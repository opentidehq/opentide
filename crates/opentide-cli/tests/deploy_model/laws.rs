//! What must hold after every job of every history. Each law is one sentence
//! and the code that checks it; a broken one says what it found.

use super::pipeline::{Job, Ran, Row, Tenant, deployed_afresh};
use super::platforms::Address;
use super::rules::{Letter, Rule, Status};
use super::vendors::Remote;
use super::world::World;

/// `Err` says how a law was broken.
type Verdict = Result<(), String>;

/// A law that was broken.
pub struct Fault {
    /// Which.
    pub law: &'static str,
    /// How.
    pub how: String,
}

type AfterAJob = fn(&World, &Ran) -> Verdict;

/// The laws that speak of one job, by the name a failure gives them.
const AFTER_A_JOB: [(&str, AfterAJob); 9] = [
    (
        "a job without trouble succeeds",
        a_job_without_trouble_succeeds,
    ),
    ("1, a rule a person made is left alone", |world, _| {
        a_rule_made_by_hand_is_left_alone(world)
    }),
    (
        "2, a pull request leaves production running",
        a_pull_request_leaves_production_running,
    ),
    (
        "3, a rule has one copy for each holder",
        a_rule_has_one_copy_per_holder,
    ),
    (
        "4, the state names every copy",
        every_copy_is_named_by_the_state,
    ),
    (
        "5, production holds the default branch",
        production_holds_the_default_branch,
    ),
    (
        "6, a job run again changes nothing",
        running_again_changes_nothing,
    ),
    (
        "9, the report says what happened",
        the_report_says_what_changed,
    ),
    (
        "10, staging holds the open pull requests",
        staging_holds_the_open_pull_requests,
    ),
];

/// Checks every law that speaks of one job, after *ran*.
pub fn after_a_job(world: &World, ran: &Ran) -> Result<(), Fault> {
    for (law, holds) in AFTER_A_JOB {
        holds(world, ran).map_err(|how| Fault { law, how })?;
    }
    Ok(())
}

/// Checks the law of a history at rest: no pull request is open and the
/// cleanup has run.
pub fn at_rest(world: &World) -> Result<(), Fault> {
    staging_holds_nothing_of_closed_pull_requests(world).map_err(|how| Fault {
        law: "7, staging holds nothing of a closed pull request",
        how,
    })
}

macro_rules! require {
    ($holds:expr, $($said:tt)+) => {
        if !$holds {
            return Err(format!($($said)+));
        }
    };
}

/// A job whose every request the tenants answered succeeds, unless a person's
/// rule has the name of one of its rules: Splunk writes by name, so that rule
/// fails and nothing is written (docs/cli/deploy.md, "A saved search a person
/// made is never replaced or deleted").
fn a_job_without_trouble_succeeds(world: &World, ran: &Ran) -> Verdict {
    let in_the_way = |row: &Row| {
        let tenants = world.pipeline.tenants;
        let named = |tenant: &&Tenant| tenant.names().any(|name| name == row.tenant);
        let tenant = tenants.iter().find(named);
        let mut made = world.made_by_hand.iter();
        row.why.starts_with("splunk_saved_search_name_taken")
            && made.any(|(host, made)| {
                tenant.is_some_and(|tenant| tenant.host == *host)
                    && row.why.contains(&format!("{:?}", made.name))
            })
    };
    let mut failed = ran.rows.iter().filter(|row| row.status == "failed");
    let taken = failed.clone().next().is_some() && failed.all(in_the_way);
    require!(
        ran.succeeded || ran.met.is_some() || taken,
        "the job failed, though nothing went wrong on its way"
    );
    Ok(())
}

/// Law 1. A rule a person made in the vendor's console is never changed.
fn a_rule_made_by_hand_is_left_alone(world: &World) -> Verdict {
    for (tenant, made) in &world.made_by_hand {
        let held = world.pipeline.wire.rules(tenant);
        let now = held.iter().find(|rule| rule.id == made.id);
        require!(
            now == Some(made),
            "{tenant}: the rule a person made changed\n  made: {made}\n  now:  {}",
            now.map_or("gone".to_owned(), ToString::to_string)
        );
    }
    Ok(())
}

/// Law 2. A pull request's jobs neither delete, disable nor move a rule the
/// default branch runs on a tenant that accepts `RELEASE`.
fn a_pull_request_leaves_production_running(world: &World, ran: &Ran) -> Verdict {
    if matches!(ran.job, Job::Production { .. }) {
        return Ok(());
    }
    for tenant in releases(world) {
        for rule in world.main.values() {
            let Some(before) = production_copy(world, *tenant, rule.letter, ran) else {
                continue;
            };
            let after = find(&ran.after[tenant.host], &before.id);
            require!(
                after.is_some_and(|after| after.enabled || !before.enabled),
                "{}: production's copy of rule {} went\n  before: {before}\n  after:  {}",
                tenant.host,
                rule.letter,
                after.map_or("gone".to_owned(), ToString::to_string)
            );
        }
    }
    Ok(())
}

/// The copy of *letter* production runs on *tenant*, as it was before *ran*:
/// the one the shard binds, or the one at the address the rule derives.
/// `None` for a rule the branch retired: what is there is a pull request's.
fn production_copy<'r>(
    world: &World,
    tenant: Tenant,
    letter: Letter,
    ran: &'r Ran,
) -> Option<&'r Remote> {
    let id = match world.pipeline.platform.address {
        Address::Recorded => {
            let (repository, platform) = (&world.pipeline.repository, world.pipeline.platform);
            let mut names = tenant.names();
            names.find_map(|name| repository.shard_id(&letter.uuid(), platform.id, name))?
        }
        Address::Derived(address) => {
            let rule = &world.main[&letter];
            if rule.status == Status::Removed {
                return None;
            }
            address(rule)
        }
    };
    let before = ran.before[tenant.host].iter();
    let mut ours = before.filter(|copy| is_of(copy, letter));
    ours.find(|copy| copy.id == id)
}

/// Law 3. Between jobs a tenant holds at most one copy of a rule for the
/// default branch and one for the pull requests that change it, beside the
/// copies the state lists for the cleanup to delete and those a lost state
/// no longer names.
fn a_rule_has_one_copy_per_holder(world: &World, ran: &Ran) -> Verdict {
    if ran.met.is_some() {
        return Ok(());
    }
    for tenant in world.pipeline.tenants {
        let listed = world.recorded(*tenant, &["displaced", "duplicates"]);
        for letter in Letter::ALL {
            let mut copies = of(&ran.after[tenant.host], letter);
            copies.retain(|copy| {
                !listed.contains(&copy.id)
                    && !world.adrift.contains(&(tenant.host, copy.id.clone()))
            });
            let production = tenant.takes_releases() && world.main.contains_key(&letter);
            let holders = usize::from(production) + usize::from(world.is_being_changed(letter));
            require!(
                copies.len() <= holders.max(1),
                "{}: {} copies of rule {letter} for {holders} holders:{}",
                tenant.host,
                copies.len(),
                shown(copies)
            );
        }
    }
    Ok(())
}

/// Law 4. Every copy of a rule on a tenant is named by the deployment state
/// (or is at the address its file derives), unless a job was cut off or the
/// state was lost before it could be.
fn every_copy_is_named_by_the_state(world: &World, ran: &Ran) -> Verdict {
    for copy in world.unnamed() {
        let (tenant, id) = &copy;
        let held = find(&ran.after[tenant], id);
        let letter = held.and_then(|held| Letter::of(held.marker.as_deref()?));
        let owed = letter.is_some_and(|letter| world.owed.contains(&letter));
        let derived = matches!(world.pipeline.platform.address, Address::Derived(_));
        let rows = ran.rows.iter().filter(|row| row.id.as_ref() == Some(id));
        let rows: Vec<String> = rows.map(ToString::to_string).collect();
        require!(
            world.adrift.contains(&copy) || (derived && owed),
            "{tenant}: no deployment state names this copy:{}\n  the job said of its id: {}",
            shown(held),
            rows.join("; ")
        );
    }
    Ok(())
}

/// Law 5. After a production job, a tenant holds each rule of the default
/// branch as an empty tenant would, had the branch been deployed to it, and
/// no rule the branch does not have, beside the copies of pull requests an
/// inflight record lists for the cleanup and no shard binds.
///
/// A `DISABLED` rule is there like any other, turned off. Only where the
/// tenant gives the ids and held no copy is there none: opentide has nothing
/// to turn off and makes none (docs/cli/deploy.md, "or a rule to disable on
/// a platform that records its ids").
///
/// A copy of a rule whose file is gone may stay when no state names it
/// ([`World::adrift`]): the state is all that is left to find it by
/// (docs/cli/deploy.md, "only the tenants and ids the rule's shard records
/// are retired").
fn production_holds_the_default_branch(world: &World, ran: &Ran) -> Verdict {
    if !matches!(ran.job, Job::Production { .. }) {
        return Ok(());
    }
    for tenant in releases(world) {
        let recorded = world.recorded(*tenant, &["platforms", "displaced", "duplicates"]);
        for letter in Letter::ALL {
            // A pull request's run writes over a tenant that takes both, and
            // the next production job that has the rule writes it back.
            let staged = tenant.takes_previews() && world.is_being_changed(letter);
            if staged || world.owed.contains(&letter) {
                continue;
            }
            let rule = world.main.get(&letter);
            let status = rule.map(|rule| rule.status);
            let expected = rule.and_then(|rule| production_leaves(world, *tenant, rule, ran));
            let mut held = of(&ran.after[tenant.host], letter);
            let bound = world.bound_by_shards(*tenant);
            let address = rule.and_then(|rule| derived_address(world, rule));
            held.retain(|copy| {
                let staged = recorded.contains(&copy.id)
                    && !bound.contains(&copy.id)
                    && address.as_ref() != Some(&copy.id);
                let lost = rule.is_none() && world.adrift.contains(&(tenant.host, copy.id.clone()));
                !staged && !lost
            });
            let same = match (held.as_slice(), &expected) {
                ([], None) => true,
                ([copy], Some(expected)) => is_as(copy, expected),
                _ => false,
            };
            require!(
                same,
                "{}: rule {letter} ({status:?}) is not as a first deploy leaves it\n  \
                 holds:{}\n  expected:{}",
                tenant.host,
                shown(held),
                shown(&expected)
            );
        }
    }
    Ok(())
}

/// The copy of *rule* the production job *ran* leaves on *tenant*: a rule to
/// disable is the rule as it would run, turned off.
fn production_leaves(world: &World, tenant: Tenant, rule: &Rule, ran: &Ran) -> Option<Remote> {
    if rule.status != Status::Disabled {
        return deployed_afresh(&world.pipeline, tenant, "RELEASE", rule);
    }
    let gives_ids = matches!(world.pipeline.platform.address, Address::Recorded);
    if gives_ids && of(&ran.before[tenant.host], rule.letter).is_empty() {
        return None;
    }
    let running = Rule {
        status: Status::Production,
        ..rule.clone()
    };
    let copy = deployed_afresh(&world.pipeline, tenant, "RELEASE", &running)?;
    Some(Remote {
        enabled: false,
        ..copy
    })
}

/// The address the file of *rule* derives, when the platform keeps no id and
/// the rule is not one to delete.
fn derived_address(world: &World, rule: &Rule) -> Option<String> {
    match world.pipeline.platform.address {
        Address::Derived(address) if rule.status != Status::Removed => Some(address(rule)),
        _ => None,
    }
}

/// Law 6. A job run again with nothing changed since leaves every tenant as
/// it was, and where opentide compares first, sends no write.
fn running_again_changes_nothing(world: &World, ran: &Ran) -> Verdict {
    if !ran.again {
        return Ok(());
    }
    for (tenant, after) in &ran.after {
        let before = &ran.before[tenant];
        require!(
            before == after,
            "{tenant}: the job run again changed it\n  before:{}\n  after:{}",
            shown(before),
            shown(after)
        );
    }
    // A delete of a rule that is not there is no write.
    let mut exchanges = ran.exchanges.iter();
    let write = exchanges.find(|sent| !sent.asked.reads() && sent.status != Some(404));
    require!(
        write.is_none() || !world.pipeline.platform.compares,
        "the job run again wrote: {}",
        write.expect("a write").asked
    );
    Ok(())
}

/// Law 7. Once every pull request is closed and the cleanup has run, a
/// tenant that takes only `PREVIEW` holds none of opentide's rules, and one
/// that takes `RELEASE` only the default branch's, but for the copy of a
/// merged rule whose production job failed: it waits for that job.
fn staging_holds_nothing_of_closed_pull_requests(world: &World) -> Verdict {
    for tenant in world.pipeline.tenants {
        for copy in world.pipeline.wire.rules(tenant.host) {
            let Some(letter) = copy.marker.as_deref().and_then(Letter::of) else {
                continue;
            };
            let owed = world.owed.contains(&letter);
            let production = tenant.takes_releases() && world.main.contains_key(&letter);
            let adrift = world.adrift.contains(&(tenant.host, copy.id.clone()));
            require!(
                production || adrift || owed,
                "{}: a closed pull request's copy is still there:{}",
                tenant.host,
                shown([&copy])
            );
        }
    }
    Ok(())
}

/// Law 10. While a pull request is open, a tenant that takes previews holds
/// each rule its file asks to preview (`DEVELOPMENT`), as an empty tenant
/// would after the last pull request's run that deployed it: they share the
/// copy, and the last run's content stays. [`World::staged`] says what ends
/// that: a job that met trouble, a production job on a tenant that takes
/// both, a person.
fn staging_holds_the_open_pull_requests(world: &World, ran: &Ran) -> Verdict {
    for (host, rule) in world.staged() {
        let mut tenants = world.pipeline.tenants.iter();
        let tenant = tenants.find(|tenant| tenant.host == host);
        let tenant = *tenant.expect("a tenant of the layout");
        let expected = deployed_afresh(&world.pipeline, tenant, "PREVIEW", rule);
        let expected = expected.expect("a PREVIEW run deploys a rule in DEVELOPMENT");
        let rules = world.pipeline.wire.rules(host);
        let copies = of(&rules, rule.letter);
        let rows = ran.rows.iter().filter(|row| row.letter == rule.letter);
        let rows: Vec<String> = rows.map(ToString::to_string).collect();
        require!(
            copies.iter().any(|copy| is_as(copy, &expected)),
            "{host}: rule {} is not there as an open pull request has it\n  holds:{}\n  \
             expected:{}\n  the job said of it: {}",
            rule.letter,
            shown(copies),
            shown([&expected]),
            rows.join("; ")
        );
    }
    Ok(())
}

/// Law 9. A job's report says what it did: every copy that changed has a row
/// that says how, and no row claims what did not happen.
fn the_report_says_what_changed(world: &World, ran: &Ran) -> Verdict {
    for tenant in world.pipeline.tenants {
        for letter in Letter::ALL {
            let before = of(&ran.before[tenant.host], letter);
            let after = of(&ran.after[tenant.host], letter);
            let rows = ran.rows.iter();
            let mut rows = rows.filter(|row| {
                row.letter == letter && tenant.names().any(|name| name == row.tenant)
            });
            let told = rows.clone().next().is_some() || before == after;
            // A create that was cut off left a copy without the marker, which a
            // delete by name takes.
            let mut held = ran.before[tenant.host].iter();
            let half_made_went = held.any(|copy| {
                copy.marker.is_none() && find(&ran.after[tenant.host], &copy.id).is_none()
            });
            // Two names of one tenant each retire the rule: the second finds
            // gone what the first says it deleted.
            let mut told_of_it = rows.clone();
            let one_did = told_of_it.any(|row| row.action == "delete" && row.status == "deployed");
            let found_gone = |row: &Row| row.status == "skipped" && one_did && after.is_empty();
            let lie = rows.find(|row| {
                let deletes = row.action == "delete" && (half_made_went || found_gone(row));
                !(deletes || is_true(row, &before, &after))
            });
            require!(
                told && lie.is_none(),
                "{}: the report does not say what happened to rule {letter}: {}\n  \
                 before:{}\n  after:{}",
                tenant.host,
                lie.map_or("no row".to_owned(), ToString::to_string),
                shown(before),
                shown(after)
            );
        }
    }
    Ok(())
}

/// Whether *row* tells what happened to the copies of its rule. A `failed`
/// row claims nothing of the tenant.
fn is_true(row: &Row, before: &[&Remote], after: &[&Remote]) -> bool {
    let was = |id: &str| find(before.iter().copied(), id);
    let is = |id: &str| find(after.iter().copied(), id);
    let gone = |id: &str| is(id).is_none();
    let created = after.iter().any(|copy| was(&copy.id).is_none());
    match (row.status.as_str(), row.action.as_str()) {
        ("deployed", "create") => created != row.adopted,
        ("deployed", "unchanged") => {
            let kept = before.iter().filter(|copy| !row.removed.contains(&copy.id));
            kept.eq(after)
        }
        ("deployed", "disable") => after.iter().all(|copy| !copy.enabled),
        ("deployed", "delete") => after.len() < before.len(),
        // An `update` whose rule was gone made it again, and names its new id
        // (docs/cli/deploy.md, "`external_id`").
        ("deployed", "update") => !created || row.id.as_deref().is_some_and(|id| !gone(id)),
        ("deployed", _) => !after.is_empty(),
        ("skipped" | "not_attempted", _) => before == after,
        ("deleted", _) => row.id.as_deref().is_some_and(gone),
        ("left", _) => row.id.as_deref().is_none_or(|id| was(id) == is(id)),
        _ => true,
    }
}

fn releases(world: &World) -> impl Iterator<Item = &'static Tenant> {
    let tenants = world.pipeline.tenants.iter();
    tenants.filter(|tenant| tenant.takes_releases())
}

/// Whether *copy* carries the marker of *letter*'s rule.
fn is_of(copy: &Remote, letter: Letter) -> bool {
    copy.marker.as_deref() == Some(letter.uuid().as_str())
}

/// The copies of *letter*'s rule among *rules*.
fn of(rules: &[Remote], letter: Letter) -> Vec<&Remote> {
    rules.iter().filter(|copy| is_of(copy, letter)).collect()
}

fn find<'r>(rules: impl IntoIterator<Item = &'r Remote>, id: &str) -> Option<&'r Remote> {
    rules.into_iter().find(|rule| rule.id == id)
}

/// Whether *copy* is *expected*, whatever id the tenant gave it.
fn is_as(copy: &Remote, expected: &Remote) -> bool {
    copy.enabled == expected.enabled && copy.name == expected.name && copy.body == expected.body
}

/// *copies*, one a line.
fn shown<'r>(copies: impl IntoIterator<Item = &'r Remote>) -> String {
    let mut lines = String::new();
    for copy in copies {
        lines.push_str("\n    ");
        lines.push_str(&copy.to_string());
    }
    if lines.is_empty() {
        " nothing".to_owned()
    } else {
        lines
    }
}
