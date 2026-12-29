//! What must hold after every job of every history. Each law is one sentence
//! and the code that checks it; a broken one says what it found.

use super::pipeline::{Job, Ran, Row, Tenant, deployed_afresh};
use super::platforms::{
    Address, adopts_its_own_create, deletes_first, of_the_other_kind, owner, without_kept,
};
use super::rules::{Letter, Rule, Status};
use super::vendors::Remote;
use super::wire::Trouble;
use super::world::{World, policies};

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

/// Whether *why*, a row's, is GravityZone's refusal of an update for a name that is taken, in the
/// words the mock assumes. A create's has to have a code of deploy's, `bitdefender_name_conflict`.
pub fn is_a_refused_rename(why: &str) -> bool {
    why.contains("updateCustomRule") && why.contains("A custom rule with this name already exists")
}

/// Whether *why*, a row's, says that a rule's name is taken on the tenant.
pub fn name_is_taken(why: &str) -> bool {
    let codes = [
        "splunk_saved_search_name_taken",
        "sysdig_rule_name_taken",
        "exabeam_name_conflict",
        "bitdefender_name_conflict",
        // Graph's words for a display name or alert title another rule holds.
        "with this name, title, or rule ID already exists",
    ];
    codes.iter().any(|code| why.contains(code)) || is_a_refused_rename(why)
}

/// The laws that speak of one job, by the name a failure gives them.
const AFTER_A_JOB: [(&str, AfterAJob); 10] = [
    (
        "a job without trouble succeeds",
        a_job_without_trouble_succeeds,
    ),
    ("1, a rule a person made is left alone", |world, _| {
        a_rule_made_by_hand_is_left_alone(world)
    }),
    (
        "2, no job stops a rule production runs",
        no_job_stops_what_production_runs,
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
    (
        "11, the state names every policy a job joined",
        every_policy_joined_is_in_the_state,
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

/// A job whose every request the tenants answered succeeds, but where a rule
/// that is not opentide's to take holds the name of one it deploys
/// ([`World::in_the_way`]): it fails, and says which.
fn a_job_without_trouble_succeeds(world: &World, ran: &Ran) -> Verdict {
    let failed = ran.rows.iter().filter(|row| row.status == "failed");
    let failed: Vec<&Row> = failed.collect();
    let refused = !world.in_the_way(ran).is_empty();
    let refused = refused && failed.iter().all(|row| name_is_taken(&row.why));
    let mut said = String::new();
    for row in failed {
        let mut tenants = world.pipeline.tenants.iter();
        let tenant = tenants.find(|tenant| tenant.names().any(|name| name == row.tenant));
        let state = tenant.map(|tenant| world.said_by_the_state(*tenant, row.letter));
        said.push_str(&format!("\n  {row}{}", state.unwrap_or_default()));
    }
    require!(
        ran.succeeded || ran.met.is_some() || refused,
        "the job failed, though nothing went wrong on its way{said}"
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

/// Law 2. No job stops a rule the default branch runs on a tenant that
/// accepts `RELEASE`, not for a moment, since it may be cut off at any. A pull
/// request's neither deletes, disables nor moves the copy production runs. A
/// production job may replace that copy by another, but one of the two runs
/// all the while (sysdig-1.1, Replacement: "never in zero policies").
fn no_job_stops_what_production_runs(world: &World, ran: &Ran) -> Verdict {
    let deploys = matches!(ran.job, Job::Production { .. });
    for tenant in releases(world) {
        for rule in world.main.values() {
            for held in ran.moments(tenant.host) {
                if deploys {
                    some_copy_still_runs(world, *tenant, rule, ran, held)?;
                } else {
                    productions_copy_still_runs(world, *tenant, rule, ran, held)?;
                }
            }
        }
    }
    Ok(())
}

/// Law 2 for a production job that has left *held* on *tenant*. A tuning does
/// not stand in for a rule that ran and is to run on: it finds nothing alone.
fn some_copy_still_runs(
    world: &World,
    tenant: Tenant,
    rule: &Rule,
    ran: &Ran,
    held: &[Remote],
) -> Verdict {
    let wanted = production_leaves(world, tenant, rule, ran).filter(|copy| copy.enabled);
    let Some(wanted) = wanted else {
        return Ok(());
    };
    let alike = |copy: &Remote| copy.marker.is_some() == wanted.marker.is_some();
    let mut ran_before = of(&ran.before[tenant.host], rule.letter);
    ran_before.retain(|copy| copy.enabled);
    let has_alike = ran_before.iter().any(|copy| alike(copy));
    let platform = world.pipeline.platform;
    let copies = of(held, rule.letter);
    // Deleted and not created again yet: never turned off.
    if copies.is_empty()
        && ran_before
            .iter()
            .any(|copy| deletes_first(platform, copy, &wanted))
    {
        return Ok(());
    }
    let mut running = copies.iter().filter(|copy| copy.enabled);
    require!(
        ran_before.is_empty() || running.any(|copy| alike(copy) || !has_alike),
        "{}: for a moment, no copy of rule {} ran:{}",
        tenant.host,
        rule.letter,
        shown(copies)
    );
    Ok(())
}

/// Law 2 for a job of pull requests that has left *held* on *tenant*.
fn productions_copy_still_runs(
    world: &World,
    tenant: Tenant,
    rule: &Rule,
    ran: &Ran,
    held: &[Remote],
) -> Verdict {
    for before in production_copies(world, tenant, rule.letter, ran) {
        let after = find(held, &before.id);
        require!(
            after.is_some_and(|after| after.enabled || !before.enabled),
            "{}: production's copy of rule {} went\n  before: {before}\n  after:  {}",
            tenant.host,
            rule.letter,
            after.map_or("gone".to_owned(), ToString::to_string)
        );
    }
    Ok(())
}

/// The copies of *letter* production runs on *tenant*, as they were before
/// *ran*: the one the shard binds and the one that one still replaces, or the
/// one at the address the rule derives. None for a rule the branch retired:
/// what is there is a pull request's.
fn production_copies<'r>(
    world: &World,
    tenant: Tenant,
    letter: Letter,
    ran: &'r Ran,
) -> Vec<&'r Remote> {
    let mut copies = of(&ran.before[tenant.host], letter);
    match world.pipeline.platform.address {
        Address::Recorded => {
            let mut ids = world.bound_by_shards(tenant);
            ids.extend(world.replaced_by_shards(tenant));
            copies.retain(|copy| ids.contains(&copy.id));
        }
        Address::Derived(address) => {
            let rule = &world.main[&letter];
            let id = (rule.status != Status::Removed).then(|| address(rule));
            copies.retain(|copy| id.as_ref() == Some(&copy.id));
        }
        Address::Mixed(address) => {
            let rule = &world.main[&letter];
            let mut ids = world.bound_by_shards(tenant);
            if rule.status != Status::Removed {
                ids.extend(address(rule));
            }
            copies.retain(|copy| ids.contains(&copy.id));
        }
    }
    copies
}

/// Law 3. Between jobs a tenant holds at most one copy of a rule for the
/// default branch and one for the pull requests that change it, or that
/// merged and wait for a production job to finish, beside the copies the state
/// lists for a later job to delete and those a lost state no longer names. The
/// copy of a rule whose file the branch deleted stays beside an open pull
/// request's while the job that deletes it has not finished. A
/// closed pull request's copy waits for the daily cleanup only when its own
/// cleanup met trouble ([`World::uncleaned`]).
fn a_rule_has_one_copy_per_holder(world: &World, ran: &Ran) -> Verdict {
    if ran.met.is_some() {
        return Ok(());
    }
    for tenant in world.pipeline.tenants {
        let mut listed = world.left_to_the_cleanup(*tenant);
        let replaced = world.replaced(*tenant);
        let bound = world.bound_by_shards(*tenant);
        listed.extend(replaced.difference(&bound).cloned());
        for letter in Letter::ALL {
            let mut copies = of(&ran.after[tenant.host], letter);
            copies.retain(|copy| {
                let outkinded = (tenant.host, copy.id.clone());
                !listed.contains(&copy.id)
                    && !world.uncleaned.contains(&outkinded)
                    && !is_adrift(world, *tenant, copy)
                    && !world.second_reports.contains(&outkinded)
                    && !world.outkinded.contains(&outkinded)
            });
            let changed = world.is_being_changed(letter);
            let unfinished = world.unfinished.contains(&letter);
            let undeleted =
                changed && unfinished && copies.iter().any(|copy| bound.contains(&copy.id));
            let kept = world.main.contains_key(&letter) || undeleted;
            let production = tenant.takes_releases() && kept;
            let previews = changed || unfinished;
            let holders = usize::from(production) + usize::from(previews);
            require!(
                copies.len() <= holders.max(1),
                "{}: {} copies of rule {letter}, for {holders} holders:{}{}",
                tenant.host,
                copies.len(),
                shown(copies),
                world.said_by_the_state(*tenant, letter)
            );
        }
    }
    Ok(())
}

/// Law 4. Every copy of a rule on a tenant is named by the deployment state
/// (or is at the address its file derives), unless a job was cut off or the
/// state was lost before it could be, or a cleanup left it to a production
/// that has lost its shard ([`World::adrift`]). What a production job's change
/// of kind left is a person's to remove ([`left_as_the_other_kind`]).
fn every_copy_is_named_by_the_state(world: &World, ran: &Ran) -> Verdict {
    for copy in world.unnamed() {
        let (tenant, id) = &copy;
        let held = find(&ran.after[tenant], id);
        let letter = held.and_then(owner);
        let owed = letter.is_some_and(|letter| world.owed.contains(&letter));
        let derived = match world.pipeline.platform.address {
            Address::Recorded => false,
            Address::Derived(_) => true,
            Address::Mixed(_) => {
                held.is_some_and(|copy| letter.is_some_and(|it| copy.id == it.uuid()))
            }
        };
        let rows = ran.rows.iter().filter(|row| row.id.as_ref() == Some(id));
        let rows: Vec<String> = rows.map(ToString::to_string).collect();
        let held_on = world.pipeline.tenants.iter().find(|it| it.host == *tenant);
        let other_kind = held.is_some_and(|copy| {
            held_on.is_some_and(|tenant| left_as_the_other_kind(world, *tenant, copy))
        });
        require!(
            world.adrift.contains(&copy)
                || other_kind
                || (derived && owed)
                || letter.is_some_and(|letter| left_by_hand(world, tenant, letter)),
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
/// tenant gives the ids and held no copy opentide can find is there none:
/// opentide has nothing to turn off and makes none (docs/cli/deploy.md, "or a
/// rule to disable on a platform that records its ids").
///
/// A copy of a rule whose file is gone may stay when no state names it
/// ([`World::adrift`]): the state is all that is left to find it by
/// (docs/cli/deploy.md, "only the tenants and ids the rule's shard records
/// are retired"). Where a rule keeps its name, so may a copy of a rule that
/// has another name now: opentide looks for none it no longer names
/// (sysdig-1.1, "A rename"). And so may a tuning to remove, which has no
/// marker to look for (sysdig-1.1, "A tuning carries no marker"), and a second
/// copy of a rule to delete, whose other copy the state named and the job
/// deleted.
fn production_holds_the_default_branch(world: &World, ran: &Ran) -> Verdict {
    if !matches!(ran.job, Job::Production { .. }) {
        return Ok(());
    }
    for tenant in releases(world) {
        let mut recorded = world.recorded(*tenant, &["platforms"]);
        recorded.extend(world.left_to_the_cleanup(*tenant));
        for letter in Letter::ALL {
            // A pull request's run writes over a tenant that takes both, and
            // the next production job that has the rule writes it back.
            let staged = tenant.takes_previews() && world.is_being_changed(letter);
            let by_hand = left_by_hand(world, tenant.host, letter);
            if staged || by_hand || world.owed.contains(&letter) {
                continue;
            }
            let rule = world.main.get(&letter);
            let status = rule.map(|rule| rule.status);
            let expected = rule.and_then(|rule| production_leaves(world, *tenant, rule, ran));
            let mut held = of(&ran.after[tenant.host], letter);
            let deleted_one = status == Some(Status::Removed)
                && held.len() < of(&ran.before[tenant.host], letter).len();
            let bound = world.bound_by_shards(*tenant);
            let address = rule.and_then(|rule| derived_address(world, rule));
            held.retain(|copy| {
                let staged = recorded.contains(&copy.id)
                    && !bound.contains(&copy.id)
                    && address.as_ref() != Some(&copy.id);
                let lost = rule.is_none_or(|rule| {
                    let unmarked = copy.marker.is_none() && expected.is_none();
                    let renamed = is_lost_under_another_name(world, *tenant, rule, copy);
                    unmarked || renamed || deleted_one
                });
                !(staged
                    || left_as_the_other_kind(world, *tenant, copy)
                    || lost && is_adrift(world, *tenant, copy))
            });
            let same = match (held.as_slice(), &expected) {
                ([], None) => true,
                ([copy], Some(expected)) => is_as(world, *tenant, copy, expected, &[]),
                _ => false,
            };
            require!(
                same,
                "{}: {} copies of rule {letter} ({status:?}), not as a first deploy leaves \
                 it\n  holds:{}\n  expected:{}{}{}",
                tenant.host,
                held.len(),
                shown(held.iter().copied()),
                shown(&expected),
                also_in(world, *tenant, held, expected.as_ref()),
                world.said_by_the_state(*tenant, letter)
            );
        }
    }
    Ok(())
}

/// Whether what *host* holds of *letter*'s rule is a person's to remove: the
/// default branch had its file and deleted it, and the platform does not
/// retire it from a tenant that accepts `RELEASE`
/// ([`Platform::leaves_deleted_rules`](super::platforms::Platform)). The copy
/// of a pull request that never merged is the cleanup's.
fn left_by_hand(world: &World, host: &str, letter: Letter) -> bool {
    let releases = releases(world).any(|tenant| tenant.host == host);
    let deleted = !world.main.contains_key(&letter) && world.deleted.contains(&letter);
    releases && deleted && world.pipeline.platform.leaves_deleted_rules()
}

/// Whether *copy* is what a change of kind on the default branch left on
/// *tenant*: of the other kind than its rule is there now.
fn left_as_the_other_kind(world: &World, tenant: Tenant, copy: &Remote) -> bool {
    let rule = owner(copy).and_then(|letter| world.main.get(&letter));
    let platform = world.pipeline.platform;
    (world.outkinded_by_production).contains(&(tenant.host, copy.id.clone()))
        && rule.is_none_or(|rule| of_the_other_kind(platform, copy, rule))
}

/// The copy of *rule* the production job *ran* leaves on *tenant*: a rule to
/// disable is the rule as it would run, turned off.
fn production_leaves(world: &World, tenant: Tenant, rule: &Rule, ran: &Ran) -> Option<Remote> {
    if rule.status != Status::Disabled {
        return deployed_afresh(&world.pipeline, tenant, "RELEASE", rule);
    }
    let mut found = of(&ran.before[tenant.host], rule.letter);
    found.retain(|copy| {
        !is_lost_under_another_name(world, tenant, rule, copy)
            && !of_the_other_kind(world.pipeline.platform, copy, rule)
    });
    if world.pipeline.platform.disables_only_what_is_there(rule) && found.is_empty() {
        return None;
    }
    if world.pipeline.platform.turns_off_in_place {
        let bound = world.bound_by_shards(tenant);
        let held = found.iter().find(|copy| bound.contains(&copy.id));
        if let Some(held) = held.or(found.first()) {
            return (world.pipeline.platform.turned_off)((*held).clone());
        }
    }
    let running = Rule {
        status: Status::Production,
        ..rule.clone()
    };
    let copy = deployed_afresh(&world.pipeline, tenant, "RELEASE", &running)?;
    (world.pipeline.platform.turned_off)(copy)
}

/// Whether no state names *copy*: a job was cut off, or the state was lost.
fn is_adrift(world: &World, tenant: Tenant, copy: &Remote) -> bool {
    world.adrift.contains(&(tenant.host, copy.id.clone()))
}

/// Whether *copy* is adrift under a name *rule* no longer has, where a rule
/// keeps its name: opentide looks for *rule* by the name it has now.
fn is_lost_under_another_name(world: &World, tenant: Tenant, rule: &Rule, copy: &Remote) -> bool {
    let platform = world.pipeline.platform;
    platform.keeps_names && copy.name != (platform.name)(rule) && is_adrift(world, tenant, copy)
}

/// The address the file of *rule* derives, when the platform keeps no id and
/// the rule is not one to delete.
fn derived_address(world: &World, rule: &Rule) -> Option<String> {
    match world.pipeline.platform.address {
        Address::Derived(address) if rule.status != Status::Removed => Some(address(rule)),
        Address::Mixed(address) if rule.status != Status::Removed => address(rule),
        _ => None,
    }
}

/// Law 6. A job run again with nothing changed since leaves every tenant as
/// it was, and where opentide compares first, sends no write. But a production
/// job deletes one copy of a retired rule, the one the state binds or else the
/// one the tenant holds, so run again it may delete one the cleanup would. And
/// a cleanup lists a copy it takes from a tenant's production for the next one
/// to delete (docs/cli/deploy.md, "`duplicates`"), which it is, run again.
fn running_again_changes_nothing(world: &World, ran: &Ran) -> Verdict {
    if !ran.again {
        return Ok(());
    }
    let mut deleted = false;
    for tenant in world.pipeline.tenants {
        let (before, after) = (&ran.before[tenant.host], &ran.after[tenant.host]);
        let mut kept: Vec<&Remote> = before.iter().collect();
        kept.retain(|copy| {
            let left = world.newly_listed.contains(&(tenant.host, copy.id.clone()));
            let left = left && matches!(ran.job, Job::ClosedCleanup { .. } | Job::DailyCleanup);
            find(after, &copy.id).is_some()
                || !(left || is_retired_and_the_cleanups(world, *tenant, copy))
        });
        deleted |= kept.len() < before.len();
        require!(
            kept.iter().copied().eq(after),
            "{}: the job run again changed it\n  before:{}\n  after:{}",
            tenant.host,
            shown(before),
            shown(after)
        );
    }
    // A delete of a rule that is not there is no write.
    let mut exchanges = ran.exchanges.iter();
    let write = exchanges.find(|sent| !sent.asked.reads() && sent.status != Some(404));
    require!(
        write.is_none() || deleted || !world.pipeline.platform.compares,
        "the job run again wrote: {}",
        write.expect("a write").asked
    );
    Ok(())
}

/// Whether *copy* is of a rule the default branch retired, and an inflight
/// record lists it: a pull request had it deployed before the rule went.
fn is_retired_and_the_cleanups(world: &World, tenant: Tenant, copy: &Remote) -> bool {
    let rule = owner(copy).and_then(|letter| world.main.get(&letter));
    let recorded = world.recorded(tenant, &["platforms", "displaced", "duplicates"]);
    rule.is_some_and(|rule| rule.status == Status::Removed) && recorded.contains(&copy.id)
}

/// Law 7. Once every pull request is closed and the cleanup has run, a
/// tenant that takes only `PREVIEW` holds none of opentide's rules, and one
/// that takes `RELEASE` one copy of each of the default branch's, but for the
/// copy of a merged rule whose production job failed: it waits for that job.
/// The one copy of a rule the branch disabled is off, unless a pull request
/// wrote over it since, or it is left in policies no state recorded.
fn staging_holds_nothing_of_closed_pull_requests(world: &World) -> Verdict {
    for tenant in world.pipeline.tenants {
        let held = world.pipeline.wire.rules(tenant.host);
        for letter in Letter::ALL {
            if world.unfinished.contains(&letter) || left_by_hand(world, tenant.host, letter) {
                continue;
            }
            let rule = world.main.get(&letter);
            let runs = rule.is_some_and(|rule| rule.status != Status::Removed);
            let mut copies = of(&held, letter);
            copies.retain(|copy| {
                !(is_adrift(world, *tenant, copy) || left_as_the_other_kind(world, *tenant, copy))
            });
            let off = rule.is_some_and(|rule| rule.status == Status::Disabled);
            let off = off && !world.owed.contains(&letter);
            let left_on = |copy: &&Remote| world.runs_where_no_state_says(tenant.host, copy);
            let still_on = off && copies.iter().any(|copy| copy.enabled && !left_on(copy));
            require!(
                copies.len() <= usize::from(tenant.takes_releases() && runs) && !still_on,
                "{}: a closed pull request's copy is still there:{}{}",
                tenant.host,
                shown(copies),
                world.said_by_the_state(*tenant, letter)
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
/// both, a person. A copy that is production's too stays in the policies
/// production's state records.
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
            copies.iter().any(|copy| {
                let productions = world.policies_of_production(tenant, &copy.id);
                // A copy that is production's, or that may be, since the
                // branch has the rule, on or off: what a preview may not take
                // off it stays there until the merge.
                let kept = tenant.takes_releases()
                    && (world.bound_by_shards(tenant).contains(&copy.id)
                        || world.keeps(rule.letter));
                let platform = world.pipeline.platform;
                let cut = kept.then(|| without_kept(platform, copy, &expected));
                is_as(
                    world,
                    tenant,
                    cut.as_ref().unwrap_or(copy),
                    &expected,
                    &productions,
                )
            }),
            "{host}: rule {} is not there as an open pull request has it\n  holds:{}\n  \
             expected:{}{}\n  the job said of it: {}{}",
            rule.letter,
            shown(copies.iter().copied()),
            shown([&expected]),
            also_in(world, tenant, copies, Some(&expected)),
            rows.join("; "),
            world.said_by_the_state(tenant, rule.letter)
        );
    }
    Ok(())
}

/// Law 9. A job's report says what it did: every copy that changed has a row
/// that says how, and no row claims what did not happen.
fn the_report_says_what_changed(world: &World, ran: &Ran) -> Verdict {
    for tenant in world.pipeline.tenants {
        let recorded = world.recorded(*tenant, &["platforms", "displaced", "duplicates"]);
        let bound = world.bound_by_shards(*tenant);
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
                owner(copy).is_none() && find(&ran.after[tenant.host], &copy.id).is_none()
            });
            // Two names of one tenant each retire the rule: the second finds
            // gone what the first says it deleted, or never got to ask (#5464).
            // The tenant may hold copies the delete does not name, the other
            // kind's after a change of kind: the first's delete took one.
            let retired = rows.clone();
            let retired = retired.filter(|row| row.action == "delete" && row.status == "deployed");
            let gone_by: Vec<&str> = retired.map(|row| row.tenant.as_str()).collect();
            let found_gone = |row: &Row| {
                matches!(row.status.as_str(), "skipped" | "not_attempted")
                    && gone_by.iter().any(|name| *name != row.tenant)
                    && (after.is_empty() || after.len() < before.len())
            };
            // A delete whose first answer was lost, sent again, finds the rule
            // gone. Nobody can tell then whether the first removed it or it was
            // gone before (#5153).
            let mut lost = ran.exchanges.iter().filter(|sent| {
                sent.host == tenant.host
                    && !sent.asked.reads()
                    && matches!(sent.status, None | Some(504))
            });
            let maybe_did = lost.next().is_some() && before.is_empty() && after.is_empty();
            // Turned off is production's copy, not a pull request's own, which
            // a record lists and no shard binds, and not one whose state was
            // lost under a name the rule has no more (law 5), nor what a change
            // of kind left, which no deploy writes, nor one left in policies
            // no state recorded, which the job warns of.
            let rule = world.main.get(&letter);
            let warned = (ran.text).contains("Some rules reported deployment warnings");
            let mut still_on = after.iter().filter(|copy| {
                let forgotten =
                    rule.is_some_and(|rule| is_lost_under_another_name(world, *tenant, rule, copy));
                let outkinded = (world.outkinded).contains(&(tenant.host, copy.id.clone()));
                let told = warned && world.runs_where_no_state_says(tenant.host, copy);
                copy.enabled
                    && !forgotten
                    && !outkinded
                    && !told
                    && (bound.contains(&copy.id) || !recorded.contains(&copy.id))
            });
            let off = still_on.next().is_none();
            let lie = rows.find(|row| {
                let deletes =
                    row.action == "delete" && (half_made_went || found_gone(row) || maybe_did);
                let disables = row.action == "disable" && off;
                // A create with no answer, found again by the same job.
                let one = matches!(after.as_slice(), [copy] if row.id.as_ref() == Some(&copy.id));
                let own = ran.met == Some(Trouble::Unanswered)
                    && adopts_its_own_create(world.pipeline.platform)
                    && row.action == "create"
                    && row.adopted
                    && before.is_empty()
                    && one;
                !(deletes || disables || own || is_true(row, &before, &after))
            });
            require!(
                told && lie.is_none(),
                "{}: the report does not say what happened to rule {letter}: {}\n  \
                 before:{}\n  after:{}{}",
                tenant.host,
                lie.map_or("no row".to_owned(), ToString::to_string),
                shown(before),
                shown(after),
                world.said_by_the_state(*tenant, letter)
            );
        }
    }
    Ok(())
}

/// Law 11. A job without trouble records every policy it put a rule in:
/// unrecorded, the rule would go on running there once it is disabled.
fn every_policy_joined_is_in_the_state(world: &World, ran: &Ran) -> Verdict {
    let unsaid = world.joined_unsaid(ran);
    require!(
        !matches!(ran.met, None | Some(Trouble::Refused)) || unsaid.is_empty(),
        "the job put a rule in a policy that no deployment state records: {unsaid:?}"
    );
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
        ("deployed", "create") => created && !row.adopted,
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

/// The copies of *letter*'s rule among *rules*.
fn of(rules: &[Remote], letter: Letter) -> Vec<&Remote> {
    let copies = rules.iter();
    copies.filter(|copy| owner(copy) == Some(letter)).collect()
}

fn find<'r>(rules: impl IntoIterator<Item = &'r Remote>, id: &str) -> Option<&'r Remote> {
    rules.into_iter().find(|rule| rule.id == id)
}

/// Whether *copy* on *tenant* is *expected*, whatever id the tenant gave it.
/// It may be in the policies *also* besides, and in those no state records
/// because a job was cut off or the state was lost ([`World::is_unrecorded`]).
fn is_as(world: &World, tenant: Tenant, copy: &Remote, expected: &Remote, also: &[i64]) -> bool {
    if (copy.enabled, &copy.name, &copy.body) == (expected.enabled, &expected.name, &expected.body)
    {
        return true;
    }
    let joined = policies_beyond(copy, expected);
    let excused =
        |policy: &i64| also.contains(policy) || world.is_unrecorded(tenant.host, &copy.id, *policy);
    !joined.is_empty() && joined.iter().all(excused)
}

/// The policies *copy* is in beside those of *expected*: none unless that is
/// all that tells them apart.
fn policies_beyond(copy: &Remote, expected: &Remote) -> Vec<i64> {
    let bare = |rule: &Remote| {
        let mut body = rule.body.clone();
        body["policies"].take();
        (rule.name.clone(), body)
    };
    let (mut joined, wanted) = (policies(&copy.body), policies(&expected.body));
    let left_one = wanted.iter().any(|policy| !joined.contains(policy));
    if left_one || bare(copy) != bare(expected) {
        return Vec::new();
    }
    joined.retain(|policy| !wanted.contains(policy));
    joined
}

/// Says so when one of *copies* is *expected* but for policies it is in
/// besides, and what the state knows of each.
fn also_in(
    world: &World,
    tenant: Tenant,
    copies: Vec<&Remote>,
    expected: Option<&Remote>,
) -> String {
    let mut lines = String::new();
    for (copy, expected) in copies.into_iter().zip(expected) {
        for policy in policies_beyond(copy, expected) {
            let known = world.who_knows(tenant.host, &copy.id, policy);
            lines.push_str(&format!(
                "\n  it is as expected, but also in policy {policy}, {known}"
            ));
        }
    }
    lines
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
