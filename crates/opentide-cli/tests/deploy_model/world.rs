//! The world a history plays in: people who open, push, merge and close pull
//! requests or reach into a vendor's console, and the jobs that follow.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

use super::laws::{is_a_refused_rename, name_is_taken};
use super::ops::Op;
use super::pipeline::{Job, Layout, Pipeline, Ran, Tenant, branch};
use super::platforms::{Address, Platform, of_the_other_kind, owner};
use super::repository::{RECORDS, SHARDS};
use super::rules::{Change, Files, Letter, NotNow, Rule, Status, title};
use super::vendors::Remote;
use super::wire::Trouble;

/// An open pull request.
struct Pull {
    number: u64,
    /// The rule files it changes: `None` for one it deletes.
    edits: BTreeMap<Letter, Option<Rule>>,
    /// The default branch's rules when it was last pushed.
    base: Files,
}

impl Pull {
    /// The rule files of its merge with *main*.
    fn merged_into(&self, main: &Files) -> Files {
        let mut files = main.clone();
        for (letter, rule) in &self.edits {
            match rule {
                Some(rule) => files.insert(*letter, rule.clone()),
                None => files.remove(letter),
            };
        }
        files
    }

    /// Whether *main* changed a rule it changes since its last push. The
    /// forge neither builds nor merges it until a push settles the conflict.
    fn conflicts_with(&self, main: &Files) -> bool {
        self.edits
            .keys()
            .any(|letter| main.get(letter) != self.base.get(letter))
    }
}

/// A rule's copy on a tenant that takes previews, as the last pull request
/// that deployed it there left it.
#[derive(Default)]
struct Staged {
    /// The rule, as that pull request had it: `None` when a job that met
    /// trouble, a person or production may have changed the copy since.
    rule: Option<Rule>,
    /// The open pull requests that deployed it.
    by: BTreeSet<u64>,
    /// Those of them whose jobs all met trouble: they may have deployed nothing.
    unsure: BTreeSet<u64>,
    /// Those the inflight record lists on it, and whether it surely does.
    listed: BTreeMap<u64, bool>,
    /// It is production's own, or stands beside it: no pull request takes
    /// production's away, so a new name leaves this one.
    beside: bool,
}

impl Staged {
    /// Whether an open pull request deployed the copy, or the record may list
    /// one that is open no more: that one still holds a rename back.
    fn matters(&self) -> bool {
        !self.by.is_empty() || !self.listed.is_empty()
    }
}

/// Where [`Staged`] is: the tenant's host, the rule, and, where a rule keeps its
/// name ([`Platform::keeps_names`]), that name, since each is a copy of its own.
type Place = (&'static str, Letter, String);

/// The last job, for a person to run again.
struct Last {
    job: Job,
    met_trouble: bool,
    /// It succeeded with no trouble, and nothing has changed since.
    settled: bool,
    /// The copies it listed for the next cleanup.
    listed: BTreeSet<(&'static str, String)>,
}

/// The world.
pub struct World {
    /// The repository, its jobs and its tenants.
    pub pipeline: Pipeline,
    /// The default branch's rules.
    pub main: Files,
    /// Rules a person made in a vendor's console, by host, as they made them,
    /// and those a tenant came with.
    pub made_by_hand: Vec<(&'static str, Remote)>,
    /// Copies no deployment state names because a job was cut off or the
    /// state was lost, by host and id: the rule's next deploy finds them.
    pub adrift: BTreeSet<(&'static str, String)>,
    /// The second reports of one Carbon Black Cloud IOC (`<id>#<number>`), by
    /// host and id: a rename that was cut off leaves the old report beside the
    /// new one until the rule's next deploy, which takes the IOC out of every
    /// other report (docs/usage/platforms/carbon-black-cloud.md), or its
    /// pull request closes.
    pub second_reports: BTreeSet<(&'static str, String)>,
    /// Copies a change of kind left ([`of_the_other_kind`]), by host and id: a
    /// job deployed their rule as the other kind, beside them.
    pub outkinded: BTreeSet<(&'static str, String)>,
    /// Those of them a production job left: the default branch changed the
    /// rule's kind, and what it had is a person's to remove.
    pub outkinded_by_production: BTreeSet<(&'static str, String)>,
    /// Copies of closed pull requests whose cleanup met trouble, by host and
    /// id: the record still names each, and the daily cleanup deletes it
    /// (docs/cli/deploy-cleanup.md, "deploy retire-staging").
    pub uncleaned: BTreeSet<(&'static str, String)>,
    /// Rules whose file the default branch had and deleted.
    pub deleted: BTreeSet<Letter>,
    /// Rules whose shard was lost and that no production job has deployed
    /// since: no state says which copy is production's.
    shard_lost: BTreeSet<Letter>,
    /// Policies a rule is in that no deployment state records, by host, rule
    /// id and policy id, because a job was cut off or the state was lost.
    /// opentide leaves such a policy as it is, and says so
    /// (`sysdig_policy_unrecorded`; sysdig-1.1, "Reconcile").
    unrecorded: BTreeSet<Joined>,
    /// Policies a rule is in, by host, rule id and policy id, that the state
    /// recorded for it until a job let go of them.
    forgotten: BTreeSet<Joined>,
    /// Rules whose copy no job has brought in step with the default branch
    /// since something else changed one of them: a merge whose production
    /// job failed, a pull request's run on a shared tenant, a person.
    pub owed: BTreeSet<Letter>,
    /// Rules that merged and whose production job has not succeeded since.
    pub unfinished: BTreeSet<Letter>,
    /// What open pull requests deployed.
    staged: BTreeMap<Place, Staged>,
    pulls: BTreeMap<u8, Pull>,
    last: Option<Last>,
    /// The copies the last job listed for the next cleanup, before a person
    /// ran it again: `displaced` and `duplicates` in the inflight records.
    pub newly_listed: BTreeSet<(&'static str, String)>,
    /// The newest production job, when it failed: a person runs it again,
    /// once the rules in its way are gone ([`World::in_the_way`]).
    failed_production: Option<(Job, BTreeSet<(&'static str, String)>)>,
    /// How often the daily cleanup of a history at rest has run.
    cleaned: u8,
}

/// A policy a rule is in: the host, the rule's id and the policy's.
pub type Joined = (&'static str, String, i64);

impl World {
    /// A repository with no rule, and empty tenants.
    pub fn new(platform: &'static Platform, layout: Layout) -> Self {
        let pipeline = Pipeline::new(platform, layout.tenants());
        let held = pipeline.holdings().into_iter();
        let made_by_hand =
            held.flat_map(|(host, rules)| rules.into_iter().map(move |it| (host, it)));
        Self {
            made_by_hand: made_by_hand.collect(),
            pipeline,
            main: Files::new(),
            adrift: BTreeSet::new(),
            second_reports: BTreeSet::new(),
            outkinded: BTreeSet::new(),
            outkinded_by_production: BTreeSet::new(),
            uncleaned: BTreeSet::new(),
            deleted: BTreeSet::new(),
            shard_lost: BTreeSet::new(),
            unrecorded: BTreeSet::new(),
            forgotten: BTreeSet::new(),
            owed: BTreeSet::new(),
            unfinished: BTreeSet::new(),
            staged: BTreeMap::new(),
            pulls: BTreeMap::new(),
            last: None,
            newly_listed: BTreeSet::new(),
            failed_production: None,
            cleaned: 0,
        }
    }

    /// Plays *op*: the job it started, if any. `Err` when it does not apply.
    pub fn play(&mut self, op: Op) -> Result<Option<Ran>, NotNow> {
        match op {
            Op::Push(slot, letter, change) => self.push(slot, letter, change).map(Some),
            Op::Merge(slot) => self.merge(slot).map(Some),
            Op::Close(slot) => self.close(slot).map(Some),
            Op::DailyCleanup => Ok(Some(self.run(Job::DailyCleanup))),
            Op::RunAgain => self.run_again().map(Some),
            Op::Trouble(at, trouble) => {
                self.pipeline.trouble = Some((usize::from(at), trouble));
                Ok(None)
            }
            Op::PersonCreates(tenant, letter) => {
                let host = self.tenant(tenant)?.host;
                let made = self.pipeline.wire.with(host, |vendor| {
                    let id = vendor.person_creates(&title(letter, 1))?;
                    vendor.rules().into_iter().find(|rule| rule.id == id)
                });
                self.made_by_hand.push((host, made.ok_or(NotNow)?));
                Ok(None)
            }
            Op::PersonDeletes(tenant, letter) => {
                let tenant = self.tenant(tenant)?;
                let copies = self.pipeline.wire.rules(tenant.host);
                let copy = copies.iter().find(|copy| owner(copy) == Some(letter));
                let id = &copy.ok_or(NotNow)?.id;
                let wire = &self.pipeline.wire;
                wire.with(tenant.host, |vendor| vendor.person_deletes(id));
                if tenant.takes_releases() {
                    self.owed.insert(letter);
                }
                self.no_longer_known(tenant, letter);
                self.unsettle();
                Ok(None)
            }
            Op::LoseState => {
                let shards = self.pipeline.repository.records(SHARDS);
                let had_one =
                    |letter: &Letter| shards.iter().any(|it| it["object_uuid"] == letter.uuid());
                self.shard_lost
                    .extend(Letter::ALL.into_iter().filter(had_one));
                self.pipeline.repository.lose_state();
                for staged in self.staged.values_mut() {
                    staged.listed.clear();
                }
                self.adrift = self.unnamed();
                self.unrecorded = &self.held_policies() - &self.recorded_policies();
                self.unsettle();
                Ok(None)
            }
        }
    }

    /// The next job that brings the history to rest, `None` once it is: a
    /// job that met trouble and a production job that failed run again, the
    /// pull requests still open close, and the daily cleanup runs, twice when
    /// the first leaves a record: it lists there a rule that production might
    /// have taken, for the next to delete (docs/cli/deploy-cleanup.md, "deploy
    /// retire-staging").
    pub fn rest(&mut self) -> Option<Ran> {
        self.pipeline.trouble = None;
        if self.last.as_ref().is_some_and(|last| last.met_trouble) {
            return self.run_again().ok();
        }
        if let Some((job, in_the_way)) = self.failed_production.take() {
            for (host, id) in in_the_way {
                self.made_by_hand
                    .retain(|(at, made)| (*at, &made.id) != (host, &id));
                let wire = &self.pipeline.wire;
                wire.with(host, |vendor| vendor.person_deletes(&id));
            }
            return Some(self.run(job));
        }
        if let Some(slot) = self.pulls.keys().next().copied() {
            return self.close(slot).ok();
        }
        let records = self.pipeline.repository.records(RECORDS);
        if self.cleaned == 2 || (self.cleaned == 1 && records.is_empty()) {
            return None;
        }
        self.cleaned += 1;
        Some(self.run(Job::DailyCleanup))
    }

    /// The rules that failed *ran*, by host and id: a row of it says that
    /// one has the name of the rule it deploys, and that one is a person's, or
    /// a tuning no state names, which carries nothing to know it by
    /// (docs/cli/deploy-cleanup.md, "Rules found by their marker"). A person deletes
    /// it, as the row says.
    pub fn in_the_way(&self, ran: &Ran) -> BTreeSet<(&'static str, String)> {
        let mut found = BTreeSet::new();
        for tenant in self.pipeline.tenants {
            let rules = self.pipeline.wire.rules(tenant.host);
            let not_ours = rules.into_iter().filter(|rule| {
                let made = self.made_by_hand.iter();
                let mut made = made.filter(|(host, _)| *host == tenant.host);
                made.any(|(_, made)| made.id == rule.id)
                    || rule.marker.is_none()
                        && self.adrift.contains(&(tenant.host, rule.id.clone()))
            });
            let said: Vec<(Letter, &str)> = (ran.rows.iter())
                .filter(|row| row.status == "failed" && name_is_taken(&row.why))
                .filter(|row| tenant.names().any(|name| name == row.tenant))
                .map(|row| (row.letter, row.why.as_str()))
                .collect();
            let blames = |rule: &Remote, why: &str| {
                let id = rule.id.as_str();
                let mut words = why.split(|letter: char| !letter.is_ascii_digit());
                words.any(|word| word == id)
                    || why.contains(&format!("{id:?}"))
                    // Exabeam names a rule by its uuid, unquoted.
                    || id.contains('-') && why.contains(id)
                    // GravityZone refuses a name, and names no rule.
                    || why.contains("bitdefender_name_conflict")
                        && why.contains(&format!("{:?}", rule.name))
            };
            // Graph names no rule, nor does GravityZone for an update: the one
            // in the way has the name the failed rule has on a branch.
            let holds = |name: &str, letter: Letter, why: &str| {
                let pulls = self
                    .pulls
                    .values()
                    .filter_map(|pull| pull.edits.get(&letter));
                let mut files = pulls.flatten().chain(self.main.get(&letter));
                (why.contains("with this name, title, or rule ID") || is_a_refused_rename(why))
                    && files.any(|rule| rule.title() == name)
            };
            let found_here = not_ours.filter(|rule| {
                said.iter()
                    .any(|(letter, why)| blames(rule, why) || holds(&rule.name, *letter, why))
            });
            found.extend(found_here.map(|rule| (tenant.host, rule.id)));
        }
        found
    }

    /// Pushes *change* to the pull request in *slot*, opened when it is not.
    fn push(&mut self, slot: u8, letter: Letter, change: Change) -> Result<Ran, NotNow> {
        let main = self.main.get(&letter);
        let edited = self.pulls.get(&slot);
        let edited = edited.and_then(|pull| pull.edits.get(&letter));
        let current = edited.map_or(main, Option::as_ref);
        let mut after = change.after(letter, current)?;
        if let (Some(rule), Some(main)) = (&mut after, main) {
            rule.version = rule.version.max(main.version + 1);
        }
        let number = 41 + self.pipeline.forge.len() as u64;
        let pull = self.pulls.entry(slot).or_insert_with(|| Pull {
            number,
            edits: BTreeMap::new(),
            base: Files::new(),
        });
        pull.edits.insert(letter, after);
        pull.base = self.main.clone();
        self.pipeline.forge.insert(pull.number, "open");
        let files = pull.merged_into(&self.main);
        let repository = &self.pipeline.repository;
        let platform = self.pipeline.platform;
        let commit =
            repository.commit_branch(&branch(pull.number), &files, &|rule| platform.yaml(rule));
        // A file the default branch has just so is no change.
        let main = &self.main;
        let changed = pull.edits.iter();
        let changed = changed.filter(|(letter, rule)| main.get(letter) != rule.as_ref());
        let job = Job::Staging {
            number: pull.number,
            commit,
            letters: changed.map(|(letter, _)| *letter).collect(),
        };
        Ok(self.run(job))
    }

    fn merge(&mut self, slot: u8) -> Result<Ran, NotNow> {
        let pull = self.pulls.get(&slot).ok_or(NotNow)?;
        if pull.conflicts_with(&self.main) {
            return Err(NotNow);
        }
        let pull = self.pulls.remove(&slot).ok_or(NotNow)?;
        self.no_longer_open(pull.number);
        self.pipeline.forge.insert(pull.number, "merged");
        let main = pull.merged_into(&self.main);
        let had = self.main.keys().filter(|letter| !main.contains_key(letter));
        self.deleted.extend(had);
        self.main = main;
        let letters: Vec<Letter> = pull.edits.keys().copied().collect();
        self.owed.extend(&letters);
        let repository = &self.pipeline.repository;
        let platform = self.pipeline.platform;
        let before = repository.tip();
        repository.write_main_rules(&self.main, &|rule| platform.yaml(rule));
        let commit = repository.commit_main(&format!("Merge pull request #{}", pull.number));
        Ok(self.run(Job::Production {
            before,
            commit,
            letters,
        }))
    }

    fn close(&mut self, slot: u8) -> Result<Ran, NotNow> {
        let number = self.pulls.remove(&slot).ok_or(NotNow)?.number;
        self.no_longer_open(number);
        self.pipeline.forge.insert(number, "closed");
        Ok(self.run(Job::ClosedCleanup { number }))
    }

    fn run_again(&mut self) -> Result<Ran, NotNow> {
        let last = self.last.as_ref().ok_or(NotNow)?;
        let (job, settled) = (last.job.clone(), last.settled);
        self.newly_listed.clone_from(&last.listed);
        let mut ran = self.run(job);
        ran.again = settled && ran.met.is_none();
        Ok(ran)
    }

    /// Runs *job*, and notes what it settled and what it left open.
    fn run(&mut self, job: Job) -> Ran {
        let recorded = self.recorded_policies();
        let listed = self.listed_for_the_cleanup();
        let ran = self.pipeline.run(job);
        self.forgotten.extend(recorded);
        let (now, held) = (self.recorded_policies(), self.held_policies());
        self.forgotten
            .retain(|joined| held.contains(joined) && !now.contains(joined));
        self.unrecorded
            .retain(|joined| held.contains(joined) && !now.contains(joined));
        if !matches!(ran.met, None | Some(Trouble::Refused)) {
            let unrecorded = &(&held - &now) - &self.forgotten;
            self.unrecorded.extend(unrecorded);
        }
        // A job that says it succeeded is taken at its word, though a tenant
        // refused a request: no person runs it again.
        let settled = ran.succeeded && matches!(ran.met, None | Some(Trouble::Refused));
        match &ran.job {
            Job::Production { letters, .. } => {
                for letter in letters {
                    if settled {
                        self.owed.remove(letter);
                        self.unfinished.remove(letter);
                        self.shard_lost.remove(letter);
                    } else {
                        self.owed.insert(*letter);
                        self.unfinished.insert(*letter);
                    }
                }
                self.failed_production =
                    (!settled).then(|| (ran.job.clone(), self.in_the_way(&ran)));
                self.read_promoted_statuses();
            }
            Job::Staging { letters, .. } if self.shares_a_tenant() => self.owed.extend(letters),
            _ => {}
        }
        self.note_outkinded(&ran);
        self.note_staged(&ran, settled);
        self.note_copies_adrift(&ran);
        self.note_uncleaned(&ran);
        self.last = Some(Last {
            job: ran.job.clone(),
            met_trouble: ran.met.is_some(),
            settled,
            listed: &self.listed_for_the_cleanup() - &listed,
        });
        ran
    }

    /// Notes the copies *ran* deployed their rule beside, as the other kind.
    fn note_outkinded(&mut self, ran: &Ran) {
        let platform = self.pipeline.platform;
        let (number, letters) = match &ran.job {
            Job::Staging {
                number, letters, ..
            } => (Some(*number), letters),
            Job::Production { letters, .. } => (None, letters),
            _ => return,
        };
        let is_other = |copy: &&Remote, rule: &Rule| of_the_other_kind(platform, copy, rule);
        let mut left = Vec::new();
        let mut back = Vec::new();
        for letter in letters {
            let rule = match number {
                Some(number) => self.previewed(number, *letter),
                None => self.main.get(letter),
            };
            let Some(rule) = rule else { continue };
            // A job says nothing of a tenant it does not write to.
            let written = |it: &&Tenant| match number {
                Some(_) => it.takes_previews(),
                None => it.takes_releases(),
            };
            for tenant in self.pipeline.tenants.iter().filter(written) {
                let after = ran.after[tenant.host].iter();
                let of_it = after.filter(|copy| owner(copy) == Some(*letter));
                let (other, same): (Vec<_>, Vec<_>) = of_it.partition(|copy| is_other(copy, rule));
                if same.is_empty() {
                    // A production job that retires or disables the rule leaves a
                    // copy of the other kind to a person only when it says which,
                    // and where: by the tenant's name in the platform's file.
                    let named = |line: &str| {
                        let mut names = tenant.names();
                        names.any(|name| line.contains(&format!("tenant {name} ")))
                    };
                    let told = |copy: &&&Remote| {
                        ran.text.lines().any(|line| {
                            line.contains("harfanglab_rule_leftover")
                                && named(line)
                                && line.contains(&copy.id)
                        })
                    };
                    let name = |copy: &&Remote| (tenant.host, copy.id.clone());
                    let ended = matches!(rule.status, Status::Removed | Status::Disabled);
                    if number.is_none() && ended {
                        left.extend(other.iter().filter(told).map(name));
                    }
                    continue;
                }
                // Beside a pull request's copy, production's own is no leftover.
                let beside = number.is_some() && tenant.takes_releases();
                let main = self.main.get(letter).filter(|_| beside);
                let left_over = |copy: &&&Remote| main.is_none_or(|main| is_other(copy, main));
                let name = |copy: &&Remote| (tenant.host, copy.id.clone());
                left.extend(other.iter().filter(left_over).map(name));
                back.extend(same.iter().map(name));
            }
        }
        for copy in back {
            self.outkinded.remove(&copy);
            self.outkinded_by_production.remove(&copy);
        }
        if number.is_none() {
            self.outkinded_by_production.extend(left.iter().cloned());
        }
        self.outkinded.extend(left);
    }

    /// Notes what *ran* did to the copies of pull requests. Of a job that did
    /// not succeed (not *settled*) nothing is known, a production job writes
    /// over a tenant that takes both, and a cleanup may delete a copy whose
    /// open pull requests no record surely lists: their jobs met trouble, or
    /// the state was lost since.
    fn note_staged(&mut self, ran: &Ran, settled: bool) {
        let job = &ran.job;
        if settled {
            self.no_longer_listed(job);
        }
        let tenants = self.pipeline.tenants.iter().copied();
        let previews = tenants.filter(|tenant| tenant.takes_previews());
        for tenant in previews {
            match job {
                Job::Staging {
                    number, letters, ..
                } => {
                    for letter in letters {
                        if !self.waits_for_another(tenant, *number, *letter, ran) {
                            self.note_preview(tenant, *number, *letter, settled);
                        }
                    }
                }
                Job::Production { letters, .. } if tenant.takes_releases() => {
                    for letter in letters {
                        self.no_longer_known(tenant, *letter);
                        self.no_longer_surely_listed(tenant, *letter);
                    }
                }
                Job::Production { .. } => {}
                Job::ClosedCleanup { .. } | Job::DailyCleanup => {
                    let staged = self.staged.values_mut();
                    let unlisted = staged.filter(|staged| !staged.listed.values().any(|&it| it));
                    unlisted.for_each(|staged| staged.rule = None);
                }
            }
        }
    }

    /// Notes what the staging job of the pull request *number* did to
    /// *letter*'s copy on *tenant*. It deploys a rule in `DEVELOPMENT`. A new
    /// name moves a copy another open pull request deployed too. Where only
    /// previews go, that copy stays as it was (docs/usage/platforms/splunk.md, "Splunk's
    /// renamed rules"). Where releases go too, and where a HarfangLab rule
    /// changes its kind on any tenant, the record lists this pull
    /// request alone on the new name, and a cleanup deletes the old one: the
    /// other "binds its own again on its next run" (the same page, "Pull-request
    /// runs: the inflight id record").
    fn note_preview(&mut self, tenant: Tenant, number: u64, letter: Letter, settled: bool) {
        let Some(rule) = self.previewed(number, letter).cloned() else {
            return;
        };
        let address = self.pipeline.platform.address;
        let place = self.place(tenant, &rule);
        self.leave_other_names(number, &place, settled);
        // A copy production deploys is not listed: it is at the address the
        // file derives, or the shard binds its id.
        let production = self.main.get(&letter).map(|main| self.place(tenant, main));
        let listed = !(tenant.takes_releases() && production.as_ref() == Some(&place));
        let beside = self.beside_production(tenant, letter);
        let staged = self.staged.entry(place).or_default();
        staged.beside = beside;
        let moves = match (address, &staged.rule) {
            (Address::Recorded, _) => Some(false),
            (Address::Derived(address), Some(held)) => Some(address(held) != address(&rule)),
            (Address::Derived(_), None) => None,
            (Address::Mixed(address), Some(held)) => Some(address(held) != address(&rule)),
            (Address::Mixed(_), None) => None,
        };
        let relisted = tenant.takes_releases() || matches!(address, Address::Mixed(_));
        if settled && moves == Some(true) && relisted {
            staged.listed.clear();
        }
        let mut others = staged.listed.iter().filter(|(other, _)| **other != number);
        let shared = others.clone().next().is_some();
        let surely_shared = others.any(|(_, surely)| *surely);
        if settled && moves == Some(true) && surely_shared {
            return;
        }
        let deployed = settled && (moves == Some(false) || !shared);
        staged.rule = deployed.then_some(rule);
        if settled {
            staged.unsure.remove(&number);
        } else if !staged.by.contains(&number) {
            staged.unsure.insert(number);
        }
        staged.by.insert(number);
        staged.listed.insert(number, deployed && listed);
    }

    fn place(&self, tenant: Tenant, rule: &Rule) -> Place {
        let platform = self.pipeline.platform;
        let name = platform.keeps_names.then(|| (platform.name)(rule));
        (tenant.host, rule.letter, name.unwrap_or_default())
    }

    /// Whether the copy pull requests deploy of *letter* on *tenant* is the one
    /// production's shard binds, or replaces it when they merge; or stands beside
    /// production's, which no shard binds.
    fn beside_production(&self, tenant: Tenant, letter: Letter) -> bool {
        let state = self.state_of(tenant, letter);
        let ids = |of: &'static str| {
            let entries = state.iter();
            let bindings =
                entries.filter(move |(kind, _, list, _)| (*kind, *list) == (of, "platforms"));
            bindings.map(|(.., binding)| (id_of(binding), replaced(binding)))
        };
        let production: BTreeSet<String> = ids("shard").map(|(id, _)| id).collect();
        let mut previews = ids("record");
        // Production's state is lost, or not written yet: its rule stands, and
        // no pull request's rename may take another's copy away (#4943).
        if production.is_empty() {
            return tenant.takes_releases() && self.keeps(letter);
        }
        previews.all(|(id, replaces)| {
            production.contains(&id) || replaces.is_some_and(|id| production.contains(&id))
        })
    }

    /// Whether *ran*, the staging job of the pull request *number*, left
    /// *letter* alone on *tenant* and may: its new name would take the place of
    /// the one copy the record holds beside production's, and another pull
    /// request uses that one ("A block renamed again, to a third name, while
    /// another open change also lists the binding is not deployed under it",
    /// docs/cli/deploy-state.md, "Pull-request runs: the inflight id record").
    fn waits_for_another(&self, tenant: Tenant, number: u64, letter: Letter, ran: &Ran) -> bool {
        let mut rows = ran.rows.iter();
        let skipped = rows.any(|row| {
            let here = tenant.names().any(|name| name == row.tenant);
            here && row.letter == letter && row.status == "skipped"
        });
        if skipped
            && self.pipeline.platform.skips_a_renamed_preview()
            && self.is_kept_under_its_old_name(tenant, number, letter, ran)
        {
            return true;
        }
        let mut copies = self.staged.iter();
        let shared = copies.any(|((host, rule, _), staged)| {
            let mut users = staged.by.iter().chain(staged.listed.keys());
            (*host, *rule) == (tenant.host, letter) && users.any(|user| *user != number)
        });
        let state = self.state_of(tenant, letter);
        // Production's state may be lost, or not written yet (#4943).
        let bound = state.iter().any(|(kind, ..)| *kind == "shard");
        let production = bound || (tenant.takes_releases() && self.keeps(letter));
        // One that merged stays listed as open until a production job runs.
        let shared = shared || self.record_lists_another(tenant, number, letter);
        skipped && shared && production && self.pipeline.platform.keeps_names
    }

    /// Whether *tenant*, which production uses, held *letter* before *ran*
    /// under other names than the pull request *number* gives it, and not as
    /// that pull request's own copy: one the record binds "for this change
    /// alone" of "a rule production does not deploy" moves with the rename
    /// (docs/usage/platforms/carbon-black-cloud.md).
    fn is_kept_under_its_old_name(
        &self,
        tenant: Tenant,
        number: u64,
        letter: Letter,
        ran: &Ran,
    ) -> bool {
        let Some(rule) = self.previewed(number, letter) else {
            return false;
        };
        let name = (self.pipeline.platform.name)(rule);
        let before = ran.before[tenant.host].iter();
        let mut held = before.filter(|copy| owner(copy) == Some(letter)).peekable();
        let renamed = held.peek().is_some() && held.all(|copy| copy.name != name);
        let platform = self.pipeline.platform.id;
        let records = self.pipeline.repository.records(RECORDS).into_iter();
        let mut records = records.filter(|record| record["object_uuid"] == letter.uuid());
        let alone = records.any(|record| {
            tenant.names().any(|name| {
                let changes = record["changes"][platform][name].as_array();
                let numbers = changes.map(|changes| changes.iter().map(|it| &it["number"]));
                numbers.is_some_and(|numbers| numbers.eq([&Value::from(number)]))
            })
        });
        let its_own = alone && !self.production_deploys(letter);
        tenant.takes_releases() && renamed && !its_own
    }

    /// Whether the inflight record lists another pull request than *number* on
    /// *letter*'s binding for *tenant*.
    fn record_lists_another(&self, tenant: Tenant, number: u64, letter: Letter) -> bool {
        let platform = self.pipeline.platform.id;
        let mut records = self.pipeline.repository.records(RECORDS).into_iter();
        records.any(|record| {
            tenant.names().any(|name| {
                let changes = record["changes"][platform][name].as_array();
                let mut listed = changes.into_iter().flatten();
                let another = listed.any(|change| change["number"] != number);
                another && record["object_uuid"] == letter.uuid()
            })
        })
    }

    /// Whether the default branch keeps *letter* on its tenants, on or off.
    pub fn keeps(&self, letter: Letter) -> bool {
        let rule = self.main.get(&letter);
        rule.is_some_and(|rule| rule.status != Status::Removed)
    }

    /// Whether a production job deploys *letter*, by the default branch.
    fn production_deploys(&self, letter: Letter) -> bool {
        let rule = self.main.get(&letter);
        rule.is_some_and(|rule| !matches!(rule.status, Status::Disabled | Status::Removed))
    }

    /// The pull request *number* deploys the copy at *place*, and no other of
    /// its rule. Beside production's rule, which a pull request never replaces,
    /// the copy it had is left to the others that use it; without one, they
    /// share a single copy, which a new name replaces (sysdig-1.1, "A run that
    /// cannot persist state"), or may have when the job was not *settled*.
    fn leave_other_names(&mut self, number: u64, place: &Place, settled: bool) {
        self.staged.retain(|other, staged| {
            if other == place || (other.0, other.1) != (place.0, place.1) {
                return true;
            }
            staged.by.remove(&number);
            staged.listed.remove(&number);
            if !staged.beside || staged.by.is_subset(&staged.unsure) {
                staged.rule = None;
            }
            (staged.beside || !settled) && staged.matters()
        });
    }

    /// The rule *letter* as the open pull request *number* asks to preview it.
    fn previewed(&self, number: u64, letter: Letter) -> Option<&Rule> {
        let mut pulls = self.pulls.values();
        let pull = pulls.find(|pull| pull.number == number)?;
        let rule = pull.edits.get(&letter)?.as_ref();
        rule.filter(|rule| rule.status == Status::Development)
    }

    /// The copy of *letter* on *tenant* may be another than was staged.
    fn no_longer_known(&mut self, tenant: Tenant, letter: Letter) {
        for ((host, rule, _), staged) in &mut self.staged {
            if (*host, *rule) == (tenant.host, letter) {
                staged.rule = None;
            }
        }
    }

    /// Production took the copy of *letter* on *tenant* over, and the record
    /// may have let go of it, with every pull request it listed.
    fn no_longer_surely_listed(&mut self, tenant: Tenant, letter: Letter) {
        for ((host, rule, _), staged) in &mut self.staged {
            if (*host, *rule) == (tenant.host, letter) {
                staged
                    .listed
                    .values_mut()
                    .for_each(|surely| *surely = false);
            }
        }
    }

    /// The pull request *number* is open no more: the copies it alone
    /// deployed are the cleanup's. The record may list it until the job that
    /// follows succeeds ([`World::no_longer_listed`]).
    fn no_longer_open(&mut self, number: u64) {
        self.staged.retain(|_, staged| {
            staged.by.remove(&number);
            if let Some(surely) = staged.listed.get_mut(&number) {
                *surely = false;
            }
            staged.matters()
        });
    }

    /// *job*, which succeeded, settled the pull requests it is about: no
    /// record lists them as open any more.
    fn no_longer_listed(&mut self, job: &Job) {
        let forge = &self.pipeline.forge;
        let settles = |number: &u64| match job {
            Job::Staging { .. } => false,
            Job::Production { .. } => forge[number] == "merged",
            Job::ClosedCleanup { number: closed } => number == closed,
            Job::DailyCleanup => forge[number] == "closed",
        };
        self.staged.retain(|_, staged| {
            staged.listed.retain(|number, _| !settles(number));
            staged.matters()
        });
    }

    /// The copies open pull requests still ask for, by host and rule, each as
    /// it was last deployed.
    pub fn staged(&self) -> impl Iterator<Item = (&'static str, &Rule)> {
        let asked = |letter: Letter, staged: &Staged| {
            let mut by = staged.by.iter();
            by.any(|number| self.previewed(*number, letter).is_some())
        };
        let staged = self.staged.iter();
        staged
            .filter(move |((_, letter, _), staged)| asked(*letter, staged))
            .filter_map(|((host, ..), staged)| Some((*host, staged.rule.as_ref()?)))
    }

    /// Notes the copies no deployment state names after *ran*. One stays
    /// adrift until a job names it again: on a tenant that takes `RELEASE`
    /// runs a production job, since a pull request's record lets go of it
    /// when the pull request closes.
    fn note_copies_adrift(&mut self, ran: &Ran) {
        let unnamed = self.unnamed();
        if !matches!(ran.met, None | Some(Trouble::Refused)) {
            self.adrift.extend(unnamed);
            self.second_reports.extend(self.second_copies());
            return;
        }
        let seconds = self.second_copies();
        if !ran.succeeded {
            self.second_reports.extend(seconds.iter().cloned());
        }
        let tenants = self.pipeline.tenants;
        let deployed = |(host, id): &(&'static str, String)| {
            ran.rows.iter().any(|row| {
                let tenant = tenants.iter().find(|it| it.host == *host);
                row.status == "deployed"
                    && id.starts_with(row.letter.uuid().as_str())
                    && tenant.is_some_and(|it| it.names().any(|name| name == row.tenant))
            })
        };
        self.second_reports
            .retain(|copy| seconds.contains(copy) && !deployed(copy));
        let production = matches!(ran.job, Job::Production { .. });
        let tenants = self.pipeline.tenants.iter();
        let staging: BTreeSet<&str> = tenants
            .filter(|tenant| !tenant.takes_releases())
            .map(|tenant| tenant.host)
            .collect();
        self.adrift.retain(|copy| {
            let may_name_it = production || staging.contains(copy.0);
            unnamed.contains(copy) || !may_name_it
        });
        let left = self.left_to_production(ran);
        self.adrift.extend(&left & &unnamed);
    }

    /// Notes the copies the cleanup *ran* of a closed pull request did not get
    /// to delete because it met trouble: they wait for a cleanup that meets
    /// none, or for a job that changes what the record says of them. A cleanup
    /// that met none and left a copy is excused nothing.
    fn note_uncleaned(&mut self, ran: &Ran) {
        let tenants = self.pipeline.tenants.iter();
        let closed: BTreeSet<_> = tenants
            .flat_map(|tenant| {
                let ids = self.held_by_closed_pulls(tenant.names());
                ids.into_iter().map(|id| (tenant.host, id))
            })
            .collect();
        self.uncleaned.retain(|copy| closed.contains(copy));
        match (&ran.job, ran.met) {
            (Job::ClosedCleanup { .. }, Some(_)) => self.uncleaned.extend(closed),
            (Job::DailyCleanup, None) => self.uncleaned.clear(),
            _ => {}
        }
    }

    /// The copies the cleanup *ran* left to a production that has lost its
    /// shard, or never wrote one since the job after the merge failed. The
    /// default branch deploys the rule there, so the record lets go of the copy
    /// a pull request made (docs/cli/deploy-cleanup.md, "deploy
    /// retire-staging", 3), and the rule's next production job finds it by its
    /// marker. With the shard there, such a copy is production's own, or the
    /// cleanup deletes it. If the rule's file is deleted before that job, no
    /// state names the copy any more (opentidehq/specifications#481).
    fn left_to_production(&self, ran: &Ran) -> BTreeSet<(&'static str, String)> {
        let mut found = BTreeSet::new();
        for tenant in self.pipeline.tenants {
            let mut copies = self.pipeline.wire.rules(tenant.host);
            copies.retain(|copy| {
                let unbound = owner(copy).is_some_and(|letter| {
                    let unwritten =
                        self.unfinished.contains(&letter) && !self.has_shard(*tenant, letter);
                    self.production_deploys(letter)
                        && (self.shard_lost.contains(&letter) || unwritten)
                });
                let mut rows = ran.rows.iter();
                unbound
                    && tenant.takes_releases()
                    && copy.marker.is_some()
                    && rows.any(|row| row.status == "left" && row.id.as_ref() == Some(&copy.id))
            });
            found.extend(copies.into_iter().map(|copy| (tenant.host, copy.id)));
        }
        found
    }

    /// Whether the shard of *letter* binds a rule on *tenant*.
    fn has_shard(&self, tenant: Tenant, letter: Letter) -> bool {
        let platform = self.pipeline.platform.id;
        let shards = self.pipeline.repository.records(SHARDS);
        shards.iter().any(|shard| {
            shard["object_uuid"] == letter.uuid()
                && tenant
                    .names()
                    .any(|name| !shard["platforms"][platform][name].is_null())
        })
    }

    /// Something changed: the last job run again may have work to do.
    fn unsettle(&mut self) {
        if let Some(last) = &mut self.last {
            last.settled = false;
        }
    }

    /// Whether one tenant takes both pull requests' runs and production's.
    fn shares_a_tenant(&self) -> bool {
        let mut tenants = self.pipeline.tenants.iter();
        tenants.any(|tenant| tenant.takes_releases() && tenant.takes_previews())
    }

    /// Reads back the statuses a production job promoted in the rule files.
    fn read_promoted_statuses(&mut self) {
        for rule in self.main.values_mut() {
            let text = self.pipeline.repository.main_rule(&rule.letter.file());
            rule.status = Rule::status_of(&text);
        }
    }

    fn tenant(&self, number: u8) -> Result<Tenant, NotNow> {
        let tenant = self.pipeline.tenants.get(usize::from(number));
        tenant.copied().ok_or(NotNow)
    }

    /// Whether an open pull request changes *letter*.
    pub fn is_being_changed(&self, letter: Letter) -> bool {
        self.pulls
            .values()
            .any(|pull| pull.edits.contains_key(&letter))
    }

    /// The ids the inflight records name on *tenant*, under each of *lists*
    /// (`platforms`, `displaced`, `duplicates`).
    pub fn recorded(&self, tenant: Tenant, lists: &[&str]) -> BTreeSet<String> {
        self.listed(RECORDS, tenant, lists)
    }

    /// The copies the inflight records list for a cleanup to delete.
    fn listed_for_the_cleanup(&self) -> BTreeSet<(&'static str, String)> {
        let mut copies = BTreeSet::new();
        for tenant in self.pipeline.tenants {
            let ids = self.recorded(*tenant, &["displaced", "duplicates"]);
            copies.extend(ids.into_iter().map(|id| (tenant.host, id)));
        }
        copies
    }

    /// The ids a cleanup deletes on *tenant* whatever pull requests close:
    /// those the inflight records list for it, and the staging copies that only
    /// merged ones hold, with the rules those replace (docs/cli/deploy.md, "A
    /// `PREVIEW`-only tenant's own prune").
    pub fn left_to_the_cleanup(&self, tenant: Tenant) -> BTreeSet<String> {
        let mut ids = self.recorded(tenant, &["displaced", "duplicates"]);
        ids.extend(self.held_by_closed_pulls(tenant.staging_names()));
        ids
    }

    /// The ids the inflight records bind under the tenant *names* for pull
    /// requests that are all open no more, with the rules those replace.
    fn held_by_closed_pulls(&self, names: impl Iterator<Item = &'static str>) -> BTreeSet<String> {
        let platform = self.pipeline.platform.id;
        let records = self.pipeline.repository.records(RECORDS);
        let mut ids = BTreeSet::new();
        for name in names {
            for record in &records {
                let changes = record["changes"][platform][name].as_array();
                let numbers = changes.into_iter().flatten();
                let mut numbers = numbers.filter_map(|change| change["number"].as_u64());
                let binding = &record["platforms"][platform][name];
                if !binding.is_null() && !numbers.any(|it| self.pipeline.forge[&it] == "open") {
                    ids.insert(id_of(binding));
                    ids.extend(replaced(binding));
                }
            }
        }
        ids
    }

    /// The ids the shards bind on *tenant*.
    pub fn bound_by_shards(&self, tenant: Tenant) -> BTreeSet<String> {
        self.listed(SHARDS, tenant, &["platforms"])
    }

    /// The ids of the rules the shards' bindings on *tenant* still replace: a
    /// rename production has not finished.
    pub fn replaced_by_shards(&self, tenant: Tenant) -> BTreeSet<String> {
        let bindings = self.bindings(SHARDS, tenant, &["platforms"]);
        bindings.iter().filter_map(replaced).collect()
    }

    /// The ids of the rules the deployment state's bindings on *tenant* still
    /// replace, a pull request's included.
    pub fn replaced(&self, tenant: Tenant) -> BTreeSet<String> {
        let mut ids = self.replaced_by_shards(tenant);
        let records = self.bindings(RECORDS, tenant, &["platforms", "displaced"]);
        ids.extend(records.iter().filter_map(replaced));
        ids
    }

    fn listed(&self, folder: &str, tenant: Tenant, lists: &[&str]) -> BTreeSet<String> {
        let bindings = self.bindings(folder, tenant, lists);
        bindings.iter().map(id_of).collect()
    }

    /// What the files of *folder* hold for *tenant* under each of *lists*.
    fn bindings(&self, folder: &str, tenant: Tenant, lists: &[&str]) -> Vec<Value> {
        let platform = self.pipeline.platform.id;
        let mut bindings = Vec::new();
        for mut record in self.pipeline.repository.records(folder) {
            for (list, name) in lists
                .iter()
                .flat_map(|list| tenant.names().map(move |it| (list, it)))
            {
                match record[*list][platform][name].take() {
                    Value::Array(held) => bindings.extend(held),
                    Value::Null => {}
                    held => bindings.push(held),
                }
            }
        }
        bindings
    }

    /// The policies production's shard records for the rule *id* on *tenant*.
    pub fn policies_of_production(&self, tenant: Tenant, id: &str) -> Vec<i64> {
        let bindings = self.bindings(SHARDS, tenant, &["platforms"]).into_iter();
        let binding = bindings.filter(|binding| id_of(binding) == id);
        binding.flat_map(|binding| policies(&binding)).collect()
    }

    /// What the deployment state knows of *policy*, which the rule *id* of
    /// *host* is in.
    pub fn who_knows(&self, host: &'static str, id: &str, policy: i64) -> &'static str {
        let joined = (host, id.to_owned(), policy);
        if self.recorded_policies().contains(&joined) {
            "which the state records"
        } else if self.forgotten.contains(&joined) {
            "which the state recorded until a job let go of it"
        } else {
            "which no state recorded"
        }
    }

    /// Whether no state records that the rule *id* on *host* is in *policy*
    /// because a job was cut off or the state was lost.
    pub fn is_unrecorded(&self, host: &'static str, id: &str, policy: i64) -> bool {
        self.unrecorded.contains(&(host, id.to_owned(), policy))
    }

    /// Whether *copy* on *host* is in policies, and only in ones no state
    /// records for such a reason ([`Self::is_unrecorded`]): a job that turns
    /// the rule off leaves it in them, and says so.
    pub fn runs_where_no_state_says(&self, host: &'static str, copy: &Remote) -> bool {
        let held = policies(&copy.body);
        let mut held = held.into_iter().peekable();
        held.peek().is_some() && held.all(|policy| self.is_unrecorded(host, &copy.id, policy))
    }

    /// The policies *ran* put a rule of opentide's in that no deployment
    /// state records, by host, rule id and policy id.
    pub fn joined_unsaid(&self, ran: &Ran) -> BTreeSet<Joined> {
        let ours = self.copies();
        let mut joined = &self.held_policies() - &self.recorded_policies();
        joined.retain(|(host, id, policy)| {
            let mut before = ran.before[host].iter();
            let held = before.any(|rule| rule.id == *id && policies(&rule.body).contains(policy));
            !held && ours.contains(&(host, id.clone()))
        });
        joined
    }

    /// The policies the deployment state records, by host, rule id and policy
    /// id.
    fn recorded_policies(&self) -> BTreeSet<Joined> {
        let mut recorded = BTreeSet::new();
        for tenant in self.pipeline.tenants {
            for folder in [SHARDS, RECORDS] {
                let lists = &["platforms", "displaced", "duplicates", "joined"];
                for binding in self.bindings(folder, *tenant, lists) {
                    let policies = policies(&binding).into_iter();
                    recorded.extend(policies.map(|it| (tenant.host, id_of(&binding), it)));
                }
            }
        }
        recorded
    }

    /// The policies rules are in, by host, rule id and policy id.
    fn held_policies(&self) -> BTreeSet<Joined> {
        let holdings = self.pipeline.holdings().into_iter();
        let rules = holdings.flat_map(|(host, rules)| rules.into_iter().map(move |it| (host, it)));
        let joined = rules.flat_map(|(host, rule)| {
            let policies = policies(&rule.body).into_iter();
            policies.map(move |policy| (host, rule.id.clone(), policy))
        });
        joined.collect()
    }

    /// What the deployment state holds of *letter* on *tenant*, one binding a
    /// line, for the report of a broken law.
    pub fn said_by_the_state(&self, tenant: Tenant, letter: Letter) -> String {
        let bindings = self.state_of(tenant, letter).into_iter();
        let lines = bindings.map(|(kind, name, list, held)| {
            format!("\n  the {kind} says of {name}, {list}: {held}")
        });
        lines.collect()
    }

    /// Each entry of *letter*'s shard and inflight record on *tenant*: which
    /// of the two, the tenant's name there, the list, the entry.
    fn state_of(
        &self,
        tenant: Tenant,
        letter: Letter,
    ) -> Vec<(&'static str, &'static str, &'static str, Value)> {
        let platform = self.pipeline.platform.id;
        let mut entries = Vec::new();
        for (kind, folder) in [("shard", SHARDS), ("record", RECORDS)] {
            let files = self.pipeline.repository.records(folder).into_iter();
            for mut file in files.filter(|file| file["object_uuid"] == letter.uuid()) {
                for name in tenant.names() {
                    for list in ["platforms", "displaced", "duplicates"] {
                        let held = file[list][platform][name].take();
                        if !held.is_null() {
                            entries.push((kind, name, list, held));
                        }
                    }
                }
            }
        }
        entries
    }

    /// The ids the default branch's deployment state names on *tenant*, and
    /// the addresses its rules derive when the platform keeps no id. A rule the
    /// branch retired derives none: no later job goes by its file.
    fn named(&self, tenant: Tenant) -> BTreeSet<String> {
        let mut named = self.recorded(tenant, &["platforms", "displaced", "duplicates"]);
        named.extend(self.replaced(tenant));
        named.extend(self.listed(SHARDS, tenant, &["platforms"]));
        let kept = || (self.main.values()).filter(|rule| rule.status != Status::Removed);
        if let Address::Derived(address) = self.pipeline.platform.address
            && tenant.takes_releases()
        {
            named.extend(kept().map(address));
        }
        if let Address::Mixed(address) = self.pipeline.platform.address
            && tenant.takes_releases()
        {
            named.extend(kept().filter_map(address));
        }
        named
    }

    /// The copies of opentide's rules that nothing names, by host and id.
    pub fn unnamed(&self) -> BTreeSet<(&'static str, String)> {
        let mut unnamed = self.copies();
        for tenant in self.pipeline.tenants {
            let named = self.named(*tenant);
            // A second Carbon Black Cloud report of one IOC is `<id>#<number>`,
            // and the state's id names it too: the IOC is the address.
            let ioc = |id: &str| named.contains(id.split_once('#').map_or(id, |(ioc, _)| ioc));
            unnamed.retain(|(host, id)| *host != tenant.host || !ioc(id));
        }
        unnamed
    }

    /// The copies that are second reports ([`Self::second_reports`]).
    fn second_copies(&self) -> BTreeSet<(&'static str, String)> {
        let mut copies = self.copies();
        copies.retain(|(_, id)| id.contains('#'));
        copies
    }

    /// Every copy of opentide's rules, by host and id.
    fn copies(&self) -> BTreeSet<(&'static str, String)> {
        let holdings = self.pipeline.holdings().into_iter();
        let ours = holdings.flat_map(|(host, rules)| {
            let ours = rules.into_iter().filter(|rule| owner(rule).is_some());
            ours.map(move |rule| (host, rule.id))
        });
        ours.collect()
    }
}

/// The id of a binding: itself, or an object's `id`.
pub fn id_of(binding: &Value) -> String {
    let id = binding.get("id").unwrap_or(binding);
    id.as_str().expect("an id is text").to_owned()
}

/// The ids under `policies` of a binding, or of a rule.
pub fn policies(holds: &Value) -> Vec<i64> {
    let policies = holds.get("policies").and_then(Value::as_array);
    let policies = policies.into_iter().flatten();
    policies.filter_map(Value::as_i64).collect()
}

/// The id of the rule *binding* still replaces, when it does.
fn replaced(binding: &Value) -> Option<String> {
    Some(binding.get("replaces")?.as_str()?.to_owned())
}
