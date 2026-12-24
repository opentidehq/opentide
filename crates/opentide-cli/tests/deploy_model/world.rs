//! The world a history plays in: people who open, push, merge and close pull
//! requests or reach into a vendor's console, and the jobs that follow.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

use super::ops::Op;
use super::pipeline::{Job, Layout, Pipeline, Ran, Tenant, branch};
use super::platforms::{Address, Platform};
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
    /// Those the inflight record lists on it, and whether it surely does.
    listed: BTreeMap<u64, bool>,
}

impl Staged {
    /// Whether an open pull request deployed the copy, or the record may list
    /// one that is open no more: that one still holds a rename back.
    fn matters(&self) -> bool {
        !self.by.is_empty() || !self.listed.is_empty()
    }
}

/// The last job, for a person to run again.
struct Last {
    job: Job,
    met_trouble: bool,
    /// It succeeded with no trouble, and nothing has changed since.
    settled: bool,
}

/// The world.
pub struct World {
    /// The repository, its jobs and its tenants.
    pub pipeline: Pipeline,
    /// The default branch's rules.
    pub main: Files,
    /// Rules a person made in a vendor's console, by host, as they made them.
    pub made_by_hand: Vec<(&'static str, Remote)>,
    /// Copies no deployment state names because a job was cut off or the
    /// state was lost, by host and id: the rule's next deploy finds them.
    pub adrift: BTreeSet<(&'static str, String)>,
    /// Rules whose copy no job has brought in step with the default branch
    /// since something else changed one of them: a merge whose production
    /// job failed, a pull request's run on a shared tenant, a person.
    pub owed: BTreeSet<Letter>,
    /// What open pull requests deployed, by host and rule.
    staged: BTreeMap<(&'static str, Letter), Staged>,
    pulls: BTreeMap<u8, Pull>,
    last: Option<Last>,
    /// The newest production job, when it failed: a person runs it again.
    failed_production: Option<Job>,
    /// The daily cleanup of a history at rest has run.
    cleaned: bool,
}

impl World {
    /// A repository with no rule, and empty tenants.
    pub fn new(platform: &'static Platform, layout: Layout) -> Self {
        Self {
            pipeline: Pipeline::new(platform, layout.tenants()),
            main: Files::new(),
            made_by_hand: Vec::new(),
            adrift: BTreeSet::new(),
            owed: BTreeSet::new(),
            staged: BTreeMap::new(),
            pulls: BTreeMap::new(),
            last: None,
            failed_production: None,
            cleaned: false,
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
                let marker = Some(letter.uuid());
                let copy = copies.iter().find(|copy| copy.marker == marker);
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
                self.pipeline.repository.lose_state();
                for staged in self.staged.values_mut() {
                    staged.listed.clear();
                }
                self.adrift = self.unnamed();
                self.unsettle();
                Ok(None)
            }
        }
    }

    /// The next job that brings the history to rest, `None` once it is: a
    /// job that met trouble and a production job that failed run again, the
    /// pull requests still open close, and the daily cleanup runs.
    pub fn rest(&mut self) -> Option<Ran> {
        self.pipeline.trouble = None;
        if self.last.as_ref().is_some_and(|last| last.met_trouble) {
            return self.run_again().ok();
        }
        if let Some(job) = self.failed_production.take() {
            return Some(self.run(job));
        }
        if let Some(slot) = self.pulls.keys().next().copied() {
            return self.close(slot).ok();
        }
        if self.cleaned {
            return None;
        }
        self.cleaned = true;
        Some(self.run(Job::DailyCleanup))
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
        let job = Job::Staging {
            number: pull.number,
            commit,
            letters: pull.edits.keys().copied().collect(),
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
        self.main = pull.merged_into(&self.main);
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
        let mut ran = self.run(job);
        ran.again = settled && ran.met.is_none();
        Ok(ran)
    }

    /// Runs *job*, and notes what it settled and what it left open.
    fn run(&mut self, job: Job) -> Ran {
        let ran = self.pipeline.run(job);
        // A job that says it succeeded is taken at its word, though a tenant
        // refused a request: no person runs it again.
        let settled = ran.succeeded && matches!(ran.met, None | Some(Trouble::Refused));
        match &ran.job {
            Job::Production { letters, .. } => {
                for letter in letters {
                    if settled {
                        self.owed.remove(letter);
                    } else {
                        self.owed.insert(*letter);
                    }
                }
                self.failed_production = (!settled).then(|| ran.job.clone());
                self.read_promoted_statuses();
            }
            Job::Staging { letters, .. } if self.shares_a_tenant() => self.owed.extend(letters),
            _ => {}
        }
        self.note_staged(&ran.job, settled);
        self.note_copies_adrift(&ran);
        self.last = Some(Last {
            job: ran.job.clone(),
            met_trouble: ran.met.is_some(),
            settled,
        });
        ran
    }

    /// Notes what *job* did to the copies of pull requests. Of a job that did
    /// not succeed (not *settled*) nothing is known, a production job writes
    /// over a tenant that takes both, and a cleanup may delete a copy whose
    /// open pull requests no record surely lists: their jobs met trouble, or
    /// the state was lost since.
    fn note_staged(&mut self, job: &Job, settled: bool) {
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
                        self.note_preview(tenant, *number, *letter, settled);
                    }
                }
                Job::Production { letters, .. } if tenant.takes_releases() => {
                    for letter in letters {
                        self.no_longer_known(tenant, *letter);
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
    /// previews go, that copy stays as it was (docs/cli/deploy.md, "Splunk's
    /// renamed rules"). Where releases go too, the record lists this pull
    /// request alone on the new name, and a cleanup deletes the old one: the
    /// other "binds its own again on its next run" (the same page, "Pull-request
    /// runs: the inflight id record").
    fn note_preview(&mut self, tenant: Tenant, number: u64, letter: Letter, settled: bool) {
        let Some(rule) = self.previewed(number, letter).cloned() else {
            return;
        };
        let address = self.pipeline.platform.address;
        // A copy production deploys is not listed: it is at the address the
        // file derives, or the shard binds its id.
        let listed = !(tenant.takes_releases() && self.main.contains_key(&letter));
        let staged = self.staged.entry((tenant.host, letter)).or_default();
        let moves = match (address, &staged.rule) {
            (Address::Recorded, _) => Some(false),
            (Address::Derived(address), Some(held)) => Some(address(held) != address(&rule)),
            (Address::Derived(_), None) => None,
        };
        if settled && moves == Some(true) && tenant.takes_releases() {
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
        staged.by.insert(number);
        staged.listed.insert(number, deployed && listed);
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
        if let Some(staged) = self.staged.get_mut(&(tenant.host, letter)) {
            staged.rule = None;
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
            .filter(move |((_, letter), staged)| asked(*letter, staged))
            .filter_map(|((host, _), staged)| Some((*host, staged.rule.as_ref()?)))
    }

    /// Notes the copies no deployment state names after *ran*. One stays
    /// adrift until a job names it again: on a tenant that takes `RELEASE`
    /// runs a production job, since a pull request's record lets go of it
    /// when the pull request closes.
    fn note_copies_adrift(&mut self, ran: &Ran) {
        let unnamed = self.unnamed();
        if !matches!(ran.met, None | Some(Trouble::Refused)) {
            self.adrift.extend(unnamed);
            return;
        }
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

    /// The ids the shards bind on *tenant*.
    pub fn bound_by_shards(&self, tenant: Tenant) -> BTreeSet<String> {
        self.listed(SHARDS, tenant, &["platforms"])
    }

    fn listed(&self, folder: &str, tenant: Tenant, lists: &[&str]) -> BTreeSet<String> {
        let platform = self.pipeline.platform.id;
        let mut listed = BTreeSet::new();
        for record in self.pipeline.repository.records(folder) {
            let of_tenant = lists
                .iter()
                .flat_map(|list| tenant.names().map(|name| &record[*list][platform][name]));
            for held in of_tenant {
                match held {
                    Value::Array(ids) => listed.extend(ids.iter().map(id_of)),
                    Value::Null => {}
                    id => drop(listed.insert(id_of(id))),
                }
            }
        }
        listed
    }

    /// The ids the default branch's deployment state names on *tenant*, and
    /// the addresses its rules derive when the platform keeps no id.
    fn named(&self, tenant: Tenant) -> BTreeSet<String> {
        let mut named = self.recorded(tenant, &["platforms", "displaced", "duplicates"]);
        named.extend(self.listed(SHARDS, tenant, &["platforms"]));
        if let Address::Derived(address) = self.pipeline.platform.address
            && tenant.takes_releases()
        {
            named.extend(self.main.values().map(address));
        }
        named
    }

    /// The copies of opentide's rules that nothing names, by host and id.
    pub fn unnamed(&self) -> BTreeSet<(&'static str, String)> {
        let mut unnamed = BTreeSet::new();
        for tenant in self.pipeline.tenants {
            let named = self.named(*tenant);
            let copies = self.pipeline.wire.rules(tenant.host).into_iter();
            let copies = copies.filter(|copy| copy.marker.is_some() && !named.contains(&copy.id));
            unnamed.extend(copies.map(|copy| (tenant.host, copy.id)));
        }
        unnamed
    }
}

/// The id of a binding: itself, or an object's `id`.
pub fn id_of(binding: &Value) -> String {
    let id = binding.get("id").unwrap_or(binding);
    id.as_str().expect("an id is text").to_owned()
}
