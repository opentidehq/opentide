//! Verus: out of scope (rule 4): reads deployment state and asks the target branch's tip; what the facts decide is proved in `opentide_workspace::state::delete`, and each fact is held by a test.
//!
//! What a run knows of a rule before it sends anything to a tenant (#4756):
//! the one builder of the [`Clearance`] that every delete of the rule is
//! decided on, one asked for as one inside an update.
//!
//! - Whether the run writes production's state ([`Settings::persists`]). One
//!   that does acts for production: nothing else is read for it, the tip of
//!   the target branch least of all.
//! - What production has of the rule on each tenant of the backend that
//!   accepts `RELEASE`: the tenant itself, and [`Settings::peers`]. The rule's
//!   shard says it. While the shard binds none, what production deploys there
//!   does, since its write-back may be missing ([`Settings::deployed_on`]): any
//!   id may be production's, or on Sysdig the one rule this change's replaces;
//!   on a platform whose address opentide derives there never is a shard, and
//!   each address production deploys counts as bound ([`Address::Derived`]).
//!   What does not read counts as production's.
//! - The ids other rules bind there, which the caller read for the whole
//!   tenant.
//! - The id another change holds too, open or merged, on a backend production
//!   uses, unless the shard shows production to run another copy than a
//!   `PREVIEW`-only tenant's. On one only `PREVIEW` reaches, open changes write
//!   over one copy in turn, as deployment 1.20 leaves it.

use opentide_workspace::FileSystem;
use opentide_workspace::state::delete::{Clearance, Deploys, Production, Reason};
use opentide_workspace::state::inflight::DeploymentRecord;
use opentide_workspace::state::shard::Shard;
use opentide_workspace::state::sysdig;

use crate::state_plan::Settings;

/// What names a platform's rule on a tenant.
#[derive(Clone, Copy)]
pub enum Address<'a> {
    /// An id the tenant gives it, which the shard binds.
    Given,
    /// An address opentide derives, which no shard keeps: those production
    /// deploys on a tenant, any rule's, or why they cannot be told.
    Derived(&'a dyn Fn(&str) -> Result<Vec<String>, String>),
}

impl std::fmt::Debug for Address<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Given => "Given",
            Self::Derived(_) => "Derived",
        })
    }
}

/// The rule and the tenant a [`Clearance`] is asked for.
#[derive(Debug)]
pub struct Asked<'a> {
    /// The rule.
    pub uuid: &'a str,
    /// Its platform.
    pub platform: &'a str,
    /// The tenant the run sends to.
    pub tenant: &'a str,
    /// Whether that tenant accepts `RELEASE`.
    pub release_tenant: bool,
    /// What a delete would be for.
    pub reason: Reason,
    /// What names the rule there.
    pub address: Address<'a>,
    /// The ids other rules bind there; `None` when a state file does not read.
    pub others: Option<Vec<String>>,
}

impl Settings<'_> {
    /// What this run knows of the rule *asked* about, state read through *fs*.
    #[must_use]
    pub fn clearance(&self, fs: &dyn FileSystem, asked: Asked<'_>) -> Clearance {
        let persists = self.persists();
        let production = if persists && asked.reason != Reason::Cleanup {
            Vec::new()
        } else {
            self.production(fs, &asked)
        };
        // Production's own binding of another id beside a tenant only
        // `PREVIEW` deploys to shows its copies to be the changes' alone.
        let beside = asked.release_tenant
            || matches!(asked.address, Address::Derived(_))
            || production.iter().any(|held| held.bound.is_none());
        let (shared, read) = if production.is_empty() || !beside {
            (Vec::new(), true)
        } else {
            self.shared(fs, &asked)
        };
        Clearance {
            reason: asked.reason,
            persists,
            production,
            others: asked.others.filter(|_| read),
            shared,
        }
    }

    /// What production has of the rule on every tenant of the backend that
    /// accepts `RELEASE`: one entry a tenant, or one an address it deploys
    /// there. Empty when production does not use the backend.
    fn production(&self, fs: &dyn FileSystem, asked: &Asked<'_>) -> Vec<Production> {
        let own = asked.release_tenant.then(|| asked.tenant.to_owned());
        let peers = (self.peers)(asked.platform, asked.tenant).into_iter();
        let tenants = own.into_iter().chain(peers.map(|peer| peer.tenant));
        let unbound = |deploys| {
            vec![Production {
                bound: None,
                replaces: None,
                deploys,
            }]
        };
        match asked.address {
            Address::Given => {
                let shard = Shard::load(fs, self.root, asked.uuid);
                tenants
                    .flat_map(|tenant| {
                        let Ok(shard) = &shard else {
                            return unbound(Deploys::Unknown);
                        };
                        let Some(id) = shard.get(asked.platform, &tenant) else {
                            let asks = [tenant];
                            let deploys =
                                match (self.deployed_on)(asked.uuid, asked.platform, &asks) {
                                    Ok(Some(_)) => Deploys::Yes,
                                    Ok(None) => return unbound(Deploys::No),
                                    Err(_) => Deploys::Unknown,
                                };
                            return vec![Production {
                                bound: self.replaced_unwritten(fs, asked),
                                replaces: None,
                                deploys,
                            }];
                        };
                        let replaces = (asked.platform == sysdig::PLATFORM)
                            .then(|| shard.sysdig_binding(&tenant)?.recorded.replaces)
                            .flatten();
                        vec![Production {
                            bound: Some(id.to_owned()),
                            replaces: replaces.map(|old| old.id),
                            deploys: Deploys::Yes,
                        }]
                    })
                    .collect()
            }
            Address::Derived(deployed) => tenants
                .flat_map(|tenant| match deployed(&tenant) {
                    Err(_) => unbound(Deploys::Unknown),
                    Ok(addresses) if addresses.is_empty() => unbound(Deploys::No),
                    Ok(addresses) => addresses
                        .into_iter()
                        .map(|address| Production {
                            bound: Some(address),
                            replaces: None,
                            deploys: Deploys::Yes,
                        })
                        .collect(),
                })
                .collect(),
        }
    }

    /// The Sysdig rule production may have on the tenant while its shard binds
    /// none: the one the inflight id record's binding `replaces`, when this
    /// change alone holds that binding ([`Settings::held_by_this_change`]). It
    /// found that rule there and made its own beside it, so its own is not
    /// production's. One a merged change lists too may be: production adopts
    /// it before its write-back lands.
    fn replaced_unwritten(&self, fs: &dyn FileSystem, asked: &Asked<'_>) -> Option<String> {
        if asked.platform != sysdig::PLATFORM {
            return None;
        }
        let record = DeploymentRecord::load(fs, self.root, asked.uuid).ok()?;
        if !self.held_by_this_change(&record, asked.platform, asked.tenant) {
            return None;
        }
        let binding = record.sysdig_binding(asked.tenant)?;
        Some(binding.recorded.replaces?.id)
    }

    /// The id the rule's inflight id record binds on the tenant, unless this
    /// change alone holds it ([`Settings::held_by_this_change`]), and whether
    /// the record reads. Only a pull or merge request run reads the record.
    fn shared(&self, fs: &dyn FileSystem, asked: &Asked<'_>) -> (Vec<String>, bool) {
        if !self.records_inflight() {
            return (Vec::new(), true);
        }
        let Ok(record) = DeploymentRecord::load(fs, self.root, asked.uuid) else {
            return (Vec::new(), false);
        };
        let own = self.held_by_this_change(&record, asked.platform, asked.tenant);
        let id = record.get(asked.platform, asked.tenant).filter(|_| !own);
        (id.map(str::to_owned).into_iter().collect(), true)
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use opentide_workspace::OsFs;
    use opentide_workspace::state::delete::{Identity, Refusal};
    use opentide_workspace::state::inflight::{Change, Forge};
    use opentide_workspace::state::shard::ExternalId;
    use opentide_workspace::state::sysdig::{OffTenant, Recorded, Replaced, SysdigBinding};
    use opentide_workspace::state::{inflight_created, inflight_sysdig, record_sysdig};

    use super::*;
    use crate::backend::Peer;
    use crate::state_plan::Planned;
    use crate::strategy::StatusStrategy;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
    /// A plugin platform: any text is an id there.
    const PLUGIN: &str = "acme";

    /// Where a run is.
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Run {
        /// Pull request 41, `--strategy PREVIEW`.
        PullRequest,
        /// A push, `--strategy PREVIEW`.
        Push,
        /// A push, `--strategy RELEASE`.
        Production,
    }

    /// What [`Settings::deployed_on`] answers for a tenant.
    type Tip<'a> = &'a dyn Fn(&str) -> Result<bool, String>;

    fn untold(tenant: &str) -> Result<bool, String> {
        panic!("the tip was read for {tenant}")
    }

    /// How a test asks.
    struct How<'a> {
        release_tenant: bool,
        reason: Reason,
        address: Address<'a>,
        others: Option<Vec<String>>,
    }

    const HOW: How<'static> = How {
        release_tenant: false,
        reason: Reason::Asked,
        address: Address::Given,
        others: Some(Vec::new()),
    };

    fn clearance(
        root: &Path,
        run: Run,
        at: (&str, &[&str]),
        tip: Tip<'_>,
        how: How<'_>,
    ) -> Clearance {
        asking(root, run, at, tip, |settings| {
            let asked = Asked {
                uuid: UUID,
                platform: at.0,
                tenant: "lab",
                release_tenant: how.release_tenant,
                reason: how.reason,
                address: how.address,
                others: how.others,
            };
            settings.clearance(&OsFs, asked)
        })
    }

    /// What *then* reads of the settings of a *run* on the staging tenant `lab` of *platform*,
    /// whose backend the *peers* share, state being under *root*.
    fn asking<T>(
        root: &Path,
        run: Run,
        (platform, peers): (&str, &[&str]),
        tip: Tip<'_>,
        then: impl FnOnce(&Settings<'_>) -> T,
    ) -> T {
        let env = |name: &str| match (name, run) {
            ("GITHUB_ACTIONS", _) => Some("true".to_owned()),
            ("GITHUB_EVENT_NAME", Run::PullRequest) => Some("pull_request".to_owned()),
            ("GITHUB_EVENT_NAME", _) => Some("push".to_owned()),
            ("INFLIGHT_CHANGE_JSON", Run::PullRequest) => Some(
                r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#
                    .to_owned(),
            ),
            _ => None,
        };
        let runs = match run {
            Run::Production => [StatusStrategy::Release],
            _ => [StatusStrategy::Preview],
        };
        let settings = Settings {
            root,
            runs: &runs,
            persist: false,
            env: &env,
            os_env: &|_| None,
            adopting: &|_| true,
            deployed_on: &|uuid, asked, tenants| {
                assert_eq!((uuid, asked), (UUID, platform));
                for tenant in tenants {
                    if tip(tenant)? {
                        return Ok(Some(tenant.clone()));
                    }
                }
                Ok(None)
            },
            peers: &|_, _| {
                peers
                    .iter()
                    .map(|name| Peer {
                        tenant: (*name).to_owned(),
                        certain: true,
                    })
                    .collect()
            },
        };
        then(&settings)
    }

    fn bind(root: &Path, tenant: &str, id: &str) {
        bind_on(root, PLUGIN, tenant, id);
    }

    fn bind_on(root: &Path, platform: &str, tenant: &str, id: &str) {
        let mut shard = Shard::load(&OsFs, root, UUID).unwrap();
        shard
            .set(platform, tenant, &ExternalId::Text(id.to_owned()))
            .unwrap();
        shard.save(&OsFs).unwrap();
    }

    fn production(bound: Option<&str>, deploys: Deploys) -> Production {
        Production {
            bound: bound.map(str::to_owned),
            replaces: None,
            deploys,
        }
    }

    fn refusal(facts: &Clearance, id: &str) -> Option<Refusal> {
        facts.permit(id, Identity::Proven).err()
    }

    /// A run that writes production's state reads neither the tip nor what
    /// production has; every other one does. A cleanup never acts for it.
    #[test]
    fn a_run_that_persists_asks_nothing_of_production() {
        let dir = tempfile::tempdir().unwrap();
        bind(dir.path(), "prod", "a");
        let at = (PLUGIN, ["prod", "other"].as_slice());
        let facts = clearance(dir.path(), Run::Production, at, &untold, HOW);
        assert!(facts.persists);
        assert_eq!(facts.production, []);
        assert_eq!(refusal(&facts, "a"), None);
        for run in [Run::PullRequest, Run::Push] {
            let facts = clearance(dir.path(), run, at, &|_| Ok(false), HOW);
            assert!(!facts.persists, "{run:?}");
            assert_eq!(refusal(&facts, "a"), Some(Refusal::Production), "{run:?}");
        }
        let facts = clearance(
            dir.path(),
            Run::Production,
            at,
            &|_| Ok(false),
            How {
                reason: Reason::Cleanup,
                ..HOW
            },
        );
        assert_eq!(refusal(&facts, "a"), Some(Refusal::Production));
    }

    /// Each production tenant of the backend counts, and its own binding
    /// alone: the tenant's when it accepts `RELEASE`, and every peer's. The
    /// tip is asked of the ones no shard binds the rule on.
    #[test]
    fn every_production_tenant_of_the_backend_counts() {
        let dir = tempfile::tempdir().unwrap();
        bind(dir.path(), "lab", "own");
        bind(dir.path(), "prod-a", "a");
        let at = (PLUGIN, ["prod-a", "prod-b"].as_slice());
        let tip = |tenant: &str| {
            assert_eq!(tenant, "prod-b");
            Ok(false)
        };
        let facts = clearance(
            dir.path(),
            Run::PullRequest,
            at,
            &tip,
            How {
                release_tenant: true,
                ..HOW
            },
        );
        assert_eq!(
            facts.production,
            [
                production(Some("own"), Deploys::Yes),
                production(Some("a"), Deploys::Yes),
                production(None, Deploys::No),
            ]
        );
        // On a tenant that takes no `RELEASE`, its own binding is not production's.
        let facts = clearance(dir.path(), Run::PullRequest, at, &tip, HOW);
        assert_eq!(refusal(&facts, "own"), None);
        assert_eq!(refusal(&facts, "a"), Some(Refusal::Production));
    }

    /// While no shard binds the rule on a production tenant, what the tip
    /// says decides, and a tip that cannot tell counts as deploying it.
    #[test]
    fn an_unbound_tenant_is_what_the_tip_says() {
        let dir = tempfile::tempdir().unwrap();
        let at = (PLUGIN, ["prod"].as_slice());
        for (tip, deploys, refused) in [
            (Ok(true), Deploys::Yes, true),
            (Ok(false), Deploys::No, false),
            (Err("not fetched".to_owned()), Deploys::Unknown, true),
        ] {
            let facts = clearance(dir.path(), Run::PullRequest, at, &|_| tip.clone(), HOW);
            assert_eq!(facts.production, [production(None, deploys)]);
            assert_eq!(refusal(&facts, "any").is_some(), refused, "{tip:?}");
        }
    }

    /// A shard that does not read may bind any id there: the tip, which could
    /// say no, is not asked.
    #[test]
    fn a_shard_that_does_not_read_counts_as_productions() {
        let dir = tempfile::tempdir().unwrap();
        bind(dir.path(), "prod", "a");
        let path = Shard::load(&OsFs, dir.path(), UUID).unwrap().path;
        std::fs::write(path, "{").unwrap();
        let at = (PLUGIN, ["prod", "other"].as_slice());
        let facts = clearance(dir.path(), Run::PullRequest, at, &untold, HOW);
        assert_eq!(
            facts.production,
            [
                production(None, Deploys::Unknown),
                production(None, Deploys::Unknown),
            ]
        );
        assert_eq!(refusal(&facts, "b"), Some(Refusal::Production));
    }

    /// The Sysdig rule a production binding still replaces is production's.
    #[test]
    fn a_rule_a_binding_replaces_is_productions() {
        let dir = tempfile::tempdir().unwrap();
        let mut recorded = Recorded::new("New", []);
        recorded.replaces = Some(Replaced::new("7", "Old"));
        let binding = SysdigBinding::new("8", recorded);
        record_sysdig(&OsFs, dir.path(), UUID, "prod", &binding).unwrap();
        let at = (sysdig::PLATFORM, ["prod"].as_slice());
        let facts = clearance(dir.path(), Run::PullRequest, at, &untold, HOW);
        assert_eq!(facts.production[0].replaces.as_deref(), Some("7"));
        for (id, refused) in [("7", true), ("8", true), ("9", false)] {
            assert_eq!(refusal(&facts, id).is_some(), refused, "{id}");
        }
    }

    /// A rename beside production's rule 7, whose shard is not written: the
    /// change's own 8 is not production's, unless its record names no rule it
    /// replaces or another change lists 8 too. Where production deploys none,
    /// neither is.
    #[test]
    fn a_rule_the_change_made_beside_productions_is_its_own() {
        let bound = |(replaces, listed): (Option<&str>, &[u64]), tip: Tip<'_>| {
            let dir = tempfile::tempdir().unwrap();
            let mut recorded = Recorded::new("New", Vec::new());
            recorded.replaces = replaces.map(|id| Replaced::new(id, "Old"));
            let binding = SysdigBinding::new("8", recorded);
            for number in listed {
                inflight_sysdig(
                    &OsFs,
                    dir.path(),
                    UUID,
                    "lab",
                    &binding,
                    &OffTenant::default(),
                    &change(*number),
                )
                .unwrap();
            }
            let how = How {
                release_tenant: true,
                ..HOW
            };
            let cleared = clearance(
                dir.path(),
                Run::PullRequest,
                (sysdig::PLATFORM, &[]),
                tip,
                how,
            );
            ["7", "8"].map(|id| cleared.may_be_productions(id))
        };
        let own = (Some("7"), &[41][..]);
        assert_eq!(bound(own, &|_| Ok(true)), [true, false]);
        assert_eq!(bound(own, &|_| Err("unread".into())), [true, false]);
        assert_eq!(bound(own, &|_| Ok(false)), [false, false]);
        assert_eq!(bound((None, &[41]), &|_| Ok(true)), [true, true]);
        let shared = (Some("7"), &[41, 42][..]);
        assert_eq!(bound(shared, &|_| Ok(true)), [true, true]);
    }

    /// An address opentide derives is production's where production deploys
    /// it, whatever rule it is of. No other is, unless the tip cannot tell.
    #[test]
    fn a_derived_address_is_productions_where_production_deploys_it() {
        let dir = tempfile::tempdir().unwrap();
        // A shard says nothing of such a platform.
        bind(dir.path(), "prod-a", "shard");
        let at = (PLUGIN, ["prod-a", "prod-b"].as_slice());
        let deployed = |tenant: &str| {
            Ok(match tenant {
                "prod-a" => vec!["Old".to_owned(), "Another rule's".to_owned()],
                _ => Vec::new(),
            })
        };
        let facts = clearance(
            dir.path(),
            Run::PullRequest,
            at,
            &untold,
            How {
                address: Address::Derived(&deployed),
                ..HOW
            },
        );
        for (id, refused) in [
            ("Old", true),
            ("Another rule's", true),
            ("New", false),
            ("shard", false),
        ] {
            assert_eq!(refusal(&facts, id).is_some(), refused, "{id}");
        }
        let unread = |tenant: &str| match tenant {
            "prod-a" => deployed(tenant),
            _ => Err("not fetched".to_owned()),
        };
        let facts = clearance(
            dir.path(),
            Run::PullRequest,
            at,
            &untold,
            How {
                address: Address::Derived(&unread),
                ..HOW
            },
        );
        assert_eq!(refusal(&facts, "New"), Some(Refusal::Production));
        // Nor is it asked for a run that writes production's state.
        clearance(
            dir.path(),
            Run::Production,
            at,
            &untold,
            How {
                address: Address::Derived(&|tenant| panic!("read for {tenant}")),
                ..HOW
            },
        );
    }

    /// The ids other rules bind are the caller's. When it could not read them
    /// all, only a run that writes production's state deletes.
    #[test]
    fn another_rules_id_is_never_let_go() {
        let dir = tempfile::tempdir().unwrap();
        for run in [Run::PullRequest, Run::Production] {
            for (others, why) in [
                (Some(vec!["theirs".to_owned()]), Refusal::OtherRule),
                (None, Refusal::OthersUnread),
            ] {
                let facts = clearance(
                    dir.path(),
                    run,
                    (PLUGIN, &[]),
                    &untold,
                    How {
                        others: others.clone(),
                        ..HOW
                    },
                );
                let unread_there = others.is_none() && run == Run::Production;
                let why = (!unread_there).then_some(why);
                assert_eq!(refusal(&facts, "theirs"), why, "{run:?}");
            }
        }
    }

    /// The pull request *number*.
    fn change(number: u64) -> Change {
        Change {
            forge: Forge::GitHub,
            number,
            url: format!("https://github.com/o/r/pull/{number}"),
            version: Some(1),
            recorded_at: "2026-12-24T00:00:00Z".to_owned(),
            merged: false,
        }
    }

    /// The id the record binds is shared while another change, open or merged,
    /// lists it, on a backend production uses. A record that does not read may
    /// list one. A push reads no record.
    #[test]
    fn a_copy_another_change_lists_is_shared() {
        const GRAYLOG: &str = "graylog";
        const COPY: &str = "0123456789abcdef01234567";
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let at = (GRAYLOG, ["prod"].as_slice());
        let facts = |run, at| clearance(root, run, at, &|_| Ok(false), HOW);
        let id = ExternalId::Text(COPY.to_owned());
        let made = |change: &Change| {
            inflight_created(&OsFs, root, UUID, GRAYLOG, "lab", &id, change).unwrap();
        };
        made(&change(41));
        assert_eq!(refusal(&facts(Run::PullRequest, at), COPY), None);
        made(&change(42));
        let shared = facts(Run::PullRequest, at);
        assert_eq!(shared.shared, [COPY]);
        assert_eq!(refusal(&shared, COPY), Some(Refusal::Shared));
        assert_eq!(refusal(&shared, "another"), None);
        // A replacement is made for both.
        let replaced = shared.on_account_of(Reason::Replaced);
        assert_eq!(refusal(&replaced, COPY), None);
        assert_eq!(refusal(&facts(Run::Push, at), COPY), None);
        // Open changes take turns with the copy where only `PREVIEW` deploys.
        assert_eq!(
            refusal(&facts(Run::PullRequest, (GRAYLOG, &[])), COPY),
            None
        );

        let path = DeploymentRecord::load(&OsFs, root, UUID).unwrap().path;
        std::fs::write(path, "{").unwrap();
        let unread = facts(Run::PullRequest, at);
        assert_eq!(refusal(&unread, COPY), Some(Refusal::OthersUnread));
    }

    /// What [`Settings::plan`] answers for a deletion, and the permit for the
    /// rule it would delete, over every state a rule can be in: the permit
    /// refuses nothing the plan sends, and lets more go only where the tip
    /// says that production does not deploy the rule, which the plan does not
    /// always ask.
    #[test]
    fn the_permit_refuses_what_the_plan_keeps_but_where_the_tip_says_no() {
        const GRAYLOG: &str = "graylog";
        const ID: &str = "0123456789abcdef01234567";
        const OTHER: &str = "76543210fedcba9876543210";
        let (mut sent, mut kept, mut more) = (0, 0, 0);
        let runs = [Run::PullRequest, Run::Push, Run::Production];
        for (shard, peer, changes) in states(ID, OTHER) {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            for (tenant, id) in [("lab", shard), ("prod", peer)] {
                if let Some(id) = id {
                    bind_on(root, GRAYLOG, tenant, id);
                }
            }
            let id = ExternalId::Text(ID.to_owned());
            for number in changes {
                let change = change(*number);
                inflight_created(&OsFs, root, UUID, GRAYLOG, "lab", &id, &change).unwrap();
            }
            for run in runs {
                // Only a pull request's run reads its record: in another, a rule
                // the shard does not bind on `lab` has nothing to delete there.
                if shard.is_none() && !(run == Run::PullRequest && changes.contains(&41)) {
                    continue;
                }
                for (release_tenant, peers) in [
                    (true, &[][..]),
                    (true, &["prod"]),
                    (false, &[]),
                    (false, &["prod"]),
                ] {
                    for tip in [Ok(true), Ok(false), Err("unread".to_owned())] {
                        let at = (GRAYLOG, peers);
                        let answer = |_: &str| tip.clone();
                        let deletion = StatusStrategy::Deletion;
                        let plan = asking(root, run, at, &answer, |settings| {
                            settings.plan(&OsFs, UUID, GRAYLOG, "lab", release_tenant, deletion)
                        });
                        let how = How {
                            release_tenant,
                            ..HOW
                        };
                        let facts = clearance(root, run, at, &answer, how);
                        let permit = facts.permit(ID, Identity::Recorded);
                        let case = format!(
                            "shard {shard:?} peer {peer:?} changes {changes:?} {run:?} \
                             {release_tenant} {peers:?} {tip:?}: {plan:?} {permit:?}"
                        );
                        if let Ok(plan) = &plan {
                            assert_eq!(plan.action, Planned::Delete(ID.to_owned()), "{case}");
                            assert!(permit.is_ok(), "{case}");
                            sent += 1;
                        } else if permit.is_err() {
                            kept += 1;
                        } else {
                            assert_eq!(tip, Ok(false), "{case}");
                            more += 1;
                        }
                    }
                }
            }
        }
        assert!(sent > 0 && kept > 0 && more > 0, "{sent} {kept} {more}");
    }

    /// Each binding of the rule by the shard, for `lab` and for `prod`, and
    /// the changes its record lists for *id* on `lab`, but none of either.
    fn states<'a>(
        id: &'a str,
        other: &'a str,
    ) -> Vec<(Option<&'a str>, Option<&'a str>, &'static [u64])> {
        let changes: [&[u64]; 4] = [&[], &[41], &[41, 42], &[42]];
        [None, Some(id)]
            .into_iter()
            .flat_map(|shard| [None, Some(id), Some(other)].map(|peer| (shard, peer)))
            .flat_map(|(shard, peer)| changes.map(|changes| (shard, peer, changes)))
            .filter(|(shard, _, changes)| shard.is_some() || !changes.is_empty())
            .collect()
    }
}
