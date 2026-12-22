//! What a rule does on a tenant of a platform that keeps ids, planned from
//! deployment state alone (#1954): create, update or delete, and why a rule
//! is refused before any request (`opentide deploy`'s screening).
//!
//! The ids a tenant gave its rules are in the rule's state shard
//! ([`opentide_workspace::state`]). A rule with an id there is updated (or
//! deleted, under a deletion strategy); one without is created, unless
//! nothing is known to exist and the strategy needs it to, or the id a
//! create would return could not be kept: git ignores the shards, or a CI run
//! that does not commit them would lose it. The refusals are [`StateError`]s
//! with their codes; a warning the plan raises is data in [`Planning`], for
//! the caller to log.
//!
//! A platform that adopts by marker ([`Settings::adopting`], #4228) is
//! planned [`Planned::Adopt`] for a rule with no id there, whatever the
//! strategy: its deployer looks the rule up on the tenant by its opentide
//! marker before it writes anything, so a create cannot leave a second
//! remote rule behind, and a run that keeps no id may create.

use std::path::Path;

use opentide_workspace::FileSystem;
use opentide_workspace::state::shard::{Shard, StateError};

use crate::git::{self, Env, IgnoreRule, OsEnv};
use crate::strategy::StatusStrategy;

/// The ignore line `opentide setup` writes, which a workspace that ignores
/// deployment state should use instead.
pub const SHARING_IGNORE: &str = ".opentide/states/sharing.jsonl";

/// The refusal while git ignores the shards, naming the replacement line.
#[must_use]
pub fn ignored_message(rule: &IgnoreRule) -> String {
    format!(
        "git ignores .opentide/states/deployment/ ({}). Deployment state shards must be \
         committed, or the next deploy creates a second remote rule. Replace that ignore line \
         with {SHARING_IGNORE} so only the sharing cache is ignored.",
        rule.describe()
    )
}

/// What planning decided for one rule on a tenant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Planned {
    /// The rule is new there.
    Create,
    /// The rule is there, under this id.
    Update(String),
    /// The rule is removed, under this id.
    Delete(String),
    /// The rule has no id here, on a platform that adopts by marker: the
    /// deployer looks it up on the tenant first. One rule carrying the
    /// marker is adopted (updated, disabled or deleted as the strategy says,
    /// its id recorded as a create's); none is created, or, for a
    /// disablement or a deletion, warned about (`external_id_missing`);
    /// several fail the rule (`<platform>_rule_duplicated`).
    Adopt,
}

/// A plan and what it raised.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Planning {
    /// What to do.
    pub action: Planned,
    /// The ignore rule that hides the shards from git, when the rule has an
    /// id there: the id is used, and the caller warns
    /// (`deployment_state_ignored`) that the next checkout will not have it.
    pub ignored: Option<IgnoreRule>,
}

/// What a run knows that planning reads.
#[derive(Clone, Copy)]
pub struct Settings<'a> {
    /// The workspace root, where the shards and git's work tree are.
    pub root: &'a Path,
    /// The strategies the run deploys.
    pub runs: &'a [StatusStrategy],
    /// Whether the run's ids are kept outside it (`--persist-state-externally`).
    pub persist: bool,
    /// The environment, as text: the CI variables.
    pub env: Env<'a>,
    /// The environment, as git reads it.
    pub os_env: OsEnv<'a>,
    /// Whether a platform adopts by marker: the registry's
    /// `adopts_by_marker` for a built-in one
    /// ([`opentide_schema::platforms::adopts_by_marker`]), `false` for a
    /// plugin. Such a platform's rule without an id is planned
    /// [`Planned::Adopt`], and the refusal of a create whose id nobody would
    /// commit ([`Settings::unpersisted`]) does not apply to it.
    pub adopting: &'a dyn Fn(&str) -> bool,
}

impl std::fmt::Debug for Settings<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Settings")
            .field("root", &self.root)
            .field("runs", &self.runs)
            .field("persist", &self.persist)
            .finish_non_exhaustive()
    }
}

impl Settings<'_> {
    /// Why a rule whose remote copy is gone must not be created again: the
    /// deployment state is ignored by git, or this run does not persist it.
    #[must_use]
    pub fn recreate_refusal(&self, uuid: &str, platform: &str, tenant: &str) -> Option<StateError> {
        match git::state_ignore(self.root, self.os_env) {
            Some(ignore) => Some(StateError {
                code: "deployment_state_ignored",
                message: ignored_message(&ignore),
            }),
            None => self.unpersisted(uuid, platform, tenant),
        }
    }

    /// A create in CI whose id nobody would commit. Never on a platform that
    /// adopts by marker ([`Settings::adopting`]): its next run finds the rule
    /// this one creates, so no second remote rule is left behind.
    #[must_use]
    pub fn unpersisted(&self, uuid: &str, platform: &str, tenant: &str) -> Option<StateError> {
        if self.persist || (self.adopting)(platform) {
            return None;
        }
        let ci = git::ci(self.env);
        if ci == git::Ci::Local {
            return None;
        }
        let change_request = git::is_change_request(ci, self.env);
        if self.runs.contains(&StatusStrategy::Release) && !change_request {
            return None;
        }
        let place = if change_request {
            "pull or merge request"
        } else {
            "push"
        };
        let names: Vec<&str> = self.runs.iter().map(|run| run.name()).collect();
        let names = if names.is_empty() {
            "no strategy".to_owned()
        } else {
            names.join(" ")
        };
        Some(StateError {
            code: "deployment_state_unpersisted",
            message: format!(
                "rule {uuid} has no {platform} id for tenant {:?}, and this {place} run ({names}) \
                 in CI cannot keep the id a create would return: only the generated production \
                 job (--strategy RELEASE on the default branch) commits \
                 .opentide/states/deployment/. The create was refused before any vendor call. \
                 Deploy the rule from the production job, or pass --persist-state-externally if \
                 this pipeline commits .opentide/states/deployment/ itself.",
                tenant.trim()
            ),
        })
    }

    /// Create, update or delete the rule *uuid* on *tenant* of *platform*,
    /// from the shard alone (read through *fs*).
    ///
    /// # Errors
    ///
    /// The shard cannot be read; or the rule has no id and the strategy needs
    /// one (`external_id_missing`, a warning); or a create would return an id
    /// nothing keeps (`deployment_state_ignored`, `deployment_state_unpersisted`).
    /// A platform that adopts by marker is planned [`Planned::Adopt`] instead
    /// of `external_id_missing` and `deployment_state_unpersisted`; git
    /// ignoring the shards still refuses its create.
    pub fn plan(
        &self,
        fs: &dyn FileSystem,
        uuid: &str,
        platform: &str,
        tenant: &str,
        strategy: StatusStrategy,
    ) -> Result<Planning, StateError> {
        let shard = Shard::load(fs, self.root, uuid)?;
        if let Some(id) = shard.get(platform, tenant) {
            return Ok(Planning {
                action: if strategy == StatusStrategy::Deletion {
                    Planned::Delete(id.to_owned())
                } else {
                    Planned::Update(id.to_owned())
                },
                ignored: git::state_ignore(self.root, self.os_env),
            });
        }
        let removes = matches!(
            strategy,
            StatusStrategy::Deletion | StatusStrategy::Disablement
        );
        let adopts = (self.adopting)(platform);
        if removes && adopts {
            // Nothing recorded: the deployer finds the rule by its marker,
            // or warns that nothing is there to remove.
            return Ok(Planning {
                action: Planned::Adopt,
                ignored: None,
            });
        }
        if removes {
            return Err(StateError {
                code: "external_id_missing",
                message: format!(
                    "rule {uuid} has no {platform} id for tenant {:?} in {}, so nothing is known \
                     to exist on that tenant and there is nothing to {}. If a remote copy \
                     exists, it must be removed by hand.",
                    tenant.trim(),
                    shard.path.display(),
                    if matches!(strategy, StatusStrategy::Deletion) {
                        "delete"
                    } else {
                        "disable"
                    }
                ),
            });
        }
        if let Some(rule) = git::state_ignore(self.root, self.os_env) {
            return Err(StateError {
                code: "deployment_state_ignored",
                message: ignored_message(&rule),
            });
        }
        if let Some(error) = self.unpersisted(uuid, platform, tenant) {
            return Err(error);
        }
        Ok(Planning {
            action: if adopts {
                Planned::Adopt
            } else {
                Planned::Create
            },
            ignored: None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::OsFs;
    use opentide_workspace::state::shard::ExternalId;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn none(_: &str) -> Option<String> {
        None
    }

    fn none_os(_: &str) -> Option<std::ffi::OsString> {
        None
    }

    /// A workspace whose rule UUID has `sentinel_one`'s id 7 on tenant `lab`.
    fn with_id() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        shard
            .set("sentinel_one", "lab", &ExternalId::Int(7))
            .unwrap();
        shard.save(&opentide_workspace::OsFs).unwrap();
        dir
    }

    fn settings<'a>(root: &'a Path, runs: &'a [StatusStrategy], env: Env<'a>) -> Settings<'a> {
        Settings {
            root,
            runs,
            persist: false,
            env,
            os_env: &none_os,
            adopting: &never,
        }
    }

    fn never(_: &str) -> bool {
        false
    }

    #[test]
    fn a_refusal_names_the_ignore_line() {
        let rule = IgnoreRule {
            pattern: ".opentide/states/".into(),
            source: Some(".gitignore".into()),
            line: Some(3),
        };
        assert!(ignored_message(&rule).starts_with(
            "git ignores .opentide/states/deployment/ (.gitignore:3: .opentide/states/). "
        ));
    }

    #[test]
    fn a_rule_with_an_id_is_updated_or_deleted_and_one_without_is_created() {
        let dir = with_id();
        let cx = settings(dir.path(), &[], &none);
        let plan = |strategy, tenant: &str| {
            cx.plan(&OsFs, UUID, "sentinel_one", tenant, strategy)
                .map(|planning| planning.action)
        };
        assert_eq!(
            plan(StatusStrategy::Release, "lab"),
            Ok(Planned::Update("7".into()))
        );
        assert_eq!(
            plan(StatusStrategy::Disablement, "lab"),
            Ok(Planned::Update("7".into()))
        );
        assert_eq!(
            plan(StatusStrategy::Deletion, "lab"),
            Ok(Planned::Delete("7".into()))
        );
        assert_eq!(plan(StatusStrategy::Release, "other"), Ok(Planned::Create));
    }

    #[test]
    fn a_deletion_or_disablement_of_a_rule_without_an_id_is_a_warning_refusal() {
        let dir = with_id();
        let cx = settings(dir.path(), &[], &none);
        for strategy in [StatusStrategy::Deletion, StatusStrategy::Disablement] {
            let error = cx
                .plan(&OsFs, UUID, "sentinel_one", "other", strategy)
                .unwrap_err();
            assert_eq!(error.code, "external_id_missing");
            assert!(
                error.message.contains("nothing is known to exist"),
                "{error:?}"
            );
        }
    }

    #[test]
    fn a_create_in_ci_that_nobody_would_commit_is_refused_before_any_request() {
        let dir = with_id();
        let github = |name: &str| match name {
            "GITHUB_ACTIONS" => Some("true".to_owned()),
            "GITHUB_EVENT_NAME" => Some("push".to_owned()),
            _ => None,
        };
        let preview = [StatusStrategy::Preview];
        let release = [StatusStrategy::Release];
        let refused = settings(dir.path(), &preview, &github)
            .plan(
                &OsFs,
                UUID,
                "sentinel_one",
                "other",
                StatusStrategy::Release,
            )
            .unwrap_err();
        assert_eq!(refused.code, "deployment_state_unpersisted");
        assert!(
            refused.message.contains("this push run (PREVIEW)"),
            "{refused:?}"
        );
        // The production job commits them; a pipeline that says so does too;
        // a local run keeps them where they are written.
        for allowed in [
            settings(dir.path(), &release, &github),
            Settings {
                persist: true,
                ..settings(dir.path(), &preview, &github)
            },
            settings(dir.path(), &preview, &none),
        ] {
            assert_eq!(
                allowed
                    .plan(
                        &OsFs,
                        UUID,
                        "sentinel_one",
                        "other",
                        StatusStrategy::Release
                    )
                    .map(|planning| planning.action),
                Ok(Planned::Create)
            );
        }
    }

    /// `sentinel_one` adopts by marker; every other platform does not.
    fn s1_adopts(platform: &str) -> bool {
        platform == "sentinel_one"
    }

    /// The CI environments a run plans in: a pull request, a push, and none.
    fn runs_in() -> [(&'static str, Env<'static>); 3] {
        fn pull_request(name: &str) -> Option<String> {
            match name {
                "GITHUB_ACTIONS" => Some("true".to_owned()),
                "GITHUB_EVENT_NAME" => Some("pull_request".to_owned()),
                _ => None,
            }
        }
        fn push(name: &str) -> Option<String> {
            match name {
                "GITHUB_ACTIONS" => Some("true".to_owned()),
                "GITHUB_EVENT_NAME" => Some("push".to_owned()),
                _ => None,
            }
        }
        [
            ("pull request", &pull_request),
            ("push", &push),
            ("local", &none),
        ]
    }

    const ALL: [StatusStrategy; 4] = [
        StatusStrategy::Preview,
        StatusStrategy::Release,
        StatusStrategy::Disablement,
        StatusStrategy::Deletion,
    ];

    #[test]
    fn a_rule_without_an_id_on_an_adopting_platform_is_adopted_in_every_run() {
        let dir = with_id();
        for (place, env) in runs_in() {
            for runs in [
                &[StatusStrategy::Preview][..],
                &[StatusStrategy::Release][..],
            ] {
                let cx = Settings {
                    adopting: &s1_adopts,
                    ..settings(dir.path(), runs, env)
                };
                for strategy in ALL {
                    let planning = cx
                        .plan(&OsFs, UUID, "sentinel_one", "other", strategy)
                        .unwrap_or_else(|error| panic!("{place} {runs:?} {strategy:?}: {error:?}"));
                    assert_eq!(planning.action, Planned::Adopt, "{place} {strategy:?}");
                    assert_eq!(planning.ignored, None);
                }
            }
        }
    }

    #[test]
    fn a_rule_with_an_id_on_an_adopting_platform_is_updated_or_deleted_by_it() {
        let dir = with_id();
        let preview = [StatusStrategy::Preview];
        for (place, env) in runs_in() {
            let cx = Settings {
                adopting: &s1_adopts,
                ..settings(dir.path(), &preview, env)
            };
            let plan = |strategy| {
                cx.plan(&OsFs, UUID, "sentinel_one", "lab", strategy)
                    .map(|planning| planning.action)
            };
            assert_eq!(
                plan(StatusStrategy::Preview),
                Ok(Planned::Update("7".into())),
                "{place}"
            );
            assert_eq!(
                plan(StatusStrategy::Disablement),
                Ok(Planned::Update("7".into())),
                "{place}"
            );
            assert_eq!(
                plan(StatusStrategy::Deletion),
                Ok(Planned::Delete("7".into())),
                "{place}"
            );
        }
    }

    #[test]
    fn a_platform_that_does_not_adopt_keeps_its_refusals_beside_one_that_does() {
        let dir = with_id();
        let preview = [StatusStrategy::Preview];
        let [(_, pull_request), (_, push), (_, local)] = runs_in();
        for env in [pull_request, push] {
            let cx = Settings {
                adopting: &s1_adopts,
                ..settings(dir.path(), &preview, env)
            };
            let refused = cx
                .plan(&OsFs, UUID, "crowdstrike", "lab", StatusStrategy::Preview)
                .unwrap_err();
            assert_eq!(refused.code, "deployment_state_unpersisted");
            assert_eq!(
                cx.recreate_refusal(UUID, "crowdstrike", "lab")
                    .map(|error| error.code),
                Some("deployment_state_unpersisted")
            );
            // The adopting platform is neither refused a create nor a
            // recreate.
            assert_eq!(cx.unpersisted(UUID, "sentinel_one", "lab"), None);
            assert_eq!(cx.recreate_refusal(UUID, "sentinel_one", "lab"), None);
            for strategy in [StatusStrategy::Disablement, StatusStrategy::Deletion] {
                assert_eq!(
                    cx.plan(&OsFs, UUID, "crowdstrike", "lab", strategy)
                        .unwrap_err()
                        .code,
                    "external_id_missing"
                );
            }
        }
        // A local run creates on both.
        let cx = Settings {
            adopting: &s1_adopts,
            ..settings(dir.path(), &preview, local)
        };
        assert_eq!(
            cx.plan(&OsFs, UUID, "crowdstrike", "lab", StatusStrategy::Preview)
                .map(|planning| planning.action),
            Ok(Planned::Create)
        );
        assert_eq!(cx.recreate_refusal(UUID, "crowdstrike", "lab"), None);
    }
}
