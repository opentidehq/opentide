//! Histories worth keeping: the bugs the model found that are still open,
//! and the ones of bugs since fixed.

use super::ops::{self, Op};
use super::pipeline::Layout;
use super::platforms::{ELASTIC, GRAYLOG, Platform, SENTINEL_ONE, SPLUNK};

/// A history that breaks a law today, and must until its bug is fixed.
pub struct Known {
    /// What goes wrong for a user, and where in the code.
    pub bug: &'static str,
    /// The platforms it happens on.
    pub platforms: &'static [&'static Platform],
    /// The tenants it needs.
    pub layout: Layout,
    /// The shortest history that shows it.
    pub history: &'static str,
    /// What the broken law says, in part: enough to tell this bug from
    /// another that breaks the same law.
    pub says: &'static [&'static str],
}

/// The bugs the model knows. When one is fixed its history keeps the laws,
/// `known_failures_still_fail` fails, and the entry moves to [`FIXED`].
pub const KNOWN: [Known; 6] = [
    Known {
        bug: "A deploy replaces a saved search a person made under the rule's name, and says it \
          updated it (#4653): Splunk is written by name, whoever's the search is \
          (docs/cli/deploy.md, \"The other platforms write a rule whether it exists or not\"). \
          A macro of a taken name is refused (`splunk_macro_name_taken`).",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "a person creates a on tenant 0
              push 1: new a",
        // What is there now is opentide's, not gone.
        says: &[
            "the rule a person made changed",
            "\"description\":\"Finds a process.",
        ],
    },
    Known {
        bug: "A pull request that renames a rule is never staged on Splunk once an earlier pull \
              request staged the rule and merged (#4694): the merged one stays listed on the copy, and \
              `decide` in crates/opentide-cli/src/commands/deploy_send/splunk_rename.rs takes it \
              for another open one. The row says `skipped` (docs/cli/deploy.md: \"when the \
              record's binding also lists another open change\").",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 2: rename 2 a",
        says: &[
            "is not there as an open pull request has it",
            "(skipped)",
            "which another open pull or merge request also holds",
        ],
    },
    Known {
        bug: "Turning off a rule a person deleted makes it again, turned off, where opentide \
              should say `external_id_missing` and forget the id (#4695; deployment-state 1.22, \"Deploy \
              decisions\", row 3b): `sentinel_one_request` in \
              crates/opentide-connectors/src/deploy.rs sends an update whatever the rule's \
              status.",
        platforms: &[&SENTINEL_ONE],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  a person deletes a on tenant 1
                  push 1: disable a
                  merge 1",
        says: &[
            "(Some(Disabled)) is not as a first deploy leaves it",
            "(off, ",
            "expected: nothing",
        ],
    },
    Known {
        bug: "Retiring a rule deletes the saved search a person made under its name (#4653, as \
              above).",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  a person creates a on tenant 1
                  push 1: retire a
                  merge 1",
        says: &["the rule a person made changed", "now:  gone"],
    },
    Known {
        bug: "A rule stays on production when its first deploy there failed half way and its file \
              is deleted later (#4709): the file still says `DEVELOPMENT`, so `--prune` deletes \
              staging's copy only (docs/cli/deploy.md: \"retired on the tenants it reached\").",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  next job: request 3 refused
                  merge 1
                  push 1: delete file a
                  merge 1",
        says: &["production: no deployment state names this copy"],
    },
    Known {
        bug: "The same on Elastic (#4709), when the first deploy got no answer.",
        platforms: &[&ELASTIC],
        layout: Layout::Separate,
        history: "push 1: new a
                  next job: request 1 unanswered
                  merge 1
                  push 1: delete file a
                  merge 1",
        says: &["production: no deployment state names this copy"],
    },
];

impl Known {
    /// Whether *history* broke a law on *platform* as this bug does: *how*
    /// says what this bug's says, and the history has the kinds of steps this
    /// bug takes.
    pub fn explains(&self, platform: &Platform, history: &[Op], how: &str) -> bool {
        let here = self.platforms.iter().any(|known| known.id == platform.id);
        let steps: Vec<&str> = history.iter().map(|op| op.kind()).collect();
        let mut needed = ops::history(self.history).into_iter();
        // A history closes at its end the pull requests it left open.
        let played = |kind: &str| kind == "close" || steps.contains(&kind);
        here && self.says.iter().all(|part| how.contains(part))
            && needed.all(|op| played(op.kind()))
    }
}

/// A history that broke a law until a bug was fixed.
pub struct Fixed {
    /// What went wrong, and the pull request that fixed it.
    pub bug: &'static str,
    /// The platforms it happened on.
    pub platforms: &'static [&'static Platform],
    /// The tenants.
    pub layout: Layout,
    /// The history.
    pub history: &'static str,
}

/// Fixed bugs, each with the history it came down to. The random histories
/// found the first five themselves. The other five were put back by hand,
/// alone, to see that a pull request's histories find them. To put one of
/// those back again, in their order:
///
/// - ask Graylog's listing for `event_definitions` (`LISTING_MEMBER`);
/// - restore none of Splunk's `TYPED_DEFAULTS` (`wanted_with`);
/// - clean up after every rename with `RenameCleanup::All` (`splunk_send`);
/// - revert #4631;
/// - answer SentinelOne's lookup by marker with an empty listing (`find` in
///   its `Deployer::deploy`).
pub const FIXED: [Fixed; 10] = [
    Fixed {
        bug: "The daily cleanup deleted a merged rule whose production job had failed (#4643).",
        platforms: &[&ELASTIC, &SPLUNK],
        layout: Layout::Shared,
        history: "push 1: new a
                  next job: request 0 unanswered
                  merge 1
                  daily cleanup",
    },
    Fixed {
        bug: "A rule its pull request took back before the merge ran in production for good \
              (#4644).",
        platforms: &[&SENTINEL_ONE, &GRAYLOG],
        layout: Layout::Shared,
        history: "push 1: new a
                  push 1: delete file a
                  merge 1",
    },
    Fixed {
        bug: "A closed pull request's copy of a rule the default branch retired stayed on the \
              tenant, and no state named it (#4645).",
        platforms: &[&SENTINEL_ONE, &GRAYLOG],
        layout: Layout::Shared,
        history: "push 1: new a
                  push 1: retire a
                  merge 1
                  push 1: edit a
                  close 1",
    },
    Fixed {
        bug: "A pull request renamed a rule, Splunk refused the delete of the old name, and no \
              state named the new saved search (#4646).",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  next job: request 5 refused
                  push 1: rename 2 a",
    },
    Fixed {
        bug: "A closed pull request's rule ran on for good, named by no state, when a person had \
              deleted production's copy and the pull request's run made it again (#4678).",
        platforms: &[&SENTINEL_ONE, &GRAYLOG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  a person deletes a on tenant 0
                  push 2: edit a
                  close 2",
    },
    Fixed {
        bug: "Every deploy of a new rule failed: the lookup by marker read a member of the \
              listing Graylog does not answer (#4447).",
        platforms: &[&GRAYLOG],
        layout: Layout::Separate,
        history: "push 1: new a",
    },
    Fixed {
        bug: "A setting taken out of a rule stayed on the saved search (#3612).",
        platforms: &[&SPLUNK],
        layout: Layout::Shared,
        history: "push 1: new a
                  push 1: toggle field a
                  merge 1",
    },
    Fixed {
        bug: "A pull request that renamed a rule deleted production's saved search (#4589).",
        platforms: &[&SPLUNK],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: rename 2 a",
    },
    Fixed {
        bug: "The cleanup of a merged pull request deleted production's rule, where the \
              staging and production entries name one tenant (#4631).",
        platforms: &[&ELASTIC],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  daily cleanup",
    },
    Fixed {
        bug: "A rule that was on the tenant with no recorded id was created a second time \
              (#4277).",
        platforms: &[&SENTINEL_ONE],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1",
    },
];
