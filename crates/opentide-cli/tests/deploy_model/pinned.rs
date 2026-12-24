//! Histories worth keeping: the bugs the model found that are still open,
//! and the ones of bugs since fixed.

use super::ops::{self, Op};
use super::pipeline::Layout;
use super::platforms::{ELASTIC, GRAYLOG, Platform, SENTINEL_ONE, SPLUNK, SYSDIG};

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
    /// The kinds of step no history shows it without, when not all of its
    /// own: a bug that more than one kind of step sets off.
    pub takes: Option<&'static [&'static str]>,
    /// What the broken law says, in part: enough to tell this bug from
    /// another that breaks the same law.
    pub says: &'static [&'static str],
}

/// The bugs the model knows. When one is fixed its history keeps the laws,
/// `known_failures_still_fail` fails, and the entry moves to [`FIXED`].
pub const KNOWN: [Known; 10] = [
    Known {
        bug: "The default branch deletes the file of a rule it had retired, and the production job \
              sends the delete again on staging too: the copy of a pull request that is still \
              open goes, and the record goes on naming it (#4794).",
        platforms: &[&ELASTIC, &SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 2: edit a
                  push 1: retire a
                  merge 1
                  push 1: delete file a
                  merge 1",
        takes: Some(&["retire", "delete file", "merge"]),
        says: &[
            "is not there as an open pull request has it",
            "holds: nothing",
        ],
    },
    Known {
        bug: "A closed pull request's copy of a rule the default branch disabled runs on, named by \
              no state, when production has no copy: the cleanup leaves it to production, which \
              deploys none until the rule changes (#4773).",
        platforms: &[&GRAYLOG, &SENTINEL_ONE],
        layout: Layout::Shared,
        history: "push 1: new a
                  a person deletes a on tenant 0
                  push 1: disable a
                  merge 1
                  push 1: edit a",
        takes: None,
        says: &[
            "no deployment state names this copy",
            "(left), id",
            "deployed by the default branch",
        ],
    },
    Known {
        bug: "A pull request puts production's rule in other policies, and no state records them, \
              so nothing takes the rule out again: disabled later, it runs on (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: edit a
                  close 1
                  push 1: disable a
                  merge 1",
        takes: Some(&["edit", "merge"]),
        says: &["shared: ", "but also in policy ", "which no state recorded"],
    },
    Known {
        bug: "The same, while the pull request is open: the report and the state say the rule \
              is disabled, and it runs (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 2: edit a
                  push 1: disable a
                  merge 1",
        takes: None,
        says: &[
            "shared: the report does not say what happened",
            "disable (deployed)",
            "\"policies\":[]",
        ],
    },
    Known {
        bug: "A pull request that finds its own rule by the marker, since production moved on \
              without it, forgets the policies the record held for it, and the rule stays in them \
              (#4781).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 2: rename 2 a
                  push 1: rename 3 a
                  merge 1
                  push 2: edit a",
        takes: None,
        says: &[
            "shared: ",
            "but also in policy ",
            "which the state recorded until a job let go of it",
        ],
    },
    Known {
        bug: "A policy took the rule, the tenant refused the read that confirms it, and the \
              state does not name the policy: the rule stays in it when its file names others \
              (#4783).",
        platforms: &[&SYSDIG],
        layout: Layout::Separate,
        history: "next job: request 5 refused
                  push 1: new a
                  push 1: edit a",
        takes: None,
        says: &["but also in policy ", "which no state recorded"],
    },
    Known {
        bug: "A rule is refused the name it had before the last merge until the cleanup deletes \
              the rule that merge displaced (#4785).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 2: rename 2 a
                  push 1: rename 3 a
                  merge 1
                  next job: request 0 killed
                  push 2: edit a
                  merge 2
                  push 1: rename 3 a",
        takes: Some(&["edit", "merge"]),
        says: &[
            "the job failed, though nothing went wrong",
            "sysdig_rule_name_taken",
            "the record says of shared, displaced",
        ],
    },
    Known {
        bug: "Each run of a pull request that makes a rule a tuning adds one more tuning, once \
              the rule production's shard binds is gone from the tenant: the record's binding \
              does not say what it replaces, and the next run goes by the shard (#4784).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  a person deletes a on tenant 0
                  push 1: toggle field a
                  run again",
        takes: None,
        says: &["the job run again changed it", "\"append\":true"],
    },
    Known {
        bug: "Where the staging and production entries name one tenant, production takes the \
              pull request's rule over but not the policies its record holds, and the rule runs \
              on in those the merged file does not name (#4781).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  push 1: edit live a
                  merge 1",
        takes: Some(&["edit", "merge"]),
        says: &[
            "shared: ",
            "but also in policy ",
            "which the state records",
            "the record says of staging, platforms",
        ],
    },
    Known {
        bug: "Where the staging and production entries name one tenant, a pull request that \
              renames a rule twice is never staged under the second name once an earlier one \
              staged the rule and merged: the warning says to wait until that one is merged \
              (#4782, as #4694 on Splunk).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: rename 2 a
                  push 1: rename 3 a",
        takes: Some(&["edit", "merge"]),
        says: &[
            "was not deployed: the rule stands on this tenant as rule",
            "the record says of staging, platforms",
        ],
    },
];

impl Known {
    /// The kinds of step the bug takes. Every history adds a rule, and closes
    /// at its end the pull requests it left open.
    pub fn needed(&self) -> Vec<&'static str> {
        let own = || ops::history(self.history).into_iter().map(Op::kind);
        let mut kinds = self.takes.map_or_else(|| own().collect(), <[_]>::to_vec);
        kinds.retain(|kind| !matches!(*kind, "new" | "close"));
        kinds
    }

    /// Whether *history* broke a law on *platform* as this bug does: *how*
    /// says what this bug's says, and the history has the kinds of steps this
    /// bug takes.
    pub fn explains(&self, platform: &Platform, history: &[Op], how: &str) -> bool {
        let here = self.platforms.iter().any(|known| known.id == platform.id);
        let steps: Vec<&str> = history.iter().map(|op| op.kind()).collect();
        here && self.says.iter().all(|part| how.contains(part))
            && self.needed().iter().all(|kind| steps.contains(kind))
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
/// found the first nine themselves. The next five were put back by hand,
/// alone, to see that a pull request's histories find them, and so were the
/// seven of Sysdig after them: a pull request's histories find the first two,
/// 300 a layout the third, and only the history here, which was written for
/// it, each of the last four. To put one of those back again, in their order:
///
/// - ask Graylog's listing for `event_definitions` (`LISTING_MEMBER`);
/// - restore none of Splunk's `TYPED_DEFAULTS` (`wanted_with`);
/// - clean up after every rename with `RenameCleanup::All` (`splunk_send`);
/// - revert #4631;
/// - answer SentinelOne's lookup by marker with an empty listing (`find` in
///   its `Deployer::deploy`);
/// - and Sysdig's (`find_marked`);
/// - share no tuning between tenants (`shared_tunings`, `deploy_send/tenant.rs`);
/// - take no rename back (`taking_back`, `sysdig.rs`);
/// - find no rule still running (`still_running`, the same file);
/// - take no tuning's copy (`copied_tunings`, `deploy_send/tenant.rs`);
/// - join a tuning to the policies like a rule (`finish`, `sysdig.rs`);
/// - list no unfinished rename (`list_unfinished`, `state/fold.rs`).
pub const FIXED: [Fixed; 24] = [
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
        bug: "A pull request that renamed a rule was never staged once an earlier one had staged \
              the rule and merged (#4694).",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 2: rename 2 a",
    },
    Fixed {
        bug: "Turning off a rule a person had deleted made it again, turned off (#4695).",
        platforms: &[&SENTINEL_ONE],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  a person deletes a on tenant 1
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "A rule stayed on production when its first deploy there had failed half way and its \
              file was deleted later: the file still said `DEVELOPMENT` (#4709).",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  next job: request 3 refused
                  merge 1
                  push 1: delete file a
                  merge 1",
    },
    Fixed {
        bug: "The same, when the first deploy had got no answer (#4709).",
        platforms: &[&ELASTIC],
        layout: Layout::Separate,
        history: "push 1: new a
                  next job: request 1 unanswered
                  merge 1
                  push 1: delete file a
                  merge 1",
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
    Fixed {
        bug: "Production was refused the name of the rule its pull request had staged on the \
              tenant the two share (#4232).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1",
    },
    Fixed {
        bug: "The same, for a tuning (#4633).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  push 1: toggle field a
                  merge 1",
    },
    Fixed {
        bug: "A block that got the name and kind of production's rule back left the pull request's \
              own rule running (#4534).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  next job: request 0 machine lost
                  push 1: edit a
                  push 2: toggle field a
                  push 1: edit a",
    },
    Fixed {
        bug: "A rule made a tuning and back was retired before its replacement ran, when the first \
              of the two deploys had not finished (#4627).",
        platforms: &[&SYSDIG],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 1: toggle field a
                  next job: request 4 refused
                  merge 1
                  push 1: toggle field a
                  merge 1",
    },
    Fixed {
        bug: "Production was refused the name of a tuning an open pull request had staged \
              (#4630).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: toggle field a
                  next job: request 0 machine lost
                  push 2: toggle field a
                  merge 2",
    },
    Fixed {
        bug: "A tuning that became a rule again switched on the rule it had tuned (#4626).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  push 1: toggle field a
                  merge 1
                  push 1: rename 2 a
                  push 1: toggle field a",
    },
    Fixed {
        bug: "A rule was renamed again before production had finished the rename before it, and no \
              state named the first one any more (#4603).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: rename 2 a
                  next job: request 5 refused
                  merge 1
                  push 1: rename 3 a
                  merge 1",
    },
    Fixed {
        bug: "Where the staging and production entries name one tenant, a pull request's tuning \
              stayed in force for good when its rule merged `DISABLED`: production looked for a \
              marker, which a tuning has not, and every cleanup kept it for production to take.",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  push 1: toggle field a
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "A deploy replaced a saved search a person made under the rule's name, and said it \
              updated it (#4653).",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "a person creates a on tenant 0
                  push 1: new a",
    },
    Fixed {
        bug: "Whatever deleted a rule deleted the saved search a person made under its name: \
              retiring it, deleting its file, a production job run again (#4653).",
        platforms: &[&SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  a person creates a on tenant 1
                  push 1: retire a
                  merge 1",
    },
];
