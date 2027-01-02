//! Histories worth keeping: the bugs the model found that are still open,
//! and the ones of bugs since fixed.

use super::ops::{self, Op};
use super::pipeline::Layout;
use super::platforms::{
    BITDEFENDER, CARBON_BLACK_CLOUD, CROWDSTRIKE, DATADOG, ELASTIC, GRAYLOG, HARFANGLAB, Platform,
    SENTINEL, SENTINEL_ONE, SPLUNK, SYSDIG,
};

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
pub const KNOWN: [Known; 0] = [];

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
pub const FIXED: [Fixed; 78] = [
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
        bug: "Not a bug of a deploy: a rename onto a name a person's rule holds is refused, and \
              the test did not know the words the mock gives GravityZone for it.",
        platforms: &[&BITDEFENDER],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 1: rename 3 a
                  a person creates a on tenant 0
                  push 3: toggle field a",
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
    Fixed {
        bug: "The default branch deleted the file of a rule it had retired, and the \
              production job sent the delete again on staging too: the copy of a pull \
              request that was still open went, and the record went on naming it (#4794).",
        platforms: &[&ELASTIC, &SPLUNK],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 2: edit a
                  push 1: retire a
                  merge 1
                  push 1: delete file a
                  merge 1",
    },
    Fixed {
        bug: "A closed pull request's copy of a rule the default branch disabled ran on, \
              named by no state, when production had no copy: the cleanup left it to \
              production, which deployed none until the rule changed (#4773).",
        platforms: &[&GRAYLOG, &SENTINEL_ONE],
        layout: Layout::Shared,
        history: "push 1: new a
                  a person deletes a on tenant 0
                  push 1: disable a
                  merge 1
                  push 1: edit a",
    },
    Fixed {
        bug: "A pull request put production's rule in other policies, and no state recorded \
              them, so nothing took the rule out again: disabled later, it ran on (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: edit a
                  close 1
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "The same, while the pull request was open: the report and the state said the \
              rule was disabled, and it ran (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 2: edit a
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "A pull request that found its own rule by the marker, since production had \
              moved on without it, forgot the policies the record held for it, and the rule \
              stayed in them (#4781).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 2: rename 2 a
                  push 1: rename 3 a
                  merge 1
                  push 2: edit a",
    },
    Fixed {
        bug: "A policy took the rule, the tenant refused the read that confirms it, and the \
              state did not name the policy: the rule stayed in it when its file named \
              others (#4783).",
        platforms: &[&SYSDIG],
        layout: Layout::Separate,
        history: "next job: request 5 refused
                  push 1: new a
                  push 1: edit a",
    },
    Fixed {
        bug: "A rule was refused the name it had before the last merge until the cleanup \
              deleted the rule that merge displaced (#4785).",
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
    },
    Fixed {
        bug: "Each run of a pull request that made a rule a tuning added one more tuning, \
              once the rule production's shard bound was gone from the tenant: the record's \
              binding did not say what it replaced, and the next run went by the shard \
              (#4784).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  a person deletes a on tenant 0
                  push 1: toggle field a
                  run again",
    },
    Fixed {
        bug: "Where the staging and production entries name one tenant, production took the \
              pull request's rule over but not the policies its record held, and the rule \
              ran on in those the merged file did not name (#4781).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  push 1: edit live a
                  merge 1",
    },
    Fixed {
        bug: "Where the staging and production entries name one tenant, a pull request that \
              renamed a rule twice was never staged under the second name once an earlier \
              one had staged the rule and merged: the warning said to wait until that one \
              was merged (#4782, as #4694 on Splunk).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: rename 2 a
                  push 1: rename 3 a",
    },
    Fixed {
        bug: "Where the staging and production entries name one tenant, the binding \
              of a closed pull request went with the policies it alone named: the \
              rule stayed in them and a disable did not stop it (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: edit a
                  close 1
                  daily cleanup
                  daily cleanup
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "The same, through the names a rename left behind (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 2: edit a
                  push 2: rename 2 a
                  push 2: rename 1 a
                  close 2
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "A policy took the rule, the tenant refused the read that confirms it \
              and then the next one, and no state named the policy (#4783).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  next job: request 3 refused
                  push 2: edit a
                  next job: request 4 refused
                  run again
                  close 2
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "A run that failed after it put the rule back under its former name \
              forgot the policies it had learnt of (#4783).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 2: rename 2 a
                  push 2: edit a
                  next job: request 7 refused
                  push 2: rename 1 a
                  close 2
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "A production run that the tenant refused half-way forgot the policies \
              the pull request's record named, and the rule stayed in them (#4781).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  push 1: edit live a
                  merge 1
                  push 1: rename 2 a
                  next job: request 0 refused
                  merge 1
                  push 2: edit a
                  close 2
                  push 1: edit live a
                  push 1: edit live a
                  next job: request 5 refused
                  merge 1
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "Production's `--prune` deleted a deleted file's saved search, and with \
              it the copy an open pull request had staged under another name \
              (#4794).",
        platforms: &[&SPLUNK],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: retire a
                  merge 1
                  push 2: rename 2 a
                  push 1: delete file a
                  merge 1",
    },
    Fixed {
        bug: "The staging cleanup forgot the policies of the rule an unfinished \
              rename in production still replaced: taken back and disabled, the rule \
              stayed in them (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 2: edit a
                  push 1: rename 2 a
                  next job: request 5 refused
                  merge 1
                  close 2
                  daily cleanup
                  push 1: rename 1 a
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "The same, where the staging and production entries name one tenant \
              (#4780).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 2: edit a
                  push 1: rename 2 a
                  next job: request 5 refused
                  merge 1
                  close 2
                  daily cleanup
                  push 1: rename 1 a
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "Production's `--prune` deleted the copy an open pull request had \
              staged under another name, where the staging and production entries \
              name one tenant (#4794).",
        platforms: &[&SPLUNK],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: retire a
                  merge 1
                  push 2: rename 2 a
                  push 1: delete file a
                  merge 1",
    },
    Fixed {
        bug: "A pull request on production's tenant kept the stop bound of production's rule, and \
              each run sent the same `PATCH` again (#4839).",
        platforms: &[&CROWDSTRIKE],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: toggle field a
                  run again",
    },
    Fixed {
        bug: "A rule adopted by its marker, then deleted and created again for its stop bound, was \
              reported as created (#4838).",
        platforms: &[&CROWDSTRIKE],
        layout: Layout::Separate,
        history: "push 1: new a
                  lose the state
                  push 1: toggle field a",
    },
    Fixed {
        bug: "A rule found by its marker was reported as created, though it was updated (#4838).",
        platforms: &[&CROWDSTRIKE, &SENTINEL_ONE, &BITDEFENDER],
        layout: Layout::Separate,
        history: "push 1: new a
                  lose the state
                  push 1: rename 2 a",
    },
    Fixed {
        bug: "A pull request's Sigma rule became a YARA file, and no state named the Sigma rule \
              still on staging (#4851).",
        platforms: &[&HARFANGLAB],
        layout: Layout::Separate,
        history: "push 1: new a
                  push 1: toggle field a",
    },
    Fixed {
        bug: "The Sigma rule of a closed pull request that had turned into a YARA file stayed on \
              staging (#4851).",
        platforms: &[&HARFANGLAB],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  a person deletes a on tenant 1
                  push 1: toggle field a",
    },
    Fixed {
        bug: "A pull request's YARA file that became a Sigma rule and a YARA file again met its \
              own file's name, and every run failed until the change closed (#4852).",
        platforms: &[&HARFANGLAB],
        layout: Layout::Separate,
        history: "push 1: new a
                  a person deletes a on tenant 0
                  push 1: toggle field a
                  push 1: toggle field a
                  push 1: toggle field a",
    },
    Fixed {
        bug: "A pull request whose own copy was gone found production's rule by its marker, and \
              deleted it to make another without its stop bound (#4895).",
        platforms: &[&CROWDSTRIKE],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  a person deletes a on tenant 0
                  merge 1
                  push 1: toggle field a",
    },
    Fixed {
        bug: "A Sigma rule in production that one merge turned into a YARA file and retired went \
              on running, and nothing said so (#4894).",
        platforms: &[&HARFANGLAB],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 1: toggle field a
                  push 1: retire a
                  merge 1",
    },
    Fixed {
        bug: "A Sigma rule in production that one merge turned into a YARA file and disabled went \
              on running, and the run said there was nothing to disable (#5506).",
        platforms: &[&HARFANGLAB],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 1: toggle field a
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "Production refused a merged tuning whose own job was killed, while the record of an \
              open pull request that renamed it named it as the one its own replaces (#4836).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  push 1: toggle field a
                  next job: request 0 killed
                  merge 1
                  push 2: rename 2 a
                  push 1: edit live a
                  merge 1",
    },
    Fixed {
        bug: "A pull request that took its rename back left the rule in the policy another open \
              pull request had put it in (#4855).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 3: edit a
                  push 1: rename 3 a
                  push 1: rename 1 a",
    },
    Fixed {
        bug: "Production's job was killed before it wrote the shard; the policy a pull request \
              joined while it took its rename back was forgotten, and the rule went on running \
              there after a merge disabled it.",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  next job: request 0 killed
                  merge 1
                  push 2: rename 3 a
                  push 2: edit a
                  push 2: rename 1 a
                  close 2
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "As above, and the policy was joined before the rename, which was not taken back.",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  next job: request 0 killed
                  merge 1
                  push 2: edit a
                  push 2: rename 3 a
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "A pull request's rename that stopped between the new report and the old one left two \
              reports with the rule's IOC, and `retire-staging` refused both on every run, so both \
              alerted after the close (#4856).",
        platforms: &[&CARBON_BLACK_CLOUD],
        layout: Layout::Separate,
        history: "push 1: new a
                  next job: request 3 killed
                  push 1: rename 3 a
                  push 1: edit live a",
    },
    Fixed {
        bug: "A pull request took production's rule back while no shard bound it, and the record \
              let go of the policies it had put the rule in with the binding: disabled, the rule \
              went on running there (#4855).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  lose the state
                  push 2: edit a
                  push 2: edit a
                  push 2: rename 3 a
                  push 2: edit a
                  push 2: rename 1 a
                  close 2
                  push 1: disable a
                  merge 1",
    },
    Fixed {
        bug: "The same where production's first job was killed (#4855).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  next job: request 0 killed
                  merge 1
                  lose the state
                  push 2: edit a
                  push 2: rename 3 a
                  push 2: edit a
                  push 2: rename 1 a",
    },
    Fixed {
        bug: "A pull request that renamed a rule again put production's rule in a policy no \
              state named, so it ran on after its disable (#4941).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: edit live a
                  push 2: rename 3 a
                  merge 2
                  push 1: rename 2 a
                  close 1
                  daily cleanup
                  push 3: disable a
                  merge 3",
    },
    Fixed {
        bug: "The same after a rename whose first request was refused (#4941).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: rename 2 a
                  next job: request 1 refused
                  push 1: edit a
                  push 1: rename 3 a",
    },
    Fixed {
        bug: "With production's state lost, a pull request renamed the rule another open one staged, and \
              its close deleted it (#4943).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  lose the state
                  push 3: rename 3 a
                  push 2: rename 3 a
                  push 2: rename 1 a
                  close 2",
    },
    Fixed {
        bug: "A pull request that took the former name back beside a merged change left the binding of \
              the rule it deleted, and the job run again wrote again (#4942).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 2: rename 2 a
                  push 2: edit live a
                  push 2: rename 1 a
                  run again",
    },
    Fixed {
        bug: "The same after a first rename, once the pull request that uses the rule left the \
              record's list (#4943).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  lose the state
                  push 2: rename 3 a
                  push 3: rename 2 a
                  push 2: edit a
                  push 3: rename 1 a
                  close 3",
    },
    Fixed {
        bug: "The same with no other rename: the job run again deleted both (#4943).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  lose the state
                  push 2: rename 3 a
                  push 1: rename 2 a
                  push 2: edit a
                  close 1
                  run again",
    },
    Fixed {
        bug: "A pull request took the former name back while production's rename was unfinished: its \
              own rule stayed, and no state named it (#4942).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: rename 2 a
                  next job: request 5 refused
                  merge 1
                  push 2: rename 3 a
                  push 2: rename 2 a",
    },
    Fixed {
        bug: "A rule's delete lost its answer, and the delete sent again found it gone: the report \
              said the rule was gone already, and warned of it (#5153).",
        platforms: &[&DATADOG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: retire a
                  next job: request 1 unanswered
                  merge 1",
    },
    Fixed {
        bug: "The same delete run again, when the rule was gone already: no answer tells the two \
              apart, and the law on reports asked for it (#5153).",
        platforms: &[&ELASTIC],
        layout: Layout::Separate,
        history: "push 1: new a
                  merge 1
                  push 1: delete file a
                  merge 1
                  next job: request 0 gateway
                  run again",
    },
    Fixed {
        bug: "Not a bug of a deploy: Splunk refused the cleanup of a closed rename, the record \
              keeps naming the copy, and the daily cleanup deletes it. The law on copies did not \
              wait for that cleanup (#5402).",
        platforms: &[&SPLUNK],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: rename 3 a
                  next job: request 0 refused
                  close 1
                  push 1: edit live a",
    },
    Fixed {
        bug: "The same, when the next job is another rule's (#5402).",
        platforms: &[&SPLUNK],
        layout: Layout::Shared,
        history: "push 1: new a
                  merge 1
                  push 1: rename 3 a
                  next job: request 0 refused
                  close 1
                  push 2: new b",
    },
    Fixed {
        bug: "Not a bug of a deploy: two names of one tenant retire a rule, the first deletes it \
              and the second cannot be reached. Its row says `not_attempted`, which is so, and \
              the law on reports read it as a claim that the rule is still there (#5464).",
        platforms: &[&SENTINEL],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  next job: request 0 killed
                  merge 1
                  push 1: delete file a
                  next job: request 2 unanswered
                  merge 1",
    },
    Fixed {
        bug: "Not a bug of a deploy: two names of one HarfangLab retire a rule whose kind changed \
              from Sigma to YARA. The first deletes the Sigma rule and the second finds it gone, \
              while the YARA copy of the open pull request stays. The law on reports took the \
              YARA copy for the rule the second names, and its \"already gone\" for a lie \
              (nightly #5774).",
        platforms: &[&HARFANGLAB],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  next job: request 0 refused
                  merge 1
                  push 1: toggle field a
                  push 1: delete file a
                  merge 1",
    },
    Fixed {
        bug: "Not a bug of a deploy: a merge turned a Sigma rule into a YARA file and retired it, and \
              the run named the Sigma rule it left, on the tenant \"production\". The model looked \
              for the name of the backend, which two names reach (#6248).",
        platforms: &[&HARFANGLAB],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  daily cleanup
                  push 1: toggle field a
                  push 1: retire a
                  merge 1",
    },
    Fixed {
        bug: "Not a bug of a deploy: no state says whether a copy is production's, which is turned \
              off, so a pull request's run keeps its stop bound and says so. The law on previews \
              allowed that only for a rule that is on (#5494).",
        platforms: &[&CROWDSTRIKE],
        layout: Layout::Shared,
        history: "push 1: new a
                  push 1: disable a
                  merge 1
                  lose the state
                  push 1: toggle field a",
    },
    Fixed {
        bug: "Not a bug of a deploy: a production job could not delete a rule whose file is gone, \
              and an open pull request, which has the file, makes a tuning of it beside the rule. \
              The law on copies did not count the one production has yet to delete (#5494).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: delete file a
                  push 2: edit a
                  next job: request 3 unanswered
                  merge 1
                  push 2: toggle field a",
    },
    Fixed {
        bug: "The same, merged: the production job deletes the rule and keeps the tuning (#5494).",
        platforms: &[&SYSDIG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  merge 1
                  push 1: delete file a
                  push 2: edit a
                  next job: request 3 unanswered
                  merge 1
                  push 2: toggle field a
                  merge 2",
    },
    Fixed {
        bug: "Not a bug of a deploy: production's job failed after the merge, and the cleanup left \
              the copy to production, which the default branch deploys there (deployment-state, \
              \"The RELEASE-tenant guard\"). The next production job finds it by its marker. The \
              law on names excused that only where production had lost its shard (#5653).",
        platforms: &[&SENTINEL_ONE, &GRAYLOG],
        layout: Layout::TwoNames,
        history: "push 1: new a
                  push 1: edit live a
                  next job: request 0 unanswered
                  merge 1
                  daily cleanup",
    },
];
