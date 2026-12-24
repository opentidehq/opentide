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
    /// What the broken law says, in part.
    pub says: &'static str,
}

/// The bugs the model knows. When one is fixed its history keeps the laws,
/// `known_failures_still_fail` fails, and the entry moves to [`FIXED`].
pub const KNOWN: [Known; 1] = [Known {
    bug: "A deploy replaces a saved search a person made under the rule's name, and says it \
          updated it (#4653): Splunk is written by name, whoever's the search is \
          (docs/cli/deploy.md, \"The other platforms write a rule whether it exists or not\"). \
          A macro of a taken name is refused (`splunk_macro_name_taken`).",
    platforms: &[&SPLUNK],
    layout: Layout::Separate,
    history: "a person creates a on tenant 0
              push 1: new a",
    says: "the rule a person made changed",
}];

impl Known {
    /// Whether *history*, cut down to the steps it needs, broke the law this
    /// bug breaks (*verdict*) with the kinds of steps this bug takes.
    pub fn explains(&self, platform: &Platform, history: &[Op], verdict: &str) -> bool {
        let says = verdict.replace("rule b", "rule a");
        let here = self.platforms.iter().any(|known| known.id == platform.id);
        let steps: Vec<&str> = history.iter().map(|op| op.kind()).collect();
        let mut needed = ops::history(self.history).into_iter();
        here && says.contains(self.says) && needed.all(|op| steps.contains(&op.kind()))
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
/// found the first four themselves. The other five were put back by hand,
/// alone, to see that a pull request's histories find them. To put one of
/// those back again, in their order:
///
/// - ask Graylog's listing for `event_definitions` (`LISTING_MEMBER`);
/// - restore none of Splunk's `TYPED_DEFAULTS` (`wanted_with`);
/// - clean up after every rename with `RenameCleanup::All` (`splunk_send`);
/// - revert #4631;
/// - answer SentinelOne's lookup by marker with an empty listing (`find` in
///   its `Deployer::deploy`).
pub const FIXED: [Fixed; 9] = [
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
