//! Deployment state shards (UC-4.6, #979), as the commands use them: the
//! model, the reader and the writer are `opentide_workspace::state`'s
//! (#1954); what stays here is the refusal while git ignores the shards.

pub use opentide_workspace::state::shard::{
    ExternalId, Shard, StateError, canonical, normalise_external_id, recorded, recorded_uuids,
    state_dir,
};
pub use opentide_workspace::state::{record_created, record_deleted};

/// The ignore line `opentide setup` writes, which a workspace that ignores
/// deployment state should use instead.
pub const SHARING_IGNORE: &str = ".opentide/states/sharing.jsonl";

/// The ignore rule that hides `.opentide/states/deployment/` from git
/// (`IgnoreRule`), as a refusal names it.
pub use opentide_compile::git::IgnoreRule;

/// The refusal while git ignores the shards, naming the replacement line
/// (`ignored_message`).
pub fn ignored_message(rule: &IgnoreRule) -> String {
    format!(
        "git ignores .opentide/states/deployment/ ({}). Deployment state shards must be \
         committed, or the next deploy creates a second remote rule. Replace that ignore line \
         with {SHARING_IGNORE} so only the sharing cache is ignored.",
        rule.describe()
    )
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
