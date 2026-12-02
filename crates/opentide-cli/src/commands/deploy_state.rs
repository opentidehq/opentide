//! Deployment state shards (UC-4.6, #979), as the commands use them: the
//! model, the reader and the writer are `opentide_workspace::state`'s
//! (#1954); what stays here is the refusal while git ignores the shards.

pub use opentide_workspace::state::shard::{
    ExternalId, Shard, StateError, canonical, normalise_external_id, recorded, recorded_uuids,
    state_dir,
};
pub use opentide_workspace::state::{record_created, record_deleted};

/// The ignore line `opentide setup` writes, which a workspace that ignores
/// deployment state should use instead, and the refusal that names it
/// (`opentide_compile::state_plan`).
pub use opentide_compile::state_plan::{SHARING_IGNORE, ignored_message};

/// The ignore rule that hides `.opentide/states/deployment/` from git
/// (`IgnoreRule`), as a refusal names it.
pub use opentide_compile::git::IgnoreRule;
