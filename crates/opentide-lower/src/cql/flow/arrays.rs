//! What the stages of one family do to a flow (S-C: arrays). Empty until the family
//! proves its stages; it declares its own modules, so that no two families edit one list.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
pub mod appended;
#[cfg(verus_keep_ghost)]
pub mod appended_flow;
#[cfg(verus_keep_ghost)]
pub mod appended_nodes;
#[cfg(verus_keep_ghost)]
pub mod appended_stage;
#[cfg(verus_keep_ghost)]
pub mod expands;
#[cfg(verus_keep_ghost)]
pub mod mapped;
/// Values written into a list column whose rest stays.
pub mod merged;
#[cfg(verus_keep_ghost)]
pub mod pieces;
pub mod sort_elements;
pub mod sort_shape;
pub mod sort_worth;
pub mod sort_written;
#[cfg(verus_keep_ghost)]
pub mod split_listed;
pub mod split_nodes;
#[cfg(verus_keep_ghost)]
pub mod split_written;
