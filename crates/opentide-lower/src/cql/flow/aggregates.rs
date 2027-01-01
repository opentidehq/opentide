//! What the stages of one family do to a flow (S-A: aggregates and groups). Empty until the family
//! proves its stages; it declares its own modules, so that no two families edit one list.
//!
//! Only ghost code: a normal build has none of it.
pub mod general;
pub mod general_mapped;
pub mod general_meant;
pub mod general_rows;
pub mod groups;
pub mod members;
pub mod top;
pub mod top_chain;
pub mod top_flows;
pub mod top_nodes;
pub mod top_present;
