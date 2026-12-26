//! What the sections of a YARA-L query mean, apart from their lowering: which rows a rule or a
//! search gives for a set of events. The pages are under
//! `docs.cloud.google.com/chronicle/docs/`, and "profile" is
//! `data/catalogs/yaral/mir/profile.toml`.
//!
//! [`after::rule_gives`] and [`after::search_gives`] are the whole of it. Below them, in the order
//! in which a query is read: [`copies`] (which copies an event has), [`events`] (which events meet
//! the `events` section together), [`groups`] (`match` and its windows), [`outcomes`], and
//! [`conditions`].
//!
//! Only ghost code: a normal build has none of it.

pub mod after;
pub mod conditions;
pub mod copies;
pub mod data;
pub mod events;
pub mod facts;
pub mod given;
pub mod groups;
pub mod outcomes;
pub mod reads;
