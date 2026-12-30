//! What the sections of a YARA-L rule and of a search mean, apart from their lowering: which rows
//! a rule or a search gives for the events of a run and an environment. The pages are under
//! `docs.cloud.google.com/chronicle/docs/`, and "profile" is `data/catalogs/yaral/mir/profile.toml`.
//!
//! [`after::rule_gives`] and [`after::search_gives`] are the whole of it. Below them, in the order
//! in which a query is read: [`data`] (the rows of the run and of the environment), [`reads`]
//! (the variables and what each part reads), [`copies`] (which copies an event has), [`events`]
//! (which events meet the `events` section together), [`groups`] (`match` and its windows),
//! [`outcomes`], [`conditions`] and [`after`] (the rows of the groups that hold, and what Search
//! does with them).
//!
//! Each condition and value is asked of an [`crate::yaral::meaning::asked::Asked`], and means what
//! [`crate::yaral::meaning::holds`] and [`crate::yaral::meaning::value`] say of it:
//! [`events::asked_at`] for a line of `events`, the value a placeholder is assigned and an
//! aggregate's argument, on one joined row; [`after::group_asked`], with the outcome variables in
//! [`after::Found::asked`], for `outcome`, `condition`, `dedup`, `order` and `select` of a group;
//! and the one in [`events::excluded_by`] for a `graph_exclude`.
//!
//! What no page decides is an open value of the profile, read with `told::second` or the
//! environment's pick, or the vendor's ([`after::is_vendors`]). Our own limits are those of the
//! meaning of a condition.
//!
//! Only ghost code: a normal build has none of it.

pub mod after;
pub mod conditions;
pub mod copies;
pub mod data;
pub mod events;
pub mod facts;
pub mod groups;
pub mod outcomes;
pub mod reads;
