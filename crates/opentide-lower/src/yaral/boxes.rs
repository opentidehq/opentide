//! The box of a part that is not lowered: what it is asked of, and what it
//! says of its answer.
//!
//! It is asked of every field, data table column, variable and count in the
//! part, in the order written, and then of the part's text. Where those are all
//! that the answer depends on, the box says so. Where something in the part
//! reads the event another way, or is not asked of, it declares nothing.
//!
//! Verus: pending #5246

use vstd::prelude::*;

use std::collections::BTreeSet;

use opentide_yaral::reading::{Call, Kind, Part};

use super::aggs::AGGREGATES;
use super::expr::itself;
use super::funcs::{names_arguments, takes_list};
use super::{Ctx, Lowering, NEST, walk};
use crate::form::{Argument, Boxed, Term, Why};
use crate::profile::{Lowers, Profile};
use crate::words::{Depends, OnFailure, Repeats};

/// The functions whose value is the time of the run, which no argument holds.
const OF_THE_RUN: &[&str] = &["timestamp.current_seconds", "timestamp.now"];

#[verus_verify]
impl Lowering<'_, '_> {
    /// A part nobody here lowers. A part that is itself a field or a variable
    /// is one that names no value: it is asked of its text alone.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    pub(super) fn boxed_term(&mut self, expr: &Part, name: &str, why: Why, ctx: Ctx) -> Term {
        self.part_box(expr, name, why, ctx, false)
    }
}

impl Lowering<'_, '_> {
    /// A part past [`NEST`] levels. One that is a field or a variable is asked
    /// of it too.
    pub(super) fn boxed_deep(&mut self, expr: &Part, ctx: Ctx) -> Term {
        self.part_box(expr, "yaral", Why::Unsupported, ctx, true)
    }

    /// The box of a part, whose own value is an argument where `own` says so.
    ///
    /// The arguments are reads, which are lowered as a part a level above
    /// [`NEST`]: one that names no value is a box of its own, asked of its text
    /// alone, so that this ends.
    // unproved(pending #5246)
    fn part_box(&mut self, expr: &Part, name: &str, why: Why, ctx: Ctx, own: bool) -> Term {
        let at = expr.at;
        // A read that is not asked of is in the text by its name alone, which is
        // the same in every event.
        let mut told = own || !is_read(expr);
        let mut missing = true;
        let mut args = Vec::new();
        // Where the paths are that a call reads as whole lists, those that
        // `group` gathers from the whole event, and those under `any` or `all`,
        // which an element or their outermost list stands for.
        let mut lists = BTreeSet::new();
        let mut gathered = BTreeSet::new();
        let mut stood_for = BTreeSet::new();
        for (n, part) in walk(expr).enumerate() {
            told &= !self.reads_more(part);
            missing &= !may_fail(self.profile, part);
            match &part.is {
                Kind::Each(_, path) => {
                    let path = itself(path);
                    let element = match &self.quantified {
                        Some((found, element)) if *found == part.at => Some(element.again()),
                        _ => self.outermost(path, ctx),
                    };
                    if let Some(term) = element {
                        args.push(Argument::Of(term));
                        stood_for.insert(path.at.start);
                    }
                }
                Kind::Call(call) => {
                    lists.extend(list_fields(call).map(|p| p.at.start));
                    if call.name == "group" {
                        let of = call.args.iter().filter_map(|a| a.value.as_ref());
                        gathered.extend(of.map(|p| p.at.start));
                    }
                }
                _ => {}
            }
            if !is_read(part) || (n == 0 && !own) || stood_for.contains(&part.at.start) {
                continue;
            }
            let field = matches!(part.is, Kind::Field(_));
            let list = if gathered.contains(&part.at.start) {
                self.outermost(part, ctx)
            } else {
                None
            };
            let term = if let Some(list) = list {
                list
            } else if field && lists.contains(&part.at.start) {
                self.field(part, ctx, true)
            } else {
                self.value(part, ctx, NEST - 1)
            };
            // An argument that is a box is a value that nobody reads, and above
            // the group there are no events, and no rows of a table, to read.
            let of_a_row = field || matches!(part.is, Kind::Column(..));
            told &= crate::form::under(term.draft(), "box").is_none()
                && !(of_a_row && matches!(ctx, Ctx::Grouped));
            args.push(Argument::Of(term));
        }
        args.push(Argument::Of(
            Term::text(self.session.written(at)).at(self.session.place(at), self.session.via()),
        ));
        let mut of = Boxed::new(name, why, args);
        if told {
            of.reads = Some(Depends::Args);
            of.same_answer = Some(Repeats::Always);
            of.on_failure = missing.then_some(OnFailure::Missing);
        }
        Term::boxed(of).at(self.session.place(at), self.session.via())
    }

    /// The outermost list of a path under `any` or `all`, or in `group`, with all
    /// that the path reads in it: reading any less of it would unnest the event
    /// once for each path, which the query does not. Nothing where the path has
    /// no repeated field.
    // unproved(pending #5246)
    fn outermost(&mut self, path: &Part, ctx: Ctx) -> Option<Term> {
        if !matches!(path.is, Kind::Field(_)) {
            return None;
        }
        let place = self.session.place(path.at);
        let (input, path) = self.locate(path)?;
        let made = self.levels(input, &path, place, ctx)?;
        made.levels.into_iter().next().map(|(list, _)| list)
    }

    /// Whether what a part itself says depends on more than the fields, the
    /// columns, the variables and the counts in it: a word that stands alone, a
    /// list, `any` and `all`, a window's bounds, the count of a table's rows, a
    /// part that the reader does not know, and a call that reads more than its
    /// arguments.
    // unproved(pending #5246)
    fn reads_more(&self, part: &Part) -> bool {
        match &part.is {
            Kind::Word(_)
            | Kind::List(_)
            | Kind::In(..)
            | Kind::Each(..)
            | Kind::Bound(_)
            | Kind::Write(_)
            | Kind::Deep(..)
            | Kind::Broken(_) => true,
            // In a rule, a field without an event variable is of no event.
            Kind::Field(path) => !path.known || (path.of.is_empty() && !self.search),
            // How many rows a table has is not in its count: rows without an
            // id are only known as none or some.
            Kind::Count(name) => self
                .input_counted(name)
                .is_some_and(|input| self.has_no_id(input)),
            Kind::Call(call) => call_reads_more(self.profile, call),
            _ => false,
        }
    }
}

/// Whether a part is one that a box is asked of.
// unproved(pending #5246)
fn is_read(part: &Part) -> bool {
    matches!(
        part.is,
        Kind::Field(_) | Kind::Column(..) | Kind::Variable(_) | Kind::Count(_)
    )
}

/// Whether a part is a call that is a box, and whose row does not say that its
/// value is missing where it fails.
// unproved(pending #5246)
fn may_fail(profile: &Profile, part: &Part) -> bool {
    let Kind::Call(call) = &part.is else {
        return false;
    };
    match profile.row("function", &call.name).map(|row| &row.lowers) {
        Some(Lowers::Box(signature)) => !matches!(
            signature.of(&call.name, Vec::new()).on_failure,
            Some(OnFailure::Missing)
        ),
        _ => false,
    }
}

/// The fields a call reads as whole lists.
// unproved(pending #5246)
fn list_fields(call: &Call) -> impl Iterator<Item = &Part> {
    let name = call.name.as_str();
    call.args
        .iter()
        .filter_map(|a| a.value.as_ref())
        .enumerate()
        .filter(move |(n, _)| takes_list(name) && (*n == 0 || name == "arrays.concat"))
        .map(|(_, value)| itself(value))
        .filter(|value| matches!(value.is, Kind::Field(_)))
}

/// Whether the answer of a call may depend on more than the values of its
/// arguments.
// unproved(pending #5246)
fn call_reads_more(profile: &Profile, call: &Call) -> bool {
    let name = call.name.as_str();
    if AGGREGATES.contains(&name)
        || OF_THE_RUN.contains(&name)
        || name == "group"
        || names_arguments(call)
        || list_fields(call).next().is_some()
    {
        return true;
    }
    match profile.row("function", name).map(|row| &row.lowers) {
        None | Some(Lowers::Nothing(_)) => true,
        // A box says it of itself.
        Some(Lowers::Box(signature)) => {
            let of = signature.of(name, Vec::new());
            !matches!(
                (of.reads, of.same_answer),
                (Some(Depends::Args), Some(Repeats::Always))
            )
        }
        Some(_) => false,
    }
}
