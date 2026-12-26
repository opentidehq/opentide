//! The box of a part that is not lowered: what it is asked of, and what it
//! says of its answer.
//!
//! It is asked of every field, data table column, variable and count in the
//! part, in the order written, and then of the part's text. Where those are all
//! that the answer depends on, the box says so. Where something in the part
//! reads the event another way, it declares nothing.
//!
//! Verus: pending #5246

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

impl Lowering<'_, '_> {
    /// A part nobody here lowers. A part that is itself a field or a variable
    /// is one that names no value: it is asked of its text alone.
    pub(super) fn boxed_term(&mut self, expr: &Part, name: &str, why: Why, ctx: Ctx) -> Term {
        self.part_box(expr, name, why, ctx, false)
    }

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
        let mut told = true;
        let mut args = Vec::new();
        // Where the paths are that are read as whole lists, and those that an
        // element stands for.
        let mut lists = BTreeSet::new();
        let mut stood_for = BTreeSet::new();
        for (n, part) in walk(expr).into_iter().enumerate() {
            told &= !self.reads_more(part);
            match &part.is {
                Kind::Each(_, path) => {
                    let start = itself(path).at.start;
                    match &self.quantified {
                        Some((found, element)) if *found == part.at => {
                            args.push(Argument::Of(element.again()));
                            stood_for.insert(start);
                        }
                        _ => {
                            lists.insert(start);
                        }
                    }
                }
                Kind::Call(call) => lists.extend(list_fields(call).map(|p| p.at.start)),
                _ => {}
            }
            let read = matches!(
                part.is,
                Kind::Field(_) | Kind::Column(..) | Kind::Variable(_) | Kind::Count(_)
            );
            if !read || (n == 0 && !own) || stood_for.contains(&part.at.start) {
                continue;
            }
            let field = matches!(part.is, Kind::Field(_));
            let term = if field && lists.contains(&part.at.start) {
                self.field(part, ctx, true)
            } else {
                self.value(part, ctx, NEST - 1)
            };
            // An argument that is a box is a value that nobody reads, and above
            // the group there are no events to read a field of.
            told &= crate::form::under(term.draft(), "box").is_none()
                && !(field && matches!(ctx, Ctx::Grouped));
            args.push(Argument::Of(term));
        }
        args.push(Argument::Of(
            Term::text(self.session.written(at)).at(self.session.place(at), self.session.via()),
        ));
        let mut of = Boxed::new(name, why, args);
        if told {
            of.reads = Some(Depends::Args);
            of.same_answer = Some(Repeats::Always);
            of.on_failure = Some(OnFailure::Missing);
        }
        Term::boxed(of).at(self.session.place(at), self.session.via())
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
