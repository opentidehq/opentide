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

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

use super::expr::itself;
#[cfg(verus_keep_ghost)]
use super::fields::lemma_placed;
use super::kinds::{behind, is_aggregate};
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::stands::function_row;
use super::{Ctx, Lowering, NEST, walk};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, says_term};
use crate::profile::{Lowers, Profile};
#[cfg(verus_keep_ghost)]
use crate::session::written_at;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, asks, gives, lemma_asks_worth, lemma_text_worth, worth};
use crate::words::{Depends, OnFailure, Repeats};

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
                Kind::Call(call) => lists.extend(list_fields(call).into_iter().map(|p| p.at.start)),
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
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The box of a part that has nothing to be asked of but its text: what
    /// [`Self::part_box`] makes of a field or a variable that names no value.
    #[verus_spec(r =>
        ensures
            told ==> forall|w: World, at: Scope|
                admits(w.module, w.env) ==> #[trigger] worth(
                    w,
                    r,
                    at,
                    answer(
                        w.env,
                        name@,
                        seq![Value::Str(written_at(self.text_read(), expr.at))],
                    ),
                ),
    )]
    pub(super) fn lone_box(&self, expr: &Part, name: &str, why: Why, told: bool) -> Term {
        let at = expr.at;
        let written = self.session.written(at);
        let text = Term::text(written);
        proof_decl! { let ghost unplaced = text; }
        let text = text.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost said = text; }
        let args = vec![Argument::Of(text)];
        let mut of = Boxed::new(name, why, args);
        if told {
            of.reads = Some(Depends::Args);
            of.same_answer = Some(Repeats::Always);
            of.on_failure = Some(OnFailure::Missing);
        }
        proof_decl! { let ghost asked = of; }
        let made = Term::boxed(of);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if told {
                assert forall|w: World, here: Scope| admits(w.module, w.env) implies #[trigger] worth(
                    w,
                    r,
                    here,
                    answer(w.env, name@, seq![Value::Str(written@)]),
                ) by {
                    let values = seq![Value::Str(written@)];
                    let given = seq![said];
                    lemma_text_worth(w, unplaced, here, written@);
                    lemma_placed(said, unplaced);
                    assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies gives(
                        w,
                        x,
                        here,
                        answer(w.env, name@, values),
                    ) by {
                        let call = x->Opaque_0;
                        assert(box_says(asked, call));
                        assert(asked.args@[0] == Argument::Of(said));
                        assert(argument_says(asked.args@[0], call.args[0]));
                        assert(asks(x, name@, given));
                        lemma_asks_worth(w, x, name@, given, here, values);
                    }
                    assert(worth(w, first, here, answer(w.env, name@, values)));
                    lemma_placed(r, first);
                }
                assert(written@ == written_at(self.text_read(), expr.at));
            }
        }
        r
    }

    /// Whether what a part itself says depends on more than the fields, the
    /// columns, the variables and the counts in it: a word that stands alone, a
    /// list, `any` and `all`, a window's bounds, the count of a table's rows, a
    /// part that the reader does not know, and a call that reads more than its
    /// arguments.
    #[verus_spec(r =>
        ensures
            part.is matches Kind::Field(path) ==> r == (!path.known || (path.of@.len() == 0
                && !self.search)),
            part.is is Column || part.is is Variable ==> !r,
            // Where it says so, the meaning asks no box of a part that has it.
            r && !(part.is is Count) ==> forall|q: meaning::Asked|
                #![trigger meaning::reads_its_own(q, *part)]
                q.search == self.search && (forall|name: Seq<char>| #[trigger]
                    (q.row)(name) == function_row(*self.profile, name))
                    ==> !meaning::reads_its_own(q, *part),
    )]
    pub(super) fn reads_more(&self, part: &Part) -> bool {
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
            Kind::Field(path) => !path.known || (path.of.as_str().is_empty() && !self.search),
            Kind::Count(name) => self.counts_rows(name),
            Kind::Call(call) => call_reads_more(self.profile, call),
            _ => false,
        }
    }

    /// Whether a count is of a table's rows without an id. How many rows a
    /// table has is not in its count: those are only known as none or some.
    // unproved(pending #5246)
    #[verus_verify(external_body)]
    fn counts_rows(&self, name: &str) -> bool {
        self.input_counted(name)
            .is_some_and(|input| self.has_no_id(input))
    }
}

/// Whether a function is one of arrays, whose first argument is a whole list:
/// [`super::funcs::takes_list`].
#[verus_spec(r =>
    ensures
        r == meaning::of_lists(name@),
)]
fn of_lists(name: &str) -> bool {
    proof! { reveal_strlit("arrays."); }
    behind(name, "arrays.").is_some()
}

/// The fields a call reads as whole lists.
#[verus_spec]
fn list_fields(call: &Call) -> Vec<&Part> {
    let name = call.name.as_str();
    let lists = of_lists(name);
    let mut fields = Vec::new();
    let (mut i, mut n) = (0, 0_usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len(),
            n <= i,
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() {
        if let Some(value) = &call.args[i].value {
            let value = itself(value);
            if lists && (n == 0 || name == "arrays.concat") && matches!(value.is, Kind::Field(_)) {
                fields.push(value);
            }
            n += 1;
        }
        i += 1;
    }
    fields
}

/// Whether the answer of a call may depend on more than the values of its
/// arguments.
#[verus_spec(r =>
    ensures
        r ==> forall|q: meaning::Asked|
            #![trigger meaning::plain_call(q, *call)]
            (forall|name: Seq<char>| #[trigger] (q.row)(name) == function_row(*profile, name))
                ==> !meaning::plain_call(q, *call),
)]
fn call_reads_more(profile: &Profile, call: &Call) -> bool {
    let name = call.name.as_str();
    // The time of the run is no argument.
    if is_aggregate(name)
        || name == "timestamp.current_seconds"
        || name == "timestamp.now"
        || name == "group"
    {
        return true;
    }
    // A named argument is a metric's, and a repeated field is read as its list.
    let lists = of_lists(name);
    let (mut i, mut n) = (0, 0_usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len(),
            name@ == call.name@,
            lists == meaning::of_lists(name@),
            n <= i,
            forall|k: int| 0 <= k < i ==> (#[trigger] call.args@[k]).value is Some ==> n > 0,
            (forall|k: int| 0 <= k < i ==> (#[trigger] call.args@[k]).value is Some) ==> n == i,
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() {
        let argument = &call.args[i];
        if argument.name.is_some() {
            proof! {
                assert forall|q: meaning::Asked| !#[trigger] meaning::plain_call(q, *call) by {
                    assert(call.args@[i as int].name is Some);
                }
            }
            return true;
        }
        if let Some(value) = &argument.value {
            if lists
                && (n == 0 || name == "arrays.concat")
                && matches!(itself(value).is, Kind::Field(_))
            {
                proof! {
                    assert forall|q: meaning::Asked| !#[trigger] meaning::plain_call(q, *call) by {
                        let a = call.args@[i as int];
                        if meaning::plain_call(q, *call) {
                            assert forall|k: int| 0 <= k < i implies (
                            #[trigger] call.args@[k]).value is Some by {
                                assert(call.args@[k].value is Some);
                            }
                            assert(n == i);
                        }
                    }
                }
                return true;
            }
            n += 1;
        }
        i += 1;
    }
    proof! { assert(name@ == call.name@); }
    match profile.row("function", name) {
        None => true,
        Some(row) => match &row.lowers {
            Lowers::Nothing(_) => true,
            // A box says it of itself.
            Lowers::Box(signature) => {
                let of = signature.of(name, Vec::new());
                !matches!(
                    (of.reads, of.same_answer),
                    (Some(Depends::Args), Some(Repeats::Always))
                )
            }
            _ => false,
        },
    }
}
