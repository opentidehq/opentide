//! The box of a part that is not lowered: what it is asked of, and what it
//! says of its answer.
//!
//! It is asked of every field, data table column, variable and count in the
//! part, in the order written, and then of the part's text. Where those are all
//! that the answer depends on, the box says so. Where something in the part
//! reads the event another way, or is not asked of, it declares nothing.
//!
//! The term of a box has the answer that the meaning says the vendor gives for
//! the part, where the host answers boxes so (`fits`): for a part without
//! `any`, `all`, `group` or a list that a function reads whole, and whose reads
//! are those that `yaral::columns` and `yaral::expr` say the value of.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_box, nth_argument};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Argument as Given;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Operator;
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

use super::aggs::AGGREGATES;
use super::expr::{has_input, itself};
use super::funcs::names_arguments;
use super::parts::{parts_of, takes_list};
use super::{Ctx, Lowering};
use crate::form::{Argument, Boxed, Term, Why};
use crate::profile::{Lowers, Profile};
use crate::words::{Depends, OnFailure, Repeats};

#[cfg(verus_keep_ghost)]
use super::boxed::{
    lemma_all_said, lemma_apart, lemma_so_far, lemma_values_before, lemma_within, so_far,
};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_one_grew, lemma_placed, reads_column, reads_column_of, reads_table};
#[cfg(verus_keep_ghost)]
use super::expr::{fieldish, lemma_placed_worth, lemma_still};
#[cfg(verus_keep_ghost)]
use super::fields::lists_last;
#[cfg(verus_keep_ghost)]
use super::fits::{
    answers_boxes, fits, grows, input_grows, input_of, lemma_fits_fewer, lemma_same_input,
    lemma_same_located, located, placeholder_column, read_term, result_column, widens,
};
#[cfg(verus_keep_ghost)]
use super::gathering::side;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{column_value, field_key, field_value};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    bare_beside_events, boxed_as, counted, eaches, eaches_list, grouped_side, held, source_at,
    told, told_argument, told_besides, told_list,
};
#[cfg(verus_keep_ghost)]
use super::parts::takes_list_of;
#[cfg(verus_keep_ghost)]
use super::parts::{
    children, is_column, lemma_child_below, lemma_preorder, pointed, preorder, preorders,
    preorders_under, values_of,
};
#[cfg(verus_keep_ghost)]
use super::spelled::{ends_repeated, written_as};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, lemma_text_worth, worth};

verus! {

/// The text of the query that a lowering is of.
pub(super) open spec fn query_of(l: Lowering) -> Text {
    l.session.source()
}

/// Whether a part is one that a box is asked of.
pub(super) open spec fn is_read_of(part: Part) -> bool {
    part.is is Field || part.is is Column || part.is is Variable || part.is is Count
}

/// What a part itself tells a box, apart from what is in it.
pub(super) open spec fn own_told(q: Asked, part: Part) -> Seq<Value> {
    match part.is {
        Kind::Field(path) => seq![field_value(q, path)],
        Kind::Column(table, name) => seq![column_value(q, table@, name@)],
        Kind::Variable(name) => seq![held(q, name@)],
        Kind::Count(name) => seq![counted(q, name@)],
        _ => Seq::empty(),
    }
}

/// Whether the box of the lowering is told what the meaning says of a part, as
/// far as the part itself goes. It is not for `any` and `all`, for `group`, and for
/// `in` of a data table's column in parentheses.
pub(super) open spec fn simple_one(part: Part) -> bool {
    match part.is {
        Kind::Each(_, _) => false,
        Kind::Call(call) => call.name@ != "group"@,
        Kind::In(left, _, right, _) => (is_column(*right) || right.is is List) && !(is_column(*left)
            && left.at.start == part.at.start),
        _ => true,
    }
}

/// The same of a part and all in it.
pub(super) open spec fn simple(part: Part) -> bool
    decreases part,
{
    simple_one(part) && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> simple(
            #[trigger] children(part)[i],
        )
}

/// Whether a part is no function that reads a field as a whole list. A box is told that
/// list by a column that the proof does not speak of.
pub(super) open spec fn apart_one(part: Part) -> bool {
    part.is matches Kind::Call(call) ==> takes_list_of(call.name@) ==> forall|k: int|
        0 <= k < values_of(call.args@).len() ==> !fieldish(#[trigger] values_of(call.args@)[k])
}

/// A simple part with no such function in it.
spec fn tight(part: Part) -> bool {
    simple(part) && forall|k: int|
        0 <= k < preorder(part).len() ==> apart_one(#[trigger] preorder(part)[k])
}

/// Empty sequences one after another are empty.
broadcast proof fn lemma_flat_of_none(parts: Seq<Seq<Part>>)
    requires
        forall|i: int| 0 <= i < parts.len() ==> #[trigger] parts[i] == Seq::<Part>::empty(),
    ensures
        #[trigger] parts.flatten() == Seq::<Part>::empty(),
    decreases parts.len(),
{
    if parts.len() > 0 {
        assert(parts.first() == parts[0]);
        lemma_flat_of_none(parts.drop_first());
        assert(parts.flatten() =~= parts.first() + parts.drop_first().flatten());
    }
}

/// The value of an argument is one of the values.
proof fn lemma_value_listed(args: Seq<Given>, k: int) -> (i: int)
    requires
        0 <= k < args.len(),
        args[k].value is Some,
    ensures
        0 <= i < values_of(args).len(),
        values_of(args)[i] == args[k].value->0,
    decreases args.len(),
{
    if k == args.len() - 1 {
        values_of(args).len() - 1
    } else {
        let i = lemma_value_listed(args.drop_last(), k);
        i
    }
}

/// Whether no part of a part is an `any` or `all`.
pub(super) open spec fn eachless(part: Part) -> bool
    decreases part,
{
    !(part.is is Each) && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> eachless(
            #[trigger] children(part)[i],
        )
}

/// None is in a simple part, nor in a `group` of fields.
pub(super) proof fn lemma_eachless(part: Part)
    requires
        side(part),
    ensures
        eachless(part),
    decreases part,
{
    if simple(part) {
        assert forall|i: int|
            0 <= i < children(part).len() && is_smaller_than(
                children(part)[i],
                part,
            ) implies eachless(#[trigger] children(part)[i]) by {
            lemma_eachless(children(part)[i]);
        }
    } else if let Kind::Call(call) = part.is {
        lemma_values_are_fields(call.args@);
        assert forall|i: int|
            0 <= i < children(part).len() && is_smaller_than(
                children(part)[i],
                part,
            ) implies eachless(#[trigger] children(part)[i]) by {
            assert(children(children(part)[i]).len() == 0);
        }
    }
}

/// Where each argument is a field, so is each value.
proof fn lemma_values_are_fields(args: Seq<Given>)
    requires
        forall|i: int|
            0 <= i < args.len() ==> (#[trigger] args[i]).value is Some
                && args[i].value->0.is is Field,
    ensures
        forall|i: int|
            0 <= i < values_of(args).len() ==> (#[trigger] values_of(args)[i]).is is Field,
    decreases args.len(),
{
    if args.len() > 0 {
        lemma_values_are_fields(args.drop_last());
        assert(args[args.len() - 1].value is Some);
    }
}

/// None is met on the way through it.
pub(super) proof fn lemma_eachless_all(part: Part)
    requires
        eachless(part),
    ensures
        forall|k: int|
            0 <= k < preorder(part).len() ==> !((#[trigger] preorder(part)[k]).is is Each),
    decreases part, 1nat,
{
    let below = preorders_under(part, children(part).len());
    lemma_eachless_under(part, children(part).len());
    assert forall|k: int| 0 <= k < preorder(part).len() implies !((#[trigger] preorder(
        part,
    )[k]).is is Each) by {
        if k > 0 {
            assert(preorder(part)[k] == below[k - 1]);
        }
    }
}

/// Nor through the first `n` parts right under it.
proof fn lemma_eachless_under(part: Part, n: nat)
    requires
        eachless(part),
        n <= children(part).len(),
    ensures
        forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> !((#[trigger] preorders_under(
                part,
                n,
            )[k]).is is Each),
    decreases part, 0nat, n,
{
    if n > 0 {
        lemma_eachless_under(part, (n - 1) as nat);
        let child = children(part)[n - 1];
        let before = preorders_under(part, (n - 1) as nat);
        if is_smaller_than(child, part) {
            lemma_eachless_all(child);
            assert forall|k: int| 0 <= k < preorders_under(part, n).len() implies !((
            #[trigger] preorders_under(part, n)[k]).is is Each) by {
                if k < before.len() {
                    assert(preorders_under(part, n)[k] == before[k]);
                } else {
                    assert(preorders_under(part, n)[k] == preorder(child)[k - before.len()]);
                }
            }
        } else {
            assert(preorders_under(part, n) =~= before);
        }
    }
}

/// No `any` or `all` is in a simple part, nor in a `group` of fields.
pub(super) proof fn lemma_simple_has_no_each(part: Part)
    requires
        side(part),
    ensures
        eaches(part) == Seq::<Part>::empty(),
{
    lemma_eachless(part);
    lemma_none_in(part);
}

/// The meaning finds none where no part is one.
proof fn lemma_none_in(part: Part)
    requires
        eachless(part),
    ensures
        eaches(part) == Seq::<Part>::empty(),
    decreases part,
{
    broadcast use lemma_flat_of_none;

    assert forall|i: int| 0 <= i < children(part).len() implies eaches(#[trigger] children(part)[i])
        == Seq::<Part>::empty() by {
        lemma_child_below(part, i);
        lemma_none_in(children(part)[i]);
    }
    match part.is {
        Kind::Math(first, rest) => {
            assert(children(part)[0] == *first);
            assert forall|i: int| 0 <= i < rest@.len() implies eaches(#[trigger] rest@[i].1)
                == Seq::<Part>::empty() by {
                assert(children(part)[i + 1] == rest@[i].1);
            }
            assert(eaches(part) =~= Seq::<Part>::empty());
        },
        Kind::Minus(of) => {
            assert(children(part)[0] == *of);
        },
        Kind::Array(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies eaches(#[trigger] parts@[i])
                == Seq::<Part>::empty() by {
                assert(children(part)[i] == parts@[i]);
            }
            assert(eaches_list(parts@) =~= Seq::<Part>::empty());
        },
        Kind::Call(call) => {
            assert forall|i: int|
                0 <= i < call.args@.len() && (
                #[trigger] call.args@[i]).value is Some implies eaches(call.args@[i].value->0)
                == Seq::<Part>::empty() by {
                let j = lemma_value_listed(call.args@, i);
                assert(children(part)[j] == call.args@[i].value->0);
            }
            assert(eaches(part) =~= Seq::<Part>::empty());
        },
        _ => {},
    }
}

/// Each part in a simple part is simple by itself.
pub(super) proof fn lemma_simple_all(part: Part)
    requires
        simple(part),
    ensures
        forall|k: int| 0 <= k < preorder(part).len() ==> simple_one(#[trigger] preorder(part)[k]),
    decreases part, 1nat,
{
    let below = preorders_under(part, children(part).len());
    lemma_simple_under(part, children(part).len());
    assert forall|k: int| 0 <= k < preorder(part).len() implies simple_one(
        #[trigger] preorder(part)[k],
    ) by {
        if k > 0 {
            assert(preorder(part)[k] == below[k - 1]);
        }
    }
}

/// The same of what is in the first `n` parts right under it.
proof fn lemma_simple_under(part: Part, n: nat)
    requires
        simple(part),
        n <= children(part).len(),
    ensures
        forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> simple_one(
                #[trigger] preorders_under(part, n)[k],
            ),
    decreases part, 0nat, n,
{
    if n > 0 {
        lemma_simple_under(part, (n - 1) as nat);
        let child = children(part)[n - 1];
        let before = preorders_under(part, (n - 1) as nat);
        if is_smaller_than(child, part) {
            lemma_simple_all(child);
            assert forall|k: int| 0 <= k < preorders_under(part, n).len() implies simple_one(
                #[trigger] preorders_under(part, n)[k],
            ) by {
                if k < before.len() {
                    assert(preorders_under(part, n)[k] == before[k]);
                } else {
                    assert(preorders_under(part, n)[k] == preorder(child)[k - before.len()]);
                }
            }
        } else {
            assert(preorders_under(part, n) =~= before);
        }
    }
}

/// Whether what a part itself tells a box in the meaning (`told`) is what the
/// box of the lowering is asked of it ([`own_told`]), then of the parts in it.
/// It is not where the meaning tells a box more than the lowering asks:
/// - a part that the query's `outcome` aggregates (`q.totals`: the group's
///   value);
/// - a field with an escape that no page has, a field of a group that `match`
///   names, a field with no variable beside event variables (the events are
///   told too; the profile boxes a query that has both, `yaral.bare_field`, so
///   no part of one is lowered);
/// - `$name`, `#name` (told what each of them reads: the value, the count, and
///   whether the event is there), `window_start` and `window_end`, and a lone
///   word that is a grouped field of a search;
/// - a function of arrays with a field as an argument ([`apart_one`]), and a
///   field in a deep expression that has a list (told its outermost list too).
/// Where the lowering asks less, the box declares nothing ([`Lowering::reads_more`]).
pub(super) open spec fn plain_one(q: Asked, part: Part) -> bool {
    &&& !q.totals.dom().contains(part.at)
    &&& apart_one(part)
    &&& match part.is {
        Kind::Field(path) => path.known && !bare_beside_events(q, path) && !(q.grouped
            && q.fields.dom().contains(field_key(path))),
        Kind::Variable(_) | Kind::Count(_) | Kind::Bound(_) => false,
        Kind::Word(_) => grouped_side(q, part) is None,
        Kind::Call(call) => forall|i: int|
            0 <= i < call.args@.len() ==> match #[trigger] call.args@[i].value {
                Some(of) => told_argument(q, call, of) == told(q, of),
                None => true,
            },
        Kind::Deep(parts, _) => forall|i: int|
            0 <= i < parts@.len() ==> #[trigger] told_besides(q, parts@[i]).len() == 0,
        _ => true,
    }
}

/// The same of a part and all in it.
pub(super) open spec fn plain(q: Asked, part: Part) -> bool
    decreases part,
{
    plain_one(q, part) && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> plain(
            q,
            #[trigger] children(part)[i],
        )
}

/// Whether a read has a term that is worth what the meaning says of it: what
/// `field`, `variable` and `count_of` say the value of.
pub(super) open spec fn readable_one(l: Lowering, ctx: Ctx, q: Asked, part: Part) -> bool {
    match part.is {
        Kind::Field(path) => !(ctx is Grouped) && reads_column(l, path, false, ctx, q),
        Kind::Column(table, _) => !(ctx is Grouped) && reads_table(l, table@, ctx, q),
        Kind::Variable(name) => result_column(l, name@, ctx) || placeholder_column(l, name@, ctx),
        Kind::Count(_) => ctx is Grouped,
        _ => true,
    }
}

/// Where the parts that a box is asked of begin among the parts of a part: at
/// the part itself only where `own` says so.
pub(super) open spec fn first_read(own: bool) -> int {
    if own {
        0
    } else {
        1
    }
}

/// The same of every read that the box of a part is asked of, and that what
/// the meaning tells the box is what the parts tell ([`plain`]).
pub(super) open spec fn readable(l: Lowering, ctx: Ctx, q: Asked, expr: Part, own: bool) -> bool {
    &&& plain(q, expr)
    &&& forall|k: int|
        first_read(own) <= k < preorder(expr).len() ==> readable_one(
            l,
            ctx,
            q,
            #[trigger] preorder(expr)[k],
        )
}

/// What each of some parts tells by itself, one after the other.
pub(super) open spec fn said_of(q: Asked, parts: Seq<Part>) -> Seq<Value>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else {
        said_of(q, parts.drop_last()) + own_told(q, parts.last())
    }
}

/// What the box of a part is told before the part's text. A part that is itself
/// a read is not asked of unless `own` says so.
pub(super) open spec fn asked(q: Asked, expr: Part, own: bool) -> Seq<Value> {
    if !own && is_read_of(expr) {
        Seq::empty()
    } else {
        told(q, expr)
    }
}

/// The vendor's answer for the box of a part.
pub(super) open spec fn box_value(q: Asked, name: Text, expr: Part, own: bool) -> Value {
    (q.said)(name, asked(q, expr, own).push(Value::Str(source_at(q.query, expr.at))))
}

/// Where a box is asked of all that the meaning tells it, its answer is that of
/// the meaning's box.
pub(super) proof fn lemma_box_value(q: Asked, name: Text, expr: Part, own: bool)
    requires
        own || !is_read_of(expr),
    ensures
        box_value(q, name, expr, own) == boxed_as(q, name, expr),
{
}

/// A read is as readable in a lowering that has grown.
pub(super) proof fn lemma_same_readable(was: Lowering, is: Lowering, ctx: Ctx, q: Asked, part: Part)
    requires
        widens(was, is),
    ensures
        readable_one(is, ctx, q, part) == readable_one(was, ctx, q, part),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    match part.is {
        Kind::Field(path) => {
            lemma_same_located(was, is, path);
            lemma_same_input(was.inputs@, is.inputs@, path.of@, 0);
            if let Some(i) = input_of(was, path.of@) {
                assert(input_grows(was.inputs@[i], is.inputs@[i]));
            }
        },
        Kind::Column(table, _) => {
            lemma_same_input(was.inputs@, is.inputs@, "%"@ + table@, 0);
            if let Some(i) = input_of(was, "%"@ + table@) {
                assert(input_grows(was.inputs@[i], is.inputs@[i]));
            }
        },
        _ => {},
    }
}

/// A lowering that has grown twice has grown.
pub(super) proof fn lemma_grows_on(a: Lowering, b: Lowering, c: Lowering)
    requires
        grows(a, b),
        grows(b, c),
    ensures
        grows(a, c),
{
    assert forall|i: int| 0 <= i < a.inputs@.len() implies input_grows(
        a.inputs@[i],
        #[trigger] c.inputs@[i],
    ) by {
        assert(input_grows(a.inputs@[i], b.inputs@[i]));
        assert(input_grows(b.inputs@[i], c.inputs@[i]));
    }
}

/// Whether these arguments are terms that are worth these values.
pub(super) open spec fn carry(
    w: World,
    args: Seq<Argument>,
    at: Scope,
    values: Seq<Value>,
) -> bool {
    &&& args.len() == values.len()
    &&& forall|i: int|
        0 <= i < args.len() ==> (#[trigger] args[i] matches Argument::Of(term) && plainly(
            term.formal(),
        ) && worth(w, term, at, values[i]))
}

proof fn lemma_carry_add(
    w: World,
    args: Seq<Argument>,
    at: Scope,
    values: Seq<Value>,
    term: Term,
    v: Value,
)
    requires
        carry(w, args, at, values),
        plainly(term.formal()),
        worth(w, term, at, v),
    ensures
        carry(w, args.push(Argument::Of(term)), at, values.push(v)),
{
    let all = args.push(Argument::Of(term));
    assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i] matches Argument::Of(t)
        && plainly(t.formal()) && worth(w, t, at, values.push(v)[i])) by {
        if i < args.len() {
            assert(all[i] == args[i]);
        }
    }
}

/// A box whose arguments are worth these values has the vendor's answer for
/// them.
pub(super) proof fn lemma_boxed_worth(
    w: World,
    q: Asked,
    at: Scope,
    of: Boxed,
    made: Term,
    values: Seq<Value>,
)
    requires
        answers_boxes(q, w),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
        carry(w, of.args@, at, values),
    ensures
        worth(w, made, at, (q.said)(of.name@, values)),
{
    let v = (q.said)(of.name@, values);
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let call = x->Opaque_0;
        assert(box_says(of, call));
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            let f = nth_argument(w, call.args, here);
            lemma_box(w, call, here);
            lemma_each(values.len(), f);
            assert forall|i: int| 0 <= i < values.len() implies #[trigger] f(i) == Ok::<
                Value,
                Stop,
            >(values[i]) by {
                assert(argument_says(of.args@[i], call.args[i]));
                assert(of.args@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(
                    w,
                    t,
                    at,
                    values[i],
                ));
                let t = call.args[i]->Term_1;
                assert(gives(w, t, at, values[i]));
                assert(alike(here.part(i as nat), at));
            }
            let given = each(values.len(), f)->Ok_0;
            assert(given =~= values);
        }
    }
}

} // verus!
/// The functions whose value is the time of the run, which no argument holds.
const OF_THE_RUN: &[&str] = &["timestamp.current_seconds", "timestamp.now"];

#[verus_verify]
impl Lowering<'_, '_> {
    /// A part nobody here lowers. A part that is itself a field or a variable
    /// is one that names no value: it is asked of its text alone.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, name@, *expr, false)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    false,
                ) ==> worth(w, r, s, box_value(q, name@, *expr, false)),
        decreases *expr, 1nat,
    )]
    pub(super) fn boxed_term(&mut self, expr: &Part, name: &str, why: Why, ctx: Ctx) -> Term {
        self.part_box(expr, name, why, ctx, false)
    }

    /// A part past [`super::NEST`] levels. One that is a field or a variable is asked
    /// of it too.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, "yaral"@, *expr, true)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    true,
                ) ==> worth(w, r, s, box_value(q, "yaral"@, *expr, true)),
    )]
    pub(super) fn boxed_deep(&mut self, expr: &Part, ctx: Ctx) -> Term {
        self.part_box(expr, "yaral", Why::Unsupported, ctx, true)
    }

    /// The value of a part that a box is asked of: a field, a data table's
    /// column, a variable or a count. It reads nothing in the part.
    #[verus_spec(r =>
        requires
            is_read_of(*part),
        ensures
            plainly(r.formal()),
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), own_told(q, *part)]
                fits(*final(self), ctx, q, w, s) && readable_one(*old(self), ctx, q, *part)
                    ==> worth(w, r, s, own_told(q, *part)[0]),
        decreases *part, 3nat,
    )]
    pub(super) fn read(&mut self, part: &Part, ctx: Ctx) -> Term {
        match &part.is {
            Kind::Variable(name) => self.variable(part, name.as_str(), ctx),
            Kind::Count(name) => self.count_of(name.as_str(), part.at, ctx),
            _ => {
                let r = self.field(part, ctx, false);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, ctx, q, w, s), own_told(q, *part)]
                        fits(*self, ctx, q, w, s) && readable_one(*old(self), ctx, q, *part)
                            implies worth(w, r, s, own_told(q, *part)[0]) by {
                        match part.is {
                            Kind::Field(path) => {
                                let v = field_value(q, path);
                                assert(worth(w, r, s, v));
                            },
                            Kind::Column(table, name) => {
                                let v = column_value(q, table@, name@);
                                assert(worth(w, r, s, v));
                            },
                            _ => {},
                        }
                    }
                }
                r
            }
        }
    }

    /// The box of a part, whose own value is an argument where `own` says so, of
    /// the arguments that [`Self::part_args`] gives.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, name@, *expr, own)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    own,
                ) ==> worth(w, r, s, box_value(q, name@, *expr, own)),
        decreases *expr, if own { 5nat } else { 0nat }, 1nat,
    )]
    fn part_box(&mut self, expr: &Part, name: &str, why: Why, ctx: Ctx, own: bool) -> Term {
        let (args, told, missing) = self.part_args(expr, ctx, own);
        proof_decl! { let ghost carried = args@; }
        let mut of = Boxed::new(name, why, args);
        if told {
            of.reads = Some(Depends::Args);
            of.same_answer = Some(Repeats::Always);
            of.on_failure = if missing {
                Some(OnFailure::Missing)
            } else {
                None
            };
        }
        proof_decl! { let ghost of_is = of; }
        let made = Term::boxed(of);
        proof_decl! { let ghost first = made; }
        let r = made.at(self.session.place(expr.at), self.session.via());
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), box_value(q, name@, *expr, own)]
                fits(*self, ctx, q, w, s) && simple(*expr) && readable(*old(self), ctx, q, *expr, own)
                    implies worth(w, r, s, box_value(q, name@, *expr, own)) by {
                let values = asked(q, *expr, own).push(Value::Str(source_at(q.query, expr.at)));
                assert(carry(w, carried, s, values));
                lemma_boxed_worth(w, q, s, of_is, first, values);
                lemma_placed_worth(w, r, first, s, box_value(q, name@, *expr, own));
            }
        }
        r
    }

    /// What the box of a part is told: what its reads are, and its text. With it,
    /// whether the box declares what its answer depends on, and whether a failure
    /// of it may be `missing`.
    ///
    /// The arguments are reads ([`Self::read`]): one that names no value is a
    /// box of its own, asked of its text alone, so that this ends.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), asked(q, *expr, own)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    own,
                ) ==> carry(
                    w,
                    r.0@,
                    s,
                    asked(q, *expr, own).push(Value::Str(source_at(q.query, expr.at))),
                ),
        decreases *expr, if own { 4nat } else { 0nat }, 0nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    pub(super) fn part_args(
        &mut self,
        expr: &Part,
        ctx: Ctx,
        own: bool,
    ) -> (Vec<Argument>, bool, bool) {
        let at = expr.at;
        // A read that is not asked of is in the text by its name alone, which is
        // the same in every event.
        // The box of a part in a test of `any` or `all` depends on the element
        // that the test is at, and on the list it is of.
        let mut told = (own || !is_read(expr)) && self.quantified.is_none();
        let mut missing = true;
        let mut args = Vec::new();
        // Where the paths are that a call reads as whole lists, those that
        // `group` gathers from the whole event, and those under `any` or `all`,
        // which an element or their outermost list stands for.
        let mut lists: Vec<usize> = Vec::new();
        let mut gathered: Vec<usize> = Vec::new();
        let mut stood_for: Vec<usize> = Vec::new();
        let mut parts: Vec<&Part> = Vec::new();
        parts_of(expr, &mut parts);
        let mut n = 0;
        proof_decl! { let ghost was = *self; }
        proof! {
            assert(pointed(parts@) =~= preorder(*expr));
            assert(so_far(*expr, own, 0) =~= Seq::<Part>::empty());
            lemma_within(*expr);
            lemma_still(*self);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                was == *old(self),
                at == expr.at,
                pointed(parts@) == preorder(*expr),
                grows(was, *self),
                tight(*expr) ==> {
                    &&& lists@.len() == 0
                    &&& gathered@.len() == 0
                    &&& stood_for@.len() == 0
                },
                forall|q: Asked|
                    tight(*expr) ==> args@.len() == #[trigger] said_of(
                        q,
                        so_far(*expr, own, n as int),
                    ).len(),
                forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s)]
                    fits(*self, ctx, q, w, s) && tight(*expr) && readable(was, ctx, q, *expr, own)
                        ==> carry(w, args@, s, said_of(q, so_far(*expr, own, n as int))),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            let part = parts[n];
            proof_decl! {
                let ghost before = *self;
                let ghost carried = args@;
            }
            proof! {
                lemma_within(*expr);
                assert(*part == preorder(*expr)[n as int]) by {
                    assert(pointed(parts@)[n as int] == *parts@[n as int]);
                }
                assert(tight(*expr) ==> simple_one(*part) && apart_one(*part));
            }
            if self.reads_more(part) {
                told = false;
            }
            if may_fail(self.profile, part) {
                missing = false;
            }
            match &part.is {
                Kind::Each(_, path) => {
                    let path = itself(path);
                    let element = match &self.quantified {
                        Some((found, element))
                            if found.start == part.at.start && found.end == part.at.end =>
                        {
                            Some(element.again())
                        }
                        _ => self.outermost(path, ctx),
                    };
                    proof! { lemma_grows_on(was, before, *self); }
                    if let Some(term) = element {
                        args.push(Argument::Of(term));
                        stood_for.push(path.at.start);
                    }
                }
                Kind::Call(call) => {
                    let whole = list_fields(call);
                    let mut i = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            i <= whole@.len(),
                            tight(*expr) ==> whole@.len() == 0 && lists@.len() == 0,
                        decreases whole@.len() - i,
                    ))]
                    while i < whole.len() {
                        lists.push(whole[i].at.start);
                        i += 1;
                    }
                    if str_is(call.name.as_str(), "group") {
                        let mut i = 0;
                        #[cfg_attr(verus_keep_ghost, verus_spec(
                            invariant
                                i <= call.args@.len(),
                                !tight(*expr),
                            decreases call.args@.len() - i,
                        ))]
                        while i < call.args.len() {
                            if let Some(of) = &call.args[i].value {
                                gathered.push(of.at.start);
                            }
                            i += 1;
                        }
                    }
                }
                _ => {}
            }
            let asked = is_read(part) && (n != 0 || own) && !has_input(&stood_for, part.at.start);
            if asked {
                let field = matches!(part.is, Kind::Field(_));
                let list = if has_input(&gathered, part.at.start) {
                    self.outermost(part, ctx)
                } else {
                    None
                };
                proof_decl! { let ghost between = *self; }
                proof! {
                    lemma_still(before);
                    lemma_grows_on(was, before, between);
                }
                let term = if let Some(list) = list {
                    list
                } else if field && has_input(&lists, part.at.start) {
                    self.field(part, ctx, true)
                } else {
                    self.read(part, ctx)
                };
                // An argument that is a box is a value that nobody reads, and
                // above the group there are no events, and no rows of a table,
                // to read.
                let of_a_row = field || matches!(part.is, Kind::Column(..));
                if crate::form::under(term.draft(), "box").is_some()
                    || (of_a_row && matches!(ctx, Ctx::Grouped))
                {
                    told = false;
                }
                proof_decl! { let ghost term_is = term; }
                args.push(Argument::Of(term));
                proof! {
                    lemma_still(between);
                    lemma_grows_on(was, between, *self);
                    if tight(*expr) {
                        assert forall|q: Asked|
                            args@.len() == #[trigger] said_of(
                                q,
                                so_far(*expr, own, n + 1),
                            ).len() by {
                            lemma_so_far(q, *expr, own, n as int);
                            assert(said_of(q, so_far(*expr, own, n as int)).len() == carried.len());
                        }
                        assert forall|q: Asked, w: World, s: Scope|
                            #![trigger fits(*self, ctx, q, w, s)]
                            fits(*self, ctx, q, w, s) && tight(*expr) && readable(
                                was,
                                ctx,
                                q,
                                *expr,
                                own,
                            ) implies carry(w, args@, s, said_of(q, so_far(*expr, own, n + 1))) by {
                            lemma_fits_fewer(before, *self, ctx, q, w, s);
                            assert(carry(w, carried, s, said_of(q, so_far(*expr, own, n as int))));
                            assert(readable_one(was, ctx, q, preorder(*expr)[n as int]));
                            lemma_same_readable(was, before, ctx, q, *part);
                            let v = own_told(q, *part)[0];
                            assert(worth(w, term_is, s, v));
                            lemma_so_far(q, *expr, own, n as int);
                            lemma_carry_add(
                                w,
                                carried,
                                s,
                                said_of(q, so_far(*expr, own, n as int)),
                                term_is,
                                v,
                            );
                            assert(said_of(q, so_far(*expr, own, n + 1)) =~= said_of(
                                q,
                                so_far(*expr, own, n as int),
                            ).push(v));
                        }
                    }
                }
            } else {
                proof! {
                    if tight(*expr) {
                        assert forall|q: Asked|
                            #[trigger] said_of(q, so_far(*expr, own, n + 1)) == said_of(
                                q,
                                so_far(*expr, own, n as int),
                            ) by {
                            lemma_so_far(q, *expr, own, n as int);
                        }
                    }
                }
            }
            n += 1;
        }
        let text = self.text_at(at);
        let last = self.placed_text(text, self.session.place(at));
        proof_decl! {
            let ghost carried = args@;
            let ghost last_is = last;
        }
        args.push(Argument::Of(last));
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), asked(q, *expr, own)]
                fits(*self, ctx, q, w, s) && simple(*expr) && readable(was, ctx, q, *expr, own)
                    implies carry(
                    w,
                    args@,
                    s,
                    asked(q, *expr, own).push(Value::Str(source_at(q.query, at))),
                ) by {
                lemma_apart(q, *expr);
                let values = said_of(q, so_far(*expr, own, n as int));
                assert(carry(w, carried, s, values));
                let written = Value::Str(source_at(q.query, at));
                lemma_text_worth(w, last_is, s, text@);
                lemma_carry_add(w, carried, s, values, last_is, written);
                lemma_all_said(q, *expr, own);
            }
        }
        (args, told, missing)
    }

    /// What the query writes at a place, which a box is told.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r@ == source_at(query_of(*self), at),
    )]
    fn text_at(&self, at: opentide_core::ByteSpan) -> &str {
        self.session.written(at)
    }

    /// The outermost list of a path under `any` or `all`, or in `group`, with all
    /// that the path reads in it: reading any less of it would unnest the event
    /// once for each path, which the query does not. Nothing where the path has
    /// no repeated field.
    // Which column it is is proved where the repeated field is the last step; of another
    // path, only that nothing else changes.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            r matches Some(made) ==> plainly(made.formal()),
            path.is matches Kind::Field(p) ==> (located(*old(self), p) matches Some((i, steps)) ==> !(ctx is Grouped)
                && ends_repeated(steps) && lists_last(steps) ==> r is Some && reads_column_of(
                *old(self),
                *final(self),
                r->0,
                i,
                written_as(steps),
                ctx,
            )),
    )]
    pub(super) fn outermost(&mut self, path: &Part, ctx: Ctx) -> Option<Term> {
        self.outermost_at(path, path.at, ctx)
    }

    /// [`Self::outermost`], with the place of the part that asks for it.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            r matches Some(made) ==> plainly(made.formal()),
            path.is matches Kind::Field(p) ==> (located(*old(self), p) matches Some((i, steps)) ==> !(ctx is Grouped)
                && ends_repeated(steps) && lists_last(steps) ==> r is Some && reads_column_of(
                *old(self),
                *final(self),
                r->0,
                i,
                written_as(steps),
                ctx,
            )),
    )]
    pub(super) fn outermost_at(
        &mut self,
        path: &Part,
        at: opentide_core::ByteSpan,
        ctx: Ctx,
    ) -> Option<Term> {
        proof! { lemma_still(*self); }
        if !matches!(path.is, Kind::Field(_)) || matches!(ctx, Ctx::Grouped) {
            return None;
        }
        let place = self.session.place(at);
        let (input, path) = self.locate(path)?;
        proof_decl! { let ghost was = *self; }
        let name = self.inputs[input].outer(&path, place);
        proof! {
            assert(self.inputs@ =~= was.inputs@.update(input as int, self.inputs@[input as int]));
            lemma_one_grew(was, *self, input as int);
        }
        let name = name?;
        let made = self.named(input, name.as_str(), ctx);
        proof_decl! { let ghost bare = made; }
        let r = made.at(place, self.session.via());
        proof! {
            lemma_placed(r, bare, read_term(*self, input as int, name@, ctx));
            assert(read_term(*self, input as int, name@, ctx) == read_term(was, input as int, name@, ctx)) by {
                assert(input_grows(was.inputs@[input as int], self.inputs@[input as int]));
            }
        }
        Some(r)
    }

    /// Whether what a part itself says depends on more than the fields, the
    /// columns, the variables and the counts in it: a word that stands alone, a
    /// list, `any` and `all`, a window's bounds, a variable or a count (which the
    /// meaning tells also what `$name` reads: its count, and whether its event
    /// is there), a part that the reader does not know, and a call that reads
    /// more than its arguments.
    // unproved(library): it claims nothing; it only says whether the box names
    // what its answer depends on, and no proof rests on that
    #[verus_verify(external_body)]
    fn reads_more(&self, part: &Part) -> bool {
        match &part.is {
            Kind::Word(_)
            | Kind::Variable(_)
            | Kind::Count(_)
            | Kind::List(_)
            | Kind::In(..)
            | Kind::Each(..)
            | Kind::Bound(_)
            | Kind::Write(_)
            | Kind::Deep(..)
            | Kind::Broken(_) => true,
            // In a rule, a field without an event variable is of no event.
            Kind::Field(path) => !path.known || (path.of.is_empty() && !self.search),
            Kind::Call(call) => call_reads_more(self.profile, call),
            _ => false,
        }
    }
}

/// Whether a part is one that a box is asked of.
#[verus_spec(r =>
    ensures
        r == is_read_of(*part),
)]
fn is_read(part: &Part) -> bool {
    matches!(
        part.is,
        Kind::Field(_) | Kind::Column(..) | Kind::Variable(_) | Kind::Count(_)
    )
}

/// Whether a part is a call that is a box, and whose row does not say that its
/// value is missing where it fails.
#[verus_verify]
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
#[verus_spec(r =>
    ensures
        takes_list_of(call.name@) && (forall|k: int|
            0 <= k < values_of(call.args@).len() ==> !fieldish(
                #[trigger] values_of(call.args@)[k],
            )) || !takes_list_of(call.name@) ==> r@.len() == 0,
)]
fn list_fields(call: &Call) -> Vec<&Part> {
    let mut found = Vec::new();
    let name = call.name.as_str();
    if !takes_list(name) {
        return found;
    }
    let concat = str_is(name, "arrays.concat");
    let mut i = 0;
    // How many of the arguments before this one have a value.
    let mut n = 0usize;
    proof! { assert(call.args@.take(0) =~= Seq::<reading::Argument>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len(),
            n <= i,
            n == values_of(call.args@.take(i as int)).len(),
            takes_list_of(call.name@) && (forall|k: int|
                0 <= k < values_of(call.args@).len() ==> !fieldish(
                    #[trigger] values_of(call.args@)[k],
                )) ==> found@.len() == 0,
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() {
        proof! {
            assert(call.args@.take(i + 1).drop_last() =~= call.args@.take(i as int));
            lemma_values_before(call.args@, i + 1);
        }
        if let Some(of) = &call.args[i].value {
            proof! {
                let more = call.args@.take(i + 1);
                assert(more.last() == call.args@[i as int]);
                assert(values_of(more) == values_of(call.args@.take(i as int)).push(*of));
                assert(values_of(more)[n as int] == *of);
            }
            if n == 0 || concat {
                let value = itself(of);
                if matches!(value.is, Kind::Field(_)) {
                    found.push(value);
                }
            }
            n += 1;
        }
        i += 1;
    }
    found
}

/// Whether the answer of a call may depend on more than the values of its
/// arguments.
// unproved(library): the answer is used to name what a box depends on, and no
// proof rests on that
#[verus_verify(external_body)]
fn call_reads_more(profile: &Profile, call: &Call) -> bool {
    let name = call.name.as_str();
    // The list of a field that a function of arrays takes is all that the event
    // has under its first repeated field, wherever the argument stands.
    let of_lists = takes_list(name)
        && call.args.iter().any(|a| {
            a.value
                .as_ref()
                .is_some_and(|of| matches!(itself(of).is, Kind::Field(_)))
        });
    if AGGREGATES.contains(&name)
        || OF_THE_RUN.contains(&name)
        || name == "group"
        || names_arguments(call)
        || of_lists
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

/// Whether two texts are the same.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
fn str_is(a: &str, b: &str) -> bool {
    a == b
}

#[cfg(test)]
mod tests {
    use serde_json::Value;

    fn gather(of: &Value, out: &mut Vec<Value>) {
        match of {
            Value::Object(members) => {
                if members.contains_key("box") {
                    out.push(of.clone());
                }
                members.values().for_each(|v| gather(v, out));
            }
            Value::Array(items) => items.iter().for_each(|v| gather(v, out)),
            _ => {}
        }
    }

    /// The box of the whole part of a rule.
    fn whole_of(rule: &str) -> Value {
        boxes(rule)
            .into_iter()
            .find(|b| b["box"] == "yaral")
            .unwrap_or_else(|| panic!("a box in {rule}"))
    }

    /// Every box of the module of a rule.
    fn boxes(rule: &str) -> Vec<Value> {
        let made = super::super::lower(rule).expect("lowered");
        let module = serde_json::from_str(&made.module.write()).expect("JSON");
        let mut out = Vec::new();
        gather(&module, &mut out);
        out
    }

    /// The rule of one condition on one event.
    fn rule(part: &str) -> String {
        format!("rule r {{ events: $e.metadata.event_type = \"A\" {part} condition: $e }}")
    }

    /// A sum of more operands than are lowered, which is one box of them all.
    fn long(first: &str) -> String {
        format!("{first}{} = 1", " + 1".repeat(40))
    }

    /// The box of the whole part.
    fn whole(part: &str) -> Value {
        let made = boxes(&rule(part));
        made.into_iter()
            .find(|b| b["box"] == "yaral")
            .expect("a box")
    }

    #[test]
    fn a_box_is_told_the_reads_and_then_the_part_s_text() {
        let part = long("$e.principal.port");
        let made = whole(&part);
        let args = made["args"].as_array().expect("arguments");
        assert_eq!(args.len(), 2, "{args:?}");
        assert_eq!(args[0]["field"], "principal.port");
        assert_eq!(args[1]["const"], part.trim_end_matches(" = 1"));
    }

    #[test]
    fn a_box_names_what_its_answer_depends_on_only_where_that_is_its_arguments() {
        let told = whole(&long("$e.principal.port"));
        assert_eq!(told["reads"], "args");
        assert_eq!(told["same_answer"], "always");
        assert_eq!(told["on_failure"], "missing");
        // A window's bound is in the text by its name alone.
        let not = whole(&long("window_start"));
        assert_eq!(not.get("reads"), None, "{not}");
        // How a call may fail is what its row says, and this row says nothing.
        let fails = whole(&long("net.lookup($e.principal.ip)"));
        assert_eq!(fails.get("on_failure"), None, "{fails}");
    }

    #[test]
    fn a_box_over_a_list_that_is_no_first_argument_declares_nothing_of_its_answer() {
        let made = whole(&long(
            "arrays.index_to_int(strings.split($e.principal.hostname), $e.principal.ip)",
        ));
        for says in ["reads", "same_answer", "on_failure"] {
            assert_eq!(made.get(says), None, "{made}");
        }
    }

    #[test]
    fn a_box_beside_an_any_declares_nothing_of_its_answer() {
        let sum = long("$e.principal.port");
        let made = whole(&format!(
            "any $e.principal.ip = {}",
            sum.trim_end_matches(" = 1")
        ));
        for says in ["reads", "same_answer", "on_failure"] {
            assert_eq!(made.get(says), None, "{made}");
        }
    }

    #[test]
    fn a_box_over_a_variable_declares_nothing_of_its_answer() {
        // The meaning tells such a box what `$h` reads besides its value: its
        // count, and whether its event is there. The box is told its value only.
        let rule = format!(
            "rule r {{ events: $e.principal.hostname = $h {} match: $h over 5m \
             condition: $e }}",
            long("$h")
        );
        let made = whole_of(&rule);
        assert_eq!(made.get("reads"), None, "{made}");
        assert_eq!(made.get("same_answer"), None, "{made}");
    }

    #[test]
    fn a_box_over_a_count_declares_nothing_of_its_answer() {
        let rule = format!(
            "rule r {{ events: $e.principal.hostname = $h match: $h over 5m \
             condition: {} }}",
            long("#e")
        );
        let made = whole_of(&rule);
        assert_eq!(made.get("reads"), None, "{made}");
    }

    #[test]
    fn a_box_under_any_is_told_the_element() {
        let made = whole(&long("any $e.principal.ip"));
        assert_eq!(made["args"][0]["element"], "$m1", "{made}");
    }

    #[test]
    fn any_of_a_path_through_two_repeated_fields_is_a_box_told_the_outermost_list() {
        let made = whole("any $e.about.ip = \"1.1.1.1\"");
        assert_eq!(made["args"].as_array().map(Vec::len), Some(2), "{made}");
        assert_eq!(made["args"][0]["field"], "about", "{made}");
    }

    #[test]
    fn each_column_of_a_data_table_has_a_type_of_its_own() {
        let module = super::super::lower(
            "rule r { events: $e.principal.ip in %t.a and $e.principal.ip in %t.b condition: $e }",
        )
        .expect("lowered");
        let made = module.module.write();
        assert!(made.contains("yaral:column_type:t.a"), "{made}");
        assert!(made.contains("yaral:column_type:t.b"), "{made}");
    }

    #[test]
    fn a_box_with_no_element_to_stand_for_a_path_is_told_its_outermost_list() {
        // A sum that stands alone is no test that `any` reads.
        let part = long("any $e.principal.ip");
        let made = whole(part.trim_end_matches(" = 1"));
        assert_eq!(made["args"].as_array().map(Vec::len), Some(2), "{made}");
        assert_eq!(made["args"][0]["field"], "principal.ip", "{made}");
    }

    #[test]
    fn a_count_read_twice_has_one_column() {
        let module = super::super::lower(
            "rule r { events: $e.principal.hostname = $h match: $h over 5m \
             condition: #e > 1 and #e < 9 }",
        )
        .expect("lowered")
        .module
        .write();
        assert_eq!(
            module.matches("\"name\":\"$count.e\"").count(),
            1,
            "{module}"
        );
    }
}
