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
use super::columns::{reads_column, reads_table};
#[cfg(verus_keep_ghost)]
use super::expr::{fieldish, lemma_placed_worth};
#[cfg(verus_keep_ghost)]
use super::fits::{
    answers_boxes, fits, grows, input_grows, input_of, lemma_fits_fewer, lemma_same_input,
    lemma_same_located, placeholder_column, result_column,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{column_value, field_value};
#[cfg(verus_keep_ghost)]
use super::meaning::{boxed_as, counted, held, source_at, told, told_list};
#[cfg(verus_keep_ghost)]
use super::parts::takes_list_of;
#[cfg(verus_keep_ghost)]
use super::parts::{
    children, is_column, lemma_child_below, lemma_preorder, pointed, preorder, preorders,
    preorders_under, values_of,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, lemma_text_worth, worth};

/// The functions whose value is the time of the run, which no argument holds.
const OF_THE_RUN: &[&str] = &["timestamp.current_seconds", "timestamp.now"];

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
/// far as the part itself goes. It is not for `any` and `all`, for `group`, for
/// a function that reads a field as a whole list, and for `in` of a data
/// table's column in parentheses.
pub(super) open spec fn simple_one(part: Part) -> bool {
    match part.is {
        Kind::Each(_, _) => false,
        Kind::Call(call) => call.name@ != "group"@ && (takes_list_of(call.name@) ==> forall|k: int|
            0 <= k < values_of(call.args@).len() ==> !fieldish(
                #[trigger] values_of(call.args@)[k],
            )),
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
        0 <= i < children(part).len() && decreases_to!(part => children(part)[i]) ==> simple(
            #[trigger] children(part)[i],
        )
}

/// Whether a read has a term that is worth what the meaning says of it: what
/// `field`, `variable` and `count_of` say the value of.
pub(super) open spec fn readable_one(l: Lowering, ctx: Ctx, q: Asked, part: Part) -> bool {
    match part.is {
        Kind::Field(path) => !(ctx is Grouped) && reads_column(l, path, false, ctx, q),
        Kind::Column(table, _) => !(ctx is Grouped) && reads_table(l, table@),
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

/// The same of every read that the box of a part is asked of.
pub(super) open spec fn readable(l: Lowering, ctx: Ctx, q: Asked, expr: Part, own: bool) -> bool {
    forall|k: int|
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

/// What several parts tell, one after the other.
pub(super) open spec fn told_each(q: Asked, parts: Seq<Part>) -> Seq<Value>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else {
        told_each(q, parts.drop_last()) + told(q, parts.last())
    }
}

proof fn lemma_told_add(q: Asked, a: Seq<Part>, b: Seq<Part>)
    ensures
        told_each(q, a + b) == told_each(q, a) + told_each(q, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(told_each(q, a) + told_each(q, b) =~= told_each(q, a));
    } else {
        lemma_told_add(q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(told_each(q, a + b) =~= told_each(q, a) + told_each(q, b));
    }
}

proof fn lemma_told_one(q: Asked, part: Part)
    ensures
        told_each(q, seq![part]) == told(q, part),
{
    assert(seq![part].drop_last() =~= Seq::<Part>::empty());
    assert(told_each(q, Seq::<Part>::empty()) =~= Seq::<Value>::empty());
    assert(Seq::<Value>::empty() + told(q, part) =~= told(q, part));
}

proof fn lemma_said_add(q: Asked, a: Seq<Part>, b: Seq<Part>)
    ensures
        said_of(q, a + b) == said_of(q, a) + said_of(q, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(said_of(q, a) + said_of(q, b) =~= said_of(q, a));
    } else {
        lemma_said_add(q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(said_of(q, a + b) =~= said_of(q, a) + said_of(q, b));
    }
}

/// A list of what each part tells, made one.
broadcast proof fn lemma_flat(q: Asked, parts: Seq<Part>, each: Seq<Seq<Value>>)
    requires
        each.len() == parts.len(),
        forall|i: int| 0 <= i < parts.len() ==> #[trigger] each[i] == told(q, parts[i]),
    ensures
        #![trigger each.flatten(), told_each(q, parts)]
        each.flatten() == told_each(q, parts),
    decreases parts.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    if parts.len() == 0 {
        assert(each.flatten() =~= told_each(q, parts));
    } else {
        let rest = each.drop_last();
        lemma_flat(q, parts.drop_last(), rest);
        assert(each =~= rest + seq![each.last()]);
        vstd::seq_lib::lemma_flatten_concat(rest, seq![each.last()]);
        seq![each.last()].lemma_flatten_one_element();
        assert(each[parts.len() - 1] == told(q, parts.last()));
    }
}

/// The same of arguments, of which one without a value tells nothing.
broadcast proof fn lemma_flat_values(q: Asked, args: Seq<reading::Argument>, each: Seq<Seq<Value>>)
    requires
        each.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> #[trigger] each[i] == match args[i].value {
                Some(of) => told(q, of),
                None => Seq::empty(),
            },
    ensures
        #![trigger each.flatten(), told_each(q, values_of(args))]
        each.flatten() == told_each(q, values_of(args)),
    decreases args.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    if args.len() == 0 {
        assert(each.flatten() =~= told_each(q, values_of(args)));
    } else {
        let rest = each.drop_last();
        lemma_flat_values(q, args.drop_last(), rest);
        assert(each =~= rest + seq![each.last()]);
        vstd::seq_lib::lemma_flatten_concat(rest, seq![each.last()]);
        seq![each.last()].lemma_flatten_one_element();
        assert(each[args.len() - 1] == each.last());
        match args.last().value {
            Some(value) => {
                assert(values_of(args).drop_last() =~= values_of(args.drop_last()));
                assert(values_of(args).last() == value);
            },
            None => {
                assert(each.flatten() =~= told_each(q, values_of(args)));
            },
        }
    }
}

/// [`lemma_told_here`] of the parts that hold a list.
#[verifier::spinoff_prover]
proof fn lemma_told_of_list(q: Asked, part: Part)
    requires
        part.is is And || part.is is Or || part.is is Of || part.is is If || part.is is Array
            || part.is is Broken || part.is is Deep,
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    match part.is {
        Kind::And(parts) | Kind::Or(parts) | Kind::Of(_, parts) | Kind::If(parts) | Kind::Array(
            parts,
        ) | Kind::Broken(parts) | Kind::Deep(parts, _) => {
            broadcast use lemma_flat;

            let all = told_each(q, parts@);
            assert(told(q, part) =~= told_list(q, parts@));
            assert(told_list(q, parts@) =~= all);
            assert(children(part) =~= parts@);
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// [`lemma_told_here`] of the parts with one or two parts under them.
#[verifier::spinoff_prover]
proof fn lemma_told_of_pair(q: Asked, part: Part)
    requires
        part.is is Not || part.is is Minus || part.is is Compare || part.is is In,
        simple_one(part),
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    match part.is {
        Kind::Not(of) => {
            lemma_told_one(q, *of);
            assert(children(part) =~= seq![*of]);
            assert(told(q, part) == told(q, *of));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        Kind::Minus(of) => {
            lemma_told_one(q, *of);
            assert(children(part) =~= seq![*of]);
            assert(told(q, part) == told(q, *of));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        Kind::Compare(a, _, b, _) => {
            lemma_told_add(q, seq![*a], seq![*b]);
            lemma_told_one(q, *a);
            lemma_told_one(q, *b);
            assert(children(part) =~= seq![*a] + seq![*b]);
            assert(told(q, part) == told(q, *a) + told(q, *b));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        Kind::In(a, _, b, _) => {
            lemma_told_one(q, *a);
            if b.is is List {
                lemma_told_add(q, seq![*a], seq![*b]);
                lemma_told_one(q, *b);
                assert(children(part) =~= seq![*a] + seq![*b]);
                assert(told(q, *b) =~= Seq::<Value>::empty());
                assert(told(q, *a) + told(q, *b) =~= told(q, *a));
            } else {
                assert(children(part) =~= seq![*a]);
            }
            assert(told(q, part) == told(q, *a));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// [`lemma_told_here`] of arithmetic.
#[verifier::spinoff_prover]
proof fn lemma_told_of_math(q: Asked, part: Part)
    requires
        part.is is Math,
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    match part.is {
        Kind::Math(first, rest) => {
            broadcast use lemma_flat;

            let parts = rest@.map_values(|one: (Operator, Part)| one.1);
            let all = told_each(q, parts);
            lemma_told_add(q, seq![*first], parts);
            lemma_told_one(q, *first);
            assert(children(part) =~= seq![*first] + parts);
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// [`lemma_told_here`] of a call.
#[verifier::spinoff_prover]
proof fn lemma_told_of_call(q: Asked, part: Part)
    requires
        part.is is Call || part.is is Write,
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    match part.is {
        Kind::Call(call) => {
            broadcast use lemma_flat_values;

            let all = told_each(q, values_of(call.args@));
            assert(told(q, part) =~= all);
        },
        Kind::Write(write) => {
            broadcast use lemma_flat_values;

            let all = told_each(q, values_of(write.args@));
            assert(told(q, part) =~= all);
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// What a part tells is what it tells itself and then what the parts right
/// under it do.
proof fn lemma_told_here(q: Asked, part: Part)
    requires
        simple_one(part),
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(told);
    hide(own_told);
    hide(children);
    match part.is {
        Kind::And(_) | Kind::Or(_) | Kind::Of(..) | Kind::If(_) | Kind::Array(_) | Kind::Broken(_)
        | Kind::Deep(..) => lemma_told_of_list(q, part),
        Kind::Not(_) | Kind::Minus(_) | Kind::Compare(..) | Kind::In(..) => lemma_told_of_pair(
            q,
            part,
        ),
        Kind::Math(..) => lemma_told_of_math(q, part),
        Kind::Call(_) | Kind::Write(_) => lemma_told_of_call(q, part),
        _ => {
            reveal(told);
            reveal(own_told);
            reveal(children);
            assert(children(part) =~= Seq::<Part>::empty());
            assert(told_each(q, children(part)) =~= Seq::<Value>::empty());
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
    }
}

/// What the parts of a simple part tell by themselves is what the meaning
/// tells of it.
proof fn lemma_said_preorder(q: Asked, part: Part)
    requires
        simple(part),
    ensures
        said_of(q, preorder(part)) == told(q, part),
    decreases part, 1nat, 0nat,
{
    let under = children(part);
    lemma_said_under(q, part, under.len());
    lemma_preorder(part);
    lemma_preorders_all(part);
    lemma_said_add(q, seq![part], preorders_under(part, under.len()));
    assert(seq![part].drop_last() =~= Seq::<Part>::empty());
    assert(said_of(q, Seq::<Part>::empty()) =~= Seq::<Value>::empty());
    assert(said_of(q, seq![part]) =~= own_told(q, part));
    assert(under.take(under.len() as int) =~= under);
    lemma_told_here(q, part);
}

proof fn lemma_preorders_all(part: Part)
    ensures
        preorders_under(part, children(part).len()) == preorders(children(part)),
{
    lemma_preorder(part);
    let all = preorders_under(part, children(part).len());
    assert(preorder(part) =~= seq![part] + all);
    assert(all =~= preorder(part).skip(1));
    assert(preorders(children(part)) =~= preorder(part).skip(1));
}

proof fn lemma_said_under(q: Asked, part: Part, n: nat)
    requires
        simple(part),
        n <= children(part).len(),
    ensures
        said_of(q, preorders_under(part, n)) == told_each(q, children(part).take(n as int)),
    decreases part, 0nat, n,
{
    let under = children(part);
    if n == 0 {
        assert(under.take(0) =~= Seq::<Part>::empty());
        assert(said_of(q, preorders_under(part, n)) =~= told_each(q, under.take(0)));
    } else {
        let one = under[n - 1];
        lemma_child_below(part, n - 1);
        lemma_said_under(q, part, (n - 1) as nat);
        lemma_said_preorder(q, one);
        lemma_said_add(q, preorders_under(part, (n - 1) as nat), preorder(one));
        assert(under.take(n as int).drop_last() =~= under.take(n - 1));
        assert(under.take(n as int).last() == one);
    }
}

/// Every part of a part, but the part itself, is smaller than it, and each part
/// of a simple part is simple.
proof fn lemma_within(part: Part)
    ensures
        preorder(part).len() > 0,
        preorder(part)[0] == part,
        forall|k: int|
            0 < k < preorder(part).len() ==> decreases_to!(part => #[trigger] preorder(part)[k]),
        simple(part) ==> forall|k: int|
            0 <= k < preorder(part).len() ==> simple_one(#[trigger] preorder(part)[k]),
    decreases part, 1nat, 0nat,
{
    let n = children(part).len();
    lemma_within_under(part, n);
    let under = preorders_under(part, n);
    assert(preorder(part) =~= seq![part] + under);
    assert forall|k: int| 0 < k < preorder(part).len() implies decreases_to!(part
        => #[trigger] preorder(part)[k]) by {
        assert(preorder(part)[k] == under[k - 1]);
    }
    if simple(part) {
        assert forall|k: int| 0 <= k < preorder(part).len() implies simple_one(
            #[trigger] preorder(part)[k],
        ) by {
            if k > 0 {
                assert(preorder(part)[k] == under[k - 1]);
            }
        }
    }
}

proof fn lemma_within_under(part: Part, n: nat)
    requires
        n <= children(part).len(),
    ensures
        forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> decreases_to!(part
                => #[trigger] preorders_under(part, n)[k]),
        simple(part) ==> forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> simple_one(
                #[trigger] preorders_under(part, n)[k],
            ),
    decreases part, 0nat, n,
{
    if n > 0 {
        let one = children(part)[n - 1];
        lemma_child_below(part, n - 1);
        lemma_within_under(part, (n - 1) as nat);
        lemma_within(one);
        let before = preorders_under(part, (n - 1) as nat);
        let all = preorders_under(part, n);
        assert(all =~= before + preorder(one));
        assert forall|k: int| 0 <= k < all.len() implies decreases_to!(part => #[trigger] all[k]) by {
            if k >= before.len() {
                let j = k - before.len();
                assert(all[k] == preorder(one)[j]);
                if j > 0 {
                    assert(decreases_to!(one => preorder(one)[j]));
                }
            } else {
                assert(all[k] == before[k]);
            }
        }
        if simple(part) {
            assert(simple(one));
            assert forall|k: int| 0 <= k < all.len() implies simple_one(#[trigger] all[k]) by {
                if k >= before.len() {
                    assert(all[k] == preorder(one)[k - before.len()]);
                } else {
                    assert(all[k] == before[k]);
                }
            }
        }
    }
}

/// The parts before the one with this number that a box is asked of, where
/// they are reads.
pub(super) open spec fn so_far(expr: Part, own: bool, n: int) -> Seq<Part> {
    if first_read(own) <= n {
        preorder(expr).subrange(first_read(own), n)
    } else {
        Seq::empty()
    }
}

/// One part more.
proof fn lemma_so_far(q: Asked, expr: Part, own: bool, n: int)
    requires
        0 <= n < preorder(expr).len(),
    ensures
        said_of(q, so_far(expr, own, n + 1)) == if first_read(own) <= n {
            said_of(q, so_far(expr, own, n)) + own_told(q, preorder(expr)[n])
        } else {
            said_of(q, so_far(expr, own, n))
        },
        preorder(expr)[n] == expr && !own && n == 0 ==> said_of(q, so_far(expr, own, n + 1))
            == said_of(q, so_far(expr, own, n)),
        own_told(q, preorder(expr)[n]).len() == if is_read_of(preorder(expr)[n]) {
            1int
        } else {
            0int
        },
{
    if first_read(own) <= n {
        assert(so_far(expr, own, n + 1).drop_last() =~= so_far(expr, own, n));
        assert(so_far(expr, own, n + 1).last() == preorder(expr)[n]);
    } else {
        assert(so_far(expr, own, n + 1) =~= Seq::<Part>::empty());
        assert(so_far(expr, own, n) =~= Seq::<Part>::empty());
    }
}

/// What the parts that are asked of tell is what the box is asked.
proof fn lemma_all_said(q: Asked, expr: Part, own: bool)
    requires
        simple(expr),
    ensures
        said_of(q, so_far(expr, own, preorder(expr).len() as int)) == asked(q, expr, own),
{
    let all = preorder(expr);
    lemma_within(expr);
    lemma_said_preorder(q, expr);
    let rest = so_far(expr, own, all.len() as int);
    if own {
        assert(rest =~= all);
    } else {
        assert(all =~= seq![expr] + rest);
        lemma_said_add(q, seq![expr], rest);
        assert(seq![expr].drop_last() =~= Seq::<Part>::empty());
        assert(said_of(q, Seq::<Part>::empty()) =~= Seq::<Value>::empty());
        assert(said_of(q, seq![expr]) =~= own_told(q, expr));
        if is_read_of(expr) {
            lemma_preorder(expr);
            assert(children(expr) =~= Seq::<Part>::empty());
            assert(rest =~= Seq::<Part>::empty());
        } else {
            assert(said_of(q, rest) =~= own_told(q, expr) + said_of(q, rest));
        }
    }
}

/// The values of the first arguments come first.
proof fn lemma_values_before(args: Seq<reading::Argument>, i: int)
    requires
        0 <= i <= args.len(),
    ensures
        values_of(args.take(i)).len() <= values_of(args).len(),
        forall|k: int|
            0 <= k < values_of(args.take(i)).len() ==> #[trigger] values_of(args.take(i))[k]
                == values_of(args)[k],
    decreases args.len() - i,
{
    if i == args.len() {
        assert(args.take(i) =~= args);
    } else {
        lemma_values_before(args, i + 1);
        assert(args.take(i + 1).drop_last() =~= args.take(i));
        let fewer = values_of(args.take(i));
        let more = values_of(args.take(i + 1));
        assert(fewer.len() <= more.len());
        assert forall|k: int| 0 <= k < fewer.len() implies #[trigger] fewer[k] == values_of(
            args,
        )[k] by {
            assert(more[k] == fewer[k]);
        }
    }
}

/// A read is as readable in a lowering that has grown.
proof fn lemma_same_readable(was: Lowering, is: Lowering, ctx: Ctx, q: Asked, part: Part)
    requires
        grows(was, is),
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
proof fn lemma_grows_on(a: Lowering, b: Lowering, c: Lowering)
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
pub(super) open spec fn carry(w: World, args: Seq<Argument>, at: Scope, values: Seq<Value>) -> bool {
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
proof fn lemma_boxed_worth(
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
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
            && u == v) by {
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

#[verus_verify]
impl Lowering<'_, '_> {
    /// A part nobody here lowers. A part that is itself a field or a variable
    /// is one that names no value: it is asked of its text alone.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            simple(*expr) ==> grows(*old(self), *final(self)),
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
            simple(*expr) ==> grows(*old(self), *final(self)),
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

    /// The box of a part, whose own value is an argument where `own` says so.
    ///
    /// The arguments are reads ([`Self::read`]): one that names no value is a
    /// box of its own, asked of its text alone, so that this ends.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            simple(*expr) ==> grows(*old(self), *final(self)),
            forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*final(self), ctx, q, w, s), box_value(q, name@, *expr, own)]
                fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                    *old(self),
                    ctx,
                    q,
                    *expr,
                    own,
                ) ==> worth(w, r, s, box_value(q, name@, *expr, own)),
        decreases *expr, if own { 5nat } else { 0nat },
    )]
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
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                was == *old(self),
                at == expr.at,
                pointed(parts@) == preorder(*expr),
                simple(*expr) ==> {
                    &&& grows(was, *self)
                    &&& lists@.len() == 0
                    &&& gathered@.len() == 0
                    &&& stood_for@.len() == 0
                },
                forall|q: Asked|
                    simple(*expr) ==> args@.len() == #[trigger] said_of(
                        q,
                        so_far(*expr, own, n as int),
                    ).len(),
                forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s)]
                    fits(*self, ctx, q, w, s) && simple(*expr) && readable(was, ctx, q, *expr, own)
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
                assert(simple(*expr) ==> simple_one(*part));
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
                            simple(*expr) ==> whole@.len() == 0 && lists@.len() == 0,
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
                                !simple(*expr),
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
                    if simple(*expr) {
                        lemma_grows_on(was, before, *self);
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
                            fits(*self, ctx, q, w, s) && simple(*expr) && readable(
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
                    if simple(*expr) {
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
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), box_value(q, name@, *expr, own)]
                fits(*self, ctx, q, w, s) && simple(*expr) && readable(was, ctx, q, *expr, own)
                    implies worth(w, r, s, box_value(q, name@, *expr, own)) by {
                let values = said_of(q, so_far(*expr, own, n as int));
                assert(carry(w, carried, s, values));
                let written = Value::Str(source_at(q.query, at));
                lemma_text_worth(w, last_is, s, text@);
                lemma_carry_add(w, carried, s, values, last_is, written);
                lemma_all_said(q, *expr, own);
                lemma_boxed_worth(w, q, s, of_is, first, values.push(written));
                lemma_placed_worth(w, r, first, s, box_value(q, name@, *expr, own));
            }
        }
        r
    }

    /// What the query writes at a place, which a box is told.
    // unproved(library): it cuts the text at bytes, which the parser gave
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
    // unproved(pending #5246): it claims nothing, so no theorem holds past one
    #[verus_verify(external_body)]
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
    // unproved(library): it claims nothing; it only says whether the box names
    // what its answer depends on, and no proof rests on that
    #[verus_verify(external_body)]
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
    if AGGREGATES.contains(&name)
        || OF_THE_RUN.contains(&name)
        || name == "group"
        || names_arguments(call)
        || !list_fields(call).is_empty()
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
