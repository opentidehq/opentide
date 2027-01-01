//! The lines that say something of the event of one variable alone.
//!
//! Such a line compares a field of one event variable with a literal or a regular expression by
//! `=` or `!=`, looks for a field in a list or a column by `in`, is a call of a function that the profile defines by a row, or is `and`, `or` or `not` of such ([`reads_only`], [`own_line`]). What it says is the
//! same whatever the other events are ([`lemma_own_holds`]).
//!
//! Ghost only.

use opentide_semantics::value::{Text, Value, one};
use opentide_semantics::words::Case;
use opentide_yaral::reading::{Argument, Call, Kind, Part, Path, Sign, Within};
use vstd::prelude::*;

use super::boxed::told_each;
use super::expr::plain_literal;
use super::marked::names_in;
use super::meaning::asked::{Asked, Defined, Typing, defined};
use super::meaning::fields::{field_value, path_type, seen};
use super::meaning::stages::events::{Bound, Ctx, Held, Picks, asked_at};
use super::meaning::stages::groups::gives_call;
use super::meaning::stages::reads::{Use, named, sides, uses, variables};
use super::meaning::{
    atom, case_of_sides, eaches, eaches_of, grouped_side, holds, leaf, literal_found, pattern_of,
    same, tested, told, told_argument, told_arguments, typing, value_in,
};
use super::parts::{children, lemma_child_below, lemma_preorder, preorder, preorders, values_of};
use super::sorting::line_covered;
use super::stood::{lemma_field_worth, of_event};

verus! {

/// Whether the profile defines a function by a value or a test.
pub(super) open spec fn has_row(name: Text) -> bool {
    match defined(name) {
        Some(Defined::Value(_)) => true,
        Some(Defined::Test(_)) => true,
        _ => false,
    }
}

/// Whether a part, for all but the parts in it, reads nothing but the event of a variable.
pub(super) open spec fn node_reads(part: Part, v: Text) -> bool {
    match part.is {
        Kind::Field(path) => of_event(path) && path.of@ == v,
        Kind::Text(_)
        | Kind::Regex(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Bool(_)
        | Kind::List(_) => true,
        Kind::And(_) | Kind::Or(_) | Kind::Not(_) => true,
        Kind::In(a, _, _, _) => a.is is Field,
        Kind::Compare(a, sign, b, _) => a.is is Field && plain_literal(*b) && (sign is Eq
            || sign is Ne),
        Kind::Call(call) => call.name@ != "group"@ && !"arrays."@.is_prefix_of(call.name@)
            && has_row(call.name@) && forall|i: int|
            0 <= i < call.args@.len() ==> (#[trigger] call.args@[i]).value is Some,
        _ => false,
    }
}

/// Whether a part and each part in it does.
pub(super) open spec fn reads_only(part: Part, v: Text) -> bool
    decreases part,
{
    &&& node_reads(part, v)
    &&& forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> reads_only(
            #[trigger] children(part)[i],
            v,
        )
}

proof fn lemma_child_reads(part: Part, v: Text, i: int)
    requires
        reads_only(part, v),
        0 <= i < children(part).len(),
    ensures
        reads_only(children(part)[i], v),
        is_smaller_than(children(part)[i], part),
{
    lemma_child_below(part, i);
}

/// So does each part of its preorder.
pub(super) proof fn lemma_nodes_read(part: Part, v: Text)
    requires
        reads_only(part, v),
    ensures
        forall|k: int|
            0 <= k < preorder(part).len() ==> node_reads(#[trigger] preorder(part)[k], v),
    decreases part, 1nat, 0nat,
{
    lemma_preorder(part);
    lemma_under_read(part, v, children(part).len());
    assert(children(part).take(children(part).len() as int) =~= children(part));
}

proof fn lemma_under_read(part: Part, v: Text, n: nat)
    requires
        reads_only(part, v),
        n <= children(part).len(),
    ensures
        forall|k: int|
            0 <= k < preorders(children(part).take(n as int)).len() ==> node_reads(
                #[trigger] preorders(children(part).take(n as int))[k],
                v,
            ),
    decreases part, 0nat, n,
{
    let some = children(part).take(n as int);
    if n > 0 {
        lemma_under_read(part, v, (n - 1) as nat);
        lemma_child_reads(part, v, n - 1);
        lemma_nodes_read(children(part)[n - 1], v);
        assert(some.drop_last() =~= children(part).take(n - 1));
        assert(some.last() == children(part)[n - 1]);
        let less = preorders(children(part).take(n - 1));
        let last = preorder(children(part)[n - 1]);
        assert(preorders(some) == less + last);
        assert forall|k: int| 0 <= k < preorders(some).len() implies node_reads(
            #[trigger] preorders(some)[k],
            v,
        ) by {
            if k < less.len() {
                assert(preorders(some)[k] == less[k]);
            } else {
                assert(preorders(some)[k] == last[k - less.len()]);
            }
        }
    }
}

/// Whether a line is a test of the event of a field's variable alone, of a kind that is proved.
pub(super) open spec fn own_line(part: Part, path: Path) -> bool {
    &&& part.is is Compare || part.is is Or || part.is is Not || part.is is Call || part.is is And
        || part.is is In
    &&& reads_only(part, path.of@)
    &&& uses(part, false).len() > 0
    &&& exists|k: int|
        0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is == Kind::Field(path)
    &&& of_event(path)
    &&& line_covered(part)
}

/// The field by which a line of one variable is known.
pub(super) open spec fn field_of(part: Part) -> Option<Path> {
    if exists|path: Path| own_line(part, path) {
        Some(choose|path: Path| own_line(part, path))
    } else {
        None
    }
}

/// The argument of a call is among the parts right under it.
proof fn lemma_argument_reads(part: Part, v: Text, i: int)
    requires
        reads_only(part, v),
        part.is matches Kind::Call(call) && 0 <= i < call.args@.len(),
    ensures
        part.is matches Kind::Call(call) && (call.args@[i].value matches Some(of) && reads_only(
            of,
            v,
        ) && is_smaller_than(of, part)),
{
    let call = match part.is {
        Kind::Call(call) => call,
        _ => arbitrary(),
    };
    assert(call.args@[i].value is Some);
    lemma_values_have(call.args@, i);
    let k = choose|k: int|
        0 <= k < values_of(call.args@).len() && values_of(call.args@)[k] == call.args@[i].value->0;
    lemma_child_reads(part, v, k);
}

proof fn lemma_values_have(args: Seq<Argument>, i: int)
    requires
        0 <= i < args.len(),
        args[i].value is Some,
    ensures
        exists|k: int| 0 <= k < values_of(args).len() && values_of(args)[k] == args[i].value->0,
    decreases args.len(),
{
    let rest = args.drop_last();
    let all = values_of(args);
    if i < args.len() - 1 {
        lemma_values_have(rest, i);
        let k = choose|k: int|
            0 <= k < values_of(rest).len() && values_of(rest)[k] == rest[i].value->0;
        assert(all[k] == values_of(rest)[k]);
    } else {
        assert(all[all.len() - 1] == args[i].value->0);
    }
}

/// A test reads its variable, names no placeholder and assigns none.
pub(super) proof fn lemma_own_uses(part: Part, v: Text)
    requires
        reads_only(part, v),
        part.is is Compare || part.is is Or || part.is is Not || part.is is Call || part.is is And
            || part.is is In,
    ensures
        forall|k: int|
            0 <= k < uses(part, false).len() ==> (#[trigger] uses(part, false)[k]).var == v,
        named(part) =~= Seq::empty(),
        sides(part) =~= Seq::empty(),
{
    lemma_reads_uses(part, v, false);
    if let Kind::Compare(a, sign, b, _) = part.is {
        assert(children(part)[0] == *a && children(part)[1] == *b);
    }
}

/// Nor does any part of it give a placeholder what a function gives.
pub(super) proof fn lemma_own_gives_none(part: Part, v: Text, x: Text)
    requires
        reads_only(part, v),
    ensures
        !gives_call(part, x),
    decreases part,
{
    match part.is {
        Kind::And(of) | Kind::Or(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies !gives_call(#[trigger] of@[i], x) by {
                lemma_child_reads(part, v, i);
                assert(children(part)[i] == of@[i]);
                lemma_own_gives_none(of@[i], v, x);
            }
        },
        Kind::Compare(a, _, b, _) => {
            assert(children(part)[0] == *a && children(part)[1] == *b);
            lemma_child_reads(part, v, 0);
            lemma_child_reads(part, v, 1);
            assert(sides(part) =~= Seq::empty());
        },
        _ => {},
    }
}

proof fn lemma_reads_uses(part: Part, v: Text, listed: bool)
    requires
        reads_only(part, v),
    ensures
        all_of(uses(part, listed), v),
        named(part) =~= Seq::empty(),
    decreases part,
{
    match part.is {
        Kind::Compare(a, _, b, _) => {
            assert(children(part)[0] == *a && children(part)[1] == *b);
            lemma_child_reads(part, v, 0);
            lemma_child_reads(part, v, 1);
            lemma_reads_uses(*a, v, listed);
            lemma_reads_uses(*b, v, listed);
        },
        Kind::Not(of) => {
            assert(children(part)[0] == *of);
            lemma_child_reads(part, v, 0);
            lemma_reads_uses(*of, v, listed);
        },
        Kind::In(a, _, _, _) => {
            lemma_left_reads(part, v);
            lemma_reads_uses(*a, v, listed);
        },
        Kind::And(parts) | Kind::Or(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies all_of(
                uses(#[trigger] parts@[i], listed),
                v,
            ) && named(parts@[i]) == Seq::<Text>::empty() by {
                lemma_child_reads(part, v, i);
                lemma_reads_uses(parts@[i], v, listed);
                assert(named(parts@[i]) =~= Seq::<Text>::empty());
            }
            lemma_or_uses(parts@, v, listed);
        },
        Kind::Call(call) => {
            assert forall|i: int| 0 <= i < call.args@.len() implies all_of(
                uses(
                    (#[trigger] call.args@[i]).value->0,
                    listed || (super::meaning::stages::reads::takes_lists(call.name@)
                        && call.args@[i].value->0.is is Field),
                ),
                v,
            ) && named(call.args@[i].value->0) == Seq::<Text>::empty()
                && call.args@[i].value is Some by {
                lemma_argument_reads(part, v, i);
                let of = call.args@[i].value->0;
                lemma_reads_uses(
                    of,
                    v,
                    listed || (super::meaning::stages::reads::takes_lists(call.name@)
                        && of.is is Field),
                );
                assert(named(of) =~= Seq::<Text>::empty());
            }
            broadcast use {lemma_flat_var, lemma_flat_empty};

            assert(all_of(uses(part, listed), v));
            assert(named(part) =~= Seq::empty());
        },
        _ => {},
    }
}

spec fn all_of(read: Seq<Use>, v: Text) -> bool {
    forall|k: int| 0 <= k < read.len() ==> (#[trigger] read[k]).var == v
}

proof fn lemma_flat_of(each: Seq<Seq<Use>>, v: Text)
    requires
        forall|i: int| 0 <= i < each.len() ==> all_of(#[trigger] each[i], v),
    ensures
        all_of(each.flatten(), v),
    decreases each.len(),
{
    if each.len() > 0 {
        assert(all_of(each.first(), v)) by {
            assert(each.first() == each[0]);
        }
        assert forall|i: int| 0 <= i < each.drop_first().len() implies all_of(
            #[trigger] each.drop_first()[i],
            v,
        ) by {
            assert(each.drop_first()[i] == each[i + 1]);
        }
        lemma_flat_of(each.drop_first(), v);
        assert(each.flatten() == each.first() + each.drop_first().flatten());
    }
}

broadcast proof fn lemma_flat_var(each: Seq<Seq<Use>>, v: Text)
    requires
        forall|i: int| 0 <= i < each.len() ==> all_of(#[trigger] each[i], v),
    ensures
        #[trigger] all_of(each.flatten(), v),
{
    lemma_flat_of(each, v);
}

broadcast proof fn lemma_flat_empty<A>(each: Seq<Seq<A>>)
    requires
        forall|i: int| 0 <= i < each.len() ==> #[trigger] each[i] == Seq::<A>::empty(),
    ensures
        #[trigger] each.flatten() == Seq::<A>::empty(),
    decreases each.len(),
{
    if each.len() > 0 {
        assert(each.first() == Seq::<A>::empty());
        lemma_flat_empty(each.drop_first());
        assert(each.flatten() =~= Seq::<A>::empty());
    }
}

proof fn lemma_or_uses(parts: Seq<Part>, v: Text, listed: bool)
    requires
        forall|i: int|
            0 <= i < parts.len() ==> all_of(uses(#[trigger] parts[i], listed), v) && named(parts[i])
                == Seq::<Text>::empty(),
    ensures
        all_of(super::meaning::stages::reads::uses_list(parts, listed), v),
        super::meaning::stages::reads::named_list(parts) =~= Seq::empty(),
{
    broadcast use {lemma_flat_var, lemma_flat_empty};

    assert(all_of(super::meaning::stages::reads::uses_list(parts, listed), v));
    assert(super::meaning::stages::reads::named_list(parts) =~= Seq::empty());
}

/// No part of it names a placeholder.
pub(super) proof fn lemma_no_names(all: Seq<Part>)
    requires
        forall|k: int| 0 <= k < all.len() ==> !((#[trigger] all[k]).is is Variable),
    ensures
        names_in(all).len() == 0,
    decreases all.len(),
{
    if all.len() > 0 {
        assert(all.last() == all[all.len() - 1]);
        assert forall|k: int| 0 <= k < all.drop_last().len() implies !((
        #[trigger] all.drop_last()[k]).is is Variable) by {
            assert(all.drop_last()[k] == all[k]);
        }
        lemma_no_names(all.drop_last());
    }
}

/// Whether two askings differ only in what other variables are.
spec fn alike(q: Asked, u: Asked, v: Text) -> bool {
    &&& u == (Asked { of: u.of, held: u.held, typed: u.typed, ..q })
    &&& seen(q, v) == seen(u, v)
    &&& !q.grouped
    &&& q.totals == Map::<opentide_core::ByteSpan, Value>::empty()
}

/// A box is told the same of such a part.
#[verifier::spinoff_prover]
proof fn lemma_own_told(q: Asked, u: Asked, part: Part, v: Text)
    requires
        alike(q, u, v),
        reads_only(part, v),
    ensures
        told(q, part) == told(u, part),
    decreases part, 1nat, 0int,
{
    hide(field_value);
    match part.is {
        Kind::Field(path) => {
            assert(!super::meaning::bare_beside_events(q, path));
            assert(!super::meaning::bare_beside_events(u, path));
            assert(field_value(q, path) == field_value(u, path)) by {
                reveal(field_value);
            }
        },
        Kind::In(a, _, _, _) => {
            lemma_left_reads(part, v);
            lemma_own_told(q, u, *a, v);
        },
        Kind::And(parts) | Kind::Or(parts) => {
            lemma_list_told(q, u, part, v, parts@.len() as int);
            assert(parts@.take(parts@.len() as int) =~= parts@);
            lemma_listed(q, parts@);
            lemma_listed(u, parts@);
        },
        Kind::Not(of) => {
            assert(children(part)[0] == *of);
            lemma_child_reads(part, v, 0);
            lemma_own_told(q, u, *of, v);
        },
        Kind::Compare(a, _, b, _) => {
            assert(children(part)[0] == *a && children(part)[1] == *b);
            lemma_child_reads(part, v, 0);
            lemma_child_reads(part, v, 1);
            lemma_own_told(q, u, *a, v);
            lemma_own_told(q, u, *b, v);
        },
        Kind::Call(call) => {
            assert forall|i: int| 0 <= i < call.args@.len() implies #[trigger] told_arguments(
                q,
                call,
            )[i] == told_arguments(u, call)[i] by {
                lemma_argument_reads(part, v, i);
                let of = call.args@[i].value->0;
                lemma_own_told(q, u, of, v);
                assert(told_argument(q, call, of) == told(q, of));
                assert(told_argument(u, call, of) == told(u, of));
            }
            assert(told_arguments(q, call) =~= told_arguments(u, call));
        },
        _ => {},
    }
}

proof fn lemma_list_told(q: Asked, u: Asked, part: Part, v: Text, n: int)
    requires
        alike(q, u, v),
        reads_only(part, v),
        0 <= n <= children(part).len(),
    ensures
        told_each(q, children(part).take(n)) == told_each(u, children(part).take(n)),
    decreases part, 0nat, n,
{
    if n > 0 {
        let parts = children(part);
        lemma_list_told(q, u, part, v, n - 1);
        lemma_child_reads(part, v, n - 1);
        lemma_own_told(q, u, parts[n - 1], v);
        assert(parts.take(n).drop_last() =~= parts.take(n - 1));
        assert(parts.take(n).last() == parts[n - 1]);
    }
}

/// A list of parts is told what each of them is.
proof fn lemma_listed(q: Asked, parts: Seq<Part>)
    ensures
        super::meaning::told_list(q, parts) == told_each(q, parts),
{
    broadcast use super::boxed::lemma_flat;

    assert(super::meaning::told_list(q, parts) =~= told_each(q, parts));
}

/// Such a part has one value to both, and holds of both or of neither.
#[verifier::spinoff_prover]
proof fn lemma_same_value(q: Asked, u: Asked, part: Part, v: Text, depth: nat)
    requires
        alike(q, u, v),
        reads_only(part, v),
    ensures
        holds(q, part, depth) == holds(u, part, depth),
        value_in(q, part, depth, None) == value_in(u, part, depth, None),
        typing(q, part) == typing(u, part),
    decreases part, 2nat,
{
    lemma_own_told(q, u, part, v);
    match part.is {
        Kind::Field(path) => {
            lemma_field_same(q, u, part, path, v, depth);
        },
        Kind::Compare(_, _, _, _) => {
            lemma_boolean_value(q, part, depth);
            lemma_boolean_value(u, part, depth);
            if depth < super::meaning::depth_limit() {
                lemma_own_compare(q, u, part, v, depth);
            } else {
                lemma_past(q, part, depth);
                lemma_past(u, part, depth);
            }
        },
        Kind::Not(of) => {
            lemma_boolean_value(q, part, depth);
            lemma_boolean_value(u, part, depth);
            if depth < super::meaning::depth_limit() {
                assert(children(part)[0] == *of);
                lemma_child_reads(part, v, 0);
                lemma_same_value(q, u, *of, v, depth + 1);
            } else {
                lemma_past(q, part, depth);
                lemma_past(u, part, depth);
            }
        },
        Kind::In(_, _, _, _) => {
            lemma_boolean_value(q, part, depth);
            lemma_boolean_value(u, part, depth);
            if depth < super::meaning::depth_limit() {
                lemma_own_in(q, u, part, v, depth);
            } else {
                lemma_past(q, part, depth);
                lemma_past(u, part, depth);
            }
        },
        Kind::And(parts) | Kind::Or(parts) => {
            lemma_boolean_value(q, part, depth);
            lemma_boolean_value(u, part, depth);
            if depth < super::meaning::depth_limit() {
                assert forall|i: int| 0 <= i < parts@.len() implies holds(q, parts@[i], depth + 1)
                    == holds(u, #[trigger] parts@[i], depth + 1) by {
                    lemma_child_reads(part, v, i);
                    lemma_same_value(q, u, parts@[i], v, depth + 1);
                }
            } else {
                lemma_past(q, part, depth);
                lemma_past(u, part, depth);
            }
        },
        Kind::Call(_) => {
            lemma_own_call(q, u, part, v, depth);
        },
        _ => {},
    }
}

proof fn lemma_boolean_value(q: Asked, part: Part, depth: nat)
    requires
        super::meaning::is_boolean(part.is),
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
    ensures
        value_in(q, part, depth, None) == Value::Bool(holds(q, part, depth)),
{
}

proof fn lemma_past(q: Asked, part: Part, depth: nat)
    requires
        depth >= super::meaning::depth_limit(),
    ensures
        holds(q, part, depth) == super::meaning::box_holds(q, part),
{
}

#[verifier::spinoff_prover]
proof fn lemma_field_same(q: Asked, u: Asked, part: Part, path: Path, v: Text, depth: nat)
    requires
        alike(q, u, v),
        part.is == Kind::Field(path),
        of_event(path),
        path.of@ == v,
        told(q, part) == told(u, part),
    ensures
        holds(q, part, depth) == holds(u, part, depth),
        value_in(q, part, depth, None) == value_in(u, part, depth, None),
        typing(q, part) == typing(u, part),
{
    hide(told);
    assert(!super::meaning::bare_beside_events(q, path));
    assert(!super::meaning::bare_beside_events(u, path));
    assert(field_value(q, path) == field_value(u, path));
    assert(path_type(q, path) == path_type(u, path));
}

/// A call of a function that the profile defines by a row.
#[verifier::spinoff_prover]
proof fn lemma_own_call(q: Asked, u: Asked, part: Part, v: Text, depth: nat)
    requires
        alike(q, u, v),
        reads_only(part, v),
        part.is is Call,
    ensures
        holds(q, part, depth) == holds(u, part, depth),
        value_in(q, part, depth, None) == value_in(u, part, depth, None),
    decreases part, 1nat,
{
    let call = match part.is {
        Kind::Call(call) => call,
        _ => arbitrary(),
    };
    lemma_own_told(q, u, part, v);
    let a = givens(q, part, call, depth);
    let b = givens(u, part, call, depth);
    assert forall|i: int| 0 <= i < call.args@.len() implies #[trigger] a[i] == b[i] by {
        lemma_argument_reads(part, v, i);
        let of = call.args@[i].value->0;
        lemma_same_value(q, u, of, v, depth + 1);
        lemma_given(q, part, call, i, depth);
        lemma_given(u, part, call, i, depth);
    }
    assert(a =~= b);
    let unknown = super::meaning::boxed_at(q, part, None);
    assert(unknown == super::meaning::boxed_at(u, part, None));
    lemma_value_alike(q, u, call, a, unknown);
    lemma_called(q, part, depth);
    lemma_called(u, part, depth);
    lemma_leaf_call(q, part, depth);
    lemma_leaf_call(u, part, depth);
    lemma_called_is(q, part, depth);
    lemma_called_is(u, part, depth);
    assert(eaches_of(part).len() == 0) by {
        lemma_no_eaches(part, v);
    }
    if depth < super::meaning::depth_limit() {
        lemma_holds_tested(q, part, depth);
        lemma_holds_tested(u, part, depth);
        lemma_tested_atom(q, part, depth);
        lemma_tested_atom(u, part, depth);
        lemma_call_atom(q, part, depth);
        lemma_call_atom(u, part, depth);
    } else {
        lemma_past(q, part, depth);
        lemma_past(u, part, depth);
    }
}

proof fn lemma_given(q: Asked, part: Part, call: Call, i: int, depth: nat)
    requires
        part.is == Kind::Call(call),
        0 <= i < call.args@.len(),
        call.args@[i].value matches Some(of) && !(of.is is Word),
        !"arrays."@.is_prefix_of(call.name@),
    ensures
        super::meaning::given(q, part, call, i, depth, None) == value_in(
            q,
            call.args@[i].value->0,
            depth + 1,
            None,
        ),
{
}

/// What such a call is as a value.
#[verifier::spinoff_prover]
proof fn lemma_called(q: Asked, part: Part, depth: nat)
    requires
        part.is is Call,
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
    ensures
        value_in(q, part, depth, None) == if depth >= super::meaning::depth_limit() {
            super::meaning::boxed_at(q, part, None)
        } else {
            leaf(q, part, depth, None)
        },
{
    hide(super::meaning::functions::call_value);
    hide(super::meaning::boxed_at);
}

#[verifier::spinoff_prover]
proof fn lemma_leaf_call(q: Asked, part: Part, depth: nat)
    requires
        part.is is Call,
    ensures
        leaf(q, part, depth, None) == super::meaning::called(q, part, depth, None),
{
    hide(super::meaning::functions::call_value);
    hide(super::meaning::boxed_at);
}

/// The values that a call's arguments give.
spec fn givens(q: Asked, part: Part, call: Call, depth: nat) -> Seq<Value> {
    Seq::new(call.args@.len(), |i: int| super::meaning::given(q, part, call, i, depth, None))
}

/// A list of those values gives what the named one does.
broadcast proof fn lemma_named_givens(
    q: Asked,
    part: Part,
    call: Call,
    depth: nat,
    read: Seq<Value>,
    unknown: Value,
)
    requires
        read.len() == call.args@.len(),
        forall|i: int|
            0 <= i < read.len() ==> #[trigger] read[i] == super::meaning::given(
                q,
                part,
                call,
                i,
                depth,
                None,
            ),
    ensures
        #![trigger super::meaning::functions::call_value(q, call, read, unknown), givens(q, part, call, depth)]
        super::meaning::functions::call_value(q, call, read, unknown)
            == super::meaning::functions::call_value(
            q,
            call,
            givens(q, part, call, depth),
            unknown,
        ),
{
    assert(read =~= givens(q, part, call, depth));
}

#[verifier::spinoff_prover]
proof fn lemma_called_is(q: Asked, part: Part, depth: nat)
    requires
        part.is is Call,
    ensures
        part.is matches Kind::Call(call) && super::meaning::called(q, part, depth, None)
            == if call.args@.len() > 32 {
            super::meaning::boxed_at(q, part, None)
        } else {
            super::meaning::functions::call_value(
                q,
                call,
                givens(q, part, call, depth),
                super::meaning::boxed_at(q, part, None),
            )
        },
{
    hide(super::meaning::functions::call_value);
    hide(super::meaning::boxed_at);
    broadcast use lemma_named_givens;

    if let Kind::Call(call) = part.is {
        assert(givens(q, part, call, depth).len() == call.args@.len());
    }
}

#[verifier::spinoff_prover]
proof fn lemma_call_atom(q: Asked, part: Part, depth: nat)
    requires
        part.is is Call,
    ensures
        atom(q, part, depth, None) == (one(leaf(q, part, depth, None)) == Value::Bool(true)),
{
}

proof fn lemma_no_eaches(part: Part, v: Text)
    requires
        reads_only(part, v),
    ensures
        eaches(part) =~= Seq::empty(),
        part.is is Call ==> eaches_of(part) =~= Seq::empty(),
    decreases part,
{
    if let Kind::Call(call) = part.is {
        assert forall|i: int| 0 <= i < call.args@.len() implies eaches(
            (#[trigger] call.args@[i]).value->0,
        ) == Seq::<Part>::empty() && call.args@[i].value is Some by {
            lemma_argument_reads(part, v, i);
            lemma_no_eaches(call.args@[i].value->0, v);
        }
        broadcast use lemma_flat_empty;

        assert(eaches(part) =~= Seq::empty());
    }
}

/// What a call of a function with a row gives reads nothing of the events but its arguments.
#[verifier::spinoff_prover]
proof fn lemma_value_alike(q: Asked, u: Asked, call: Call, args: Seq<Value>, unknown: Value)
    requires
        u == (Asked { of: u.of, held: u.held, typed: u.typed, ..q }),
        has_row(call.name@),
    ensures
        super::meaning::functions::call_value(q, call, args, unknown)
            == super::meaning::functions::call_value(u, call, args, unknown),
{
    hide(super::meaning::functions::coded);
    hide(super::meaning::functions::vendor_told);
    hide(super::meaning::literal_found);
}

/// What `=` or `!=` of a field and a literal or a regular expression is.
spec fn verdict(q: Asked, a: Part, sign: Sign, b: Part, nocase: bool, depth: nat) -> bool {
    let x = value_in(q, a, depth + 1, None);
    let y = value_in(q, b, depth + 1, None);
    let types = (typing(q, a), typing(q, b));
    let case = case_of_sides(q, nocase, types.0, types.1);
    let found = if b.is is Regex {
        literal_found(pattern_of(b), x, case)
    } else {
        same(types.0 is Enum && types.1 is Enum, x, y, case)
    };
    if sign == Sign::Eq {
        found
    } else {
        !found
    }
}

/// A comparison or a call holds where it does as a test.
#[verifier::spinoff_prover]
proof fn lemma_holds_tested(q: Asked, part: Part, depth: nat)
    requires
        part.is is Compare || part.is is Call || part.is is In,
        depth < super::meaning::depth_limit(),
    ensures
        holds(q, part, depth) == tested(q, part, depth),
{
}

/// A test without `any` and `all` is one test.
#[verifier::spinoff_prover]
proof fn lemma_tested_atom(q: Asked, part: Part, depth: nat)
    requires
        eaches_of(part).len() == 0,
    ensures
        tested(q, part, depth) == atom(q, part, depth, None),
{
}

/// That test of a field and a literal by `=` or `!=`.
#[verifier::spinoff_prover]
proof fn lemma_atom_verdict(q: Asked, part: Part, depth: nat)
    requires
        part.is matches Kind::Compare(a, sign, b, _) && a.is is Field && plain_literal(*b) && (
        sign is Eq || sign is Ne),
    ensures
        part.is matches Kind::Compare(a, sign, b, nocase) && atom(q, part, depth, None) == verdict(
            q,
            *a,
            sign,
            *b,
            nocase,
            depth,
        ),
{
    hide(typing);
    hide(same);
    hide(literal_found);
    hide(case_of_sides);
    hide(pattern_of);
    hide(super::meaning::ordered);
    hide(super::meaning::grouped_holds);
    hide(super::meaning::instant);
    hide(super::meaning::boxed_as_at);
}

#[verifier::spinoff_prover]
proof fn lemma_verdict(q: Asked, part: Part, v: Text, depth: nat)
    requires
        reads_only(part, v),
        part.is is Compare,
        depth < super::meaning::depth_limit(),
    ensures
        part.is matches Kind::Compare(a, sign, b, nocase) && holds(q, part, depth) == verdict(
            q,
            *a,
            sign,
            *b,
            nocase,
            depth,
        ),
{
    hide(verdict);
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(eaches(*a) =~= Seq::empty());
        assert(eaches(*b) =~= Seq::empty());
        assert(eaches_of(part) =~= Seq::empty());
        lemma_holds_tested(q, part, depth);
        lemma_tested_atom(q, part, depth);
        lemma_atom_verdict(q, part, depth);
    }
}

/// A comparison of such a field with a literal holds of both or of neither.
#[verifier::spinoff_prover]
proof fn lemma_own_compare(q: Asked, u: Asked, part: Part, v: Text, depth: nat)
    requires
        alike(q, u, v),
        reads_only(part, v),
        part.is is Compare,
        depth < super::meaning::depth_limit(),
    ensures
        holds(q, part, depth) == holds(u, part, depth),
    decreases part, 1nat,
{
    hide(holds);
    hide(value_in);
    hide(typing);
    lemma_verdict(q, part, v, depth);
    lemma_verdict(u, part, v, depth);
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(children(part)[0] == *a && children(part)[1] == *b);
        lemma_child_reads(part, v, 0);
        lemma_child_reads(part, v, 1);
        lemma_same_value(q, u, *a, v, depth + 1);
        lemma_same_value(q, u, *b, v, depth + 1);
    }
}

/// The left side of `in` is a field, and is read.
proof fn lemma_left_reads(part: Part, v: Text)
    requires
        reads_only(part, v),
        part.is is In,
    ensures
        part.is matches Kind::In(a, _, _, _) && a.is is Field && reads_only(*a, v)
            && is_smaller_than(*a, part),
{
    if let Kind::In(a, _, _, _) = part.is {
        assert(children(part)[0] == *a);
        lemma_child_reads(part, v, 0);
    }
}

/// What `in` of a field is.
spec fn found_so(q: Asked, part: Part, depth: nat) -> bool {
    match part.is {
        Kind::In(a, within, b, nocase) => match super::meaning::found_among(
            q,
            within,
            one(value_in(q, *a, depth + 1, None)),
            b.is,
            case_of_sides(q, nocase, typing(q, *a), Typing::Unknown),
        ) {
            Some(found) => found,
            None => super::meaning::box_holds_at(q, part, None),
        },
        _ => false,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_atom_in(q: Asked, part: Part, depth: nat)
    requires
        part.is matches Kind::In(a, _, _, _) && a.is is Field,
    ensures
        atom(q, part, depth, None) == found_so(q, part, depth),
{
    hide(typing);
    hide(leaf);
    hide(case_of_sides);
    hide(super::meaning::found_among);
    hide(super::meaning::grouped_holds);
    hide(super::meaning::box_holds_at);
}

/// An `in` of such a field holds of both or of neither.
#[verifier::spinoff_prover]
proof fn lemma_own_in(q: Asked, u: Asked, part: Part, v: Text, depth: nat)
    requires
        alike(q, u, v),
        reads_only(part, v),
        part.is is In,
        depth < super::meaning::depth_limit(),
        told(q, part) == told(u, part),
    ensures
        holds(q, part, depth) == holds(u, part, depth),
    decreases part, 1nat,
{
    hide(holds);
    hide(value_in);
    hide(typing);
    hide(atom);
    hide(told);
    lemma_left_reads(part, v);
    if let Kind::In(a, within, b, nocase) = part.is {
        assert(eaches(*a) =~= Seq::empty());
        assert(eaches_of(part) =~= Seq::empty());
        lemma_holds_tested(q, part, depth);
        lemma_holds_tested(u, part, depth);
        lemma_tested_atom(q, part, depth);
        lemma_tested_atom(u, part, depth);
        lemma_atom_in(q, part, depth);
        lemma_atom_in(u, part, depth);
        lemma_same_value(q, u, *a, v, depth + 1);
        let x = one(value_in(q, *a, depth + 1, None));
        let case = case_of_sides(q, nocase, typing(q, *a), Typing::Unknown);
        assert(case == case_of_sides(u, nocase, typing(u, *a), Typing::Unknown));
        lemma_among_same(q, u, within, x, b.is, case);
        assert(super::meaning::box_holds_at(q, part, None) == super::meaning::box_holds_at(
            u,
            part,
            None,
        ));
    }
}

/// A list or a column is the same to both.
#[verifier::spinoff_prover]
proof fn lemma_among_same(q: Asked, u: Asked, within: Within, x: Value, among: Kind, case: Case)
    requires
        q.env == u.env,
    ensures
        super::meaning::found_among(q, within, x, among, case) == super::meaning::found_among(
            u,
            within,
            x,
            among,
            case,
        ),
{
    hide(super::meaning::member);
    hide(super::meaning::cell);
}

/// So a line says of the choice what it says of the event of its variable.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_own_holds(
    ctx: Ctx,
    p: Picks,
    h: Held,
    r: Picks,
    g: Held,
    part: Part,
    v: Text,
    depth: nat,
)
    requires
        reads_only(part, v),
        p.contains_key(v),
        r.contains_key(v),
        p[v] == r[v],
    ensures
        holds(asked_at(ctx, p, Map::empty(), h), part, depth) == holds(
            asked_at(ctx, r, Map::empty(), g),
            part,
            depth,
        ),
{
    hide(holds);
    let q = asked_at(ctx, p, Map::empty(), h);
    let u = asked_at(ctx, r, Map::empty(), g);
    super::handing::lemma_seen_own(ctx, variables(ctx.query), p, r, v);
    assert(seen(q, v) == seen(u, v));
    lemma_same_value(q, u, part, v, depth);
}

} // verus!
