//! A chain of operators: `*`, `/` and `%` bind tighter than `+`, `-` and `.`, and each is
//! joined from the left.
use super::Val;
use super::joins::{Sum, whole_sum};
use crate::spl::Lowering;
use crate::spl::plain::{Expr, Join};
use crate::spl::table::Table;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::joins::{join_said, join_told, seen, told_sides, told_sum, well_split};
#[cfg(verus_keep_ghost)]
use super::ordered::{
    all_bind, each_as, goes_by, lemma_chained_as, lemma_chained_same, lemma_grows_term,
    lemma_grows_tight,
};
#[cfg(verus_keep_ghost)]
use super::reach::{
    chain_reached, join_reached, lemma_reach_part, operands_reached, reaches, told_reach,
};
#[cfg(verus_keep_ghost)]
use super::said::lemma_value_said_stays;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, asked, cut_free, is_covered, lemma_cut_free_chain, made_said, told_condition,
    told_covered, told_known, told_made, told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{binds, chained, joined_by};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{
    Checked, checked, join_column, join_known, join_type, known,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, settled};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, is_of, plain as as_splunk_has};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::Says;
#[cfg(verus_keep_ghost)]
use crate::spl::table::Column;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed};

verus! {

// ---- What the meaning finds of some operands
/// What is known of an expression before there is a row: its column, its type and whether
/// Splunk refuses it.
#[verifier::opaque]
spec fn fixed_of(cols: Layout, of: Expr) -> (Column, (Checked, bool)) {
    (known(cols, of), checked(of))
}

/// The same of two with a join between them.
spec fn fixed_by(join: Join, a: (Column, (Checked, bool)), b: (Column, (Checked, bool))) -> (
    Column,
    (Checked, bool),
) {
    (join_column(join, a.0, b.0, a.1.0, b.1.0), join_type(join, a.1, b.1))
}

/// The same of some operands.
spec fn fixed_chain(cols: Layout, x: Expr, s: Seq<(Join, Expr)>) -> (Column, (Checked, bool)) {
    chained(
        fixed_of(cols, x),
        each_as(s, |of: Expr| fixed_of(cols, of)),
        |join: Join, a: (Column, (Checked, bool)), b: (Column, (Checked, bool))|
            fixed_by(join, a, b),
    )
}

/// What some operands give at a row, and whether all that is computed is held.
spec fn made_chain(on: On, x: Expr, s: Seq<(Join, Expr)>) -> (Meant, bool) {
    chained(
        (told_made(on, x), true),
        each_as(s, |of: Expr| (told_made(on, of), true)),
        |join: Join, a: (Meant, bool), b: (Meant, bool)| join_reached(join, a, b),
    )
}

/// Whether each operand is of the kinds that are proved.
spec fn all_covered(x: Expr, s: Seq<(Join, Expr)>) -> bool {
    is_covered(x) && forall|i: int| 0 <= i < s.len() ==> is_covered((#[trigger] s[i]).1)
}

/// Whether each operand computes what is held.
spec fn all_reached(on: On, x: Expr, s: Seq<(Join, Expr)>) -> bool {
    told_reach(on, x) && forall|i: int| 0 <= i < s.len() ==> told_reach(on, (#[trigger] s[i]).1)
}

/// Whether a sum is what the meaning finds of some operands.
#[verifier::opaque]
spec fn sum_said(me: Lowering, table: Table, r: Sum, x: Expr, s: Seq<(Join, Expr)>) -> bool {
    let k = fixed_chain(table.layout(me.elements()), x, s);
    all_covered(x, s) && !k.1.1 ==> {
        &&& r.val.kind == k.0.kind
        &&& r.val.list == k.0.list
        &&& r.val.check.says() == k.1.0
        &&& forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && all_reached(on, x, s) && made_chain(on, x, s).1
                ==> told_sum(r, w, at, made_chain(on, x, s).0)
    }
}

/// Whether these operands are the ones before with one more: one that binds to what all
/// binds to, or one with all that binds to it.
spec fn grows(p: Seq<(Join, Expr)>, next: (Join, Expr), t: Seq<(Join, Expr)>) -> bool {
    if binds(next.0) {
        all_bind(p) && t.len() == 0
    } else {
        all_bind(t)
    }
}

/// What is known of them goes by what is known of the two.
#[verifier::spinoff_prover]
proof fn lemma_fixed_grows(
    cols: Layout,
    x: Expr,
    p: Seq<(Join, Expr)>,
    next: (Join, Expr),
    t: Seq<(Join, Expr)>,
)
    requires
        grows(p, next, t),
    ensures
        fixed_chain(cols, x, p.push(next) + t) == fixed_by(
            next.0,
            fixed_chain(cols, x, p),
            fixed_chain(cols, next.1, t),
        ),
{
    let f = |of: Expr| fixed_of(cols, of);
    let by = |join: Join, a: (Column, (Checked, bool)), b: (Column, (Checked, bool))|
        fixed_by(join, a, b);
    let (q, u) = (each_as(p, f), each_as(t, f));
    let last = (next.0, f(next.1));
    if binds(next.0) {
        assert(all_bind(q)) by {
            assert forall|i: int| 0 <= i < q.len() implies binds(#[trigger] q[i].0) by {
                assert(binds(p[i].0));
            }
        }
        lemma_grows_tight(f(x), q, last, by);
        assert(each_as(p.push(next) + t, f) =~= q.push(last));
        assert(u =~= Seq::empty());
        lemma_alone(f(next.1), by);
    } else {
        assert(all_bind(u)) by {
            assert forall|i: int| 0 <= i < u.len() implies binds(#[trigger] u[i].0) by {
                assert(binds(t[i].0));
            }
        }
        lemma_grows_term(f(x), q, last, u, by);
        assert(each_as(p.push(next) + t, f) =~= q.push(last) + u);
    }
}

/// What they give goes by what the two give.
#[verifier::spinoff_prover]
proof fn lemma_made_grows(
    on: On,
    x: Expr,
    p: Seq<(Join, Expr)>,
    next: (Join, Expr),
    t: Seq<(Join, Expr)>,
)
    requires
        grows(p, next, t),
    ensures
        made_chain(on, x, p.push(next) + t) == join_reached(
            next.0,
            made_chain(on, x, p),
            made_chain(on, next.1, t),
        ),
{
    let f = |of: Expr| (told_made(on, of), true);
    let by = |join: Join, a: (Meant, bool), b: (Meant, bool)| join_reached(join, a, b);
    let (q, u) = (each_as(p, f), each_as(t, f));
    let last = (next.0, f(next.1));
    if binds(next.0) {
        assert(all_bind(q)) by {
            assert forall|i: int| 0 <= i < q.len() implies binds(#[trigger] q[i].0) by {
                assert(binds(p[i].0));
            }
        }
        lemma_grows_tight(f(x), q, last, by);
        assert(each_as(p.push(next) + t, f) =~= q.push(last));
        assert(u =~= Seq::empty());
        lemma_alone(f(next.1), by);
    } else {
        assert(all_bind(u)) by {
            assert forall|i: int| 0 <= i < u.len() implies binds(#[trigger] u[i].0) by {
                assert(binds(t[i].0));
            }
        }
        lemma_grows_term(f(x), q, last, u, by);
        assert(each_as(p.push(next) + t, f) =~= q.push(last) + u);
    }
}

/// One operand alone is what it is.
proof fn lemma_alone<T>(x: T, by: spec_fn(Join, T, T) -> T)
    ensures
        chained(x, Seq::empty(), by) == x,
{
    let none = Seq::<(Join, T)>::empty();
    assert(none.take(0) =~= none);
    assert(none.skip(0) =~= none);
}

// ---- What is told of them
/// A value is a sum of one operand.
#[verifier::spinoff_prover]
proof fn lemma_one_said(me: Lowering, table: Table, r: Sum, x: Expr)
    requires
        value_said(me, table, x, r.val),
        r.parts is None,
        !r.timed,
    ensures
        sum_said(me, table, r, x, Seq::empty()),
{
    reveal(sum_said);
    reveal(fixed_of);
    reveal(told_covered);
    reveal(told_known);
    reveal(told_type);
    let none = Seq::<(Join, Expr)>::empty();
    let cols = table.layout(me.elements());
    assert(each_as(none, |of: Expr| fixed_of(cols, of)) =~= Seq::empty());
    lemma_alone(
        fixed_of(cols, x),
        |join: Join, a: (Column, (Checked, bool)), b: (Column, (Checked, bool))|
            fixed_by(join, a, b),
    );
    let k = fixed_chain(cols, x, none);
    assert(k == fixed_of(cols, x));
    if all_covered(x, none) && !k.1.1 {
        assert(told_covered(cols, x));
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && all_reached(on, x, none) && made_chain(
                on,
                x,
                none,
            ).1 implies told_sum(r, w, at, made_chain(on, x, none).0) by {
            assert(each_as(none, |of: Expr| (told_made(on, of), true)) =~= Seq::empty());
            lemma_alone(
                (told_made(on, x), true),
                |join: Join, a: (Meant, bool), b: (Meant, bool)| join_reached(join, a, b),
            );
            lemma_seen(r.val, w, at, told_made(on, x));
        }
    }
}

/// A value as its own column has it is the value.
#[verifier::spinoff_prover]
proof fn lemma_seen(of: Val, w: World, at: Scope, m: Meant)
    requires
        told_val(of, w, at, m),
    ensures
        seen(of.kind, m) == m,
{
    if !(of.kind is Time) && !(m.v is Missing) {
        if let Value::List(items) = m.v {
            if items.len() == 1 {
                assert(opentide_semantics::value::one(m.v) == m.v);
            } else {
                assert(listed(m.v) == items);
                assert forall|i: int| 0 <= i < items.len() implies as_splunk_has(
                    #[trigger] items[i],
                ) == items[i] by {
                    assert(is_of(of.kind, listed(m.v)[i]));
                }
                assert(items.map_values(|v: Value| as_splunk_has(v)) =~= items);
            }
        } else {
            assert(listed(m.v)[0] == m.v);
            assert(is_of(of.kind, listed(m.v)[0]));
        }
    }
}

/// Two sums joined are the sum of all their operands.
#[verifier::spinoff_prover]
proof fn lemma_step(
    me: Lowering,
    table: Table,
    left: (Sum, Expr, Seq<(Join, Expr)>),
    join: Join,
    right: (Sum, Expr, Seq<(Join, Expr)>),
    r: Sum,
    all: Seq<(Join, Expr)>,
)
    requires
        sum_said(me, table, left.0, left.1, left.2),
        sum_said(me, table, right.0, right.1, right.2),
        !right.0.timed,
        join_said(join, left.0, right.0.val, r),
        join_told(join, left.0, right.0.val, r),
        grows(left.2, (join, right.1), right.2),
        all == left.2.push((join, right.1)) + right.2,
    ensures
        sum_said(me, table, r, left.1, all),
{
    hide(join_column);
    hide(chained);
    hide(told_sum);
    hide(asked);
    reveal(sum_said);
    let cols = table.layout(me.elements());
    let (x, p, y, t) = (left.1, left.2, right.1, right.2);
    let next = (join, y);
    lemma_fixed_grows(cols, x, p, next, t);
    let k = fixed_chain(cols, x, all);
    if all_covered(x, all) && !k.1.1 {
        lemma_parts_covered(x, p, next, t);
        let (a, b) = (fixed_chain(cols, x, p), fixed_chain(cols, y, t));
        assert(!a.1.1 && !b.1.1);
        lemma_column_by_kind(join, a, b, left.0.val, right.0.val);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && all_reached(on, x, all) && made_chain(
                on,
                x,
                all,
            ).1 implies told_sum(r, w, at, made_chain(on, x, all).0) by {
            lemma_made_grows(on, x, p, next, t);
            lemma_parts_reached(on, x, p, next, t);
            let (m, n) = (made_chain(on, x, p), made_chain(on, y, t));
            assert(told_sum(left.0, w, at, m.0));
            assert(told_sum(right.0, w, at, n.0));
            lemma_joined(join, left.0, right.0, r, w, at, m.0, n.0);
        }
    }
}

/// A join of two that are told of is told of.
proof fn lemma_joined(
    join: Join,
    left: Sum,
    right: Sum,
    r: Sum,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        join_told(join, left, right.val, r),
        !right.timed,
        told_sum(left, w, at, a),
        told_sum(right, w, at, b),
        reaches(join, a, b),
    ensures
        told_sum(r, w, at, joined_by(join, a, b)),
{
    reveal(join_told);
    assert(told_sides(left, right.val, w, at, a, b));
}

/// What is known of a join goes by the kinds of its sides alone.
proof fn lemma_column_by_kind(
    join: Join,
    a: (Column, (Checked, bool)),
    b: (Column, (Checked, bool)),
    left: Val,
    right: Val,
)
    requires
        left.kind == a.0.kind,
        right.kind == b.0.kind,
        left.check.says() == a.1.0,
        right.check.says() == b.1.0,
    ensures
        ({
            let k = fixed_by(join, a, b);
            let c = join_column(
                join,
                crate::spl::meaning::values::typing::column(left.kind, left.list),
                crate::spl::meaning::values::typing::column(right.kind, right.list),
                left.check.says(),
                right.check.says(),
            );
            &&& k.0.kind == c.kind
            &&& !k.0.list
            &&& k.1.0 == join_type(join, (left.check.says(), false), (right.check.says(), false)).0
        }),
{
}

/// The operands of a chain are those of its parts.
proof fn lemma_parts_covered(
    x: Expr,
    p: Seq<(Join, Expr)>,
    next: (Join, Expr),
    t: Seq<(Join, Expr)>,
)
    requires
        all_covered(x, p.push(next) + t),
    ensures
        all_covered(x, p),
        all_covered(next.1, t),
{
    let all = p.push(next) + t;
    assert(all[p.len() as int] == next);
    assert forall|i: int| 0 <= i < p.len() implies is_covered((#[trigger] p[i]).1) by {
        assert(all[i] == p[i]);
    }
    assert forall|i: int| 0 <= i < t.len() implies is_covered((#[trigger] t[i]).1) by {
        assert(all[p.len() + 1 + i] == t[i]);
    }
}

proof fn lemma_parts_reached(
    on: On,
    x: Expr,
    p: Seq<(Join, Expr)>,
    next: (Join, Expr),
    t: Seq<(Join, Expr)>,
)
    requires
        all_reached(on, x, p.push(next) + t),
    ensures
        all_reached(on, x, p),
        all_reached(on, next.1, t),
{
    let all = p.push(next) + t;
    assert(all[p.len() as int] == next);
    assert forall|i: int| 0 <= i < p.len() implies told_reach(on, (#[trigger] p[i]).1) by {
        assert(all[i] == p[i]);
    }
    assert forall|i: int| 0 <= i < t.len() implies told_reach(on, (#[trigger] t[i]).1) by {
        assert(all[p.len() + 1 + i] == t[i]);
    }
}

/// The sums of operands stay said of where the lowering stays.
proof fn lemma_sum_said_stays(
    me: Lowering,
    was: Lowering,
    table: Table,
    r: Sum,
    x: Expr,
    s: Seq<(Join, Expr)>,
)
    requires
        me.stays_but_aside(was),
        sum_said(me, table, r, x, s),
    ensures
        sum_said(was, table, r, x, s),
{
    reveal(sum_said);
    me.lemma_aside_elements(was);
    assert forall|on: On, w: World, at: Scope| #[trigger]
        asked(was, table, on, w, at) implies asked(me, table, on, w, at) by {
        me.lemma_aside_fits(was, table, on, w, at);
    }
}

// ---- The whole chain
/// What is known of a chain is what is known of its operands: its type.
#[verifier::spinoff_prover]
proof fn lemma_chain_checked(cols: Layout, of: Expr, first: Expr, rest: Seq<(Join, Expr)>)
    requires
        of.says matches Says::Chain(a, b) && *a == first && b@ == rest,
    ensures
        checked(of) == fixed_chain(cols, first, rest).1,
{
    hide(join_column);
    hide(chained);
    hide(join_type);
    reveal(fixed_of);
    let f = |e: Expr| fixed_of(cols, e);
    let by = |join: Join, a: (Column, (Checked, bool)), b: (Column, (Checked, bool))|
        fixed_by(join, a, b);
    let s = each_as(rest, f);
    let as_type = |k: (Column, (Checked, bool))| k.1;
    let other = |join: Join, a: (Checked, bool), b: (Checked, bool)| join_type(join, a, b);
    let u = Seq::new(
        rest.len(),
        |i: int|
            if 0 <= i < rest.len() {
                (rest[i].0, checked(rest[i].1))
            } else {
                (Join::Point, (Checked::Any, false))
            },
    );
    assert(goes_by(as_type, by, other));
    assert(u =~= each_as(s, as_type));
    lemma_chained_as(f(first), s, by, as_type, checked(first), u, other);
    lemma_chained_same(checked(first), u, other);
}

/// The type of a join does not go by whether its sides are refused.
proof fn lemma_known_goes_by(
    by: spec_fn(Join, (Column, (Checked, bool)), (Column, (Checked, bool))) -> (
        Column,
        (Checked, bool),
    ),
    as_known: spec_fn((Column, (Checked, bool))) -> (Column, Checked),
    other: spec_fn(Join, (Column, Checked), (Column, Checked)) -> (Column, Checked),
)
    requires
        by == (|join: Join, a: (Column, (Checked, bool)), b: (Column, (Checked, bool))|
            fixed_by(join, a, b)),
        as_known == (|k: (Column, (Checked, bool))| (k.0, k.1.0)),
        other == (|join: Join, a: (Column, Checked), b: (Column, Checked)| join_known(join, a, b)),
    ensures
        goes_by(as_known, by, other),
{
}

/// The same of its column.
#[verifier::spinoff_prover]
proof fn lemma_chain_known(cols: Layout, of: Expr, first: Expr, rest: Seq<(Join, Expr)>)
    requires
        of.says matches Says::Chain(a, b) && *a == first && b@ == rest,
    ensures
        known(cols, of) == fixed_chain(cols, first, rest).0,
{
    hide(join_column);
    hide(chained);
    hide(join_type);
    reveal(fixed_of);
    let f = |e: Expr| fixed_of(cols, e);
    let by = |join: Join, a: (Column, (Checked, bool)), b: (Column, (Checked, bool))|
        fixed_by(join, a, b);
    let s = each_as(rest, f);
    let as_known = |k: (Column, (Checked, bool))| (k.0, k.1.0);
    let other = |join: Join, a: (Column, Checked), b: (Column, Checked)| join_known(join, a, b);
    let u = Seq::new(
        rest.len(),
        |i: int|
            if 0 <= i < rest.len() {
                (rest[i].0, (known(cols, rest[i].1), checked(rest[i].1).0))
            } else {
                (Join::Point, (crate::spl::meaning::values::typing::anything(), Checked::Any))
            },
    );
    lemma_known_goes_by(by, as_known, other);
    assert(u =~= each_as(s, as_known));
    let y = (known(cols, first), checked(first).0);
    lemma_chained_as(f(first), s, by, as_known, y, u, other);
    lemma_chained_same(y, u, other);
}

/// Both, as the theorem has them.
#[verifier::spinoff_prover]
proof fn lemma_chain_fixed(cols: Layout, of: Expr, first: Expr, rest: Seq<(Join, Expr)>)
    requires
        of.says matches Says::Chain(a, b) && *a == first && b@ == rest,
        rest.len() > 0,
    ensures
        ({
            let k = fixed_chain(cols, first, rest);
            &&& told_known(cols, of) == k.0
            &&& told_type(of) == k.1.0
            &&& told_covered(cols, of) ==> !k.1.1 && all_covered(first, rest)
        }),
{
    hide(checked);
    hide(known);
    hide(fixed_chain);
    reveal(told_known);
    reveal(told_type);
    reveal(told_covered);
    lemma_chain_checked(cols, of, first, rest);
    lemma_chain_known(cols, of, first, rest);
}

/// What a chain gives, before it is as its column has it.
#[verifier::spinoff_prover]
proof fn lemma_chain_joined(on: On, first: Expr, rest: Seq<(Join, Expr)>, u: Seq<(Join, Meant)>)
    requires
        u =~= each_as(rest, |e: Expr| told_made(on, e)),
    ensures
        made_chain(on, first, rest).0 == chained(
            told_made(on, first),
            u,
            |join: Join, a: Meant, b: Meant| joined_by(join, a, b),
        ),
        chain_reached(on, first, rest) == made_chain(on, first, rest).1,
{
    hide(chained);
    hide(joined_by);
    hide(reaches);
    let f = |e: Expr| (told_made(on, e), true);
    let by = |join: Join, a: (Meant, bool), b: (Meant, bool)| join_reached(join, a, b);
    let s = each_as(rest, f);
    let as_made = |k: (Meant, bool)| k.0;
    let other = |join: Join, a: Meant, b: Meant| joined_by(join, a, b);
    assert(goes_by(as_made, by, other));
    assert(u =~= each_as(s, as_made));
    lemma_chained_as(f(first), s, by, as_made, told_made(on, first), u, other);
    assert(operands_reached(on, rest) =~= s);
    assert(chain_reached(on, first, rest) == made_chain(on, first, rest).1) by {
        reveal(chain_reached);
        lemma_chained_same(f(first), s, by);
    }
}

/// What a chain gives is what its operands give, as its column has it.
#[verifier::spinoff_prover]
proof fn lemma_chain_made(on: On, of: Expr, first: Expr, rest: Seq<(Join, Expr)>)
    requires
        of.says matches Says::Chain(a, b) && *a == first && b@ == rest,
    ensures
        told_made(on, of) == seen(told_known(on.cols, of).kind, made_chain(on, first, rest).0),
        chain_reached(on, first, rest) == made_chain(on, first, rest).1,
{
    hide(chained);
    hide(joined_by);
    hide(known);
    hide(made_chain);
    reveal(told_made);
    reveal(told_known);
    let u = Seq::new(
        rest.len(),
        |i: int|
            if 0 <= i < rest.len() {
                (rest[i].0, crate::spl::meaning::values::made(on, rest[i].1))
            } else {
                (Join::Point, crate::spl::meaning::values::operators::nothing())
            },
    );
    let other = |join: Join, a: Meant, b: Meant| joined_by(join, a, b);
    assert(u =~= each_as(rest, |e: Expr| told_made(on, e)));
    lemma_chain_joined(on, first, rest, u);
    lemma_chained_same(told_made(on, first), u, other);
}

/// A chain is what the sum of its operands is.
#[verifier::spinoff_prover]
proof fn lemma_chain_said(
    me: Lowering,
    table: Table,
    of: Expr,
    r: Sum,
    first: Expr,
    rest: Seq<(Join, Expr)>,
)
    requires
        of.says matches Says::Chain(a, b) && *a == first && b@ == rest,
        rest.len() > 0,
        sum_said(me, table, r, first, rest),
        !(r.val.check.says() is Bool),
    ensures
        made_said(me, table, of, Made::Value(r.val)),
{
    let cols = table.layout(me.elements());
    lemma_chain_fixed(cols, of, first, rest);
    if told_covered(cols, of) {
        reveal(sum_said);
        assert(!told_condition(of)) by {
            reveal(told_condition);
            reveal(told_type);
        }
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r.val,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            lemma_chain_made(on, of, first, rest);
            lemma_reach_part(on, of, 0);
            assert forall|i: int| 0 <= i < rest.len() implies told_reach(
                on,
                (#[trigger] rest[i]).1,
            ) by {
                lemma_reach_part(on, of, i);
            }
            assert(all_reached(on, first, rest));
            assert(told_sum(r, w, at, made_chain(on, first, rest).0));
        }
    }
}

/// The operand at a place of a chain: the first, and then the others.
spec fn operand_at(of: Expr, i: int) -> Expr {
    match of.says {
        Says::Chain(first, rest) => if i == 0 {
            *first
        } else {
            rest@[i - 1].1
        },
        _ => of,
    }
}

/// An operand is smaller than its chain.
proof fn lemma_operand_smaller(of: Expr, i: int)
    requires
        of.says matches Says::Chain(_, rest) && 0 <= i <= rest@.len(),
    ensures
        is_smaller_than(operand_at(of, i), of),
{
}

} // verus!

/// Whether a join binds tighter than `+`, `-` and `.`.
#[verus_spec(r => ensures r == binds(join))]
fn is_tight(join: Join) -> bool {
    matches!(join, Join::Times | Join::Over | Join::Modulo)
}

/// Where the joins that bind tighter end, from a place on.
#[verus_spec(r =>
    requires
        from <= rest@.len(),
    ensures
        from <= r <= rest@.len(),
        forall|i: int| from <= i < r ==> binds((#[trigger] rest@[i]).0),
        r < rest@.len() ==> !binds(rest@[r as int].0),
    decreases rest@.len() - from,
)]
fn tight_until(rest: &[(Join, Expr)], from: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= rest@.len(),
            forall|k: int| from <= k < i ==> binds((#[trigger] rest@[k]).0),
        decreases rest@.len() - i,
    ))]
    while i < rest.len() {
        if !is_tight(rest[i].0) {
            return i;
        }
        i += 1;
    }
    i
}

#[verus_verify]
impl Lowering<'_> {
    /// A chain that is too large for a module is told of.
    #[verus_spec(
        ensures
            final(self).stays_but_aside(*old(self)),
            forall|was: Lowering| #[trigger] old(self).stays_but_aside(was) ==> final(self).stays_but_aside(was)
                && !cut_free(*final(self), was),
    )]
    fn cut_chain(&mut self, of: &Expr) {
        self.session.too_large(of.at.span);
        proof! {
            self.lemma_aside_large(*old(self));
            assert forall|was: Lowering| #[trigger] old(self).stays_but_aside(was) implies self.stays_but_aside(was)
                && !cut_free(*self, was) by {
                self.lemma_aside_trans(*old(self), was);
                old(self).lemma_aside_cuts(was);
            }
        }
    }

    /// An operand of a chain, and all that binds to it. None where that is too large for a
    /// module, and told of.
    #[verus_spec(r =>
        requires
            of.says matches Says::Chain(f, s) && *f == *first && s@ == rest@,
            from <= rest@.len(),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> r is Some,
            r matches Some((sum, end)) ==> {
                &&& from <= end <= rest@.len()
                &&& all_bind(rest@.subrange(from as int, end as int))
                &&& end < rest@.len() ==> !binds(rest@[end as int].0)
                &&& !sum.timed && well_split(sum)
                &&& end > from ==> !(sum.val.check.says() is Bool)
                &&& cut_free(*final(self), *old(self)) ==> sum_said(*old(self), *table, sum, operand_at(*of, from as int), rest@.subrange(from as int, end as int))
            },
        decreases *of, 0int, 0int,
    )]
    fn term_of(
        &mut self,
        of: &Expr,
        first: &Expr,
        rest: &[(Join, Expr)],
        from: usize,
        table: &Table,
    ) -> Option<(Sum, usize)> {
        proof! { lemma_operand_smaller(*of, from as int); }
        proof_decl! { let ghost x = operand_at(*of, from as int); }
        let end = tight_until(rest, from);
        let one = if from == 0 { first } else { &rest[from - 1].1 };
        let mut sum = whole_sum(self.value(one, table));
        proof! {
            assert(rest@.subrange(from as int, from as int) =~= Seq::empty());
            if cut_free(*self, *old(self)) {
                lemma_one_said(*old(self), *table, sum, x);
            }
        }
        let mut i = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                of.says matches Says::Chain(f, s) && *f == *first && s@ == rest@,
                x == operand_at(*of, from as int),
                from <= i <= end <= rest@.len(),
                forall|k: int| from <= k < end ==> binds((#[trigger] rest@[k]).0),
                self.stays_but_aside(*old(self)),
                !sum.timed,
                well_split(sum),
                i > from ==> !(sum.val.check.says() is Bool),
                cut_free(*self, *old(self)) ==> sum_said(*old(self), *table, sum, x, rest@.subrange(from as int, i as int)),
            decreases end - i,
        ))]
        while i < end {
            proof! { lemma_operand_smaller(*of, i + 1); }
            proof_decl! { let ghost (before, was) = (*self, sum); }
            let (join, side) = (rest[i].0, &rest[i].1);
            let right = self.value(side, table);
            proof_decl! { let ghost between = *self; }
            sum = self.one_more(of.at.span, join, &sum, &right);
            proof! {
                between.lemma_aside_trans(before, *old(self));
                self.lemma_aside_trans(between, *old(self));
                let (p, all) = (rest@.subrange(from as int, i as int), rest@.subrange(from as int, i + 1));
                assert(binds(rest@[i as int].0));
                assert(all_bind(p));
                if cut_free(*self, *old(self)) {
                    lemma_cut_free_chain(*old(self), between, *self);
                    lemma_cut_free_chain(*old(self), before, between);
                    lemma_value_said_stays(before, *old(self), *table, *side, right);
                    let other = Sum { val: right, parts: None, timed: false };
                    lemma_one_said(*old(self), *table, other, *side);
                    assert(all =~= p.push((join, *side)) + Seq::empty());
                    lemma_step(*old(self), *table, (was, x, p), join, (other, *side, Seq::empty()), sum, all);
                }
            }
            i += 1;
            if super::is_too_large(sum.val.term.draft()) {
                self.cut_chain(of);
                return None;
            }
        }
        proof! { assert(all_bind(rest@.subrange(from as int, end as int))); }
        Some((sum, end))
    }

    /// Operands with `.`, `+` and the other joins between them. One that is too large for a
    /// module is none, and told of.
    #[verus_spec(r =>
        requires
            of.says matches Says::Chain(f, s) && *f == *first && s@ == rest@,
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> r is Some,
            cut_free(*final(self), *old(self)) && rest@.len() > 0 ==> made_said(*old(self), *table, *of, Made::Value(r->0)),
        decreases *of, 0int, 1int,
    )]
    pub(super) fn chain(
        &mut self,
        of: &Expr,
        first: &Expr,
        rest: &[(Join, Expr)],
        table: &Table,
    ) -> Option<Val> {
        let (mut sum, mut i) = self.term_of(of, first, rest, 0, table)?;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                of.says matches Says::Chain(f, s) && *f == *first && s@ == rest@,
                i <= rest@.len(),
                i < rest@.len() ==> !binds(rest@[i as int].0),
                self.stays_but_aside(*old(self)),
                well_split(sum),
                i > 0 ==> !(sum.val.check.says() is Bool),
                cut_free(*self, *old(self)) ==> sum_said(*old(self), *table, sum, *first, rest@.subrange(0, i as int)),
            decreases rest@.len() - i,
        ))]
        while i < rest.len() {
            proof_decl! { let ghost (before, was) = (*self, sum); }
            let join = rest[i].0;
            let made = self.term_of(of, first, rest, i + 1, table);
            proof_decl! { let ghost between = *self; }
            proof! {
                if made is None {
                    between.lemma_aside_trans(before, *old(self));
                    if cut_free(*self, *old(self)) {
                        lemma_cut_free_chain(*old(self), before, between);
                    }
                }
            }
            let (side, end) = made?;
            sum = self.one_more(of.at.span, join, &sum, &side.val);
            proof! {
                between.lemma_aside_trans(before, *old(self));
                self.lemma_aside_trans(between, *old(self));
                if cut_free(*self, *old(self)) {
                    lemma_cut_free_chain(*old(self), between, *self);
                    lemma_cut_free_chain(*old(self), before, between);
                    let y = operand_at(*of, i + 1);
                    let (p, t) = (rest@.subrange(0, i as int), rest@.subrange(i + 1, end as int));
                    let all = rest@.subrange(0, end as int);
                    lemma_sum_said_stays(before, *old(self), *table, side, y, t);
                    assert(all =~= p.push((join, y)) + t);
                    lemma_step(*old(self), *table, (was, *first, p), join, (side, y, t), sum, all);
                }
            }
            i = end;
            if super::is_too_large(sum.val.term.draft()) {
                self.cut_chain(of);
                return None;
            }
        }
        proof! {
            assert(rest@.subrange(0, i as int) =~= rest@);
            if cut_free(*self, *old(self)) && rest@.len() > 0 {
                lemma_chain_said(*old(self), *table, *of, sum, *first, rest@);
            }
        }
        Some(sum.val)
    }
}
