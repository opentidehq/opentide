//! The aggregates of a `STATS`: a call becomes one aggregate more of the stage's, and what
//! is read for it is the column that the aggregate gives.
//!
//! Verus: proved in #5242
//!
//! [`Lower::aggregated`] is proved for `COUNT()`, `COUNT(*)`, `COUNT(x)`, `MIN(x)`,
//! `MAX(x)`, `SUM(x)`, `AVG(x)`, `COUNT_DISTINCT(x)` and `VALUES(x)` of an expression that reads a
//! column ([`is_ready`]): the
//! aggregate it adds is read as the call's, with the argument and the condition of the query's. What it makes of any other is
//! [`Lower::aggregated_so`]'s, of which nothing is claimed.
#[cfg(verus_keep_ghost)]
use super::fits::{covered, fits, said_of, singles_hold, steady, steady_under, written_only};
#[cfg(verus_keep_ghost)]
use super::meaning::{Columns, kept};
#[cfg(verus_keep_ghost)]
use super::stages::on;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Stats};
use opentide_esql::reading::{Expr, Field, Says, Title};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json as Written;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::evaluated_proof::plain;
#[cfg(verus_keep_ghost)]
use super::expr::Aggs;
use super::expr::{Lower, Rank, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, column_in, const_of, extends, gives_expr, int_of, keeps, proved, truth_of, typed,
};
#[cfg(verus_keep_ghost)]
use super::meaning::type_of;
#[cfg(verus_keep_ghost)]
use super::staged::{How, is_read, singles};
#[cfg(verus_keep_ghost)]
use super::stages::{Told, asked, title};
#[cfg(verus_keep_ghost)]
use super::stats_proof::among;
#[cfg(verus_keep_ghost)]
use super::stats_proof::{
    adds, agg_is, arg_ok, call_in, counts_rows, differs, field_ready, gathers, given_type,
    is_precision, lemma_precision_typed, only_of, only_ok, ranks, reads_one, stats_ready,
    stats_row_ok, type_added, type_ranked, value_of,
};
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, Val, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Predicate, Term, int};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, aggregate_says, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{put_in, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, may_be, only as exact};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::groups::each::{is_loose, reads_as};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives as term_gives, tells, worth};

#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

broadcast use super::fits::lemma_extends_refl, super::fits::lemma_extends_trans;

/// Whether a lowering is that of the rows that the aggregates of another read.
pub(super) open spec fn of_rows(beside: Lower<'_>, rows: Lower<'_>) -> bool {
    &&& beside.aggs matches Some(a) && rows.env == a.env
    &&& rows.aggs is None
    &&& rows.text@ == beside.text@
}

/// Whether the aggregates of a stage are those of before with more, or none.
pub(super) open spec fn aggs_grow(before: Lower<'_>, after: Lower<'_>, more: nat) -> bool {
    &&& after.env == before.env
    &&& after.text@ == before.text@
    &&& extends(before, after)
    &&& before.aggs matches Some(a) && after.aggs matches Some(b) && {
        &&& b.env == a.env && b.only == a.only && b.keys == a.keys
        &&& b.made@.len() == a.made@.len() + more
        &&& b.made@.take(a.made@.len() as int) == a.made@
    }
}

/// Whether a call is one of the aggregates that are proved, over these rows.
pub(super) open spec fn is_ready(rows: Aggs, c: Call) -> bool {
    ||| counts_rows(c)
    ||| reads_one(c) && {
        let (cols, x) = (cols_of(rows.env), c.args@[0]);
        &&& typed(cols, x)
        &&& !(type_of(cols, x) is Vector || type_of(cols, x) is Summary)
        &&& ranks(c) ==> type_ranked(type_of(cols, x))
        &&& adds(c) ==> type_added(type_of(cols, x))
    }
}

/// Whether what is written is read as the aggregate that a call stands for: under this
/// name, of what the call's argument is worth on the rows, and of those rows that the
/// condition of its field is true of.
pub(super) open spec fn reads_call(
    l: Lower<'_>,
    of: Written,
    name: Text,
    only: Option<Predicate>,
    c: Call,
    stands: Stands,
) -> bool {
    forall|a: means::Aggregate| #[trigger]
        says_aggregate(of, a) ==> {
            &&& a.name == name && agg_is(c, a) && is_loose(a)
            &&& match only {
                Some(p) => a.condition matches Some(x) && says(p.formal(), x),
                None => a.condition is None,
            }
            &&& if counts_rows(c) {
                a.of is None
            } else {
                a.of matches Some(x) && exists|rows: Lower<'_>, v: Val|
                    of_rows(l, rows) && #[trigger] says_term(v.term.formal(), x)
                        && #[trigger] gives_expr(rows, v, c.args@[0], stands)
            }
        }
}

/// What [`Lower::aggregated`] does for an aggregate that is proved.
pub(super) open spec fn adds_call(
    before: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    c: Call,
    stands: Stands,
) -> bool {
    &&& aggs_grow(before, after, 1)
    &&& r.one == !gathers(c) && const_of(r.term) is None
    &&& r.ty == given_type(cols_of(before.aggs->Some_0.env), c)
    &&& column_in(r.term) matches Some(name) && written_call(
        before,
        after.aggs->Some_0.made@.last().formal(),
        name,
        before.aggs->Some_0.only,
        c,
        stands,
    )
}

/// The module's name of an aggregate that is proved.
pub(super) open spec fn word_of(c: Call) -> Text {
    if differs(c) {
        "distinct"@
    } else if gathers(c) {
        "set"@
    } else {
        c.name@
    }
}

/// The names under which an aggregate says what it is.
pub(super) open spec fn is_plain(of: Written, name: Text, word: Text, x: Option<Written>) -> bool {
    &&& of is Object
    &&& get(of, "name"@) == Some(Written::Str(name))
    &&& get(of, "agg"@) == Some(Written::Str(word))
    &&& get(of, "of"@) == x
    &&& x is Some ==> get(of, "elements"@) is Some
    &&& get(of, "skip_missing"@) is None && get(of, "order"@) is None && get(of, "empty"@) == (
    if word == "set"@ {
        Some(Written::Str("missing"@))
    } else {
        None
    }) && get(of, "max"@) is None && (word != "distinct"@ ==> get(of, "estimate"@) is None)
}

/// What an aggregate is written with, of those that are proved.
proof fn lemma_written(name: Text, of: Agg)
    requires
        of is Rows || of is Count || of is Min || of is Max || of is Sum || of is Avg
            || of is Distinct || of is Set,
    ensures
        ({
            let j = aggregate_json(name, of);
            let x = match of {
                Agg::Count(x)
                | Agg::Min(x)
                | Agg::Max(x)
                | Agg::Sum(x)
                | Agg::Avg(x)
                | Agg::Distinct(x)
                | Agg::Set(x) => Some(x.formal()),
                _ => None,
            };
            &&& j is Object
            &&& forall|k: Text| #[trigger]
                get(j, k) == if k == "name"@ {
                    Some(Written::Str(name))
                } else if k == "agg"@ {
                    Some(
                        Written::Str(
                            if of is Min {
                                "min"@
                            } else if of is Max {
                                "max"@
                            } else if of is Sum {
                                "sum"@
                            } else if of is Avg {
                                "avg"@
                            } else if of is Distinct {
                                "distinct"@
                            } else if of is Set {
                                "set"@
                            } else {
                                "count"@
                            },
                        ),
                    )
                } else if k == "of"@ {
                    x
                } else {
                    None
                }
        }),
{
    letters!["name" "agg" "of"];
    assert("name"@.len() == 4 && "agg"@.len() == 3 && "of"@.len() == 2);
    reveal_with_fuel(member, 5);
    let all = aggregate_json(name, of)->Object_0;
    assert(all[0] == ("name"@, Written::Str(name)));
    assert(all[1].0 == "agg"@);
    let two = seq![all[0], all[1]];
    assert(two.drop_last() =~= seq![all[0]]);
    assert(two.drop_last().drop_last() =~= Seq::<(Text, Written)>::empty());
    if of is Rows {
        assert(all =~= two);
    } else {
        assert(all.len() == 3 && all[2].0 == "of"@);
        assert(all.drop_last() =~= two);
    }
}

/// Whether an aggregate is written as the one that a call stands for, under a name.
pub(super) open spec fn written_call(
    l: Lower<'_>,
    of: Written,
    name: Text,
    only: Option<Predicate>,
    c: Call,
    stands: Stands,
) -> bool {
    &&& get(of, "where"@) == match only {
        Some(p) => Some(p.formal()),
        None => None,
    }
    &&& if counts_rows(c) {
        is_plain(of, name, word_of(c), None)
    } else {
        exists|rows: Lower<'_>, v: Val|
            of_rows(l, rows) && #[trigger] is_plain(of, name, word_of(c), Some(v.term.formal()))
                && #[trigger] gives_expr(rows, v, c.args@[0], stands)
    }
}

/// It is read as the call's.
pub(super) proof fn lemma_written_reads(
    l: Lower<'_>,
    of: Written,
    name: Text,
    only: Option<Predicate>,
    c: Call,
    stands: Stands,
)
    requires
        l.aggs is Some,
        is_ready(*l.aggs->Some_0, c),
        written_call(l, of, name, only, c, stands),
    ensures
        reads_call(l, of, name, only, c, stands),
{
    if counts_rows(c) {
        lemma_plain_reads(l, l, of, name, word_of(c), None, only, c, stands);
    } else {
        let (rows, v) = choose|rows: Lower<'_>, v: Val|
            of_rows(l, rows) && #[trigger] is_plain(of, name, word_of(c), Some(v.term.formal()))
                && #[trigger] gives_expr(rows, v, c.args@[0], stands);
        lemma_plain_reads(l, rows, of, name, word_of(c), Some(v), only, c, stands);
    }
}

/// Under another name it is the same.
pub(super) proof fn lemma_written_renamed(
    l: Lower<'_>,
    of: Written,
    name: Text,
    only: Option<Predicate>,
    c: Call,
    stands: Stands,
    other: Text,
    r: Written,
)
    requires
        written_call(l, of, name, only, c, stands),
        put_in(of, "name"@, Written::Str(other), r),
    ensures
        written_call(l, r, other, only, c, stands),
{
    letters!["name" "agg" "of" "elements" "where" "skip_missing" "empty" "order" "max" "estimate"];
    if !counts_rows(c) {
        let (rows, v) = choose|rows: Lower<'_>, v: Val|
            of_rows(l, rows) && #[trigger] is_plain(of, name, word_of(c), Some(v.term.formal()))
                && #[trigger] gives_expr(rows, v, c.args@[0], stands);
        assert(is_plain(r, other, word_of(c), Some(v.term.formal())));
    }
}

/// The aggregate that such names say is the call's.
proof fn lemma_plain_reads(
    before: Lower<'_>,
    rows: Lower<'_>,
    of: Written,
    name: Text,
    word: Text,
    v: Option<Val>,
    only: Option<Predicate>,
    c: Call,
    stands: Stands,
)
    requires
        before.aggs is Some,
        is_ready(*before.aggs->Some_0, c),
        word_of(c) == word,
        is_plain(
            of,
            name,
            word,
            match v {
                Some(v) => Some(v.term.formal()),
                None => None,
            },
        ),
        v is None <==> counts_rows(c),
        v matches Some(v) ==> of_rows(before, rows) && gives_expr(rows, v, c.args@[0], stands),
        get(of, "where"@) == match only {
            Some(p) => Some(p.formal()),
            None => None,
        },
    ensures
        reads_call(before, of, name, only, c, stands),
{
    letters!["count" "min" "max" "distinct" "sum" "avg" "count_distinct" "values" "set" "missing"];
    assert("count_distinct"@.len() == 14 && "count"@.len() == 5 && "min"@.len() == 3 && "max"@.len()
        == 3 && "distinct"@.len() == 8 && "set"@.len() == 3 && "set"@[1] == 'e' && "sum"@[1] == 'u'
        && "values"@.len() == 6);
    assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[0] == 'm' && "max"@[0] == 'm' && "min"@[1]
        == 'i' && "max"@[1] == 'a');
    assert forall|a: means::Aggregate| #[trigger] says_aggregate(of, a) implies {
        &&& a.name == name && agg_is(c, a) && is_loose(a)
        &&& match only {
            Some(p) => a.condition matches Some(x) && says(p.formal(), x),
            None => a.condition is None,
        }
        &&& if counts_rows(c) {
            a.of is None
        } else {
            a.of matches Some(x) && exists|rows: Lower<'_>, v: Val|
                of_rows(before, rows) && #[trigger] says_term(v.term.formal(), x)
                    && #[trigger] gives_expr(rows, v, c.args@[0], stands)
        }
    } by {
        lemma_aggregate_says(of, a);
        reveal(opentide_semantics::form::agg);
        assert(aggregate_says(of, a));
        assert(a.name == name);
        assert(a.empty == Some(opentide_semantics::value::Value::Missing));
        assert(agg_is(c, a));
        assert(is_loose(a));
        if let Some(v) = v {
            assert(says_term(v.term.formal(), a.of->Some_0));
            assert(of_rows(before, rows) && gives_expr(rows, v, c.args@[0], stands));
        }
    }
}

/// A term is worth on a row what the expression is, where the two agree on it.
proof fn lemma_worth_here(
    l: Lower<'_>,
    v: Val,
    of: Expr,
    h: How,
    w: World,
    x: means::Term,
    here: Scope,
)
    requires
        is_read(h, w),
        l.aggs is None,
        h.t.text == l.text@,
        gives_expr(l, v, of, plain()),
        !(of.says is Star || of.says is Options),
        says_term(v.term.formal(), x),
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
        covered(asked(h.t, cols_of(l.env), here.row), false, of),
        steady(asked(h.t, cols_of(l.env), here.row), plain(), of),
    ensures
        term_gives(w, x, here, on(h.t, cols_of(l.env), here.row, of)),
{
    let q = asked(h.t, cols_of(l.env), here.row);
    assert(fits(l, q, w, here));
    assert(stays_worth(w, v.term, here, super::meaning::value(q, of)));
    assert(elsewhere(here, here));
    assert(worth(w, v.term, here, super::meaning::value(q, of)));
}

/// A value that is said to be no list is none, where the two agree on it.
pub(super) proof fn lemma_one_here(l: Lower<'_>, v: Val, of: Expr, h: How, w: World, here: Scope)
    requires
        is_read(h, w),
        l.aggs is None,
        h.t.text == l.text@,
        gives_expr(l, v, of, plain()),
        !written_only(of),
        v.one,
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
        covered(asked(h.t, cols_of(l.env), here.row), false, of),
        steady(asked(h.t, cols_of(l.env), here.row), plain(), of),
    ensures
        !(on(h.t, cols_of(l.env), here.row, of) is List),
{
    let q = asked(h.t, cols_of(l.env), here.row);
    assert(fits(l, q, w, here));
    assert(stays_worth(w, v.term, here, super::meaning::value(q, of)));
}

/// Whether an aggregate reads of each row what that of a field does.
pub(super) open spec fn reads_as_of(
    w: World,
    a: means::Aggregate,
    at: Scope,
    t: Told,
    cols: Columns,
    f: Field,
    rows: Table,
) -> bool {
    reads_as(w, a, at, value_of(t, cols, call_in(f.value)), only_of(t, cols, f), among(rows))
}

/// A predicate tells of a row whether the condition keeps it, where the two agree on it.
proof fn lemma_tells_here(
    l: Lower<'_>,
    p: Predicate,
    of: Expr,
    h: How,
    w: World,
    x: means::Predicate,
    here: Scope,
)
    requires
        is_read(h, w),
        l.aggs is None,
        h.t.text == l.text@,
        truth_of(l, p, of, plain()),
        !(of.says is Star || of.says is Options),
        says(p.formal(), x),
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
        covered(asked(h.t, cols_of(l.env), here.row), false, of),
        steady_under(asked(h.t, cols_of(l.env), here.row), plain(), of),
        said_of(asked(h.t, cols_of(l.env), here.row), of, plain()) is True <==> kept(
            asked(h.t, cols_of(l.env), here.row),
            of,
        ),
    ensures
        tells(w, x, here, kept(asked(h.t, cols_of(l.env), here.row), of)),
{
    let q = asked(h.t, cols_of(l.env), here.row);
    assert(fits(l, q, w, here));
    let truth = said_of(q, of, plain());
    assert(stays_truth(w, p, here, truth));
    assert(elsewhere(here, here));
    assert(may_be(w, p, here, exact(truth)));
    assert(comes_to(w, x, here, exact(truth)));
    reveal(tells);
    reveal(comes_to);
    assert forall|there: Scope| alike(there, here) implies (pred(w, x, there) matches Ok(u) && (
    u is True <==> kept(q, of))) by {
        assert(exact(truth)(pred(w, x, there)));
    }
}

/// What an aggregate reads of each row, where the lowering and the meaning agree on it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_reads_value(
    l: Lower<'_>,
    v: Val,
    of: Expr,
    h: How,
    w: World,
    x: means::Term,
    at: Scope,
    rows: Table,
)
    requires
        is_read(h, w),
        l.aggs is None,
        h.t.text == l.text@,
        gives_expr(l, v, of, plain()),
        !(of.says is Star || of.says is Options),
        says_term(v.term.formal(), x),
        singles(h.t, cols_of(l.env), rows),
        forall|k: int|
            0 <= k < rows.len() ==> covered(
                asked(h.t, cols_of(l.env), (#[trigger] rows[k]).row),
                false,
                of,
            ) && steady(asked(h.t, cols_of(l.env), rows[k].row), plain(), of),
    ensures
        forall|here: Scope|
            #![trigger within(here, at)]
            within(here, at) && among(rows)(here.row) ==> term_gives(
                w,
                x,
                here,
                on(h.t, cols_of(l.env), here.row, of),
            ),
{
    hide(covered);
    hide(steady);
    hide(is_read);
    hide(gives_expr);
    hide(singles_hold);
    hide(super::meaning::value);
    assert forall|here: Scope|
        #![trigger within(here, at)]
        within(here, at) && among(rows)(here.row) implies term_gives(
        w,
        x,
        here,
        on(h.t, cols_of(l.env), here.row, of),
    ) by {
        let k = choose|k: int| 0 <= k < rows.len() && (#[trigger] rows[k]).row == here.row;
        assert(singles_hold(asked(h.t, cols_of(l.env), rows[k].row)));
        lemma_worth_here(l, v, of, h, w, x, here);
    }
}

/// Which rows it reads, in the same way.
#[verifier::spinoff_prover]
proof fn lemma_reads_only(
    l: Lower<'_>,
    p: Predicate,
    of: Expr,
    h: How,
    w: World,
    x: means::Predicate,
    at: Scope,
    rows: Table,
)
    requires
        is_read(h, w),
        l.aggs is None,
        h.t.text == l.text@,
        truth_of(l, p, of, plain()),
        !(of.says is Star || of.says is Options),
        says(p.formal(), x),
        singles(h.t, cols_of(l.env), rows),
        forall|k: int|
            0 <= k < rows.len() ==> {
                let q = asked(h.t, cols_of(l.env), (#[trigger] rows[k]).row);
                &&& covered(q, false, of) && steady_under(q, plain(), of)
                &&& said_of(q, of, plain()) is True <==> kept(q, of)
            },
    ensures
        forall|here: Scope|
            #![trigger within(here, at)]
            within(here, at) && among(rows)(here.row) ==> tells(
                w,
                x,
                here,
                kept(asked(h.t, cols_of(l.env), here.row), of),
            ),
{
    hide(covered);
    hide(steady_under);
    hide(is_read);
    hide(truth_of);
    hide(said_of);
    hide(singles_hold);
    hide(kept);
    assert forall|here: Scope|
        #![trigger within(here, at)]
        within(here, at) && among(rows)(here.row) implies tells(
        w,
        x,
        here,
        kept(asked(h.t, cols_of(l.env), here.row), of),
    ) by {
        let k = choose|k: int| 0 <= k < rows.len() && (#[trigger] rows[k]).row == here.row;
        assert(singles_hold(asked(h.t, cols_of(l.env), rows[k].row)));
        lemma_tells_here(l, p, of, h, w, x, here);
    }
}

/// What the proof asks of the rows, for the field of one aggregate.
#[verifier::spinoff_prover]
proof fn lemma_field_rows(t: Told, cols: Columns, stats: Stats, i: int, rows: Table)
    requires
        0 <= i < stats.gives@.len(),
        stats_ready(t, cols, stats),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, stats, rows, (#[trigger] rows[k]).row),
    ensures
        ({
            let f = stats.gives@[i];
            let c = call_in(f.value);
            &&& !counts_rows(c) ==> {
                &&& reads_one(c)
                &&& !(c.args@[0].says is Star || c.args@[0].says is Options)
                &&& forall|k: int|
                    0 <= k < rows.len() ==> covered(
                        asked(t, cols, (#[trigger] rows[k]).row),
                        false,
                        c.args@[0],
                    ) && steady(asked(t, cols, rows[k].row), plain(), c.args@[0])
            }
            &&& f.only matches Some(of) ==> {
                &&& !(of.says is Star || of.says is Options)
                &&& forall|k: int|
                    0 <= k < rows.len() ==> {
                        let q = asked(t, cols, (#[trigger] rows[k]).row);
                        &&& covered(q, false, of) && steady_under(q, plain(), of)
                        &&& said_of(q, of, plain()) is True <==> kept(q, of)
                    }
            }
        }),
{
    hide(covered);
    hide(steady);
    hide(steady_under);
    hide(said_of);
    hide(kept);
    let f = stats.gives@[i];
    assert(field_ready(t, cols, stats, f));
    assert forall|k: int| 0 <= k < rows.len() implies {
        &&& !counts_rows(call_in(f.value)) ==> arg_ok(
            t,
            cols,
            stats,
            rows,
            call_in(f.value),
            (#[trigger] rows[k]).row,
        )
        &&& f.only matches Some(c) ==> only_ok(t, cols, stats, rows, c, rows[k].row)
    } by {
        assert(stats_row_ok(t, cols, stats, rows, rows[k].row));
    }
}

/// The aggregate of a field, as [`Lower::aggregated`] makes it, reads what the meaning of
/// `STATS` reads of each row: it is one of those that a node of the `STATS`
/// ([`super::stats_proof::is_stats_node`]) has.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_call_reads(
    l: Lower<'_>,
    of: Written,
    name: Text,
    only: Option<Predicate>,
    stats: Stats,
    i: int,
    a: means::Aggregate,
    h: How,
    w: World,
    at: Scope,
    rows: Table,
)
    requires
        is_read(h, w),
        l.aggs is Some,
        h.t.text == l.text@,
        0 <= i < stats.gives@.len(),
        stats_ready(h.t, cols_of(l.aggs->Some_0.env), stats),
        reads_call(l, of, name, only, call_in(stats.gives@[i].value), plain()),
        says_aggregate(of, a),
        only is None <==> stats.gives@[i].only is None,
        only matches Some(p) ==> exists|under: Lower<'_>| #[trigger]
            of_rows(l, under) && truth_of(under, p, stats.gives@[i].only->Some_0, plain()),
        singles(h.t, cols_of(l.aggs->Some_0.env), rows),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(
                h.t,
                cols_of(l.aggs->Some_0.env),
                stats,
                rows,
                (#[trigger] rows[k]).row,
            ),
    ensures
        a.name == name,
        agg_is(call_in(stats.gives@[i].value), a),
        reads_as(
            w,
            a,
            at,
            value_of(h.t, cols_of(l.aggs->Some_0.env), call_in(stats.gives@[i].value)),
            only_of(h.t, cols_of(l.aggs->Some_0.env), stats.gives@[i]),
            among(rows),
        ),
{
    hide(is_read);
    hide(gives_expr);
    hide(truth_of);
    hide(stats_ready);
    hide(stats_row_ok);
    hide(covered);
    hide(steady);
    hide(steady_under);
    hide(said_of);
    hide(kept);
    hide(singles_hold);
    let cols = cols_of(l.aggs->Some_0.env);
    let f = stats.gives@[i];
    let c = call_in(f.value);
    lemma_field_rows(h.t, cols, stats, i, rows);
    if let Some(x) = a.of {
        let (under, v) = choose|under: Lower<'_>, v: Val|
            of_rows(l, under) && #[trigger] says_term(v.term.formal(), x) && #[trigger] gives_expr(
                under,
                v,
                c.args@[0],
                plain(),
            );
        lemma_reads_value(under, v, c.args@[0], h, w, x, at, rows);
    }
    if let Some(p) = only {
        let under = choose|under: Lower<'_>| #[trigger]
            of_rows(l, under) && truth_of(under, p, f.only->Some_0, plain());
        lemma_reads_only(under, p, f.only->Some_0, h, w, a.condition->Some_0, at, rows);
    }
}

} // verus!

/// A named expression of a `STATS`, before it is read.
#[verus_verify]
pub(super) struct Asked<'e> {
    /// The column that it gives.
    pub(super) name: String,
    /// What it is.
    pub(super) value: &'e Expr,
    /// Which rows it is of.
    pub(super) only: Option<&'e Expr>,
}

/// The whole number that a value is, where the query writes it: past a `long`, the most that
/// Elasticsearch takes as a precision.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is None ==> int_of(*of) is None,
)]
fn written_whole(of: &Val) -> Option<i64> {
    match of.term.as_constant() {
        Some((number, _)) => match &number.kind {
            Is::Int(n) => Some(*n),
            Is::Huge(..) => Some(40_000),
            _ => None,
        },
        None => None,
    }
}

/// The name of an aggregate of the module's own, by `format!`: nothing is claimed of it.
#[verus_verify(external_body)]
#[verus_spec]
fn agg_name(n: usize) -> String {
    format!("$agg.{n}")
}

#[verus_verify]
impl Lower<'_> {
    /// A field of `STATS` or `BY`: its name, value and condition; `None` where its name has a
    /// parameter.
    #[verus_spec(r =>
        ensures
            r is None <==> field.name is Parameter,
            r matches Some(a) ==> {
                &&& forall|t: Told| t.text == self.text@ ==> #[trigger] title(t, *field) == Some(a.name@)
                &&& *a.value == field.value
                &&& a.only is None <==> field.only is None
                &&& a.only matches Some(c) ==> field.only == Some(*c)
            },
    )]
    pub(super) fn asked<'e>(&self, field: &'e Field) -> Option<Asked<'e>> {
        let name = match &field.name {
            Title::Name(name) => name.clone(),
            Title::Text => self.of(field.at),
            Title::Parameter => return None,
        };
        Some(Asked {
            name,
            value: &field.value,
            only: field.only.as_ref(),
        })
    }

    /// A condition over the rows that a `STATS` reads.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
        ensures
            aggs_grow(*old(self), *final(self), 0),
            final(self).aggs->Some_0.made@ == old(self).aggs->Some_0.made@,
            exists|rows: Lower<'_>| #[trigger] of_rows(*old(self), rows)
                && (proved(*of) ==> truth_of(rows, r, *of, stands)),
    )]
    pub(super) fn condition_of_rows(&mut self, of: &Expr, stands: Stands) -> Predicate {
        proof_decl! { let ghost start = *self; }
        let taken = self.aggs.take();
        let mut aggs = match taken {
            Some(aggs) => *aggs,
            None => return self.condition(of, stands),
        };
        std::mem::swap(&mut self.env, &mut aggs.env);
        proof_decl! { let ghost rows = *self; }
        let r = self.condition(of, stands);
        std::mem::swap(&mut self.env, &mut aggs.env);
        self.aggs = Some(Box::new(aggs));
        proof! {
            assert(of_rows(start, rows));
            let a = start.aggs->Some_0.made@;
            assert(a.take(a.len() as int) =~= a);
        }
        r
    }

    /// An expression over the rows that a `STATS` reads.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
        ensures
            aggs_grow(*old(self), *final(self), 0),
            final(self).aggs->Some_0.made@ == old(self).aggs->Some_0.made@,
            exists|rows: Lower<'_>| #[trigger] of_rows(*old(self), rows)
                && (proved(*of) ==> gives_expr(rows, r, *of, stands)),
    )]
    fn value_of_rows(&mut self, of: &Expr, stands: Stands) -> Val {
        proof_decl! { let ghost start = *self; }
        let taken = self.aggs.take();
        let mut aggs = match taken {
            Some(aggs) => *aggs,
            None => return self.opaque(of),
        };
        std::mem::swap(&mut self.env, &mut aggs.env);
        proof_decl! { let ghost rows = *self; }
        let r = self.value(of, stands);
        std::mem::swap(&mut self.env, &mut aggs.env);
        self.aggs = Some(Box::new(aggs));
        proof! {
            assert(of_rows(start, rows));
            let a = start.aggs->Some_0.made@;
            assert(a.take(a.len() as int) =~= a);
        }
        r
    }

    /// One more aggregate, which nothing but the condition of its field restricts; the term
    /// that reads it.
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            of.formal() is Object,
        ensures
            aggs_grow(*old(self), *final(self), 1),
            column_in(r) == Some(name@),
            const_of(r) is None,
            ({
                let made = final(self).aggs->Some_0.made@.last().formal();
                &&& made is Object
                &&& get(made, "where"@) == match old(self).aggs->Some_0.only {
                    Some(p) => Some(p.formal()),
                    None => get(of.formal(), "where"@),
                }
                &&& forall|k: Text| k != "where"@ ==> #[trigger] get(made, k) == get(of.formal(), k)
            }),
    )]
    fn add(&mut self, name: &str, of: Aggregate) -> Term {
        proof_decl! { let ghost start = *self; }
        if let Some(mut aggs) = self.aggs.take() {
            let of = match &aggs.only {
                Some(only) => of.only(only.again()),
                None => of,
            };
            aggs.made.push(of);
            self.aggs = Some(aggs);
        }
        proof! {
            let a = start.aggs->Some_0.made@;
            let b = self.aggs->Some_0.made@;
            assert(b.take(a.len() as int) =~= a);
        }
        Term::field(name, None)
    }

    /// The number of the next name of the module's own.
    #[verus_spec(r =>
        ensures
            final(self).env == old(self).env,
            final(self).text == old(self).text,
            final(self).aggs == old(self).aggs,
            final(self).s == old(self).s,
    )]
    fn next_name(&mut self) -> String {
        self.named = self.named.wrapping_add(1);
        agg_name(self.named)
    }

    /// The precision of a `COUNT_DISTINCT`; none where the query writes no whole number.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            args@.len() > 0,
        ensures
            aggs_grow(*old(self), *final(self), 0),
            final(self).aggs->Some_0.made@ == old(self).aggs->Some_0.made@,
            args@.len() == 1 ==> r is Some,
            args@.len() == 2 && is_precision(args@[1]) ==> r is Some,
    )]
    fn precision_of(&mut self, args: &[Expr], stands: Stands) -> Option<i64> {
        if args.len() < 2 {
            proof! {
                let a = self.aggs->Some_0.made@;
                assert(a.take(a.len() as int) =~= a);
            }
            return Some(3000);
        }
        proof_decl! { let ghost start = *self; }
        let of = self.value_of_rows(&args[1], stands);
        proof! {
            if args@.len() == 2 && is_precision(args@[1]) {
                let cols = cols_of(start.aggs->Some_0.env);
                lemma_precision_typed(cols, args@[1]);
                assert(int_of(of) is Some);
            }
        }
        written_whole(&of)
    }

    /// A call of an aggregate function, beside the aggregates of its `STATS`.
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call| #![trigger is_ready(*old(self).aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && old(self).aggs is Some
                    && is_ready(*old(self).aggs->Some_0, c)
                    ==> adds_call(*old(self), *final(self), r, c, stands),
    )]
    pub(super) fn aggregated(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! {
            reveal_strlit("each");
            letters!["count" "min" "max" "sum" "avg" "distinct" "count_distinct" "name" "agg" "of" "elements" "at" "via" "written" "where" "skip_missing"
                "empty" "order" "estimate" "values" "set" "missing" "max"];
            assert("count"@.len() == 5 && "min"@.len() == 3 && "max"@.len() == 3);
            assert("min"@[1] == 'i' && "max"@[1] == 'a' && "sum"@[0] == 's' && "avg"@[0] == 'a');
            assert("set"@.len() == 3 && "set"@[1] == 'e' && "sum"@[1] == 'u' && "values"@.len() == 6);
            assert("distinct"@.len() == 8 && "count_distinct"@.len() == 14);
            assert("sum"@.len() == 3 && "avg"@.len() == 3 && "min"@[0] == 'm' && "max"@[0] == 'm');
        }
        let place = self.s.place(at);
        let counts = function == "count";
        if self.aggs.is_none() || args.len() > takes(function) {
            return self.otherwise(function, args, None, at, stands);
        }
        if args.is_empty() || matches!(args[0].says, Says::Star) {
            if !counts {
                return self.otherwise(function, args, None, at, stands);
            }
            let name = self.next_name();
            proof! { lemma_written(name@, Agg::Rows); }
            let of = Aggregate::new(&name, Agg::Rows).at(place, self.s.via());
            proof_decl! { let ghost made = of.formal(); }
            proof_decl! { let ghost middle = *self; }
            let term = self.add(&name, of);
            let r = Val::one(term, Ty::Long);
            proof! {
                assert forall|c: Call| #![trigger is_ready(*start.aggs->Some_0, c)]
                    c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                        && is_ready(*start.aggs->Some_0, c) implies adds_call(start, *self, r, c, stands) by {
                    assert(counts_rows(c));
                    let of = self.aggs->Some_0.made@.last().formal();
                    assert(is_plain(of, name@, "count"@, None));

                    assert(aggs_grow(start, *self, 1));
                }
            }
            return r;
        }
        let of = self.value_of_rows(&args[0], stands);
        proof_decl! {
            let ghost middle = *self;
            let ghost read_as = of;
            let ghost rows = choose|rows: Lower<'_>| #[trigger] of_rows(start, rows)
                && (proved(args@[0]) ==> gives_expr(rows, of, args@[0], stands));
        }
        // What an aggregate gives of a constant is not what it gives of a column, nor of an
        // expression that reads one and always has one value.
        let read = (args[0].has_name || !of.literal() || matches!(of.ty, Ty::Null))
            && !matches!(of.ty, Ty::Vector | Ty::Summary);
        let least = function == "min";
        let ranked = (least || function == "max") && matches!(self.rank(&of), Rank::Own);
        let sums = function == "sum";
        let means = function == "avg";
        let whole = matches!(of.ty, Ty::Int | Ty::Long);
        let added = (sums || means) && (whole || matches!(of.ty, Ty::Double | Ty::Unknown));
        let limit = if function == "count_distinct" {
            self.precision_of(args, stands)
        } else {
            None
        };
        let differ = limit.is_some();
        let set = function == "values";
        if !read || !(counts || ranked || added || differ || set) {
            return self.otherwise(function, args, Some(of), at, stands);
        }
        let ty = if counts || differ || sums && whole {
            Ty::Long
        } else if means {
            Ty::Double
        } else {
            of.ty
        };
        let term = of.term.again();
        let agg = if counts {
            Agg::Count(term)
        } else if differ {
            Agg::Distinct(term)
        } else if set {
            Agg::Set(term)
        } else if sums {
            Agg::Sum(term)
        } else if means {
            Agg::Avg(term)
        } else if least {
            Agg::Min(term)
        } else {
            Agg::Max(term)
        };
        let name = self.next_name();
        proof! { lemma_written(name@, agg); }
        let of = Aggregate::new(&name, agg).with("elements", "each");
        let of = of.at(place, self.s.via());
        let of = if differ {
            // `COUNT_DISTINCT` is an estimate past its precision, or 3,000 values.
            of.estimate(match limit {
                Some(n) => Some(("close_up_to", int(n))),
                None => None,
            })
        } else if set {
            of.with("empty", "missing")
        } else {
            of
        };
        proof_decl! { let ghost x = read_as.term.formal(); }
        let term = self.add(&name, of);
        let r = Val {
            term,
            ty,
            one: !set,
        };
        proof! {
            assert forall|c: Call| #![trigger is_ready(*start.aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                    && is_ready(*start.aggs->Some_0, c) implies adds_call(start, *self, r, c, stands) by {
                let of = self.aggs->Some_0.made@.last().formal();
                assert(!counts_rows(c));
                assert(reads_one(c));
                assert(proved(args@[0]) && args@[0].has_name);
                assert(is_plain(of, name@, word_of(c), Some(x)));
                assert(of_rows(start, rows) && gives_expr(rows, read_as, args@[0], stands));
                assert(middle.aggs->Some_0.made@ == start.aggs->Some_0.made@);
                assert(aggs_grow(start, *self, 1));
            }
            assert(start == *old(self));
        }
        r
    }

    /// What an aggregate that is not proved is ([`Lower::aggregated_so`], pending #5242).
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn otherwise(
        &mut self,
        function: &str,
        args: &[Expr],
        of: Option<Val>,
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        self.aggregated_so(function, args, of, at, stands)
    }
}

/// How many arguments of an aggregate its lowering reads. One that nothing reads is not
/// dropped: the call is a box.
#[verus_verify]
#[verus_spec(r =>
    ensures
        function@ == "count"@ || function@ == "min"@ || function@ == "max"@
            || function@ == "sum"@  || function@ == "avg"@
            || function@ == "count_distinct"@ || function@ == "values"@ ==> r >= 1,
        function@ == "count_distinct"@ ==> r == 2,
)]
fn takes(function: &str) -> usize {
    proof! { letters!["count" "min" "max" "sum" "avg" "count_distinct" "percentile" "weighted_avg" "first" "last" "top" "values"]; }
    if function == "count_distinct"
        || function == "percentile"
        || function == "weighted_avg"
        || function == "first"
        || function == "last"
    {
        2
    } else if function == "top" {
        3
    } else if function == "count"
        || function == "sum"
        || function == "avg"
        || function == "min"
        || function == "max"
        || function == "values"
        || function == "median"
        || function == "std_dev"
        || function == "variance"
        || function == "present"
        || function == "absent"
    {
        1
    } else {
        usize::MAX
    }
}

/// Whether a key is anything but a column under its own name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (column_in(key.term) != Some(doubled(name@))),
)]
pub(super) fn is_computed(name: &str, key: &Val) -> bool {
    let own = stored(name);
    match key.column() {
        Some(column) => column != own.as_str(),
        None => true,
    }
}

/// Whether an expression is a name or a constant that the query writes.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (of.says is Name || of.says is Number || of.says is Text || of.says is Bool
            || of.says is Null),
)]
pub(super) fn is_name_or_constant(of: &Expr) -> bool {
    matches!(
        of.says,
        Says::Name(_) | Says::Number(_) | Says::Text(_) | Says::Bool(_) | Says::Null
    )
}
