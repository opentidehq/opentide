//! The aggregates of a `STATS`: a call becomes one aggregate more of the stage's, and what
//! is read for it is the column that the aggregate gives.
//!
//! Verus: proved in #5242
//!
//! [`Lower::aggregated`] is proved for `COUNT()`, `COUNT(*)`, `COUNT(x)`, `MIN(x)`,
//! `MAX(x)`, `SUM(x)`, `AVG(x)`, `COUNT_DISTINCT(x)` and `VALUES(x)` of an expression that reads a
//! column, and `FIRST(x, y)` and `LAST(x, y)` of two columns ([`is_ready`]): the
//! aggregate it adds is read as the call's, with the argument and the condition of the query's.
//! A `MIN` or `MAX` of a type that only the mapping says adds two, and picks one where the
//! command's columns are written ([`is_open`]). Any other is asked of the engine with the values
//! of its arguments, also one of a constant that is computed, `MIN(ABS(5))`, which the engine
//! works out before it reads a row.
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_no_query;
#[cfg(verus_keep_ghost)]
use super::fits::{
    covered, fits, no_query, said_of, singles_hold, steady, steady_under, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Columns;
#[cfg(verus_keep_ghost)]
use super::stages::on;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Stats};
use opentide_esql::reading::{Expr, Field, Kind, Says, Title};
use opentide_mir::{Kind as Is, Value as Read, read_number};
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
use opentide_semantics::value::{Record, Text, Value, column, listed, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word as _;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::evaluated_proof::plain;
#[cfg(verus_keep_ghost)]
use super::expr::Aggs;
use super::expr::{Lower, Rank, Stands, uppercase};
#[cfg(verus_keep_ghost)]
use super::fits::{
    cols_of, column_in, const_of, extends, fits_64, gives_expr, int_of, keeps, mapping_of, proved,
    said_single, truth_of, typed, whole_literal,
};
#[cfg(verus_keep_ghost)]
use super::keyed_proof::own_key;
#[cfg(verus_keep_ghost)]
use super::meaning::type_of;
use super::same::lowered;
use super::sorted::end;
#[cfg(verus_keep_ghost)]
use super::staged::{How, is_read, singles};
#[cfg(verus_keep_ghost)]
use super::stages::{Told, asked, reads_only, title};
use super::stats_fixed::{fixed_column, fixed_of, is_fixed};
#[cfg(verus_keep_ghost)]
use super::stats_fixed::{fixed_value, fixes, is_fixed_val, lemma_fixed_flag, lemma_fixed_free};
#[cfg(verus_keep_ghost)]
use super::stats_proof::among;
#[cfg(verus_keep_ghost)]
use super::stats_proof::ends::{
    by_read, end_ok, ends, gives_one, is_last, lemma_ends_apart, named, stamped,
};
#[cfg(verus_keep_ghost)]
use super::stats_proof::tops::{is_top_of, top_count, top_falls, tops};
#[cfg(verus_keep_ghost)]
use super::stats_proof::{
    adds, agg_is, arg_ok, call_in, counts_rows, differs, field_ready, flags, gathers, given_type,
    is_precision, lemma_precision_typed, numbers_rows, only_of, only_ok, only_stands, order_name,
    p_of, percent_in, presence, ranks, reads_one, shown, sorts, splits, stats_ready, stats_row_ok,
    type_added, type_ranked, value_of, varies,
};
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_two_to;
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::{Ty, Val};
use crate::eql::value::decimal;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Order, Predicate, Term, Unknown, Why, int, under,
};
use crate::form::{Constant, Op};
#[cfg(verus_keep_ghost)]
use crate::made::constant_says;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, aggregate_says, lemma_aggregate_says, lemma_count, lemma_order,
    lemma_order_key, lemma_set, says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, put_in, says, says_term};
use crate::texts::number::double;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, may_be, only as exact};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::groups::each::{is_loose, is_ranked, pair_in, ranks_as, reads_as, sorts_itself};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives as term_gives, tells, worth};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_constant_worth, lemma_each, lemma_plain_gives, lemma_tests_tell, one_meets,
    plain as plain_test, tests, usual,
};
use crate::words::{Dir, Method, OfOne, Over, Place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_bool, lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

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
        &&& b.is_grouped == a.is_grouped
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
        &&& ranks(c) || tops(c) ==> type_ranked(type_of(cols, x))
        &&& adds(c) || varies(c) || splits(c) ==> type_added(type_of(cols, x))
        &&& named(c) ==> typed(cols, c.args@[1])
    }
}

/// Whether an aggregate reads all the rows it is said to read: an `EARLIEST` leaves a
/// condition of its field out, and a `PRESENT` with no key beside it may take a row that meets
/// one for a value. Each is a box beside a condition.
pub(super) open spec fn takes_all(rows: Aggs, c: Call) -> bool {
    stamped(c) || presence(c) && !rows.is_grouped ==> rows.only is None
}

/// Whether a term is the least, or the greatest, of what a value holds.
pub(super) open spec fn end_of(of: Val, r: Term, greatest: bool) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of.term, at, v) && (of.one ==> !(v is List)) && fits_64(listed(v).len() as int)
            ==> worth(w, r, at, own_key(v, greatest))
}

/// Whether a value is the column `@timestamp` of these rows, as the rows are ordered by it.
pub(super) open spec fn is_stamp(cols: super::meaning::Columns, v: Val) -> bool {
    &&& v.one == said_single(cols, "@timestamp"@)
    &&& forall|x: means::Term| #[trigger]
        says_term(v.term.formal(), x) ==> x == means::Term::Field(
            super::meaning::stored(cols, "@timestamp"@),
            None,
        )
}

/// Whether a value is what a call orders its rows by.
pub(super) open spec fn sorts_by(rows: Lower<'_>, v: Val, c: Call, stands: Stands) -> bool {
    if named(c) {
        gives_expr(rows, v, c.args@[1], stands)
    } else {
        is_stamp(cols_of(rows.env), v)
    }
}

/// Whether an order is that of one term, a row without a value of it at the end that is not
/// taken.
pub(super) open spec fn order_to(of: Order, by: Term, last: bool) -> bool {
    &&& of.0@.len() == 1 && of.0@[0].0 == by
    &&& of.0@[0].1.formal() == Dir::Asc.formal()
    &&& of.0@[0].2.formal() == if last {
        Place::First.formal()
    } else {
        Place::Last.formal()
    }
}

/// Whether an aggregate is written with the order of the second argument of a `FIRST` or a
/// `LAST`.
pub(super) open spec fn written_end(l: Lower<'_>, of: Written, c: Call, stands: Stands) -> bool {
    exists|rows: Lower<'_>, v: Val, by: Term, order: Order|
        of_rows(l, rows) && #[trigger] sorts_by(rows, v, c, stands) && #[trigger] end_of(
            v,
            by,
            is_last(c),
        ) && #[trigger] order_to(order, by, is_last(c)) && get(of, "order"@) == Some(order.formal())
}

/// Whether an aggregate is written as the list that a `TOP` stands for: in the order of its
/// own values, those that are missing last, and of no more than it takes.
pub(super) open spec fn written_top(of: Written, c: Call) -> bool {
    &&& get(of, "max"@) == Some(Written::Int(top_count(c)))
    &&& exists|order: Order| #[trigger]
        order_up(order, top_falls(c)) && get(of, "order"@) == Some(order.formal())
}

/// Whether an order is that of the values themselves.
pub(super) open spec fn order_up(order: Order, falls: bool) -> bool {
    &&& order.0@.len() == 1
    &&& forall|x: means::Term| #[trigger]
        says_term(order.0@[0].0.formal(), x) ==> x == means::Term::Element("value"@)
    &&& order.0@[0].1.formal() == (if falls {
        Dir::Desc
    } else {
        Dir::Asc
    }).formal()
    &&& order.0@[0].2.formal() == Place::Last.formal()
}

/// Whether the aggregate that is read goes by that order.
pub(super) open spec fn reads_end(
    l: Lower<'_>,
    a: means::Aggregate,
    c: Call,
    stands: Stands,
) -> bool {
    exists|rows: Lower<'_>, v: Val, by: Term|
        of_rows(l, rows) && #[trigger] sorts_by(rows, v, c, stands) && #[trigger] end_of(
            v,
            by,
            is_last(c),
        ) && says_term(by.formal(), a.order->Some_0->Set_0[0].by)
}

/// Whether a call is a `MIN`, a `MAX` or a `TOP` of a type that only the mapping says, over these
/// rows.
pub(super) open spec fn is_open(rows: Aggs, c: Call) -> bool {
    &&& reads_one(c) && sorts(c)
    &&& typed(cols_of(rows.env), c.args@[0]) && type_of(cols_of(rows.env), c.args@[0]) is Unknown
}

/// The open value that such a call depends on.
pub(super) open spec fn open_id(rows: Aggs, c: Call) -> Option<Text> {
    if is_open(rows, c) {
        Some(order_name(cols_of(rows.env), c.args@[0]))
    } else {
        None
    }
}

/// The name that an aggregate is written under.
pub(super) open spec fn name_in(of: Written) -> Option<Text> {
    match get(of, "name"@) {
        Some(Written::Str(name)) => Some(name),
        _ => None,
    }
}

/// Whether each of some aggregates has a name of the module's own, and no two have one.
pub(super) open spec fn names_apart(made: Seq<Aggregate>) -> bool {
    &&& forall|a: int|
        #![trigger made[a]]
        0 <= a < made.len() ==> (name_in(made[a].formal()) matches Some(name) && own(name)
            && "$agg."@.is_prefix_of(name))
    &&& forall|a: int, b: int|
        0 <= a < b < made.len() ==> name_in((#[trigger] made[a]).formal()) != name_in(
            (#[trigger] made[b]).formal(),
        )
}

/// Whether a term is read as the column of this name, or as one of two terms, of which it
/// is the first, where this names what is open; of a `PRESENT` and an `ABSENT`, as the
/// comparison of the column with 0.
pub(super) open spec fn takes_name(of: Written, c: Call, name: Text, id: Option<Text>) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(of, x) ==> if flags(c) {
            is_flag(x, c, name)
        } else {
            ||| x == means::Term::Field(name, None)
            ||| x matches means::Term::Open(o) && {
                &&& id == Some(o.id)
                &&& o.candidates matches Some(xs) && xs.len() == 2 && xs[0] == means::Term::Field(
                    name,
                    None,
                )
            }
        }
}

/// Whether a term says of a count what the call does.
pub(super) open spec fn is_flag(x: means::Term, c: Call, name: Text) -> bool {
    forall|w: World, at: Scope, n: int|
        column(Value::Map(at.row), name) == Value::Int(n) ==> #[trigger] term_gives(
            w,
            x,
            at,
            one(shown(c, Value::Int(n))),
        )
}

/// Whether an aggregate is written as the list of the values of a term.
pub(super) open spec fn is_list(of: Written, x: Written) -> bool {
    &&& get(of, "agg"@) == Some(Written::Str("list"@))
    &&& get(of, "of"@) == Some(x)
    &&& get(of, "skip_missing"@) is None && get(of, "order"@) is None
}

/// Whether an aggregate collects the values that a call reads.
pub(super) open spec fn written_list(
    l: Lower<'_>,
    of: Written,
    only: Option<Predicate>,
    c: Call,
    stands: Stands,
) -> bool {
    &&& get(of, "where"@) == match only {
        Some(p) => Some(p.formal()),
        None => None,
    }
    &&& exists|rows: Lower<'_>, v: Val|
        of_rows(l, rows) && #[trigger] is_list(of, v.term.formal()) && #[trigger] gives_expr(
            rows,
            v,
            c.args@[0],
            stands,
        )
}

/// What [`Lower::aggregated`] does for any aggregate that is proved, of a type that only the
/// mapping says too: the call's aggregate, and there the values for the engine beside it.
pub(super) open spec fn adds_wide(
    before: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    c: Call,
    stands: Stands,
) -> bool {
    let rows = before.aggs->Some_0;
    let n = rows.made@.len() as int;
    let made = after.aggs->Some_0.made@;
    &&& aggs_grow(
        before,
        after,
        if is_open(*rows, c) {
            2
        } else {
            1
        },
    )
    &&& r.one == gives_one(cols_of(rows.env), c)
    &&& r.ty == given_type(cols_of(rows.env), c)
    &&& names_apart(rows.made@) ==> names_apart(made)
    &&& flags(c) ==> column_in(r.term) is None
    &&& exists|name: Text| #[trigger]
        written_call(before, made[n].formal(), name, rows.only, c, stands) && takes_name(
            r.term.formal(),
            c,
            name,
            open_id(*rows, c),
        )
    &&& is_open(*rows, c) ==> written_list(before, made[n + 1].formal(), rows.only, c, stands)
}

/// The `p` of a `MEDIAN` or a `PERCENTILE` as it is written.
pub(super) open spec fn written_p(c: Call) -> Written {
    written_percent(p_of(c))
}

/// A number from 0 to 100 as it is written.
pub(super) open spec fn written_percent(of: Value) -> Written {
    match of {
        Value::Real(bits) => Written::Real(bits),
        p => Written::Int(p->Int_0),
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
            &&& a.name == name && agg_is(c, a) && (is_loose(a) || ends(c) || tops(c))
            &&& ends(c) ==> reads_end(l, a, c, stands)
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
    &&& r.one == gives_one(cols_of(before.aggs->Some_0.env), c) && const_of(r.term) is None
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
    } else if tops(c) {
        "list"@
    } else if flags(c) {
        "count"@
    } else if c.name@ == "earliest"@ {
        "first"@
    } else if c.name@ == "latest"@ {
        "last"@
    } else if super::stats_proof::weighed(c) {
        "avg"@
    } else if c.name@ == "std_dev"@ {
        "stdev"@
    } else if c.name@ == "median"@ {
        "percentile"@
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
    &&& if word == "first"@ || word == "last"@ {
        &&& get(of, "elements"@) is None && get(of, "order"@) is Some
        &&& get(of, "skip_missing"@) == Some(Written::Bool(false))
    } else {
        &&& x is Some ==> get(of, "elements"@) is Some
        &&& get(of, "skip_missing"@) is None && (get(of, "order"@) is None || word == "list"@)
    }
    &&& get(of, "empty"@) == (if word == "set"@ || word == "list"@ {
        Some(Written::Str("missing"@))
    } else {
        None
    }) && (get(of, "max"@) is None || word == "list"@) && (word != "distinct"@ && word
        != "percentile"@ ==> get(of, "estimate"@) is None)
    &&& word == "percentile"@ ==> {
        &&& get(of, "method"@) == Some(Method::Linear.formal())
        &&& get(of, "estimate"@) == Some(Written::Object(Seq::empty()))
    }
    &&& word == "variance"@ || word == "stdev"@ ==> {
        &&& get(of, "over"@) == Some(Over::Population.formal())
        &&& get(of, "one"@) == Some(OfOne::Zero.formal())
    }
}

/// What an aggregate is written with, of those that are proved.
pub(super) proof fn lemma_written(name: Text, of: Agg)
    requires
        of is Rows || of is Count || of is Min || of is Max || of is Sum || of is Avg
            || of is Distinct || of is Set || of is List || of is Variance || of is Stdev
            || of is Percentile,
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
                | Agg::Set(x)
                | Agg::List(x)
                | Agg::Variance(x, _, _)
                | Agg::Stdev(x, _, _)
                | Agg::Percentile(x, _, _) => Some(x.formal()),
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
                            } else if of is List {
                                "list"@
                            } else if of is Variance {
                                "variance"@
                            } else if of is Stdev {
                                "stdev"@
                            } else if of is Percentile {
                                "percentile"@
                            } else {
                                "count"@
                            },
                        ),
                    )
                } else if k == "of"@ {
                    x
                } else if of is Percentile && k == "p"@ {
                    Some(
                        match of {
                            Agg::Percentile(_, p, _) => opentide_mir::json(p),
                            _ => arbitrary(),
                        },
                    )
                } else if of is Percentile && k == "method"@ {
                    Some(
                        match of {
                            Agg::Percentile(_, _, method) => method.formal(),
                            _ => arbitrary(),
                        },
                    )
                } else if of is Stdev && k == "over"@ {
                    Some(
                        match of {
                            Agg::Stdev(_, over, _) => over.formal(),
                            _ => arbitrary(),
                        },
                    )
                } else if of is Stdev && k == "one"@ {
                    Some(
                        match of {
                            Agg::Stdev(_, _, one) => one.formal(),
                            _ => arbitrary(),
                        },
                    )
                } else if of is Variance && k == "over"@ {
                    Some(
                        match of {
                            Agg::Variance(_, over, _) => over.formal(),
                            _ => arbitrary(),
                        },
                    )
                } else if of is Variance && k == "one"@ {
                    Some(
                        match of {
                            Agg::Variance(_, _, one) => one.formal(),
                            _ => arbitrary(),
                        },
                    )
                } else {
                    None
                }
        }),
{
    letters!["name" "agg" "of" "over" "one" "stdev" "variance" "p" "method" "percentile"];
    assert("p"@.len() == 1 && "method"@.len() == 6 && "p"@[0] == 'p');
    assert("stdev"@.len() == 5 && "variance"@.len() == 8 && "stdev"@[0] == 's');
    assert("over"@.len() == 4 && "over"@[0] == 'o' && "one"@.len() == 3 && "name"@[0] == 'n');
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
    } else if of is Variance || of is Stdev || of is Percentile {
        assert(all.len() == 5 && all[2].0 == "of"@);
        assert(of is Percentile ==> all[3].0 == "p"@ && all[4].0 == "method"@);
        assert(!(of is Percentile) ==> all[3].0 == "over"@ && all[4].0 == "one"@);
        assert(all.drop_last() =~= seq![all[0], all[1], all[2], all[3]]);
        assert(all.drop_last().drop_last() =~= seq![all[0], all[1], all[2]]);
        assert(all.drop_last().drop_last().drop_last() =~= two);
    } else {
        assert(all.len() == 3 && all[2].0 == "of"@);
        assert(all.drop_last() =~= two);
    }
}

/// What a `first` and a `last` are written with.
proof fn lemma_written_end(name: Text, of: Agg)
    requires
        of is First || of is Last,
    ensures
        ({
            let j = aggregate_json(name, of);
            let (x, order) = match of {
                Agg::First(x, order) | Agg::Last(x, order) => (x.formal(), order.formal()),
                _ => arbitrary(),
            };
            &&& j is Object
            &&& forall|k: Text| #[trigger]
                get(j, k) == if k == "name"@ {
                    Some(Written::Str(name))
                } else if k == "agg"@ {
                    Some(
                        Written::Str(
                            if of is First {
                                "first"@
                            } else {
                                "last"@
                            },
                        ),
                    )
                } else if k == "of"@ {
                    Some(x)
                } else if k == "order"@ {
                    Some(order)
                } else {
                    None
                }
        }),
{
    letters!["name" "agg" "of" "order"];
    assert("name"@.len() == 4 && "agg"@.len() == 3 && "of"@.len() == 2 && "order"@.len() == 5);
    reveal_with_fuel(member, 6);
    let all = aggregate_json(name, of)->Object_0;
    assert(all.len() == 4);
    assert(all[0] == ("name"@, Written::Str(name)));
    assert(all[1].0 == "agg"@ && all[2].0 == "of"@ && all[3].0 == "order"@);
    assert(all.drop_last() =~= seq![all[0], all[1], all[2]]);
    assert(all.drop_last().drop_last() =~= seq![all[0], all[1]]);
    assert(all.drop_last().drop_last().drop_last() =~= seq![all[0]]);
    assert(all.drop_last().drop_last().drop_last().drop_last() =~= Seq::<(Text, Written)>::empty());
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
    &&& ends(c) ==> written_end(l, of, c, stands)
    &&& tops(c) ==> written_top(of, c)
    &&& splits(c) ==> get(of, "p"@) == Some(written_p(c))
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
        is_ready(*l.aggs->Some_0, c) || is_open(*l.aggs->Some_0, c),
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
    letters!["name" "agg" "of" "elements" "where" "skip_missing" "empty" "order" "max" "estimate" "p" "method"];
    assert("p"@.len() == 1 && "name"@.len() == 4 && "method"@.len() == 6 && "method"@[0] == 'm');
    if !counts_rows(c) {
        let (rows, v) = choose|rows: Lower<'_>, v: Val|
            of_rows(l, rows) && #[trigger] is_plain(of, name, word_of(c), Some(v.term.formal()))
                && #[trigger] gives_expr(rows, v, c.args@[0], stands);
        assert(is_plain(r, other, word_of(c), Some(v.term.formal())));
    }
    if ends(c) {
        let (rows, v, by, order) = choose|rows: Lower<'_>, v: Val, by: Term, order: Order|
            of_rows(l, rows) && #[trigger] sorts_by(rows, v, c, stands) && #[trigger] end_of(
                v,
                by,
                is_last(c),
            ) && #[trigger] order_to(order, by, is_last(c)) && get(of, "order"@) == Some(
                order.formal(),
            );
        assert(get(r, "order"@) == get(of, "order"@));
        assert(written_end(l, r, c, stands));
    }
    if tops(c) {
        let order = choose|order: Order| #[trigger]
            order_up(order, top_falls(c)) && get(of, "order"@) == Some(order.formal());
        assert(get(r, "order"@) == get(of, "order"@) && get(r, "max"@) == get(of, "max"@));
        assert(written_top(r, c));
    }
}

/// An option that is false is read as that.
proof fn lemma_no_skip()
    ensures
        opentide_semantics::form::option::<bool>(Written::Bool(false)) == Some(
            means::Choice::Set(false),
        ),
{
    letters!["open"];
    let b = false;
    let j = Written::Bool(b);
    assert(opentide_semantics::json::value_of(j) == Value::Bool(b));
    assert(b.word() == Value::Bool(b));
    let w = choose|w: bool| #[trigger] w.word() == opentide_semantics::json::value_of(j);
    assert(w.word() == Value::Bool(w));
    assert(opentide_semantics::form::word_of::<bool>(j) == Some(b));
    assert(!opentide_semantics::canonical::has_key(j, "open"@));
    reveal(opentide_semantics::form::choice);
}

/// The order that such an aggregate is read with.
#[verifier::spinoff_prover]
proof fn lemma_end_says(l: Lower<'_>, of: Written, a: means::Aggregate, c: Call, stands: Stands)
    requires
        ends(c),
        written_end(l, of, c, stands),
        aggregate_says(of, a),
        a.agg is First || a.agg is Last,
        a.agg is Last <==> is_last(c),
        a.of is Some,
        get(of, "elements"@) is None,
        get(of, "estimate"@) is None,
        get(of, "skip_missing"@) == Some(Written::Bool(false)),
    ensures
        is_ranked(a),
        reads_end(l, a, c, stands),
{
    hide(gives_expr);
    hide(end_of);
    letters!["order" "elements" "estimate" "skip_missing"];
    let (rows, v, by, order) = choose|rows: Lower<'_>, v: Val, by: Term, order: Order|
        of_rows(l, rows) && #[trigger] sorts_by(rows, v, c, stands) && #[trigger] end_of(
            v,
            by,
            is_last(c),
        ) && #[trigger] order_to(order, by, is_last(c)) && get(of, "order"@) == Some(
            order.formal(),
        );
    lemma_order(order, a.order->Some_0);
    let keys = a.order->Some_0->Set_0;
    lemma_order_key(order.0@[0], keys[0]);
    lemma_set::<Dir>(Dir::Asc, keys[0].dir);
    lemma_set::<Place>(
        if is_last(c) {
            Place::First
        } else {
            Place::Last
        },
        keys[0].missing,
    );
    lemma_no_skip();
    assert(says_term(by.formal(), keys[0].by));
}

/// The order and the length that such a list is read with.
#[verifier::spinoff_prover]
proof fn lemma_top_says(of: Written, a: means::Aggregate, c: Call)
    requires
        tops(c),
        written_top(of, c),
        aggregate_says(of, a),
        a.agg is List,
        a.of is Some,
        a.each,
        get(of, "estimate"@) is None,
    ensures
        is_top_of(c, a),
{
    letters!["order" "max" "estimate"];
    let order = choose|order: Order| #[trigger]
        order_up(order, top_falls(c)) && get(of, "order"@) == Some(order.formal());
    lemma_order(order, a.order->Some_0);
    let keys = a.order->Some_0->Set_0;
    lemma_order_key(order.0@[0], keys[0]);
    lemma_set::<Dir>(
        if top_falls(c) {
            Dir::Desc
        } else {
            Dir::Asc
        },
        keys[0].dir,
    );
    lemma_set::<Place>(Place::Last, keys[0].missing);
    let n = top_count(c) as u32;
    assert(n.formal() == Written::Int(n as int));
    lemma_count(n, a.max->Some_0);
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
        is_ready(*before.aggs->Some_0, c) || is_open(*before.aggs->Some_0, c),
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
        ends(c) ==> written_end(before, of, c, stands),
        tops(c) ==> written_top(of, c),
        splits(c) ==> get(of, "p"@) == Some(written_p(c)),
        get(of, "where"@) == match only {
            Some(p) => Some(p.formal()),
            None => None,
        },
    ensures
        reads_call(before, of, name, only, c, stands),
{
    lemma_ends_apart(c);
    Over::Population.lemma_reads();
    OfOne::Zero.lemma_reads();
    Method::Linear.lemma_reads();
    letters!["p" "method" "median" "percentile"];
    assert("median"@.len() == 6 && "median"@[0] == 'm' && "median"@[1] == 'e' && "percentile"@.len()
        == 10 && "percentile"@[0] == 'p' && "p"@.len() == 1);
    letters!["count" "min" "max" "distinct" "sum" "avg" "count_distinct" "values" "set" "missing"
        "first" "last" "variance" "stdev" "std_dev" "over" "one" "list"];
    assert("list"@.len() == 4 && "list"@[1] == 'i' && "last"@[1] == 'a' && "list"@[0] == 'l');
    assert("stdev"@.len() == 5 && "stdev"@[0] == 's' && "std_dev"@.len() == 7 && "stdev"@[1] == 't'
        && "set"@[1] == 'e' && "count"@[0] == 'c');
    assert("variance"@[0] == 'v' && "variance"@.len() == 8 && "variance"@[1] == 'a' && "values"@[1]
        == 'a' && "variance"@[2] == 'r' && "values"@[2] == 'l');
    assert("first"@[0] == 'f' && "last"@[0] == 'l' && "first"@.len() == 5 && "last"@.len() == 4
        && "count"@[0] == 'c' && "distinct"@[0] == 'd' && "set"@[0] == 's');
    assert("count_distinct"@.len() == 14 && "count"@.len() == 5 && "min"@.len() == 3 && "max"@.len()
        == 3 && "distinct"@.len() == 8 && "set"@.len() == 3 && "set"@[1] == 'e' && "sum"@[1] == 'u'
        && "values"@.len() == 6);
    assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[0] == 'm' && "max"@[0] == 'm' && "min"@[1]
        == 'i' && "max"@[1] == 'a');
    assert forall|a: means::Aggregate| #[trigger] says_aggregate(of, a) implies {
        &&& a.name == name && agg_is(c, a) && (is_loose(a) || ends(c) || tops(c))
        &&& ends(c) ==> reads_end(before, a, c, stands)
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
        if ends(c) {
            lemma_end_says(before, of, a, c, stands);
        }
        if tops(c) {
            lemma_top_says(of, a, c);
        }
        assert(agg_is(c, a));
        assert(is_loose(a) || ends(c) || tops(c));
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
    is_filter: bool,
    h: How,
    w: World,
    x: means::Predicate,
    here: Scope,
)
    requires
        is_read(h, w),
        l.aggs is None,
        h.t.text == l.text@,
        truth_of(l, p, of, only_stands(is_filter)),
        !(of.says is Star || of.says is Options),
        says(p.formal(), x),
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
        covered(asked(h.t, cols_of(l.env), here.row), is_filter, of),
        steady_under(asked(h.t, cols_of(l.env), here.row), only_stands(is_filter), of),
        no_query(of),
    ensures
        tells(w, x, here, reads_only(asked(h.t, cols_of(l.env), here.row), is_filter, of)),
{
    let q = asked(h.t, cols_of(l.env), here.row);
    assert(fits(l, q, w, here));
    lemma_no_query(w, of);
    let truth = said_of(q, of, only_stands(is_filter));
    assert(stays_truth(w, p, here, truth));
    assert(elsewhere(here, here));
    assert(may_be(w, p, here, exact(truth)));
    assert(comes_to(w, x, here, exact(truth)));
    reveal(tells);
    reveal(comes_to);
    assert forall|there: Scope| alike(there, here) implies (pred(w, x, there) matches Ok(u) && (
    u is True <==> reads_only(q, is_filter, of))) by {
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
    is_filter: bool,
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
        truth_of(l, p, of, only_stands(is_filter)),
        !(of.says is Star || of.says is Options),
        says(p.formal(), x),
        singles(h.t, cols_of(l.env), rows),
        forall|k: int|
            0 <= k < rows.len() ==> {
                let q = asked(h.t, cols_of(l.env), (#[trigger] rows[k]).row);
                &&& covered(q, is_filter, of) && steady_under(q, only_stands(is_filter), of)
                &&& no_query(of)
            },
    ensures
        forall|here: Scope|
            #![trigger within(here, at)]
            within(here, at) && among(rows)(here.row) ==> tells(
                w,
                x,
                here,
                reads_only(asked(h.t, cols_of(l.env), here.row), is_filter, of),
            ),
{
    hide(covered);
    hide(steady_under);
    hide(is_read);
    hide(truth_of);
    hide(reads_only);
    hide(singles_hold);
    assert forall|here: Scope|
        #![trigger within(here, at)]
        within(here, at) && among(rows)(here.row) implies tells(
        w,
        x,
        here,
        reads_only(asked(h.t, cols_of(l.env), here.row), is_filter, of),
    ) by {
        let k = choose|k: int| 0 <= k < rows.len() && (#[trigger] rows[k]).row == here.row;
        assert(singles_hold(asked(h.t, cols_of(l.env), rows[k].row)));
        lemma_tells_here(l, p, of, is_filter, h, w, x, here);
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
                        covered(q, f.is_filter, of) && steady_under(q, only_stands(f.is_filter), of)
                            && no_query(of)
                    }
            }
        }),
{
    hide(covered);
    hide(steady);
    hide(steady_under);
    hide(reads_only);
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
        &&& f.only matches Some(c) ==> only_ok(t, cols, stats, rows, f.is_filter, c, rows[k].row)
    } by {
        assert(stats_row_ok(t, cols, stats, rows, rows[k].row));
    }
}

/// What a `FIRST` or a `LAST` orders a row by is worth what the meaning has of it.
proof fn lemma_end_here(
    l: Lower<'_>,
    v: Val,
    by: Term,
    of: Expr,
    last: bool,
    h: How,
    w: World,
    here: Scope,
)
    requires
        is_read(h, w),
        l.aggs is None,
        h.t.text == l.text@,
        gives_expr(l, v, of, plain()),
        of.says is Name,
        end_of(v, by, last),
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
        covered(asked(h.t, cols_of(l.env), here.row), false, of),
        steady(asked(h.t, cols_of(l.env), here.row), plain(), of),
        fits_64(listed(on(h.t, cols_of(l.env), here.row, of)).len() as int),
    ensures
        worth(w, by, here, own_key(on(h.t, cols_of(l.env), here.row, of), last)),
{
    let q = asked(h.t, cols_of(l.env), here.row);
    assert(fits(l, q, w, here));
    assert(stays_worth(w, v.term, here, super::meaning::value(q, of)));
    assert(elsewhere(here, here));
    assert(worth(w, v.term, here, super::meaning::value(q, of)));
}

/// The same of `@timestamp`.
proof fn lemma_stamp_here(l: Lower<'_>, v: Val, by: Term, last: bool, h: How, w: World, here: Scope)
    requires
        h.t.text == l.text@,
        is_stamp(cols_of(l.env), v),
        end_of(v, by, last),
        singles_hold(asked(h.t, cols_of(l.env), here.row)),
        ({
            let b = value_at(here.row, super::meaning::stored(cols_of(l.env), "@timestamp"@));
            &&& one(
                column(Value::Map(here.row), super::meaning::stored(cols_of(l.env), "@timestamp"@)),
            ) == b
            &&& fits_64(listed(b).len() as int)
        }),
    ensures
        worth(
            w,
            by,
            here,
            own_key(
                value_at(here.row, super::meaning::stored(cols_of(l.env), "@timestamp"@)),
                last,
            ),
        ),
{
    let cols = cols_of(l.env);
    let name = super::meaning::stored(cols, "@timestamp"@);
    let b = value_at(here.row, name);
    let q = asked(h.t, cols, here.row);
    assert(super::meaning::read(q, "@timestamp"@) == b);
    assert forall|x: means::Term| #[trigger] says_term(v.term.formal(), x) implies term_gives(
        w,
        x,
        here,
        b,
    ) by {
        crate::told::lemma_plain_gives(w, x, here, b);
    }
    assert(worth(w, v.term, here, b));
}

/// What the order of a `FIRST` or a `LAST` reads of each row.
#[verifier::spinoff_prover]
proof fn lemma_end_reads(
    l: Lower<'_>,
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
        ends(call_in(stats.gives@[i].value)),
        reads_end(l, a, call_in(stats.gives@[i].value), plain()),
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
        ranks_as(
            w,
            a,
            at,
            value_of(h.t, cols_of(l.aggs->Some_0.env), call_in(stats.gives@[i].value))->Some_0,
            among(rows),
        ),
{
    hide(is_read);
    hide(gives_expr);
    hide(end_of);
    hide(covered);
    hide(steady);
    hide(singles_hold);
    hide(own_key);
    hide(super::meaning::value);
    let cols = cols_of(l.aggs->Some_0.env);
    let c = call_in(stats.gives@[i].value);
    let last = is_last(c);
    lemma_ends_apart(c);
    let value = value_of(h.t, cols, c)->Some_0;
    let (under, v, by) = choose|under: Lower<'_>, v: Val, by: Term|
        of_rows(l, under) && #[trigger] sorts_by(under, v, c, plain()) && #[trigger] end_of(
            v,
            by,
            last,
        ) && says_term(by.formal(), a.order->Some_0->Set_0[0].by);
    let x = a.order->Some_0->Set_0[0].by;
    assert forall|here: Scope, e: Value|
        #![trigger here.element(0, "value"@, e)]
        within(here, at) && among(rows)(here.row) implies term_gives(
        w,
        x,
        here.element(0, "value"@, e),
        pair_in(value(here.row)).1,
    ) by {
        let k = choose|k: int| 0 <= k < rows.len() && (#[trigger] rows[k]).row == here.row;
        assert(singles_hold(asked(h.t, cols, rows[k].row)));
        assert(stats_row_ok(h.t, cols, stats, rows, rows[k].row));
        assert(arg_ok(h.t, cols, stats, rows, c, rows[k].row));
        assert(end_ok(h.t, cols, stats, rows, c, rows[k].row));
        let there = here.element(0, "value"@, e);
        assert(there.row == rows[k].row);
        if named(c) {
            lemma_end_here(under, v, by, c.args@[1], last, h, w, there);
        } else {
            lemma_stamp_here(under, v, by, last, h, w, there);
        }
        assert(pair_in(value(here.row)).1 == own_key(by_read(h.t, cols, c, here.row), last));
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
            of_rows(l, under) && truth_of(
                under,
                p,
                stats.gives@[i].only->Some_0,
                only_stands(stats.gives@[i].is_filter),
            ),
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
    hide(reads_only);
    hide(singles_hold);
    let cols = cols_of(l.aggs->Some_0.env);
    let f = stats.gives@[i];
    let c = call_in(f.value);
    lemma_field_rows(h.t, cols, stats, i, rows);
    lemma_ends_apart(c);
    if ends(c) {
        lemma_end_reads(l, stats, i, a, h, w, at, rows);
    }
    if tops(c) {
        assert(sorts_itself(w, a, at)) by {
            assert forall|here: Scope, j: nat, x: Value|
                #![trigger here.element(j, "value"@, x)]
                within(here, at) implies term_gives(
                w,
                a.order->Some_0->Set_0[0].by,
                here.element(j, "value"@, x),
                x,
            ) by {
                lemma_plain_gives(
                    w,
                    means::Term::Element("value"@),
                    here.element(j, "value"@, x),
                    x,
                );
            }
        }
    }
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
            of_rows(l, under) && truth_of(under, p, f.only->Some_0, only_stands(f.is_filter));
        lemma_reads_only(
            under,
            p,
            f.only->Some_0,
            f.is_filter,
            h,
            w,
            a.condition->Some_0,
            at,
            rows,
        );
    }
}

/// What such an aggregate is read as.
proof fn lemma_list_says(of: Written, x: Written, only: Option<Predicate>, a: means::Aggregate)
    requires
        is_list(of, x),
        says_aggregate(of, a),
        get(of, "where"@) == match only {
            Some(p) => Some(p.formal()),
            None => None,
        },
    ensures
        crate::told::groups::each::beside::is_of_group(a),
        is_loose(a),
        a.of matches Some(v) && says_term(x, v),
        match only {
            Some(p) => a.condition matches Some(v) && says(p.formal(), v),
            None => a.condition is None,
        },
{
    letters!["count" "min" "max" "list" "first" "last" "any"];
    assert("list"@.len() == 4 && "list"@[1] == 'i' && "last"@[1] == 'a');
    lemma_aggregate_says(of, a);
    reveal(opentide_semantics::form::agg);
}

/// The aggregate that collects the values of a field for the engine reads them as the
/// meaning does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_list_reads(
    l: Lower<'_>,
    of: Written,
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
        sorts(call_in(stats.gives@[i].value)),
        written_list(l, of, only, call_in(stats.gives@[i].value), plain()),
        says_aggregate(of, a),
        only is None <==> stats.gives@[i].only is None,
        only matches Some(p) ==> exists|under: Lower<'_>| #[trigger]
            of_rows(l, under) && truth_of(
                under,
                p,
                stats.gives@[i].only->Some_0,
                only_stands(stats.gives@[i].is_filter),
            ),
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
        crate::told::groups::each::beside::is_of_group(a),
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
    hide(reads_only);
    hide(singles_hold);
    letters!["count" "min" "max"];
    assert("count"@[0] == 'c' && "min"@[0] == 'm' && "max"@[0] == 'm');
    let cols = cols_of(l.aggs->Some_0.env);
    let f = stats.gives@[i];
    let c = call_in(f.value);
    assert(!counts_rows(c));
    lemma_field_rows(h.t, cols, stats, i, rows);
    let (under, v) = choose|under: Lower<'_>, v: Val|
        of_rows(l, under) && #[trigger] is_list(of, v.term.formal()) && #[trigger] gives_expr(
            under,
            v,
            c.args@[0],
            plain(),
        );
    lemma_list_says(of, v.term.formal(), only, a);
    let x = a.of->Some_0;
    assert(says_term(v.term.formal(), x));
    lemma_reads_value(under, v, c.args@[0], h, w, x, at, rows);
    if let Some(p) = only {
        let below = choose|below: Lower<'_>| #[trigger]
            of_rows(l, below) && truth_of(below, p, f.only->Some_0, only_stands(f.is_filter));
        lemma_reads_only(
            below,
            p,
            f.only->Some_0,
            f.is_filter,
            h,
            w,
            a.condition->Some_0,
            at,
            rows,
        );
    }
}

/// One aggregate for a call is what [`adds_wide`] says too.
proof fn lemma_call_wide(before: Lower<'_>, after: Lower<'_>, r: Val, c: Call, stands: Stands)
    requires
        adds_call(before, after, r, c, stands),
        !is_open(*before.aggs->Some_0, c),
        !flags(c),
        names_apart(before.aggs->Some_0.made@) ==> names_apart(after.aggs->Some_0.made@),
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> x == means::Term::Field(
                column_in(r.term)->Some_0,
                None,
            ),
    ensures
        adds_wide(before, after, r, c, stands),
{
    let name = column_in(r.term)->Some_0;
    let made = after.aggs->Some_0.made@;
    let n = before.aggs->Some_0.made@.len() as int;
    assert(made.last() == made[n]);
    assert(written_call(before, made[n].formal(), name, before.aggs->Some_0.only, c, stands));
    assert(takes_name(r.term.formal(), c, name, open_id(*before.aggs->Some_0, c)));
}

/// An order over the rows of one lowering is one over those of another with the same.
pub(super) proof fn lemma_end_rows(a: Lower<'_>, b: Lower<'_>, of: Written, c: Call, stands: Stands)
    requires
        written_end(a, of, c, stands),
        forall|rows: Lower<'_>| #[trigger] of_rows(a, rows) ==> of_rows(b, rows),
    ensures
        written_end(b, of, c, stands),
{
    let (rows, v, by, order) = choose|rows: Lower<'_>, v: Val, by: Term, order: Order|
        of_rows(a, rows) && #[trigger] sorts_by(rows, v, c, stands) && #[trigger] end_of(
            v,
            by,
            is_last(c),
        ) && #[trigger] order_to(order, by, is_last(c)) && get(of, "order"@) == Some(
            order.formal(),
        );
    assert(of_rows(b, rows));
}

/// What is added after a step that adds none is added to what was before it.
proof fn lemma_wide_from(
    start: Lower<'_>,
    middle: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    c: Call,
    stands: Stands,
)
    requires
        start.aggs is Some,
        aggs_grow(start, middle, 0),
        middle.aggs->Some_0.made@ == start.aggs->Some_0.made@,
        adds_wide(middle, after, r, c, stands),
    ensures
        adds_wide(start, after, r, c, stands),
{
    assert forall|rows: Lower<'_>| #[trigger] of_rows(middle, rows) == of_rows(start, rows) by {}
    let n = start.aggs->Some_0.made@.len() as int;
    let made = after.aggs->Some_0.made@;
    let only = start.aggs->Some_0.only;
    let name = choose|name: Text| #[trigger]
        written_call(middle, made[n].formal(), name, only, c, stands) && takes_name(
            r.term.formal(),
            c,
            name,
            open_id(*start.aggs->Some_0, c),
        );
    if !counts_rows(c) {
        let (rows, v) = choose|rows: Lower<'_>, v: Val|
            of_rows(middle, rows) && #[trigger] is_plain(
                made[n].formal(),
                name,
                word_of(c),
                Some(v.term.formal()),
            ) && #[trigger] gives_expr(rows, v, c.args@[0], stands);
        assert(of_rows(middle, rows) == of_rows(start, rows));
    }
    if ends(c) {
        lemma_end_rows(middle, start, made[n].formal(), c, stands);
    }
    assert(written_call(start, made[n].formal(), name, only, c, stands));
    if is_open(*start.aggs->Some_0, c) {
        let (rows, v) = choose|rows: Lower<'_>, v: Val|
            of_rows(middle, rows) && #[trigger] is_list(made[n + 1].formal(), v.term.formal())
                && #[trigger] gives_expr(rows, v, c.args@[0], stands);
        assert(of_rows(middle, rows) == of_rows(start, rows));
        assert(written_list(start, made[n + 1].formal(), only, c, stands));
    }
}

/// The same of [`adds_call`].
proof fn lemma_call_from(
    start: Lower<'_>,
    middle: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    c: Call,
    stands: Stands,
)
    requires
        start.aggs is Some,
        !counts_rows(c),
        aggs_grow(start, middle, 0),
        middle.aggs->Some_0.made@ == start.aggs->Some_0.made@,
        adds_call(middle, after, r, c, stands),
    ensures
        adds_call(start, after, r, c, stands),
{
    assert forall|rows: Lower<'_>| #[trigger] of_rows(middle, rows) == of_rows(start, rows) by {}
    lemma_ends_apart(c);
    let of = after.aggs->Some_0.made@.last().formal();
    let name = column_in(r.term)->Some_0;
    let (rows, v) = choose|rows: Lower<'_>, v: Val|
        of_rows(middle, rows) && #[trigger] is_plain(of, name, word_of(c), Some(v.term.formal()))
            && #[trigger] gives_expr(rows, v, c.args@[0], stands);
    assert(of_rows(middle, rows) == of_rows(start, rows));
    if ends(c) {
        lemma_end_rows(middle, start, of, c, stands);
    }
    assert(written_call(start, of, name, start.aggs->Some_0.only, c, stands));
}

/// One more aggregate of a name that none has.
proof fn lemma_apart_more(before: Seq<Aggregate>, after: Seq<Aggregate>, name: Text)
    requires
        after.len() == before.len() + 1,
        after.take(before.len() as int) == before,
        name_in(after.last().formal()) == Some(name),
        own(name),
        "$agg."@.is_prefix_of(name),
        forall|k: int|
            0 <= k < before.len() ==> name_in((#[trigger] before[k]).formal()) != Some(name),
    ensures
        names_apart(before) ==> names_apart(after),
{
    assert forall|a: int| 0 <= a < before.len() implies after[a] == #[trigger] before[a] by {
        assert(after.take(before.len() as int)[a] == after[a]);
    }
    if names_apart(before) {
        assert forall|a: int| 0 <= a < after.len() implies (name_in(
            (#[trigger] after[a]).formal(),
        ) matches Some(n) && own(n) && "$agg."@.is_prefix_of(n)) by {
            if a < before.len() {
                assert(after[a] == before[a]);
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < after.len() implies name_in(
            (#[trigger] after[a]).formal(),
        ) != name_in((#[trigger] after[b]).formal()) by {
            assert(after[a] == before[a]);
            if b < before.len() {
                assert(after[b] == before[b]);
            }
        }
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

/// The `p` of a `PERCENTILE`; none where the query writes no number from 0 to 100.
#[verus_verify]
#[verus_spec(r =>
    ensures
        percent_in(*of) matches Some(p) ==> (r matches Some(k) && k.says().0 == written_percent(p)),
        percent_in(*of) is None ==> r is None,
)]
pub(super) fn percent_of(of: &Expr) -> Option<Constant> {
    let number = match &of.says {
        Says::Number(s) => read_number(s),
        _ => None,
    };
    match number {
        Some(Read::Int(n @ 0..=100)) => Some(Constant::Int(n)),
        Some(Read::Real(bits)) if bits <= 0x4059_0000_0000_0000 => {
            Some(Constant::Real(double(bits)))
        }
        _ => None,
    }
}

/// How many values a `TOP` takes, and whether it takes the greatest; none where the query
/// does not write both, or writes an argument more.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "the number is one from 1 to `u32::MAX`"
)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        forall|c: Call| #[trigger] tops(c) && c.args@ == args@
            ==> (r matches Some(all) && all.0 as int == top_count(c) && all.1 == top_falls(c)),
)]
fn top_args(args: &[Expr]) -> Option<(u32, bool)> {
    proof! {
        reveal_strlit("asc");
        reveal_strlit("desc");
    }
    if args.len() < 2 || args.len() > 3 {
        return None;
    }
    let number = match &args[1].says {
        Says::Number(s) => read_number(s),
        _ => None,
    };
    let count = match number {
        Some(Read::Int(n @ 1..=4_294_967_295)) => n as u32,
        _ => return None,
    };
    if args.len() == 2 {
        return Some((count, false));
    }
    let Says::Text(Some(order)) = &args[2].says else {
        return None;
    };
    let order = lowered(order);
    if order.as_str() == "desc" {
        Some((count, true))
    } else if order.as_str() == "asc" {
        Some((count, false))
    } else {
        None
    }
}

/// The name of an aggregate: it is one of the module's own, and no column of another has it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        own(r@),
        "$agg."@.is_prefix_of(r@),
)]
fn agg_name(n: usize) -> String {
    let mut name = String::new();
    name.push_str("$agg.");
    decimal(n as u64, &mut name);
    proof! {
        let head = "$agg."@;
        assert(name@.take(head.len() as int) =~= head);
        reveal_strlit("$agg.");
        assert(name@[0] == head[0] && name@[1] == head[1]);
    }
    name
}

#[cfg(verus_keep_ghost)]
verus! {

/// Each item of a constant list, and each step of a constant chain, is a constant.
proof fn lemma_folded_item(of: Expr, i: int)
    ensures
        super::stages::is_folded(of) ==> match of.says {
            Says::List(items) => 0 <= i < items@.len() ==> super::stages::is_folded(items@[i].1),
            Says::Chain(_, rest) => 0 <= i < rest@.len() ==> super::stages::is_folded(rest@[i].1),
            _ => true,
        },
{
    match of.says {
        Says::List(items) => {
            let it = items@[i];
        },
        Says::Chain(first, rest) => {
            let it = rest@[i];
        },
        _ => {},
    }
}

/// Whether a term written so says of a count what the call does.
pub(super) open spec fn says_flag(of: Written, c: Call, name: Text) -> bool {
    forall|x: means::Term| #[trigger] says_term(of, x) ==> is_flag(x, c, name)
}

/// A count compared with 0 says what a `PRESENT`, or an `ABSENT`, of the values does.
proof fn lemma_flag(p: means::Predicate, count: Term, op: Op, zero: Seq<Term>, c: Call, name: Text)
    requires
        tests(p, count, op, zero),
        presence(c),
        c.name@ == "present"@ ==> op == Op::Gt,
        c.name@ == "absent"@ ==> op == Op::Eq(None),
        zero.len() == 1,
        forall|x: means::Term| #[trigger]
            says_term(zero[0].formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Int(0).says(),
                v,
            )),
        forall|x: means::Term| #[trigger]
            says_term(count.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        is_flag(means::Term::Bool(Box::new(p)), c, name),
{
    letters!["present" "absent"];
    assert("present"@.len() == 7 && "absent"@.len() == 6);
    let x = means::Term::Bool(Box::new(p));
    assert forall|w: World, at: Scope, n: int|
        column(Value::Map(at.row), name) == Value::Int(n) implies #[trigger] term_gives(
        w,
        x,
        at,
        one(shown(c, Value::Int(n))),
    ) by {
        let (v, values) = (Value::Int(n), seq![Value::Int(0)]);
        assert(one(v) == v);
        assert(worth(w, count, at, v)) by {
            assert forall|y: means::Term| #[trigger]
                says_term(count.formal(), y) implies term_gives(w, y, at, v) by {
                lemma_plain_gives(w, y, at, v);
            }
        }
        lemma_constant_worth(w, Constant::Int(0), zero[0], at);
        lemma_tests_tell(w, p, count, op, zero, at, v, values);
        let t = p->Test_0;
        let case = taken(w.env, t.case);
        lemma_two_to(1074);
        let unit = two_to(1074) as int;
        assert((n * unit > 0 * unit) == (n > 0)) by (nonlinear_arith)
            requires
                unit > 0,
        ;
        assert((n * unit == 0 * unit) == (n == 0)) by (nonlinear_arith)
            requires
                unit > 0,
        ;
        let same = plain_test(t.op, case);
        let holds = if c.name@ == "present"@ {
            n > 0
        } else {
            n == 0
        };
        assert(listed(v) =~= seq![v]);
        assert(compare(w.env, w.module.tokenizers, same, v, Value::Int(0)) is True == holds);
        assert(one_meets(w.env, w.module.tokenizers, t.op, case, v, values) == holds) by {
            if holds {
                assert(compare(
                    w.env,
                    w.module.tokenizers,
                    same,
                    listed(one(v))[0],
                    values[0],
                ) is True);
            }
        }
        lemma_two_valued(w, t, at, v, values, holds);
        assert(shown(c, v) == Value::Bool(holds));
    }
}

/// A usual test that tells one of two is worth it.
#[verifier::spinoff_prover]
proof fn lemma_two_valued(
    w: World,
    t: means::Test,
    at: Scope,
    v: Value,
    values: Seq<Value>,
    holds: bool,
)
    requires
        usual(t),
        values.len() == 1,
        !(values[0] is List),
        t.values.len() == 1,
        term_gives(w, t.test, at, v),
        term_gives(w, t.values[0], at, values[0]),
        tells(w, means::Predicate::Test(t), at, holds),
    ensures
        term_gives(
            w,
            means::Term::Bool(Box::new(means::Predicate::Test(t))),
            at,
            Value::Bool(holds),
        ),
{
    reveal(tells);
    reveal(term_gives);
    let p = means::Predicate::Test(t);
    let x = means::Term::Bool(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == Value::Bool(holds)) by {
        lemma_bool(w, Box::new(p), here);
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        assert(alike(here.part(1).part(0nat), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(1, f);
        assert(f(0) is Ok);
        reveal(test);
    }
}

/// Whether a function and its arguments are those of a `FIRST` or a `LAST` of a column by a
/// column, or of an `EARLIEST` or a `LATEST` of a column.
pub(super) open spec fn is_taking(function: Seq<char>, args: Seq<Expr>) -> bool {
    &&& args.len() > 0
    &&& args[0].says matches Says::Name(Some(_))
    &&& (function == "first"@ || function == "last"@) ==> args.len() == 2 && (
    args[1].says matches Says::Name(Some(_)))
    &&& !(function == "first"@ || function == "last"@) ==> (function == "earliest"@ || function
        == "latest"@) && args.len() == 1
}

} // verus!

/// Whether a call takes the value of one row.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == is_taking(function@, args@),
)]
fn is_end_call(function: &str, args: &[Expr]) -> bool {
    (function == "first" || function == "last")
        && args.len() == 2
        && matches!(args[0].says, Says::Name(Some(_)))
        && matches!(args[1].says, Says::Name(Some(_)))
        || (function == "earliest" || function == "latest")
            && args.len() == 1
            && matches!(args[0].says, Says::Name(Some(_)))
}

/// `true` where the count is above 0, for a `PRESENT`, and where it is 0, for an `ABSENT`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        column_in(r) is None,
        const_of(r) is None,
        forall|c: Call, name: Text| #![trigger says_flag(r.formal(), c, name)]
            presence(c) && (c.name@ == "present"@) == present
                && (forall|x: means::Term| #[trigger] says_term(count.formal(), x)
                    ==> x == means::Term::Field(name, None))
                ==> says_flag(r.formal(), c, name),
)]
fn flag_of(present: bool, count: Term) -> Term {
    let op = if present { Op::Gt } else { Op::Eq(None) };
    let zero = vec![Term::constant(Constant::Int(0))];
    proof_decl! { let ghost (counted, against) = (count, zero@); }
    let of = crate::index::test(count, op, zero);
    proof_decl! { let ghost written = of.formal(); }
    let r = Term::bool(of);
    proof! {
        assert forall|c: Call, name: Text| #![trigger says_flag(r.formal(), c, name)]
            presence(c) && (c.name@ == "present"@) == present
                && (forall|x: means::Term| #[trigger] says_term(counted.formal(), x)
                    ==> x == means::Term::Field(name, None))
                implies says_flag(r.formal(), c, name) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies is_flag(x, c, name) by {
                let p = x->Bool_0;
                assert(says(written, *p));
                lemma_flag(*p, counted, op, against, c, name);
            }
        }
    }
    r
}

/// Whether one of some aggregates has this name.
#[expect(clippy::collapsible_if, reason = "the form that the proof reads")]
#[verus_verify]
#[verus_spec(r =>
    ensures
        !r ==> forall|k: int| 0 <= k < made@.len()
            ==> name_in((#[trigger] made@[k]).formal()) != Some(name@),
)]
fn is_taken(made: &[Aggregate], name: &str) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= made@.len(),
            forall|n: int| 0 <= n < k ==> name_in((#[trigger] made@[n]).formal()) != Some(name@),
        decreases made@.len() - k,
    ))]
    while k < made.len() {
        if let Some(of) = under(made[k].draft(), "name") {
            if let Is::Str(own) = &of.kind {
                if own.as_str() == name {
                    return true;
                }
            }
        }
        k += 1;
    }
    false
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
            forall|x: means::Term| #[trigger] says_term(r.formal(), x)
                ==> x == means::Term::Field(name@, None),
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

    /// The next name of the module's own, which no aggregate so far has.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            final(self).env == old(self).env,
            final(self).text == old(self).text,
            final(self).aggs == old(self).aggs,
            final(self).s == old(self).s,
            final(self).names == old(self).names,
            own(r@),
            "$agg."@.is_prefix_of(r@),
            old(self).aggs matches Some(a) ==> forall|k: int| 0 <= k < a.made@.len()
                ==> name_in((#[trigger] a.made@[k]).formal()) != Some(r@),
    )]
    fn next_name(&mut self) -> String {
        proof_decl! { let ghost start = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.env == start.env,
                self.text == start.text,
                self.aggs == start.aggs,
                self.s == start.s,
                self.names == start.names,
        ))]
        loop {
            self.named = self.named.wrapping_add(1);
            let name = agg_name(self.named);
            let taken = match &self.aggs {
                Some(aggs) => is_taken(&aggs.made, &name),
                None => false,
            };
            if !taken {
                return name;
            }
        }
    }

    /// `MIN` or `MAX` of a value whose type only the mapping says: the extreme by the values'
    /// own order, or what the engine says of all of them, where it is an address or a version.
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            function@ == "min"@ || function@ == "max"@,
            of.ty is Unknown,
            why.name() == mapping_of(of),
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call, rows: Lower<'_>| #![trigger is_open(*old(self).aggs->Some_0, c), of_rows(*old(self), rows)]
                c.name@ == function@ && c.args@.len() == 1 && is_open(*old(self).aggs->Some_0, c)
                    && of_rows(*old(self), rows) && gives_expr(rows, of, c.args@[0], stands)
                    ==> adds_wide(*old(self), *final(self), r, c, stands),
    )]
    fn extreme_of(
        &mut self,
        function: &str,
        of: Val,
        why: &Unknown,
        at: ByteSpan,
        outer: ByteSpan,
        stands: Stands,
    ) -> Val {
        let _ = stands;
        proof_decl! {
            let ghost start = *self;
            let ghost read_as = of;
        }
        proof! {
            reveal_strlit("each");
            letters!["count" "min" "max" "distinct" "values" "set" "missing" "list" "name" "agg" "of" "elements" "at"
                "via" "written" "where" "skip_missing" "empty" "order" "estimate" "max" "count_distinct"];
            assert("count"@.len() == 5 && "min"@.len() == 3 && "max"@.len() == 3 && "values"@.len() == 6);
            assert("min"@[1] == 'i' && "max"@[1] == 'a' && "set"@[0] == 's' && "count_distinct"@.len() == 14);
        }
        let least = function == "min";
        let agg = if least {
            Agg::Min(of.term.again())
        } else {
            Agg::Max(of.term.again())
        };
        let name = self.next_name();
        proof! { lemma_written(name@, agg); }
        let one = Aggregate::new(&name, agg)
            .with("elements", "each")
            .at(self.s.place(at), self.s.via());
        let own_one = self.add(&name, one);
        proof_decl! { let ghost first = *self; }
        let all = self.next_name();
        let listed = Agg::List(of.term);
        proof! { lemma_written(all@, listed); }
        let list = Aggregate::new(&all, listed)
            .with("elements", "each")
            .at(self.s.place(outer), &[]);
        let values = self.add(&all, list);
        let asked = Boxed::new(
            if least { "MIN" } else { "MAX" },
            Why::Unsupported,
            vec![Argument::Of(values)],
        );
        let r = Val {
            term: Term::open(why, own_one, Term::boxed(asked)),
            ty: Ty::Unknown,
            one: true,
        };
        proof! {
            let (a, b, d) = (start.aggs->Some_0.made@, first.aggs->Some_0.made@, self.aggs->Some_0.made@);
            let n = a.len() as int;
            assert(d.take(n) =~= a) by {
                assert(d.take(b.len() as int).take(n) =~= d.take(n));
            }
            assert(d[n] == b[n]) by {
                assert(d.take(b.len() as int)[n] == d[n]);
            }
            assert(b.last() == b[n] && d.last() == d[n + 1]);
            lemma_apart_more(a, b, name@);
            lemma_apart_more(b, d, all@);
            let x = read_as.term.formal();
            assert forall|c: Call, rows: Lower<'_>| #![trigger is_open(*start.aggs->Some_0, c), of_rows(start, rows)]
                c.name@ == function@ && c.args@.len() == 1 && is_open(*start.aggs->Some_0, c)
                    && of_rows(start, rows) && gives_expr(rows, read_as, c.args@[0], stands)
                    implies adds_wide(start, *self, r, c, stands) by {
                assert(!counts_rows(c) && !gathers(c) && word_of(c) == function@);
                assert(is_plain(d[n].formal(), name@, word_of(c), Some(x)));
                assert(written_call(start, d[n].formal(), name@, start.aggs->Some_0.only, c, stands));
                assert(is_list(d[n + 1].formal(), x));
                assert(of_rows(start, rows) && gives_expr(rows, read_as, c.args@[0], stands));
                assert(written_list(start, d[n + 1].formal(), start.aggs->Some_0.only, c, stands));
                assert(rows.aggs is None && typed(cols_of(rows.env), c.args@[0]));
                assert(why.name() == order_name(cols_of(rows.env), c.args@[0]));
                assert(takes_name(r.term.formal(), c, name@, open_id(*start.aggs->Some_0, c)));
                assert(aggs_grow(start, *self, 2));
            }
        }
        r
    }

    /// `FIRST` or `LAST` of a column by a column, and `EARLIEST` or `LATEST` of one, which
    /// have no `by`: the value of the row with the least, or the greatest, of the other, or of
    /// `@timestamp`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            by is Some ==> (function@ == "first"@ || function@ == "last"@) && by->0.says is Name,
            by is None ==> function@ == "earliest"@ || function@ == "latest"@,
        ensures
            keeps(*old(self), *final(self)),
            old(self).aggs is Some ==> final(self).aggs is Some,
            names_apart(old(self).aggs->Some_0.made@) ==> names_apart(final(self).aggs->Some_0.made@),
            forall|x: means::Term| #[trigger] says_term(r.term.formal(), x)
                ==> x == means::Term::Field(column_in(r.term)->Some_0, None),
            forall|c: Call, rows: Lower<'_>| #![trigger is_ready(*old(self).aggs->Some_0, c), of_rows(*old(self), rows)]
                c.name@ == function@ && ends(c)
                    && (match by { Some(by) => c.args@.len() == 2 && c.args@[1] == *by, None => stamped(c) })
                    && of.one == super::meaning::single(cols_of(old(self).aggs->Some_0.env), c.args@[0])
                    && of.ty == type_of(cols_of(old(self).aggs->Some_0.env), c.args@[0])
                    && is_ready(*old(self).aggs->Some_0, c) && of_rows(*old(self), rows)
                    && gives_expr(rows, of, c.args@[0], stands)
                    ==> adds_call(*old(self), *final(self), r, c, stands),
    )]
    fn end_of_rows(
        &mut self,
        function: &str,
        of: Val,
        by: Option<&Expr>,
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        proof_decl! {
            let ghost start = *self;
            let ghost read_as = of;
        }
        proof! {
            letters!["first" "last" "earliest" "latest" "name" "agg" "of" "elements" "at" "via" "written" "where" "skip_missing" "empty"
                "order" "estimate" "max" "set" "distinct" "count_distinct" "values"];
            assert("first"@.len() == 5 && "last"@.len() == 4 && "set"@.len() == 3 && "values"@.len() == 6);
            assert("distinct"@.len() == 8 && "count_distinct"@.len() == 14);
            assert("earliest"@.len() == 8 && "latest"@.len() == 6 && "first"@[0] == 'f' && "last"@[0] == 'l'
                && "latest"@[2] == 't' && "earliest"@[0] == 'e' && "values"@[2] == 'l');
        }
        let place = self.s.place(at);
        let newest = function == "last" || function == "latest";
        let sorts = match by {
            Some(by) => self.value_of_rows(by, stands),
            None => self.stamp(),
        };
        proof_decl! {
            let ghost middle = *self;
            let ghost sorted_as = sorts;
            let ghost under = choose|rows: Lower<'_>| #[trigger] of_rows(start, rows)
                && (by matches Some(by) ==> proved(*by) ==> gives_expr(rows, sorts, *by, stands));
        }
        // A row without `by` is read only where no row has one: it stands at the end that is
        // not taken.
        let key = end(sorts, newest);
        proof_decl! { let ghost key_as = key; }
        let missing = if newest { Place::First } else { Place::Last };
        let order = Order(vec![(key, Choice::of(Dir::Asc), Choice::of(missing))]);
        proof_decl! { let ghost order_as = order; }
        proof! {
            assert(end_of(sorted_as, key_as, newest));
            assert(order_to(order_as, key_as, newest));
        }
        let (ty, one) = (of.ty, of.one);
        let agg = if newest {
            Agg::Last(of.term, Choice::of(order))
        } else {
            Agg::First(of.term, Choice::of(order))
        };
        let name = self.next_name();
        proof! { lemma_written_end(name@, agg); }
        let made = Aggregate::new(&name, agg)
            .at(place, self.s.via())
            .with("skip_missing", false);
        let term = self.add(&name, made);
        let r = Val { term, ty, one };
        proof! {
            let (a, b) = (start.aggs->Some_0.made@, self.aggs->Some_0.made@);
            assert(middle.aggs->Some_0.made@ == a);
            lemma_apart_more(a, b, name@);
            let x = read_as.term.formal();
            assert forall|c: Call, rows: Lower<'_>| #![trigger is_ready(*start.aggs->Some_0, c), of_rows(start, rows)]
                c.name@ == function@ && ends(c)
                    && (match by { Some(by) => c.args@.len() == 2 && c.args@[1] == *by, None => stamped(c) })
                    && of.one == super::meaning::single(cols_of(start.aggs->Some_0.env), c.args@[0])
                    && of.ty == type_of(cols_of(start.aggs->Some_0.env), c.args@[0])
                    && is_ready(*start.aggs->Some_0, c) && of_rows(start, rows)
                    && gives_expr(rows, read_as, c.args@[0], stands)
                    implies adds_call(start, *self, r, c, stands) by {
                lemma_ends_apart(c);
                let of = b.last().formal();
                assert(reads_one(c));
                assert(newest == is_last(c));
                assert(get(of, "order"@) == Some(order_as.formal()));
                let sorted_over = if by is Some { under } else { rows };
                assert(of_rows(start, sorted_over) && sorts_by(sorted_over, sorted_as, c, stands)) by {
                    if let Some(by) = by {
                        assert(proved(*by));
                    }
                }
                assert(written_end(start, of, c, stands));
                assert(word_of(c) == if newest { "last"@ } else { "first"@ });
                assert(is_plain(of, name@, word_of(c), Some(x)));
                assert(written_call(start, of, name@, start.aggs->Some_0.only, c, stands));
                assert(aggs_grow(start, *self, 1));
            }
        }
        r
    }

    /// The column `@timestamp` of the rows.
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
        ensures
            *final(self) == *old(self),
            is_stamp(cols_of(old(self).aggs->Some_0.env), r),
    )]
    fn stamp(&mut self) -> Val {
        proof! { reveal_strlit("@timestamp"); }
        let column = match &self.aggs {
            Some(stage) => stage.env.column("@timestamp"),
            None => self.env.column("@timestamp"),
        };
        Val {
            term: Term::field(&column.stored, None),
            ty: column.ty,
            one: column.one,
        }
    }

    /// `TOP`: the first values of the rows in the order of the values themselves.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
        ensures
            keeps(*old(self), *final(self)),
            old(self).aggs is Some ==> final(self).aggs is Some,
            names_apart(old(self).aggs->Some_0.made@) ==> names_apart(final(self).aggs->Some_0.made@),
            forall|x: means::Term| #[trigger] says_term(r.term.formal(), x)
                ==> x == means::Term::Field(column_in(r.term)->Some_0, None),
            forall|c: Call, rows: Lower<'_>| #![trigger is_ready(*old(self).aggs->Some_0, c), of_rows(*old(self), rows)]
                tops(c) && count as int == top_count(c) && falls == top_falls(c)
                    && of.ty == type_of(cols_of(old(self).aggs->Some_0.env), c.args@[0])
                    && is_ready(*old(self).aggs->Some_0, c) && of_rows(*old(self), rows)
                    && gives_expr(rows, *of, c.args@[0], stands)
                    ==> adds_call(*old(self), *final(self), r, c, stands),
            forall|c: Call, rows: Lower<'_>| #![trigger is_open(*old(self).aggs->Some_0, c), of_rows(*old(self), rows)]
                tops(c) && count as int == top_count(c) && falls == top_falls(c)
                    && of.ty == type_of(cols_of(old(self).aggs->Some_0.env), c.args@[0])
                    && is_open(*old(self).aggs->Some_0, c) && of_rows(*old(self), rows)
                    && gives_expr(rows, *of, c.args@[0], stands)
                    ==> adds_call(*old(self), *final(self), r, c, stands),
    )]
    fn top_of_rows(
        &mut self,
        of: &Val,
        count: u32,
        falls: bool,
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        let _ = stands;
        proof_decl! {
            let ghost start = *self;
            let ghost read_as = *of;
        }
        proof! {
            reveal_strlit("each");
            letters!["name" "agg" "of" "elements" "at" "via" "written" "where" "skip_missing" "empty" "missing" "value"
                "order" "estimate" "max" "set" "list" "distinct" "percentile" "variance" "stdev" "first" "last"];
            assert("list"@.len() == 4 && "list"@[1] == 'i' && "last"@[1] == 'a' && "set"@.len() == 3 && "first"@.len() == 5
                && "distinct"@.len() == 8 && "percentile"@.len() == 10 && "variance"@.len() == 8 && "stdev"@.len() == 5);
        }
        let place = self.s.place(at);
        let dir = if falls { Dir::Desc } else { Dir::Asc };
        let order = Order(vec![(
            Term::element("value"),
            Choice::of(dir),
            Choice::of(Place::Last),
        )]);
        proof_decl! { let ghost order_as = order; }
        proof! { assert(order_up(order_as, falls)); }
        let ty = of.ty;
        let agg = Agg::List(of.term.again());
        let name = self.next_name();
        proof! { lemma_written(name@, agg); }
        let made = Aggregate::new(&name, agg)
            .with("elements", "each")
            .at(place, self.s.via())
            .with("max", count)
            .with("order", order)
            .with("empty", "missing");
        let term = self.add(&name, made);
        let r = Val {
            term,
            ty,
            one: count == 1,
        };
        proof! {
            let (a, b) = (start.aggs->Some_0.made@, self.aggs->Some_0.made@);
            lemma_apart_more(a, b, name@);
            let x = read_as.term.formal();
            assert forall|c: Call, rows: Lower<'_>|
                #![trigger is_ready(*start.aggs->Some_0, c), of_rows(start, rows)]
                #![trigger is_open(*start.aggs->Some_0, c), of_rows(start, rows)]
                tops(c) && count as int == top_count(c) && falls == top_falls(c)
                    && of.ty == type_of(cols_of(start.aggs->Some_0.env), c.args@[0])
                    && (is_ready(*start.aggs->Some_0, c) || is_open(*start.aggs->Some_0, c))
                    && of_rows(start, rows)
                    && gives_expr(rows, read_as, c.args@[0], stands)
                    implies adds_call(start, *self, r, c, stands) by {
                lemma_ends_apart(c);
                let of = b.last().formal();
                assert(get(of, "order"@) == Some(order_as.formal()));
                assert(get(of, "max"@) == Some(Written::Int(count as int)));
                assert(written_top(of, c));
                assert(word_of(c) == "list"@);
                assert(is_plain(of, name@, word_of(c), Some(x)));
                assert(written_call(start, of, name@, start.aggs->Some_0.only, c, stands));
                assert(aggs_grow(start, *self, 1));
            }
        }
        r
    }

    /// A `TOP` of a value whose type only the mapping says: the first by the values' own order,
    /// or what the engine says of all of them, where it is an address or a version.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            of.ty is Unknown,
            why.name() == mapping_of(of),
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call, rows: Lower<'_>| #![trigger is_open(*old(self).aggs->Some_0, c), of_rows(*old(self), rows)]
                tops(c) && count as int == top_count(c) && falls == top_falls(c)
                    && is_open(*old(self).aggs->Some_0, c)
                    && of_rows(*old(self), rows) && gives_expr(rows, of, c.args@[0], stands)
                    ==> adds_wide(*old(self), *final(self), r, c, stands),
    )]
    fn top_open(
        &mut self,
        of: Val,
        (count, falls): (u32, bool),
        why: &Unknown,
        at: ByteSpan,
        outer: ByteSpan,
        stands: Stands,
    ) -> Val {
        proof_decl! {
            let ghost start = *self;
            let ghost read_as = of;
        }
        proof! {
            reveal_strlit("each");
            letters!["count" "min" "max" "distinct" "values" "set" "missing" "list" "name" "agg" "of" "elements" "at"
                "via" "written" "where" "skip_missing" "empty" "order" "estimate" "max" "count_distinct"];
        }
        let own = self.top_of_rows(&of, count, falls, at, stands);
        proof_decl! { let ghost first = *self; }
        let all = self.next_name();
        let listed = Agg::List(of.term);
        proof! { lemma_written(all@, listed); }
        let list = Aggregate::new(&all, listed)
            .with("elements", "each")
            .at(self.s.place(outer), &[]);
        let values = self.add(&all, list);
        let order = if falls { "desc" } else { "asc" };
        let asked = Boxed::new(
            "TOP",
            Why::Unsupported,
            vec![
                Argument::Of(values),
                Argument::Of(Term::constant(Constant::Int(i64::from(count)))),
                Argument::Of(Term::text(order)),
            ],
        );
        let r = Val {
            term: Term::open(why, own.term, Term::boxed(asked)),
            ty: Ty::Unknown,
            one: own.one,
        };
        proof! {
            let (a, b, d) = (start.aggs->Some_0.made@, first.aggs->Some_0.made@, self.aggs->Some_0.made@);
            let n = a.len() as int;
            lemma_apart_more(b, d, all@);
            let x = read_as.term.formal();
            assert forall|c: Call, rows: Lower<'_>| #![trigger is_open(*start.aggs->Some_0, c), of_rows(start, rows)]
                tops(c) && count as int == top_count(c) && falls == top_falls(c)
                    && is_open(*start.aggs->Some_0, c)
                    && of_rows(start, rows) && gives_expr(rows, read_as, c.args@[0], stands)
                    implies adds_wide(start, *self, r, c, stands) by {
                lemma_ends_apart(c);
                assert(adds_call(start, first, own, c, stands));
                let name = column_in(own.term)->Some_0;
                assert(d.take(n) =~= a) by {
                    assert(d.take(b.len() as int).take(n) =~= d.take(n));
                }
                assert(d[n] == b[n]) by {
                    assert(d.take(b.len() as int)[n] == d[n]);
                }
                assert(b.last() == b[n] && d.last() == d[n + 1]);
                assert(written_call(start, d[n].formal(), name, start.aggs->Some_0.only, c, stands));
                assert(is_list(d[n + 1].formal(), x));
                assert(written_list(start, d[n + 1].formal(), start.aggs->Some_0.only, c, stands));
                assert(rows.aggs is None && typed(cols_of(rows.env), c.args@[0]));
                assert(why.name() == order_name(cols_of(rows.env), c.args@[0]));
                assert(takes_name(r.term.formal(), c, name, open_id(*start.aggs->Some_0, c)));
                assert(aggs_grow(start, *self, 2));
            }
        }
        r
    }

    /// `MIN`, `MAX` or `TOP` of a value whose type only the mapping says.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            args@.len() > 0,
            function@ == "min"@ || function@ == "max"@ || function@ == "top"@,
            of.ty is Unknown,
            why.name() == mapping_of(of),
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call, rows: Lower<'_>| #![trigger is_open(*old(self).aggs->Some_0, c), of_rows(*old(self), rows)]
                c.name@ == function@ && c.args@ == args@ && is_open(*old(self).aggs->Some_0, c)
                    && of_rows(*old(self), rows) && gives_expr(rows, of, c.args@[0], stands)
                    ==> adds_wide(*old(self), *final(self), r, c, stands),
    )]
    fn sorted_open(
        &mut self,
        function: &str,
        args: &[Expr],
        of: Val,
        why: &Unknown,
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        proof! {
            letters!["min" "max" "top"];
            assert("min"@[0] == 'm' && "max"@[0] == 'm' && "top"@[0] == 't');
        }
        if function != "top" {
            return self.extreme_of(function, of, why, at, args[0].outer, stands);
        }
        match top_args(args) {
            Some(taken) => self.top_open(of, taken, why, at, args[0].outer, stands),
            None => self.otherwise(function, args, stands),
        }
    }

    /// The same for the arguments of the call, and the value of the first.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            is_taking(function@, args@),
            function@ == "earliest"@ || function@ == "latest"@ ==> old(self).aggs->Some_0.only is None,
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call, rows: Lower<'_>| #![trigger is_ready(*old(self).aggs->Some_0, c), of_rows(*old(self), rows)]
                c.name@ == function@ && c.args@ == args@ && is_ready(*old(self).aggs->Some_0, c)
                    && of_rows(*old(self), rows) && gives_expr(rows, of, c.args@[0], stands)
                    ==> adds_call(*old(self), *final(self), r, c, stands)
                        && adds_wide(*old(self), *final(self), r, c, stands),
    )]
    fn end_of_args(
        &mut self,
        function: &str,
        args: &[Expr],
        of: Val,
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        proof_decl! {
            let ghost start = *self;
            let ghost read_as = of;
        }
        let one = match (&self.aggs, &args[0].says) {
            (Some(stage), Says::Name(Some(name))) => stage.env.column(name).one,
            _ => of.one,
        };
        let of = Val {
            term: of.term,
            ty: of.ty,
            one,
        };
        proof_decl! { let ghost given = of; }
        proof! {
            letters!["first" "last" "earliest" "latest"];
            assert("first"@[0] == 'f' && "last"@[0] == 'l' && "earliest"@[0] == 'e' && "latest"@[2] == 't'
                && "first"@.len() == 5 && "last"@.len() == 4 && "earliest"@.len() == 8 && "latest"@.len() == 6);
        }
        let by = if args.len() == 2 {
            Some(&args[1])
        } else {
            None
        };
        let r = self.end_of_rows(function, of, by, at, stands);
        proof! {
            assert forall|c: Call, rows: Lower<'_>| #![trigger is_ready(*start.aggs->Some_0, c), of_rows(start, rows)]
                c.name@ == function@ && c.args@ == args@ && is_ready(*start.aggs->Some_0, c)
                    && of_rows(start, rows) && gives_expr(rows, read_as, c.args@[0], stands)
                    implies adds_call(start, *self, r, c, stands)
                        && adds_wide(start, *self, r, c, stands) by {
                lemma_ends_apart(c);
                assert(gives_expr(rows, given, args@[0], stands));
                lemma_call_wide(start, *self, r, c, stands);
            }
        }
        r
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

    /// Whether the field has a condition and the `STATS` no key. Elasticsearch then takes a row
    /// that meets the condition for a value, or does not, as the rows are split.
    #[verus_spec(r =>
        ensures
            self.aggs matches Some(rows) ==> r == (rows.only is Some && !rows.is_grouped),
    )]
    fn is_blind(&self) -> bool {
        match &self.aggs {
            Some(stage) => stage.only.is_some() && !stage.is_grouped,
            None => false,
        }
    }

    /// The number of the rows, or what an aggregate of a constant is of it.
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            fixed is None ==> function@ == "count"@,
            fixed matches Some(of) ==> is_fixed_val(of, args@),
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call| #![trigger is_ready(*old(self).aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && counts_rows(c) && (fixed is Some <==> fixes(c))
                    && !flags(c) ==> adds_call(*old(self), *final(self), r, c, stands),
            forall|c: Call| #![trigger is_ready(*old(self).aggs->Some_0, c)]
                #![trigger is_open(*old(self).aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && counts_rows(c) && (fixed is Some <==> fixes(c))
                    ==> adds_wide(*old(self), *final(self), r, c, stands),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "its contract names it")
    )]
    fn rows_counted(
        &mut self,
        function: &str,
        args: &[Expr],
        fixed: Option<Val>,
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        proof_decl! { let ghost start = *self; }
        let place = self.s.place(at);
        let name = self.next_name();
        proof! { lemma_written(name@, Agg::Rows); }
        let of = Aggregate::new(&name, Agg::Rows).at(place, self.s.via());
        let term = self.add(&name, of);
        proof_decl! { let ghost counted = term; }
        let r = match fixed {
            Some(of) => fixed_column(function, args, of, term),
            None => Val::one(term, Ty::Long),
        };
        proof! {
            letters!["count" "min" "max" "count_distinct" "sum" "avg" "median" "percentile" "present" "absent" "values" "top" "weighted_avg" "first" "last" "earliest" "latest"];
            lemma_apart_more(start.aggs->Some_0.made@, self.aggs->Some_0.made@, name@);
            assert forall|c: Call| #![trigger is_ready(*start.aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && counts_rows(c) && !flags(c)
                && (fixed is Some <==> fixes(c)) implies adds_call(start, *self, r, c, stands) by {
                let of = self.aggs->Some_0.made@.last().formal();
                assert(is_plain(of, name@, "count"@, None));
                assert(aggs_grow(start, *self, 1));
            }
            assert forall|c: Call| #![trigger adds_wide(start, *self, r, c, stands)]
                c.name@ == function@ && c.args@ == args@ && counts_rows(c)
                && (fixed is Some <==> fixes(c))
                implies adds_wide(start, *self, r, c, stands) by {
                if fixes(c) {
                    let made = self.aggs->Some_0.made@;
                    let n = start.aggs->Some_0.made@.len() as int;
                    assert(made.last() == made[n]);
                    assert(is_plain(made[n].formal(), name@, "count"@, None));
                    assert(written_call(start, made[n].formal(), name@, start.aggs->Some_0.only, c, stands));
                    lemma_fixed_flag(c, r.term, counted, name@);
                    assert(takes_name(r.term.formal(), c, name@, open_id(*start.aggs->Some_0, c)));
                } else {
                    lemma_call_wide(start, *self, r, c, stands);
                }
            }
        }
        r
    }

    /// A call of an aggregate function that reads its argument on each row.
    #[expect(
        clippy::collapsible_if,
        clippy::too_many_lines,
        reason = "the form the proof reads, and much of it is the proof"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        requires
            old(self).aggs is Some,
            args@.len() > 0,
            forall|c: Call| #[trigger] counts_rows(c) ==> c.name@ != function@ || c.args@ != args@,
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call| #![trigger is_ready(*old(self).aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && old(self).aggs is Some
                    && is_ready(*old(self).aggs->Some_0, c) && takes_all(*old(self).aggs->Some_0, c)
                    && !flags(c)
                    ==> adds_call(*old(self), *final(self), r, c, stands),
            forall|c: Call| #![trigger is_ready(*old(self).aggs->Some_0, c)]
                #![trigger is_open(*old(self).aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && old(self).aggs is Some
                    && (is_ready(*old(self).aggs->Some_0, c) || is_open(*old(self).aggs->Some_0, c))
                    && takes_all(*old(self).aggs->Some_0, c)
                    ==> adds_wide(*old(self), *final(self), r, c, stands),
    )]
    fn read_each(&mut self, function: &str, args: &[Expr], at: ByteSpan, stands: Stands) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! {
            reveal_strlit("each");
            letters!["count" "min" "max" "sum" "avg" "distinct" "count_distinct" "first" "last" "name" "agg" "of" "elements" "at" "via" "written" "where" "skip_missing"
                "empty" "order" "estimate" "values" "set" "missing" "max" "variance" "present" "absent" "std_dev" "stdev" "median" "percentile" "p" "method"];
            assert("median"@.len() == 6 && "percentile"@.len() == 10 && "median"@[0] == 'm' && "median"@[1] == 'e' && "percentile"@[0] == 'p' && "p"@.len() == 1 && "method"@.len() == 6 && "method"@[0] == 'm');
            assert("std_dev"@.len() == 7 && "std_dev"@[0] == 's' && "stdev"@.len() == 5 && "sum"@[0] == 's');
            assert("present"@.len() == 7 && "absent"@.len() == 6 && "present"@[0] == 'p' && "absent"@[0] == 'a');
            assert("variance"@.len() == 8 && "variance"@[0] == 'v' && "variance"@[2] == 'r' && "values"@[2] == 'l');
            assert("count"@.len() == 5 && "min"@.len() == 3 && "max"@.len() == 3);
            assert("min"@[1] == 'i' && "max"@[1] == 'a' && "sum"@[0] == 's' && "avg"@[0] == 'a');
            assert("set"@.len() == 3 && "set"@[1] == 'e' && "sum"@[1] == 'u' && "values"@.len() == 6);
            assert("first"@[0] == 'f' && "last"@[0] == 'l' && "count"@[0] == 'c');
            assert("distinct"@.len() == 8 && "count_distinct"@.len() == 14);
            assert("sum"@.len() == 3 && "avg"@.len() == 3 && "min"@[0] == 'm' && "max"@[0] == 'm');
        }
        proof! {
            let had = *start.aggs->Some_0;
            assert forall|c: Call| c.name@ == function@ && c.args@ == args@
                && (#[trigger] is_ready(had, c) || is_open(had, c))
                implies reads_one(c) && !counts_rows(c) && !fixes(c) && !numbers_rows(c) by {}
            assert forall|c: Call| c.name@ == function@ && c.args@ == args@
                && #[trigger] is_open(had, c)
                implies reads_one(c) && !counts_rows(c) && !fixes(c) && !numbers_rows(c) by {}
        }
        let place = self.s.place(at);
        let counts = function == "count";
        let of = self.value_of_rows(&args[0], stands);
        proof_decl! {
            let ghost middle = *self;
            let ghost read_as = of;
            let ghost rows = choose|rows: Lower<'_>| #[trigger] of_rows(start, rows)
                && (proved(args@[0]) ==> gives_expr(rows, of, args@[0], stands));
        }
        // Elasticsearch works most aggregates of what reads no column out before it reads a row,
        // and some of them row by row. `COUNT` of it is the number of rows that it is not null on.
        let by_rows =
            args[0].has_name || counts || matches!(of.ty, Ty::Null) || !is_folded(&args[0]);
        let read = by_rows && !matches!(of.ty, Ty::Vector | Ty::Summary);
        let least = function == "min";
        let ranked = (least || function == "max") && matches!(self.rank(&of), Rank::Own);
        let sums = function == "sum";
        let weighed = function == "weighted_avg" && args.len() == 2 && is_folded(&args[1]);
        let means = function == "avg" || weighed;
        let whole = matches!(of.ty, Ty::Int | Ty::Long);
        let deviates = function == "std_dev";
        let spreads = function == "variance" || deviates;
        let percent = if function == "median" {
            Some(Constant::Int(50))
        } else if function == "percentile" && args.len() == 2 {
            percent_of(&args[1])
        } else {
            None
        };
        let halves = percent.is_some();
        let added = (sums || means || spreads || halves)
            && (whole || matches!(of.ty, Ty::Double | Ty::Unknown));
        let limit = if function == "count_distinct" {
            self.precision_of(args, stands)
        } else {
            None
        };
        let differ = limit.is_some();
        let set = function == "values";
        let present = function == "present";
        let flag = present || function == "absent";
        if read && (least || function == "max" || function == "top") {
            if let Rank::Open(why) = self.rank(&of) {
                let r = self.sorted_open(function, args, of, &why, at, stands);
                proof! {
                    assert forall|c: Call| c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                        && (is_ready(*start.aggs->Some_0, c) || #[trigger] is_open(*start.aggs->Some_0, c))
                        implies adds_wide(start, *self, r, c, stands) by {
                        assert(reads_one(c) && !counts_rows(c));
                        assert(of_rows(start, rows) && of_rows(middle, rows));
                        assert(is_open(*start.aggs->Some_0, c));
                        assert(is_open(*middle.aggs->Some_0, c));
                        assert(middle.aggs->Some_0.made@ == start.aggs->Some_0.made@);
                        assert(adds_wide(middle, *self, r, c, stands));
                        lemma_wide_from(start, middle, *self, r, c, stands);
                    }
                    assert forall|c: Call| #![trigger is_ready(*start.aggs->Some_0, c)]
                        c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                        && is_ready(*start.aggs->Some_0, c) implies adds_call(start, *self, r, c, stands) by {
                        assert(false);
                    }
                }
                return r;
            }
        }
        let filtered = match &self.aggs {
            Some(stage) => stage.only.is_some(),
            None => false,
        };
        let stamps = function == "earliest" || function == "latest";
        if read && is_end_call(function, args) && !(stamps && filtered) {
            let r = self.end_of_args(function, args, of, at, stands);
            proof! {
                assert forall|c: Call| #![trigger is_ready(*start.aggs->Some_0, c)]
                    c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                    && is_ready(*start.aggs->Some_0, c) implies adds_call(start, *self, r, c, stands)
                        && adds_wide(start, *self, r, c, stands) by {
                    lemma_ends_apart(c);
                    assert(of_rows(start, rows) && of_rows(middle, rows));
                    assert(is_ready(*middle.aggs->Some_0, c));
                    lemma_wide_from(start, middle, *self, r, c, stands);
                    lemma_call_from(start, middle, *self, r, c, stands);
                }
            }
            return r;
        }
        if read && function == "top" && matches!(self.rank(&of), Rank::Own) {
            if let Some((count, falls)) = top_args(args) {
                let r = self.top_of_rows(&of, count, falls, at, stands);
                proof! {
                    assert forall|c: Call| #![trigger is_ready(*start.aggs->Some_0, c)]
                        c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                        && is_ready(*start.aggs->Some_0, c) implies adds_call(start, *self, r, c, stands)
                            && adds_wide(start, *self, r, c, stands) by {
                        lemma_ends_apart(c);
                        assert(reads_one(c) && !counts_rows(c));
                        assert(tops(c));
                        assert(of_rows(start, rows) && of_rows(middle, rows));
                        assert(is_ready(*middle.aggs->Some_0, c));
                        lemma_call_from(start, middle, *self, r, c, stands);
                        lemma_call_wide(start, *self, r, c, stands);
                    }
                }
                return r;
            }
        }
        let blind = flag && self.is_blind();
        if !read || blind || !(counts || flag || ranked || added || differ || set) {
            return self.otherwise(function, args, stands);
        }
        let ty = if flag {
            Ty::Bool
        } else if counts || differ || sums && whole {
            Ty::Long
        } else if means || spreads || halves {
            Ty::Double
        } else {
            of.ty
        };
        let term = of.term.again();
        let agg = if let Some(p) = percent {
            Agg::Percentile(term, p.json().0, Choice::of(Method::Linear))
        } else if counts || flag {
            Agg::Count(term)
        } else if differ {
            Agg::Distinct(term)
        } else if set {
            Agg::Set(term)
        } else if sums {
            Agg::Sum(term)
        } else if means {
            Agg::Avg(term)
        } else if deviates {
            Agg::Stdev(term, Over::Population, OfOne::Zero)
        } else if spreads {
            Agg::Variance(term, Over::Population, OfOne::Zero)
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
        } else if halves {
            of.estimate(None)
        } else if set {
            of.with("empty", "missing")
        } else {
            of
        };
        proof_decl! { let ghost x = read_as.term.formal(); }
        let term = self.add(&name, of);
        proof_decl! { let ghost counted = term; }
        let term = if flag { flag_of(present, term) } else { term };
        let r = Val {
            term,
            ty,
            one: !set,
        };
        proof! {
            assert forall|c: Call| #![trigger is_ready(*start.aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                    && is_ready(*start.aggs->Some_0, c) && !flags(c) implies adds_call(start, *self, r, c, stands) by {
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
            lemma_apart_more(start.aggs->Some_0.made@, self.aggs->Some_0.made@, name@);
            assert forall|c: Call| c.name@ == function@ && c.args@ == args@ && start.aggs is Some
                && (is_ready(*start.aggs->Some_0, c) || #[trigger] is_open(*start.aggs->Some_0, c))
                implies adds_wide(start, *self, r, c, stands) by {
                if flags(c) {
                    let made = self.aggs->Some_0.made@;
                    let n = start.aggs->Some_0.made@.len() as int;
                    assert(made.last() == made[n]);
                    assert(!counts_rows(c) && !is_open(*start.aggs->Some_0, c));
                    assert(is_plain(made[n].formal(), name@, word_of(c), Some(x)));
                    assert(of_rows(start, rows) && gives_expr(rows, read_as, args@[0], stands));
                    assert(written_call(start, made[n].formal(), name@, start.aggs->Some_0.only, c, stands));
                    assert((c.name@ == "present"@) == present);
                    assert(says_flag(r.term.formal(), c, name@));
                    assert(takes_name(r.term.formal(), c, name@, open_id(*start.aggs->Some_0, c)));
                } else {
                    lemma_call_wide(start, *self, r, c, stands);
                }
            }
        }
        r
    }

    /// A call of an aggregate function, beside the aggregates of its `STATS`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|c: Call| #![trigger is_ready(*old(self).aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && old(self).aggs is Some
                    && is_ready(*old(self).aggs->Some_0, c) && takes_all(*old(self).aggs->Some_0, c)
                    && !flags(c)
                    ==> adds_call(*old(self), *final(self), r, c, stands),
            forall|c: Call| #![trigger is_ready(*old(self).aggs->Some_0, c)]
                #![trigger is_open(*old(self).aggs->Some_0, c)]
                c.name@ == function@ && c.args@ == args@ && old(self).aggs is Some
                    && (is_ready(*old(self).aggs->Some_0, c) || is_open(*old(self).aggs->Some_0, c))
                    && takes_all(*old(self).aggs->Some_0, c)
                    ==> adds_wide(*old(self), *final(self), r, c, stands),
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
            letters!["count" "min" "max" "sum" "avg" "count_distinct" "median" "percentile" "weighted_avg" "first" "last" "top" "values" "variance" "earliest" "latest" "present" "absent" "std_dev"];
        }
        let counts = function == "count";
        if self.aggs.is_none() || args.len() > takes(function) {
            return self.otherwise(function, args, stands);
        }
        let fixed = fixed_of(function, args);
        let bare = args.is_empty() || matches!(args[0].says, Says::Star);
        if fixed.is_some() || bare || counts && is_fixed(&args[0]) {
            if fixed.is_none() && !counts {
                return self.otherwise(function, args, stands);
            }
            proof! {
                if args@.len() > 0 && fixed_value(args@[0]) is Some {
                    lemma_fixed_free(args@[0]);
                }
            }
            return self.rows_counted(function, args, fixed, at, stands);
        }
        self.read_each(function, args, at, stands)
    }

    /// An aggregate that no node stands for: the engine is asked, with the values of each
    /// argument over the rows, and with what an option says.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn otherwise(&mut self, function: &str, args: &[Expr], stands: Stands) -> Val {
        proof_decl! { let ghost start = *self; }
        let mut of = Vec::with_capacity(args.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                keeps(start, *self),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            let given = self.given_to(&args[i], stands);
            of.push(given);
            i += 1;
        }
        Val {
            term: Term::boxed(Boxed::new(&uppercase(function), Why::Unsupported, of)),
            ty: Ty::Unknown,
            one: false,
        }
    }

    /// What the engine is given of an argument of an aggregate that it is asked of: the values
    /// of the rows, a constant, or what the query writes of an option.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn given_to(&mut self, of: &Expr, stands: Stands) -> Argument {
        if matches!(of.says, Says::Options | Says::Star) {
            return Argument::Of(Term::text(&self.of(of.at)));
        }
        if self.aggs.is_none() {
            let value = self.value(of, stands);
            return Argument::Of(value.term);
        }
        let value = self.value_of_rows(of, stands);
        if value.literal() {
            return Argument::Of(value.term);
        }
        let name = self.next_name();
        let listed = Agg::List(value.term);
        proof! { lemma_written(name@, listed); }
        let mut list = Aggregate::new(&name, listed);
        // Each value of a list is one, but a vector is one as a whole.
        if !matches!(value.ty, Ty::Vector) {
            list = list.with("elements", "each");
        }
        let list = list.at(self.s.place(of.outer), &[]);
        Argument::Of(self.add(&name, list))
    }
}

/// How many arguments of an aggregate its lowering reads. One that nothing reads is not
/// dropped: the call is a box.
#[verus_verify]
#[verus_spec(r =>
    ensures
        function@ == "count"@ || function@ == "min"@ || function@ == "max"@
            || function@ == "sum"@  || function@ == "avg"@
            || function@ == "count_distinct"@ || function@ == "values"@ || function@ == "variance"@ || function@ == "std_dev"@ || function@ == "median"@ ==> r >= 1,
        function@ == "percentile"@ ==> r == 2,
        function@ == "top"@ ==> r == 3,
        function@ == "count_distinct"@ || function@ == "weighted_avg"@ ==> r == 2,
        function@ == "first"@ || function@ == "last"@ ==> r == 2,
        function@ == "earliest"@ || function@ == "latest"@ ==> r >= 1,
        function@ == "present"@ || function@ == "absent"@ ==> r >= 1,
)]
fn takes(function: &str) -> usize {
    proof! { letters!["count" "min" "max" "sum" "avg" "count_distinct" "percentile" "weighted_avg" "first" "last" "top" "values" "variance" "earliest" "latest" "present" "absent" "std_dev" "median"]; }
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

/// Whether a weight is a constant that the engine folds before it plans the `STATS`
/// ([`is_folded`](super::stages::is_folded)).
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == super::stages::is_folded(*of),
)]
pub(super) fn is_folded(of: &Expr) -> bool {
    match &of.says {
        Says::Null | Says::Bool(_) | Says::Number(_) | Says::Text(_) | Says::Interval(..) => true,
        Says::Minus(x) | Says::Cast(x, _) | Says::Not(x) | Says::IsNull(x, _) => is_folded(x),
        Says::Compare(_, left, right) => is_folded(left) && is_folded(right),
        Says::All(parts) | Says::Any(parts) => all_folded(parts),
        Says::In(x, _, values) => is_folded(x) && all_folded(values),
        Says::Like(like) => is_folded(&like.of) && all_folded(&like.patterns),
        Says::Call(c) => {
            let name = c.name.as_str();
            let waits =
                name == "to_integer" || name == "to_long" || name == "to_ip" || name == "clamp";
            let searches =
                name == "match" || name == "match_phrase" || name == "kql" || name == "qstr";
            !waits && !searches && !matches!(c.kind, Kind::Aggregate) && all_folded(&c.args)
        }
        Says::List(items) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says == Says::List(*items),
                    0 <= i <= items@.len(),
                    forall|j: int|
                        0 <= j < i ==> super::stages::is_folded((#[trigger] items@[j]).1),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                if !is_folded(&items[i].1) {
                    proof! { lemma_folded_item(*of, i as int); }
                    return false;
                }
                i += 1;
            }
            true
        }
        Says::Chain(first, rest) => {
            if !is_folded(first) {
                return false;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    of.says == Says::Chain(*first, *rest),
                    0 <= i <= rest@.len(),
                    forall|j: int|
                        0 <= j < i ==> super::stages::is_folded((#[trigger] rest@[j]).1),
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                if !is_folded(&rest[i].1) {
                    proof! { lemma_folded_item(*of, i as int); }
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => false,
    }
}

/// Whether each of these is such a constant.
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        r <==> forall|i: int|
            0 <= i < of@.len() ==> super::stages::is_folded(#[trigger] of@[i]),
)]
fn all_folded(of: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= of@.len(),
            forall|j: int| 0 <= j < i ==> super::stages::is_folded(#[trigger] of@[j]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !is_folded(&of[i]) {
            proof! { assert(!super::stages::is_folded(of@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}
