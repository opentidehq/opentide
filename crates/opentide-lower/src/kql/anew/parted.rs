//! Stages over one of the outcomes of a table (#5243): what a pipeline gives of a table, it gives
//! of one of the outcomes that the table may have, and gives the same of a table that is alike
//! under the names that the query writes ([`super::super::unnamed_stages`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::value::{Record, Text, Value};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::meaning::tables::grouped::{self, keyed_plainly};
use super::super::meaning::tables::named::{
    gives_many, is_made, item_row, items_at, items_of, made_at, made_names, made_rows,
};
use super::super::meaning::tables::rows::{
    Rows, exactly, in_any_order, in_order_of, reorders, row_by_row, set_value, then,
};
use super::super::meaning::tables::shapes::item_types;
use super::super::meaning::tables::{
    after, at_row, count_of, in_keys_order, keyed, on_row, step, where_at, where_rows,
};
use super::super::meaning::{Asked, Tabled, value};
use super::super::staged::{after_stage, after_stages};
use super::super::tree::{Does, Gives, Item, Stage};
use super::super::unnamed_stages::{
    grown, grown_after, lemma_item_types, lemma_items_at, lemma_same_columns, lemma_stage,
    lemma_summaries, ordered, paired, plain_item, plain_items, plain_stage, rows_pair,
    shapes_alike, tables_alike,
};

verus! {

// ------------------------------------------------------------------ outcomes one by one
/// What is made of some outcomes is made of one of them.
proof fn lemma_then_part(may: Rows, step: spec_fn(Seq<Record>) -> Rows, f: Fate<Seq<Record>>) -> (h:
    Fate<Seq<Record>>)
    requires
        then(may, step)(f),
    ensures
        may(h),
        then(exactly(h), step)(f),
{
    let h = choose|g: Fate<Seq<Record>>| #[trigger]
        may(g) && match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => step(rows)(f),
        };
    assert(exactly(h)(h));
    h
}

/// More outcomes make no fewer.
proof fn lemma_then_grows(
    less: Rows,
    more: Rows,
    step: spec_fn(Seq<Record>) -> Rows,
    f: Fate<Seq<Record>>,
)
    requires
        forall|g: Fate<Seq<Record>>| #[trigger] less(g) ==> more(g),
        then(less, step)(f),
    ensures
        then(more, step)(f),
{
    let h = lemma_then_part(less, step, f);
    assert(more(h));
}

proof fn lemma_order_part(may: Rows, f: Fate<Seq<Record>>) -> (h: Fate<Seq<Record>>)
    requires
        in_any_order(may)(f),
    ensures
        may(h),
        in_any_order(exactly(h))(f),
{
    let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
        reorders(may, h, order, f);
    assert(reorders(exactly(h), h, order, f));
    h
}

proof fn lemma_order_grows(less: Rows, more: Rows, f: Fate<Seq<Record>>)
    requires
        forall|g: Fate<Seq<Record>>| #[trigger] less(g) ==> more(g),
        in_any_order(less)(f),
    ensures
        in_any_order(more)(f),
{
    let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
        reorders(less, h, order, f);
    assert(reorders(more, h, order, f));
}

// ------------------------------------------------------------------ the rows of a stage
/// The first `n` of some rows.
pub(in crate::kql) open spec fn cut(n: int) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>|
        exactly(
            Ok(
                if n <= 0 {
                    Seq::empty()
                } else if n >= rows.len() {
                    rows
                } else {
                    rows.take(n)
                },
            ),
        )
}

/// How many rows there are, in one.
pub(in crate::kql) open spec fn how_many(name: Text) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>|
        exactly(
            Ok(seq![set_value(Map::empty(), Seq::empty(), name, Value::Int(rows.len() as int))]),
        )
}

/// The rows that a stage of [`plain_stage`] gives where the table before it has these outcomes:
/// of the table nothing is asked but what it says beside its rows.
pub(in crate::kql) open spec fn rows_of(q: Asked, t: Tabled, s: Stage, may: Rows) -> Rows {
    match s.is {
        Does::Where(Some(e)) => then(may, where_rows(q, t, e)),
        Does::Take(word, c) => {
            let n = count_of(after(q, t), c)->0;
            if word@ != "sample"@ && t.sorted {
                then(may, cut(n))
            } else {
                then(in_any_order(may), cut(n))
            }
        },
        Does::Count(name) => then(may, how_many(name@)),
        Does::Summarize(..) => in_any_order(
            then(may, grouped::summaries(q, t, s, grouped::summary_names(t, s))),
        ),
        Does::Top(c, _) => then(then(may, ordered(q, t, s)), cut(count_of(after(q, t), c)->0)),
        Does::Project(_) | Does::Extend(_) => then(may, made_rows(q, t, s)),
        _ => may,
    }
}

/// They are of one of the outcomes.
proof fn lemma_rows_part(q: Asked, t: Tabled, s: Stage, may: Rows, f: Fate<Seq<Record>>) -> (h:
    Fate<Seq<Record>>)
    requires
        rows_of(q, t, s, may)(f),
    ensures
        may(h),
        rows_of(q, t, s, exactly(h))(f),
{
    match s.is {
        Does::Where(Some(e)) => lemma_then_part(may, where_rows(q, t, e), f),
        Does::Take(word, c) => {
            let n = count_of(after(q, t), c)->0;
            if word@ != "sample"@ && t.sorted {
                lemma_then_part(may, cut(n), f)
            } else {
                let g = lemma_then_part(in_any_order(may), cut(n), f);
                let h = lemma_order_part(may, g);
                lemma_then_grows(exactly(g), in_any_order(exactly(h)), cut(n), f);
                h
            }
        },
        Does::Count(name) => lemma_then_part(may, how_many(name@), f),
        Does::Summarize(..) => {
            let of = grouped::summaries(q, t, s, grouped::summary_names(t, s));
            let g = lemma_order_part(then(may, of), f);
            let h = lemma_then_part(may, of, g);
            lemma_order_grows(exactly(g), then(exactly(h), of), f);
            h
        },
        Does::Top(c, _) => {
            let n = count_of(after(q, t), c)->0;
            let by = ordered(q, t, s);
            let g = lemma_then_part(then(may, by), cut(n), f);
            let h = lemma_then_part(may, by, g);
            lemma_then_grows(exactly(g), then(exactly(h), by), cut(n), f);
            h
        },
        Does::Project(_) | Does::Extend(_) => lemma_then_part(may, made_rows(q, t, s), f),
        _ => f,
    }
}

/// And what they are of one outcome they are of all.
proof fn lemma_rows_within(
    q: Asked,
    t: Tabled,
    s: Stage,
    may: Rows,
    h: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
)
    requires
        may(h),
        rows_of(q, t, s, exactly(h))(f),
    ensures
        rows_of(q, t, s, may)(f),
{
    let one = exactly(h);
    match s.is {
        Does::Where(Some(e)) => lemma_then_grows(one, may, where_rows(q, t, e), f),
        Does::Take(word, c) => {
            let n = count_of(after(q, t), c)->0;
            if word@ != "sample"@ && t.sorted {
                lemma_then_grows(one, may, cut(n), f);
            } else {
                assert forall|g: Fate<Seq<Record>>| #[trigger]
                    in_any_order(one)(g) implies in_any_order(may)(g) by {
                    lemma_order_grows(one, may, g);
                }
                lemma_then_grows(in_any_order(one), in_any_order(may), cut(n), f);
            }
        },
        Does::Count(name) => lemma_then_grows(one, may, how_many(name@), f),
        Does::Summarize(..) => {
            let of = grouped::summaries(q, t, s, grouped::summary_names(t, s));
            assert forall|g: Fate<Seq<Record>>| #[trigger] then(one, of)(g) implies then(may, of)(
                g,
            ) by {
                lemma_then_grows(one, may, of, g);
            }
            lemma_order_grows(then(one, of), then(may, of), f);
        },
        Does::Top(c, _) => {
            let n = count_of(after(q, t), c)->0;
            let by = ordered(q, t, s);
            assert forall|g: Fate<Seq<Record>>| #[trigger] then(one, by)(g) implies then(may, by)(
                g,
            ) by {
                lemma_then_grows(one, may, by, g);
            }
            lemma_then_grows(then(one, by), then(may, by), cut(n), f);
        },
        Does::Project(_) | Does::Extend(_) => lemma_then_grows(one, may, made_rows(q, t, s), f),
        _ => {},
    }
}

// ------------------------------------------------------------------ of a table with other rows
/// The table with these outcomes.
pub(in crate::kql) open spec fn with_may(t: Tabled, may: Rows) -> Tabled {
    Tabled { may, ..t }
}

proof fn lemma_same_where(q: Asked, t: Tabled, may: Rows, s: Stage)
    requires
        s.is matches Does::Where(Some(_)),
    ensures
        s.is matches Does::Where(Some(e)) && where_rows(q, with_may(t, may), e) == where_rows(
            q,
            t,
            e,
        ),
{
    let u = with_may(t, may);
    if let Does::Where(Some(e)) = s.is {
        assert forall|rows: Seq<Record>| #[trigger]
            where_rows(q, u, e)(rows) == where_rows(q, t, e)(rows) by {
            assert forall|i: int, g: Fate<Seq<Record>>| #[trigger]
                where_at(q, u, e, rows)(i, g) == where_at(q, t, e, rows)(i, g) by {
                assert(at_row(q, u, rows, i) == at_row(q, t, rows, i));
            }
            assert(where_at(q, u, e, rows) =~= where_at(q, t, e, rows));
        }
        assert(where_rows(q, u, e) =~= where_rows(q, t, e));
    }
}

/// What the items of a stage come to where they are asked `here`.
pub(in crate::kql) open spec fn items_come(
    here: Asked,
    items: Seq<Item>,
    vs: Seq<Fate<Value>>,
) -> bool {
    &&& vs.len() == items.len()
    &&& forall|k: int|
        0 <= k < items.len() ==> match items[k].gives {
            Gives::Named(_, Some(e)) => value(here, e)(#[trigger] vs[k]),
            Gives::Unnamed(e) => value(here, e)(#[trigger] vs[k]),
            _ => false,
        }
}

/// What a row may give, said of its items alone.
pub(in crate::kql) open spec fn comes_made(
    here: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    g: Fate<Seq<Record>>,
) -> bool {
    exists|vs: Seq<Fate<Value>>|
        items_come(here, items_of(s), vs) && is_made(s, g, #[trigger] item_row(t, s, row, vs))
}

/// What the stage says of a row's items is said of them alone.
#[verifier::spinoff_prover]
proof fn lemma_items_to(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    vs: Seq<Fate<Value>>,
)
    requires
        s.is is Extend || s.is is Project,
        items_at(q, t, s, rows, i, vs),
    ensures
        items_come(at_row(q, t, rows, i), items_of(s), vs),
{
    let here = at_row(q, t, rows, i);
    let items = items_of(s);
    // Said by the item, for what no value stands under has no value to ask by.
    assert forall|k: int| 0 <= k < items.len() implies match (#[trigger] items[k]).gives {
        Gives::Named(_, Some(_)) | Gives::Unnamed(_) => true,
        _ => false,
    } by {
        let v = vs[k];
    }
    assert forall|k: int| 0 <= k < items.len() implies match items[k].gives {
        Gives::Named(_, Some(e)) => value(here, e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => value(here, e)(#[trigger] vs[k]),
        _ => false,
    } by {
        let v = vs[k];
        match items[k].gives {
            Gives::Named(_, Some(e)) => assert(value(here, e)(v)),
            Gives::Unnamed(e) => assert(value(here, e)(v)),
            _ => {},
        }
    }
}

/// And the other way round.
#[verifier::spinoff_prover]
proof fn lemma_items_from(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    vs: Seq<Fate<Value>>,
)
    requires
        s.is is Extend || s.is is Project,
        items_come(at_row(q, t, rows, i), items_of(s), vs),
    ensures
        items_at(q, t, s, rows, i, vs),
{
    let here = at_row(q, t, rows, i);
    let items = items_of(s);
    // Said by the item, for what no value stands under has no value to ask by.
    assert forall|k: int| 0 <= k < items.len() implies match (#[trigger] items[k]).gives {
        Gives::Named(_, Some(_)) | Gives::Unnamed(_) => true,
        _ => false,
    } by {
        let v = vs[k];
    }
    assert forall|k: int| 0 <= k < items.len() implies match items[k].gives {
        Gives::Named(_, Some(e)) => value(here, e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => value(here, e)(#[trigger] vs[k]),
        _ => false,
    } by {
        let v = vs[k];
        match items[k].gives {
            Gives::Named(_, Some(e)) => assert(value(here, e)(v)),
            Gives::Unnamed(e) => assert(value(here, e)(v)),
            _ => {},
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_items_come(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    vs: Seq<Fate<Value>>,
)
    requires
        s.is is Extend || s.is is Project,
    ensures
        items_at(q, t, s, rows, i, vs) == items_come(at_row(q, t, rows, i), items_of(s), vs),
{
    hide(items_at);
    hide(items_come);
    if items_at(q, t, s, rows, i, vs) {
        lemma_items_to(q, t, s, rows, i, vs);
    }
    if items_come(at_row(q, t, rows, i), items_of(s), vs) {
        lemma_items_from(q, t, s, rows, i, vs);
    }
}

/// [`made_at`] is that.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_comes_made(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    g: Fate<Seq<Record>>,
)
    requires
        s.is is Extend || s.is is Project,
    ensures
        made_at(q, t, s, rows)(i, g) == comes_made(at_row(q, t, rows, i), t, s, rows[i], g),
{
    hide(item_row);
    hide(is_made);
    hide(at_row);
    hide(items_come);
    reveal_with_fuel(made_at, 2);
    reveal_with_fuel(items_at, 1);
    assert forall|vs: Seq<Fate<Value>>|
        #![trigger item_row(t, s, rows[i], vs)]
        items_at(q, t, s, rows, i, vs) == items_come(at_row(q, t, rows, i), items_of(s), vs) by {
        lemma_items_come(q, t, s, rows, i, vs);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_same_made(q: Asked, t: Tabled, may: Rows, s: Stage)
    requires
        s.is is Extend || s.is is Project,
    ensures
        made_rows(q, with_may(t, may), s) == made_rows(q, t, s),
{
    reveal_with_fuel(made_rows, 2);
    reveal_with_fuel(made_at, 1);
    let u = with_may(t, may);
    assert forall|rows: Seq<Record>| #[trigger]
        made_rows(q, u, s)(rows) == made_rows(q, t, s)(rows) by {
        lemma_same_made_at(q, t, may, s, rows);
        assert(made_rows(q, u, s)(rows) == row_by_row(rows.len(), made_at(q, u, s, rows)));
        assert(made_rows(q, t, s)(rows) == row_by_row(rows.len(), made_at(q, t, s, rows)));
    }
    assert(made_rows(q, u, s) =~= made_rows(q, t, s));
}

/// What the rows of a table give is the same of a table that may have others.
#[verifier::spinoff_prover]
proof fn lemma_same_made_at(q: Asked, t: Tabled, may: Rows, s: Stage, rows: Seq<Record>)
    requires
        s.is is Extend || s.is is Project,
    ensures
        made_at(q, with_may(t, may), s, rows) == made_at(q, t, s, rows),
{
    hide(items_at);
    hide(is_made);
    hide(made_at);
    hide(items_come);
    let u = with_may(t, may);
    assert forall|i: int, g: Fate<Seq<Record>>| #[trigger]
        made_at(q, u, s, rows)(i, g) == made_at(q, t, s, rows)(i, g) by {
        lemma_comes_made(q, u, s, rows, i, g);
        lemma_comes_made(q, t, s, rows, i, g);
        assert(at_row(q, u, rows, i) == at_row(q, t, rows, i));
        assert forall|vs: Seq<Fate<Value>>| #[trigger]
            item_row(u, s, rows[i], vs) == item_row(t, s, rows[i], vs) by {}
        let here = at_row(q, t, rows, i);
        if comes_made(here, u, s, rows[i], g) {
            let vs = choose|vs: Seq<Fate<Value>>|
                items_come(here, items_of(s), vs) && is_made(
                    s,
                    g,
                    #[trigger] item_row(u, s, rows[i], vs),
                );
            assert(is_made(s, g, item_row(t, s, rows[i], vs)));
        }
        if comes_made(here, t, s, rows[i], g) {
            let vs = choose|vs: Seq<Fate<Value>>|
                items_come(here, items_of(s), vs) && is_made(
                    s,
                    g,
                    #[trigger] item_row(t, s, rows[i], vs),
                );
            assert(is_made(s, g, item_row(u, s, rows[i], vs)));
        }
    }
    assert(made_at(q, u, s, rows) =~= made_at(q, t, s, rows));
}

proof fn lemma_same_ordered(q: Asked, t: Tabled, may: Rows, s: Stage)
    requires
        s.is is Top,
    ensures
        ordered(q, with_may(t, may), s) == ordered(q, t, s),
{
    let u = with_may(t, may);
    assert forall|rows: Seq<Record>| #[trigger]
        ordered(q, u, s)(rows) == ordered(q, t, s)(rows) by {
        assert forall|i: int, j: int, v: Fate<Value>| #[trigger]
            keyed(q, u, s, rows)(i, j, v) == keyed(q, t, s, rows)(i, j, v) by {
            assert(on_row(q, u, rows[i]) == on_row(q, t, rows[i]));
        }
        assert(keyed(q, u, s, rows) =~= keyed(q, t, s, rows));
        assert(ordered(q, u, s)(rows) =~= ordered(q, t, s)(rows));
    }
    assert(ordered(q, u, s) =~= ordered(q, t, s));
}

proof fn lemma_same_summaries(q: Asked, t: Tabled, may: Rows, s: Stage, n: ISet<Text>)
    requires
        s.is is Summarize,
        plain_stage(q, t, s, n),
    ensures
        ({
            let u = with_may(t, may);
            let names = grouped::summary_names(t, s);
            &&& grouped::summary_names(u, s) == names
            &&& grouped::summary_columns(q, u, s) == grouped::summary_columns(q, t, s)
            &&& grouped::summaries(q, u, s, names) == grouped::summaries(q, t, s, names)
        }),
{
    hide(grouped::summary_columns);
    hide(grouped::summary_names);
    let u = with_may(t, may);
    lemma_same_columns(q, u, t, s, n);
    let names = grouped::summary_names(t, s);
    let (l, r) = (grouped::summaries(q, u, s, names), grouped::summaries(q, t, s, names));
    assert forall|rows: Seq<Record>| #[trigger] l(rows) == r(rows) by {
        assert forall|f: Fate<Seq<Record>>| #[trigger] l(rows)(f) == r(rows)(f) by {
            if l(rows)(f) {
                lemma_summaries(q, u, t, s, n, names, rows, rows, f);
            }
            if r(rows)(f) {
                lemma_summaries(q, t, u, s, n, names, rows, rows, f);
            }
        }
        assert(l(rows) =~= r(rows));
    }
    assert(l =~= r);
}

/// What a stage makes of the table with other outcomes differs in its rows alone, which are
/// [`rows_of`].
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_after_with(
    q: Asked,
    t: Tabled,
    may: Rows,
    s: Stage,
    n: ISet<Text>,
)
    requires
        plain_stage(q, t, s, n),
    ensures
        after_stage(q, with_may(t, may), s) == with_may(
            after_stage(q, t, s),
            rows_of(q, t, s, may),
        ),
{
    let u = with_may(t, may);
    assert(after(q, u) == after(q, t));
    match s.is {
        Does::Where(Some(_)) => lemma_same_where(q, t, may, s),
        Does::Summarize(..) => lemma_after_summary(q, t, may, s, n),
        Does::Top(..) => {
            lemma_same_ordered(q, t, may, s);
            assert(in_keys_order(q, u, s).may == then(may, ordered(q, u, s)));
        },
        Does::Project(_) | Does::Extend(_) => lemma_after_items(q, t, may, s, n),
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_after_summary(q: Asked, t: Tabled, may: Rows, s: Stage, n: ISet<Text>)
    requires
        s.is is Summarize,
        plain_stage(q, t, s, n),
    ensures
        after_stage(q, with_may(t, may), s) == with_may(
            after_stage(q, t, s),
            rows_of(q, t, s, may),
        ),
{
    hide(grouped::summary_columns);
    hide(grouped::summary_names);
    let u = with_may(t, may);
    lemma_same_summaries(q, t, may, s, n);
    let keys = grouped::keys_of(s);
    assert(keyed_plainly(s)) by {
        assert forall|j: int| 0 <= j < keys.len() implies !((
        #[trigger] keys[j]).gives is Several) by {
            assert(plain_item(keys[j], n));
        }
    }
    super::super::grouped::lemma_after_is(q, t, s);
    super::super::grouped::lemma_after_is(q, u, s);
    reveal_with_fuel(step, 2);
    reveal_with_fuel(grouped::summarized, 2);
}

#[verifier::spinoff_prover]
proof fn lemma_after_items(q: Asked, t: Tabled, may: Rows, s: Stage, n: ISet<Text>)
    requires
        s.is is Extend || s.is is Project,
        plain_stage(q, t, s, n),
    ensures
        after_stage(q, with_may(t, may), s) == with_may(
            after_stage(q, t, s),
            rows_of(q, t, s, may),
        ),
{
    let u = with_may(t, may);
    lemma_same_made(q, t, may, s);
    lemma_item_types(q, u, t, s, n, items_of(s).len());
    assert(!gives_many(s)) by {
        assert forall|k: int| 0 <= k < items_of(s).len() implies !((#[trigger] items_of(
            s,
        )[k]).gives is Several) by {
            assert(plain_item(items_of(s)[k], n));
        }
    }
}

// ------------------------------------------------------------------ one outcome after the other
/// Whether `f`, which a pipeline may give of a table, comes of its outcome `h`: of any table that
/// is alike and has an outcome that pairs with `h`, the pipeline gives one that pairs with `f`.
pub(in crate::kql) open spec fn comes_of(
    q: Asked,
    a: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: ISet<Text>,
    h: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    forall|b: Tabled, g: Fate<Seq<Record>>|
        #![trigger shapes_alike(a, b, n), (b.may)(g)]
        shapes_alike(a, b, n) && (b.may)(g) && paired(a.stored, n, h, g) ==> exists|
            e: Fate<Seq<Record>>,
        | #[trigger]
            (after_stages(q, b, of, k).may)(e) && paired(
                after_stages(q, a, of, k).stored,
                grown_after(q, a, of, n, k),
                f,
                e,
            )
}

/// A pair holds both ways.
proof fn lemma_paired_back(
    stored: Map<Text, Text>,
    n: ISet<Text>,
    f: Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
)
    requires
        paired(stored, n, f, g),
    ensures
        paired(stored, n, g, f),
{
    if let (Ok(x), Ok(y)) = (f, g) {
        assert forall|i: int| 0 <= i < y.len() implies super::super::unnamed::rows_alike(
            #[trigger] y[i],
            x[i],
            stored,
            n,
        ) by {
            assert(super::super::unnamed::rows_alike(x[i], y[i], stored, n));
        }
    }
}

/// One stage, of one outcome and its pair.
proof fn lemma_one_more(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: ISet<Text>,
    h: Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> (e: Fate<Seq<Record>>)
    requires
        shapes_alike(a, b, n),
        plain_stage(q, a, s, n),
        rows_of(q, a, s, exactly(h))(f),
        (b.may)(g),
        paired(a.stored, n, h, g),
    ensures
        (after_stage(q, b, s).may)(e),
        paired(after_stage(q, a, s).stored, grown(a, s, n), f, e),
        shapes_alike(after_stage(q, a, s), after_stage(q, b, s), grown(a, s, n)),
{
    let (x, y) = (with_may(a, exactly(h)), with_may(b, exactly(g)));
    lemma_paired_back(a.stored, n, h, g);
    assert(rows_pair(a.stored, n, x.may, y.may)) by {
        assert((y.may)(g));
    }
    assert(rows_pair(a.stored, n, y.may, x.may)) by {
        assert((x.may)(h));
    }
    assert(tables_alike(x, y, n));
    assert(grown(x, s, n) == grown(a, s, n));
    assert(plain_stage(q, x, s, n)) by {
        assert(after(q, x) == after(q, a));
    }
    lemma_stage(q, x, y, s, n);
    lemma_after_with(q, a, exactly(h), s, n);
    let e = choose|e: Fate<Seq<Record>>| #[trigger]
        (after_stage(q, y, s).may)(e) && paired(after_stage(q, x, s).stored, grown(a, s, n), f, e);
    assert(plain_stage(q, b, s, n)) by {
        assert(after(q, y) == after(q, b));
        assert(grown(y, s, n) == grown(b, s, n));
    }
    lemma_after_with(q, b, exactly(g), s, n);
    lemma_after_with(q, b, b.may, s, n);
    assert(with_may(b, b.may) == b);
    lemma_rows_within(q, b, s, b.may, g, e);
    e
}

/// What a pipeline of such stages may give of a table comes of one of its outcomes.
pub(in crate::kql) proof fn lemma_comes_of(
    q: Asked,
    a: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: ISet<Text>,
    f: Fate<Seq<Record>>,
) -> (h: Fate<Seq<Record>>)
    requires
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(
                q,
                after_stages(q, a, of, i as nat),
                #[trigger] of[i],
                grown_after(q, a, of, n, i as nat),
            ),
        (after_stages(q, a, of, k).may)(f),
    ensures
        (a.may)(h),
        comes_of(q, a, of, k, n, h, f),
    decreases k,
{
    if k == 0 {
        f
    } else {
        let m = (k - 1) as nat;
        let s = of[m as int];
        let (was, some) = (after_stages(q, a, of, m), grown_after(q, a, of, n, m));
        assert(plain_stage(q, was, s, some));
        lemma_after_with(q, was, was.may, s, some);
        assert(with_may(was, was.may) == was);
        let g = lemma_rows_part(q, was, s, was.may, f);
        let h = lemma_comes_of(q, a, of, m, n, g);
        assert forall|b: Tabled, o: Fate<Seq<Record>>|
            #![trigger shapes_alike(a, b, n), (b.may)(o)]
            shapes_alike(a, b, n) && (b.may)(o) && paired(a.stored, n, h, o) implies exists|
            e: Fate<Seq<Record>>,
        | #[trigger]
            (after_stages(q, b, of, k).may)(e) && paired(
                after_stages(q, a, of, k).stored,
                grown_after(q, a, of, n, k),
                f,
                e,
            ) by {
            let u = after_stages(q, b, of, m);
            let p = choose|p: Fate<Seq<Record>>| #[trigger]
                (u.may)(p) && paired(was.stored, some, g, p);
            lemma_shapes_after(q, a, b, of, m, n);
            let e = lemma_one_more(q, was, u, s, some, g, p, f);
            assert((after_stages(q, b, of, k).may)(e));
        }
        h
    }
}

/// Tables that are alike but for their rows stay so.
pub(in crate::kql) proof fn lemma_shapes_after(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: ISet<Text>,
)
    requires
        shapes_alike(a, b, n),
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(
                q,
                after_stages(q, a, of, i as nat),
                #[trigger] of[i],
                grown_after(q, a, of, n, i as nat),
            ),
    ensures
        shapes_alike(
            after_stages(q, a, of, k),
            after_stages(q, b, of, k),
            grown_after(q, a, of, n, k),
        ),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        let s = of[m as int];
        lemma_shapes_after(q, a, b, of, m, n);
        let (x, y) = (after_stages(q, a, of, m), after_stages(q, b, of, m));
        let some = grown_after(q, a, of, n, m);
        assert(plain_stage(q, x, s, some));
        let none = Err::<Seq<Record>, Stop>(Stop::Run);
        let (u, v) = (with_may(x, exactly(none)), with_may(y, exactly(none)));
        assert(rows_pair(x.stored, some, u.may, v.may)) by {
            assert((v.may)(none));
        }
        assert(rows_pair(x.stored, some, v.may, u.may)) by {
            assert((u.may)(none));
        }
        assert(tables_alike(u, v, some));
        assert(after(q, u) == after(q, x));
        assert(grown(u, s, some) == grown(x, s, some));
        assert(plain_stage(q, u, s, some));
        lemma_stage(q, u, v, s, some);
        lemma_after_with(q, x, exactly(none), s, some);
        assert(plain_stage(q, y, s, some)) by {
            assert(after(q, v) == after(q, y));
            assert(grown(v, s, some) == grown(y, s, some));
        }
        lemma_after_with(q, y, exactly(none), s, some);
    }
}

/// A stop goes through a stage.
proof fn lemma_stop_goes(q: Asked, t: Tabled, s: Stage, stop: Stop, f: Fate<Seq<Record>>)
    requires
        rows_of(q, t, s, exactly(Err(stop)))(f),
    ensures
        f == Err::<Seq<Record>, Stop>(stop),
{
    let one = exactly(Err::<Seq<Record>, Stop>(stop));
    assert forall|g: Fate<Seq<Record>>| #[trigger] in_any_order(one)(g) implies g == Err::<
        Seq<Record>,
        Stop,
    >(stop) by {
        let h = lemma_order_part(one, g);
        let (i, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
            reorders(one, h, order, g);
    }
    match s.is {
        Does::Summarize(..) => {
            let of = grouped::summaries(q, t, s, grouped::summary_names(t, s));
            let g = lemma_order_part(then(one, of), f);
            assert(g == Err::<Seq<Record>, Stop>(stop));
            let (i, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
                reorders(then(one, of), h, order, f);
            assert(i == g);
        },
        _ => {},
    }
}

/// What a pipeline may give comes of a stop only where it is that stop.
pub(in crate::kql) proof fn lemma_stays_stopped(
    q: Asked,
    a: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: ISet<Text>,
    stop: Stop,
    f: Fate<Seq<Record>>,
)
    requires
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(
                q,
                after_stages(q, a, of, i as nat),
                #[trigger] of[i],
                grown_after(q, a, of, n, i as nat),
            ),
        comes_of(q, a, of, k, n, Err(stop), f),
    ensures
        f == Err::<Seq<Record>, Stop>(stop),
{
    let none = exactly(Err::<Seq<Record>, Stop>(stop));
    let b = with_may(a, none);
    assert(shapes_alike(a, b, n));
    assert((b.may)(Err(stop)));
    let e = choose|e: Fate<Seq<Record>>| #[trigger]
        (after_stages(q, b, of, k).may)(e) && paired(
            after_stages(q, a, of, k).stored,
            grown_after(q, a, of, n, k),
            f,
            e,
        );
    lemma_only_stops(q, a, b, of, k, n, stop, e);
}

proof fn lemma_only_stops(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: ISet<Text>,
    stop: Stop,
    f: Fate<Seq<Record>>,
)
    requires
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(
                q,
                after_stages(q, a, of, i as nat),
                #[trigger] of[i],
                grown_after(q, a, of, n, i as nat),
            ),
        b == with_may(a, exactly(Err(stop))),
        (after_stages(q, b, of, k).may)(f),
    ensures
        f == Err::<Seq<Record>, Stop>(stop),
        after_stages(q, b, of, k) == with_may(
            after_stages(q, a, of, k),
            after_stages(q, b, of, k).may,
        ),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        let s = of[m as int];
        let (x, y) = (after_stages(q, a, of, m), after_stages(q, b, of, m));
        lemma_same_but_rows(q, a, b, of, m, n);
        assert(plain_stage(q, x, s, grown_after(q, a, of, n, m)));
        lemma_after_with(q, x, y.may, s, grown_after(q, a, of, n, m));
        let g = lemma_rows_part(q, x, s, y.may, f);
        lemma_only_stops(q, a, b, of, m, n, stop, g);
        lemma_stop_goes(q, x, s, stop, f);
    }
}

/// The stages make tables that differ in rows alone of two that do.
proof fn lemma_same_but_rows(q: Asked, a: Tabled, b: Tabled, of: Seq<Stage>, k: nat, n: ISet<Text>)
    requires
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(
                q,
                after_stages(q, a, of, i as nat),
                #[trigger] of[i],
                grown_after(q, a, of, n, i as nat),
            ),
        b == with_may(a, b.may),
    ensures
        after_stages(q, b, of, k) == with_may(
            after_stages(q, a, of, k),
            after_stages(q, b, of, k).may,
        ),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        let s = of[m as int];
        lemma_same_but_rows(q, a, b, of, m, n);
        let (x, y) = (after_stages(q, a, of, m), after_stages(q, b, of, m));
        assert(plain_stage(q, x, s, grown_after(q, a, of, n, m)));
        lemma_after_with(q, x, y.may, s, grown_after(q, a, of, n, m));
    }
}

} // verus!
