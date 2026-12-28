//! What a search gives, as `results` says it, of what its filter and stages give and of
//! the tables that are empty: the lemmas of the end of `stages::search`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
use opentide_exabeam::statements::Stage;
use opentide_semantics::json::Json;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::given::{How, May, given, lemma_given_twice, lemma_given_wider, then};
use super::lookup::{Table, lists};
use super::meaning::{self, Named};
use super::results::{self, Row, Setting, asked, passes};
use super::stages::{first_filter, searching, staged};

verus! {

// ---- The tables that are empty
/// Whether each of the first `n` tables has a row.
pub open spec fn all_filled(s: Setting, tables: Seq<Table>, n: int) -> bool {
    forall|k: int| 0 <= k < n ==> (s.env.references)((#[trigger] tables[k]).name@).len() > 0
}

/// No row where one of the first `n` tables has none.
pub open spec fn emptied(tables: Seq<Table>, n: int) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        out == if all_filled(s, tables, n) {
            before
        } else {
            Seq::<Row>::empty()
        }
}

/// A filter that says the same of every row keeps all or none.
proof fn lemma_filter_same(rows: Seq<Row>, keeps: spec_fn(Row) -> bool, all: bool)
    requires
        forall|one: Row| #[trigger] keeps(one) == all,
    ensures
        rows.filter(keeps) == if all {
            rows
        } else {
            Seq::<Row>::empty()
        },
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_filter_same(rows.drop_last(), keeps, all);
        assert(keeps(rows.last()) == all);
        assert(rows.drop_last().push(rows.last()) =~= rows);
    } else {
        assert(rows =~= Seq::<Row>::empty());
    }
}

/// With no table yet, every row stays.
pub proof fn lemma_emptied_none(j: Json, how: How, by: Seq<Named>, may: May, tables: Seq<Table>)
    requires
        given(j, how, by, may),
    ensures
        given(j, how, by, then(may, emptied(tables, 0))),
{
    let step = emptied(tables, 0);
    let to = then(may, step);
    assert forall|s: Setting, out: Seq<Row>| #[trigger] may(s, out) implies to(s, out) by {
        assert(all_filled(s, tables, 0));
        assert(step(s, out, out));
    }
    lemma_given_wider(j, how, by, may, to);
}

/// The filter of one more table.
pub proof fn lemma_emptied_one(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    tables: Seq<Table>,
    i: int,
    finds: spec_fn(Setting, Record) -> bool,
)
    requires
        0 <= i < tables.len(),
        forall|s: Setting, row: Record| #[trigger]
            finds(s, row) == ((s.env.references)(tables[i].name@).len() > 0),
        given(
            j,
            how,
            by,
            then(
                then(may, emptied(tables, i)),
                |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    out == before.filter(|one: Row| finds(s, one.row)),
            ),
        ),
    ensures
        given(j, how, by, then(may, emptied(tables, i + 1))),
{
    let one = emptied(tables, i);
    let two = |s: Setting, before: Seq<Row>, out: Seq<Row>|
        out == before.filter(|one: Row| finds(s, one.row));
    let both = emptied(tables, i + 1);
    assert forall|s: Setting, a: Seq<Row>, b: Seq<Row>, c: Seq<Row>|
        #![trigger one(s, a, b), two(s, b, c)]
        one(s, a, b) && two(s, b, c) implies both(s, a, c) by {
        let keeps = |row: Row| finds(s, row.row);
        let filled = (s.env.references)(tables[i].name@).len() > 0;
        assert forall|row: Row| #[trigger] keeps(row) == filled by {
            assert(finds(s, row.row) == filled);
        }
        lemma_filter_same(b, keeps, filled);
        if all_filled(s, tables, i + 1) {
            assert(all_filled(s, tables, i)) by {
                assert forall|k: int| 0 <= k < i implies (s.env.references)(
                    (#[trigger] tables[k]).name@,
                ).len() > 0 by {}
            }
        }
        if all_filled(s, tables, i) && filled {
            assert(all_filled(s, tables, i + 1)) by {
                assert forall|k: int| 0 <= k < i + 1 implies (s.env.references)(
                    (#[trigger] tables[k]).name@,
                ).len() > 0 by {}
            }
        }
        if !filled {
            assert(!all_filled(s, tables, i + 1));
        }
    }
    lemma_given_twice(j, how, by, may, one, two, both);
}

// ---- A search
/// The events, which a search starts from.
pub open spec fn the_events() -> May {
    |s: Setting, out: Seq<Row>| out == s.events
}

/// What may come before the `LIMIT` of what a search returns.
pub open spec fn gathered(
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
    tables: Seq<Table>,
) -> May {
    then(
        then(
            then(the_events(), super::stages::finding(results::as_events(), filter)),
            staged(stages, filter.len() > 0, stages.len() as int),
        ),
        emptied(tables, tables.len() as int),
    )
}

/// Whether these are the tables that the search looks in.
pub open spec fn are_looked(
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
    tables: Seq<Table>,
) -> bool {
    &&& filter.len() <= 1
    &&& forall|name: Text| #[trigger]
        lists(tables, name) <==> results::looks_anywhere(first_filter(filter), stages, name)
}

/// The first filter of a search keeps the events that it finds.
pub(super) proof fn lemma_search_start(s: Setting, filter: Seq<(Part, ByteSpan)>)
    requires
        filter.len() <= 1,
    ensures
        ({
            let first = first_filter(filter);
            s.events.filter(|row: Row| passes(asked(s, results::as_events(), row.row), filter))
                == s.events.filter(
                |one: Row|
                    first matches Some(of) ==> meaning::holds(
                        asked(s, results::as_events(), one.row),
                        of,
                        0,
                    ),
            )
        }),
{
    let first = first_filter(filter);
    let one = |row: Row| passes(asked(s, results::as_events(), row.row), filter);
    let two = |one: Row|
        first matches Some(of) ==> meaning::holds(asked(s, results::as_events(), one.row), of, 0);
    assert(one =~= two) by {
        assert forall|row: Row| #[trigger] one(row) == two(row) by {
            let q = asked(s, results::as_events(), row.row);
            if filter.len() > 0 && meaning::holds(q, filter[0].0, 0) {
                assert forall|i: int| 0 <= i < filter.len() implies meaning::holds(
                    q,
                    (#[trigger] filter[i]).0,
                    0,
                ) by {
                    assert(i == 0);
                }
            }
            if filter.len() > 0 && passes(q, filter) {
                assert(meaning::holds(q, filter[0].0, 0));
            }
        }
    }
}

/// A search may give what its stages give of the events that its filter finds, and
/// nothing where a table is empty: all of it, or the first rows.
proof fn lemma_search_gives(
    s: Setting,
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
    tables: Seq<Table>,
    rows: Seq<Row>,
    out: Seq<Row>,
)
    requires
        are_looked(filter, stages, tables),
        gathered(filter, stages, tables)(s, rows),
        ends_limited(filter, stages) ==> out == rows,
        !ends_limited(filter, stages) ==> results::is_first(
            s,
            results::known(stages, filter.len() > 0, stages.len() as int),
            3000,
            rows,
            out,
        ),
    ensures
        results::search_gives(s, first_filter(filter), stages, out),
{
    let first = first_filter(filter);
    let preceded = filter.len() > 0;
    assert((first is Some) == preceded);
    let many = stages.len() as int;
    let find = super::stages::finding(results::as_events(), filter);
    let begins = then(the_events(), find);
    let after = then(begins, staged(stages, preceded, many));
    let found = choose|found: Seq<Row>| #[trigger]
        after(s, found) && emptied(tables, tables.len() as int)(s, found, rows);
    let begun = choose|begun: Seq<Row>| #[trigger]
        begins(s, begun) && staged(stages, preceded, many)(s, begun, found);
    let events = choose|events: Seq<Row>| #[trigger]
        the_events()(s, events) && find(s, events, begun);
    lemma_search_start(s, filter);
    let start = s.events.filter(
        |one: Row|
            first matches Some(of) ==> meaning::holds(
                asked(s, results::as_events(), one.row),
                of,
                0,
            ),
    );
    assert(begun == start);
    assert(results::stages_give(s, stages, preceded, many, start, found));
    if all_filled(s, tables, tables.len() as int) {
        assert forall|name: Text| #[trigger] results::looks_anywhere(first, stages, name) implies (
        s.env.references)(name).len() != 0 by {
            assert(lists(tables, name));
            let k = choose|k: int| 0 <= k < tables.len() && (#[trigger] tables[k]).name@ == name;
            assert((s.env.references)(tables[k].name@).len() > 0);
        }
    } else {
        let k = choose|k: int|
            0 <= k < tables.len() && !((s.env.references)((#[trigger] tables[k]).name@).len() > 0);
        let name = tables[k].name@;
        assert(lists(tables, name));
        assert(results::looks_anywhere(first, stages, name));
        assert((s.env.references)(name).len() == 0);
    }
    if many > 0 {
        assert(stages.last() == stages[many - 1]);
    }
    assert(results::default_rows() == 3000);
}

/// Whether the last stage of a search has a `LIMIT` of its own.
pub open spec fn ends_limited(filter: Seq<(Part, ByteSpan)>, stages: Seq<Stage>) -> bool {
    stages.len() > 0 && results::has_limit(
        results::known(stages, filter.len() > 0, stages.len() - 1),
        stages.last(),
        filter.len() > 0 || stages.len() > 1,
    )
}

/// A search whose last statement has a `LIMIT` returns what is gathered.
pub proof fn lemma_search_whole(
    j: Json,
    how: How,
    by: Seq<Named>,
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
    tables: Seq<Table>,
)
    requires
        are_looked(filter, stages, tables),
        ends_limited(filter, stages),
        given(j, how, by, gathered(filter, stages, tables)),
    ensures
        given(j, how, by, searching(filter, stages)),
{
    let (from, to) = (gathered(filter, stages, tables), searching(filter, stages));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        lemma_search_gives(s, filter, stages, tables, out, out);
    }
    lemma_given_wider(j, how, by, from, to);
}

/// Another returns the first of them, as many as a search returns.
pub proof fn lemma_search_first(
    j: Json,
    how: How,
    by: Seq<Named>,
    filter: Seq<(Part, ByteSpan)>,
    stages: Seq<Stage>,
    tables: Seq<Table>,
)
    requires
        are_looked(filter, stages, tables),
        !ends_limited(filter, stages),
        given(
            j,
            how,
            by,
            then(
                gathered(filter, stages, tables),
                |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::is_first(
                        s,
                        results::known(stages, filter.len() > 0, stages.len() as int),
                        3000 as nat,
                        before,
                        out,
                    ),
            ),
        ),
    ensures
        given(j, how, by, searching(filter, stages)),
{
    let all = gathered(filter, stages, tables);
    let k = results::known(stages, filter.len() > 0, stages.len() as int);
    let top = |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::is_first(s, k, 3000 as nat, before, out);
    let (from, to) = (then(all, top), searching(filter, stages));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let rows = choose|rows: Seq<Row>| #[trigger] all(s, rows) && top(s, rows, out);
        lemma_search_gives(s, filter, stages, tables, rows, out);
    }
    lemma_given_wider(j, how, by, from, to);
}

} // verus!
