//! What the steps of a search give together, as `results` says each statement, stage and
//! search does: the lemmas of `stages`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
use opentide_exabeam::statements::{Each, Limited, Selected, Stage, Stages, Statement};
use opentide_semantics::env::Scope;
use opentide_semantics::json::Json;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::given::{
    How, May, beside, boxing, given, gives_so, is_read, lemma_given_named, lemma_given_twice,
    lemma_given_wider, rows_of, setting, then,
};
use super::meaning::{self, Named, looks_in, value_of};
use super::results::{self, Known, Row, Setting, asked, asked_names, passes};
use super::stages::{first_filter, staged, staging, stating};
use crate::made::says_plan;
use crate::session::refers;

verus! {

// ---- The plans that have a name
/// Whether no two of them have one name.
pub open spec fn apart(named: Seq<(Text, Json)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0
}

// ---- The steps of a statement
/// The step that adds what `RGX_EXTRACT` takes.
pub open spec fn widening(k: Known, columns: Seq<Selected>) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>| results::is_widened(s, k, columns, before, out)
}

/// The step of the columns of a `SELECT`, where each has a name.
pub open spec fn choosing(
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
) -> spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::is_selected(
            s,
            k,
            of,
            columns,
            later,
            before,
            out,
        )
}

/// The step of a statement before its `LIMIT`.
pub open spec fn making(k: Known, of: Statement, later: Seq<Stage>) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::makes(s, k, of, later, before, out)
}

/// The rows that a statement reads: those before it, or, where its `FROM` names no result
/// before it, what Exabeam answers for that `FROM`.
pub open spec fn arrived(may: May, reads: bool, from: ByteSpan) -> May {
    if reads {
        may
    } else {
        then(may, boxing(from))
    }
}

/// Whether a statement is a `DISTINCT` over every column, of which no page says which
/// columns it compares.
pub open spec fn compares_all(of: Statement, columns: Seq<Selected>) -> bool {
    !results::groups(of) && results::is_distinct(of) && results::shows_all(columns)
}

/// What the filter of a `SELECT` can read.
pub open spec fn early(k: Known, columns: Seq<Selected>) -> Known {
    Known { shown: k.shown + results::early_names(k, columns), ..k }
}

/// A statement of which no page says what it gives is answered by Exabeam.
pub proof fn lemma_statement_unread(
    j: Json,
    how: How,
    may: May,
    k: Known,
    of: Statement,
    at: ByteSpan,
    later: Seq<Stage>,
)
    requires
        given(j, how, Seq::empty(), then(may, boxing(at))),
        results::unread(results::start(k, of), of),
    ensures
        given(j, how, Seq::empty(), then(may, stating(k, of, at, later))),
{
    let (from, to) = (then(may, boxing(at)), then(may, stating(k, of, at, later)));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let before = choose|before: Seq<Row>| #[trigger]
            may(s, before) && boxing(at)(s, before, out);
        let step = stating(k, of, at, later);
        assert(step(s, before, out));
    }
    lemma_given_wider(j, how, Seq::empty(), from, to);
}

/// What a statement gives of the rows that it reads is what may come of it.
proof fn lemma_may_give(
    s: Setting,
    k: Known,
    of: Statement,
    at: ByteSpan,
    later: Seq<Stage>,
    may: May,
    before: Seq<Row>,
    out: Seq<Row>,
)
    requires
        !results::unread(results::start(k, of), of),
        arrived(may, results::reads_before(of, k), results::from_at(of))(s, before),
        results::gives(s, results::start(k, of), of, later, before, out),
    ensures
        then(may, stating(k, of, at, later))(s, out),
{
    let step = stating(k, of, at, later);
    if results::reads_before(of, k) {
        assert(may(s, before));
        assert(step(s, before, out));
    } else {
        let from = results::from_at(of);
        let first = choose|first: Seq<Row>| #[trigger]
            may(s, first) && boxing(from)(s, first, before);
        assert(results::is_boxed(s, from, first, before));
        assert(results::gives(s, results::as_events(), of, later, before, out));
        assert(step(s, first, out));
    }
}

/// A statement with no `LIMIT` gives what it makes.
pub proof fn lemma_statement_whole(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    of: Statement,
    at: ByteSpan,
    later: Seq<Stage>,
)
    requires
        given(
            j,
            how,
            by,
            then(
                arrived(may, results::reads_before(of, k), results::from_at(of)),
                making(results::start(k, of), of, later),
            ),
        ),
        !results::unread(results::start(k, of), of),
        of.limit is None,
    ensures
        given(j, how, by, then(may, stating(k, of, at, later))),
{
    let start = results::start(k, of);
    let came = arrived(may, results::reads_before(of, k), results::from_at(of));
    let (from, to) = (then(came, making(start, of, later)), then(may, stating(k, of, at, later)));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let before = choose|before: Seq<Row>| #[trigger]
            came(s, before) && making(start, of, later)(s, before, out);
        assert(results::makes(s, start, of, later, before, out));
        assert(results::gives(s, start, of, later, before, out));
        lemma_may_give(s, k, of, at, later, may, before, out);
    }
    lemma_given_wider(j, how, by, from, to);
}

/// One with a `LIMIT` gives the first of what it makes.
pub proof fn lemma_statement_limit(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    of: Statement,
    at: ByteSpan,
    later: Seq<Stage>,
    n: u32,
)
    requires
        !results::unread(results::start(k, of), of),
        of.limit matches Some((most, _)) && most == n,
        given(
            j,
            how,
            by,
            then(
                then(
                    arrived(may, results::reads_before(of, k), results::from_at(of)),
                    making(results::start(k, of), of, later),
                ),
                |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::is_first(
                        s,
                        results::after(results::start(k, of), of, later),
                        n as nat,
                        before,
                        out,
                    ),
            ),
        ),
    ensures
        given(j, how, by, then(may, stating(k, of, at, later))),
{
    let start = results::start(k, of);
    let came = arrived(may, results::reads_before(of, k), results::from_at(of));
    let top = |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::is_first(s, results::after(start, of, later), n as nat, before, out);
    let made = then(came, making(start, of, later));
    let (from, to) = (then(made, top), then(may, stating(k, of, at, later)));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let rows = choose|rows: Seq<Row>| #[trigger] made(s, rows) && top(s, rows, out);
        let before = choose|before: Seq<Row>| #[trigger]
            came(s, before) && making(start, of, later)(s, before, rows);
        assert(results::makes(s, start, of, later, before, rows));
        assert(results::gives(s, start, of, later, before, out));
        lemma_may_give(s, k, of, at, later, may, before, out);
    }
    lemma_given_wider(j, how, by, from, to);
}

/// Whether a statement has a meaning depends only on the names that can be read.
pub proof fn lemma_unread_same(a: Known, b: Known, of: Statement)
    requires
        a.shown == b.shown,
        a.closed == b.closed,
        a.before == b.before,
    ensures
        results::unread(a, of) == results::unread(b, of),
{
    assert(asked_names(a) == asked_names(b));
    if results::listed_columns(of) is Some {
        let columns = results::listed_columns(of)->0;
        assert(asked_names(results::with_names(a, columns)) == asked_names(
            results::with_names(b, columns),
        ));
    }
}

/// The steps of a `SELECT` are what it makes of the rows that it reads.
proof fn lemma_chosen_rows(
    s: Setting,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
    may: May,
    out: Seq<Row>,
)
    requires
        results::listed_columns(of) == Some(columns),
        !compares_all(of, columns),
        then(
            then(then(may, widening(k, columns)), finding_in(k, of, columns)),
            choosing(results::with_names(k, columns), of, columns, later),
        )(s, out),
    ensures
        then(may, making(k, of, later))(s, out),
{
    let named = results::with_names(k, columns);
    let wide_may = then(may, widening(k, columns));
    let found_may = then(wide_may, finding_in(k, of, columns));
    let found = choose|found: Seq<Row>| #[trigger]
        found_may(s, found) && choosing(named, of, columns, later)(s, found, out);
    let wide = choose|wide: Seq<Row>| #[trigger]
        wide_may(s, wide) && finding_in(k, of, columns)(s, wide, found);
    let before = choose|before: Seq<Row>| #[trigger]
        may(s, before) && widening(k, columns)(s, before, wide);
    let step = making(k, of, later);
    lemma_found(s, k, of, columns, wide, found);
    assert(results::is_widened(s, k, columns, before, wide));
    assert(results::is_selected(s, named, of, columns, later, found, out));
    assert(results::makes(s, k, of, later, before, out));
    assert(step(s, before, out));
}

/// The filter of a `SELECT`, with the names that it can read.
pub open spec fn finding_in(k: Known, of: Statement, columns: Seq<Selected>) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    super::stages::finding(early(results::with_names(k, columns), columns), of.filters@)
}

/// The same of a plan.
pub proof fn lemma_chosen(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
)
    requires
        results::listed_columns(of) == Some(columns),
        !compares_all(of, columns),
        given(
            j,
            how,
            by,
            then(
                then(then(may, widening(k, columns)), finding_in(k, of, columns)),
                choosing(results::with_names(k, columns), of, columns, later),
            ),
        ),
    ensures
        given(j, how, by, then(may, making(k, of, later))),
{
    let from = then(
        then(then(may, widening(k, columns)), finding_in(k, of, columns)),
        choosing(results::with_names(k, columns), of, columns, later),
    );
    let to = then(may, making(k, of, later));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        lemma_chosen_rows(s, k, of, columns, later, may, out);
    }
    lemma_given_wider(j, how, by, from, to);
}

/// And of a `DISTINCT` over every column: what Exabeam answers for it over what is
/// selected.
pub proof fn lemma_chosen_whole(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
)
    requires
        results::listed_columns(of) == Some(columns),
        compares_all(of, columns),
        given(
            j,
            how,
            by,
            then(
                then(
                    then(then(may, widening(k, columns)), finding_in(k, of, columns)),
                    choosing(results::with_names(k, columns), of, columns, later),
                ),
                boxing(of.select->0.at),
            ),
        ),
    ensures
        given(j, how, by, then(may, making(k, of, later))),
{
    let named = results::with_names(k, columns);
    let chosen = then(
        then(then(may, widening(k, columns)), finding_in(k, of, columns)),
        choosing(named, of, columns, later),
    );
    let at = of.select->0.at;
    let (from, to) = (then(chosen, boxing(at)), then(may, making(k, of, later)));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let mid = choose|mid: Seq<Row>| #[trigger] chosen(s, mid) && boxing(at)(s, mid, out);
        let wide_may = then(may, widening(k, columns));
        let found_may = then(wide_may, finding_in(k, of, columns));
        let found = choose|found: Seq<Row>| #[trigger]
            found_may(s, found) && choosing(named, of, columns, later)(s, found, mid);
        let wide = choose|wide: Seq<Row>| #[trigger]
            wide_may(s, wide) && finding_in(k, of, columns)(s, wide, found);
        let before = choose|before: Seq<Row>| #[trigger]
            may(s, before) && widening(k, columns)(s, before, wide);
        lemma_found(s, k, of, columns, wide, found);
        assert(results::is_widened(s, k, columns, before, wide));
        assert(results::is_selected(s, named, of, columns, later, found, mid));
        assert(results::is_boxed(s, at, mid, out));
        assert(results::makes(s, k, of, later, before, out));
        let step = making(k, of, later);
        assert(step(s, before, out));
    }
    lemma_given_wider(j, how, by, from, to);
}

/// What the filter of a `SELECT` finds is what `results` says its filters keep.
proof fn lemma_found(
    s: Setting,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    wide: Seq<Row>,
    found: Seq<Row>,
)
    requires
        results::listed_columns(of) == Some(columns),
        finding_in(k, of, columns)(s, wide, found),
    ensures
        found == results::filtered(s, results::with_names(k, columns), of, wide),
{
    let named = results::with_names(k, columns);
    let one = |row: Row| passes(asked(s, early(named, columns), row.row), of.filters@);
    let two = |row: Row|
        passes(
            asked(
                s,
                Known { shown: named.shown + results::early_names(named, columns), ..named },
                row.row,
            ),
            of.filters@,
        );
    assert(one =~= two);
}

/// A statement with no `SELECT` and no order keeps what its filters find.
pub proof fn lemma_kept(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    of: Statement,
    later: Seq<Stage>,
)
    requires
        given(j, how, by, then(may, super::stages::finding(k, of.filters@))),
        results::listed_columns(of) is None,
        of.order is None,
    ensures
        given(j, how, by, then(may, making(k, of, later))),
{
    let find = super::stages::finding(k, of.filters@);
    let (from, to) = (then(may, find), then(may, making(k, of, later)));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let before = choose|before: Seq<Row>| #[trigger] may(s, before) && find(s, before, out);
        let one = |row: Row| passes(asked(s, k, row.row), of.filters@);
        assert(out == before.filter(one));
        assert(results::makes(s, k, of, later, before, out));
        let step = making(k, of, later);
        assert(step(s, before, out));
    }
    lemma_given_wider(j, how, by, from, to);
}

/// What holds of the rows sorted one way holds of what they give sorted another.
proof fn lemma_given_over(j: Json, how: How, by: Seq<Named>, into: Seq<Named>, may: May, next: May)
    requires
        given(j, how, by, may),
        forall|s: Setting, t: opentide_semantics::env::Table| #[trigger]
            may(s, rows_of(s.env, by, t)) ==> next(s, rows_of(s.env, into, t)),
    ensures
        given(j, how, into, next),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        into,
        next,
    ) by {
        assert(gives_so(p, how, w, at, by, may));
        let s = setting(how, w, at);
        let t = table(w, p, at)->Ok_0;
        assert(may(s, rows_of(s.env, by, t)));
    }
}

/// The same with an order, which changes what sorts the rows and no row.
pub proof fn lemma_kept_sorted(
    j: Json,
    how: How,
    by: Seq<Named>,
    into: Seq<Named>,
    may: May,
    k: Known,
    of: Statement,
    later: Seq<Stage>,
)
    requires
        given(j, how, by, then(may, super::stages::finding(k, of.filters@))),
        results::listed_columns(of) is None,
        of.order is Some,
        forall|s: Setting, row: Record| #[trigger]
            super::given::place_of(s.env, into, row) == (of.order->0).0@.map_values(
                |field: (String, Option<bool>)|
                    {
                        let q = asked(s, k, row);
                        value_of(q, meaning::field_of(q, field.0@))
                    },
            ),
    ensures
        given(j, how, into, then(may, making(k, of, later))),
{
    let find = super::stages::finding(k, of.filters@);
    let fields = (of.order->0).0@;
    let (from, to) = (then(may, find), then(may, making(k, of, later)));
    assert forall|s: Setting, t: opentide_semantics::env::Table| #[trigger]
        from(s, rows_of(s.env, by, t)) implies to(s, rows_of(s.env, into, t)) by {
        let rows = rows_of(s.env, by, t);
        let before = choose|before: Seq<Row>| #[trigger] may(s, before) && find(s, before, rows);
        let one = |row: Row| passes(asked(s, k, row.row), of.filters@);
        assert(rows == results::filtered(s, k, of, before));
        let sorted = results::sorted_by(s, k, fields, rows);
        let other = rows_of(s.env, into, t);
        assert(sorted =~= other) by {
            assert forall|i: int| 0 <= i < t.len() implies #[trigger] sorted[i] == other[i] by {
                assert(rows[i].row == t[i].row);
                assert(super::given::place_of(s.env, into, t[i].row) =~= sorted[i].place);
            }
        }
        assert(results::makes(s, k, of, later, before, other));
        let step = making(k, of, later);
        assert(step(s, before, other));
    }
    lemma_given_over(j, how, by, into, from, to);
}

// ---- Boxes
/// A stage of which no page says what it gives is answered by Exabeam.
pub proof fn lemma_stage_unread(
    j: Json,
    how: How,
    may: May,
    k: Known,
    of: Stage,
    preceded: bool,
    later: Seq<Stage>,
)
    requires
        given(j, how, Seq::empty(), then(may, boxing(of.at))),
        results::unread_stage(k, of, preceded),
    ensures
        given(j, how, Seq::empty(), then(may, staging(k, of, preceded, later))),
{
    let (from, to) = (then(may, boxing(of.at)), then(may, staging(k, of, preceded, later)));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let before = choose|before: Seq<Row>| #[trigger]
            may(s, before) && boxing(of.at)(s, before, out);
        let step = staging(k, of, preceded, later);
        assert(step(s, before, out));
    }
    lemma_given_wider(j, how, Seq::empty(), from, to);
}

// ---- Stages
/// Before the first stage there is what there was.
pub proof fn lemma_staged_none(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    stages: Seq<Stage>,
    preceded: bool,
)
    requires
        given(j, how, by, may),
    ensures
        given(j, how, by, then(may, staged(stages, preceded, 0))),
{
    let step = staged(stages, preceded, 0);
    let to = then(may, step);
    assert forall|s: Setting, out: Seq<Row>| #[trigger] may(s, out) implies to(s, out) by {
        assert(step(s, out, out));
    }
    lemma_given_wider(j, how, by, may, to);
}

/// What the first stages give, and the next one of it, is what one more gives.
proof fn lemma_stages_more(
    s: Setting,
    stages: Seq<Stage>,
    preceded: bool,
    n: int,
    start: Seq<Row>,
    before: Seq<Row>,
    out: Seq<Row>,
)
    requires
        0 < n <= stages.len(),
        results::stages_give(s, stages, preceded, n - 1, start, before),
        results::stage_gives(
            s,
            results::known(stages, preceded, n - 1),
            stages[n - 1],
            preceded || n > 1,
            stages.skip(n),
            before,
            out,
        ),
    ensures
        results::stages_give(s, stages, preceded, n, start, out),
{
    assert(results::is_between(before));
}

/// One more stage is one stage more.
pub proof fn lemma_staged_one(
    j: Json,
    how: How,
    by: Seq<Named>,
    may: May,
    stages: Seq<Stage>,
    preceded: bool,
    i: int,
)
    requires
        0 <= i < stages.len(),
        given(
            j,
            how,
            by,
            then(
                then(may, staged(stages, preceded, i)),
                staging(
                    results::known(stages, preceded, i),
                    stages[i],
                    preceded || i > 0,
                    stages.skip(i + 1),
                ),
            ),
        ),
    ensures
        given(j, how, by, then(may, staged(stages, preceded, i + 1))),
{
    let one = staged(stages, preceded, i);
    let two = staging(
        results::known(stages, preceded, i),
        stages[i],
        preceded || i > 0,
        stages.skip(i + 1),
    );
    let both = staged(stages, preceded, i + 1);
    assert forall|s: Setting, a: Seq<Row>, b: Seq<Row>, c: Seq<Row>|
        #![trigger one(s, a, b), two(s, b, c)]
        one(s, a, b) && two(s, b, c) implies both(s, a, c) by {
        assert((preceded || i + 1 > 1) == (preceded || i > 0));
        assert(results::stages_give(s, stages, preceded, i + 1 - 1, a, b));
        assert(results::known(stages, preceded, i + 1 - 1) == results::known(stages, preceded, i));
        assert(stages[i + 1 - 1] == stages[i]);
        lemma_stages_more(s, stages, preceded, i + 1, a, b, c);
    }
    lemma_given_twice(j, how, by, may, one, two, both);
}

/// A plan that may have been given a name gives what it gave.
pub proof fn lemma_given_eased(
    j: Json,
    r: Json,
    how: How,
    named: Seq<(Text, Json)>,
    by: Seq<Named>,
    may: May,
)
    requires
        given(j, how, by, may),
        r == j && named == how.named || exists|name: Text|
            named == how.named.push((name, j)) && #[trigger] refers(r, name),
    ensures
        given(r, beside(how, named), by, may),
{
    if r == j && named == how.named {
        assert(beside(how, named) == how);
    } else {
        let name = choose|name: Text|
            named == how.named.push((name, j)) && #[trigger] refers(r, name);
        lemma_given_named(j, r, name, how, by, may);
    }
}

// ---- FOREACH
/// The statement that is repeated gives of the events what may come of it, so the rows
/// of the values, one after the other, are what `FOREACH` may give.
pub proof fn lemma_each(
    j: Json,
    how: How,
    may: May,
    k: Known,
    at: ByteSpan,
    each: Each,
    preceded: bool,
    later: Seq<Stage>,
    field: String,
    inner: Statement,
    limit: Option<(u32, ByteSpan)>,
)
    requires
        preceded,
        each.field == Some(field),
        !(each.limit is Unread),
        results::repeated(each) == Some(inner),
        limit == match each.limit {
            Limited::Rows(rows, place) => Some((rows, place)),
            Limited::Absent | Limited::Unread => None,
        },
        given(
            j,
            how,
            Seq::empty(),
            then(
                may,
                |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::repeats(
                        s,
                        k,
                        field@,
                        match limit {
                            Some((most, _)) => Some(most as nat),
                            None => None,
                        },
                        then(
                            |s: Setting, out: Seq<Row>| out == s.events,
                            stating(results::as_events(), inner, each.inner->0.at, Seq::empty()),
                        ),
                        before,
                        out,
                    ),
            ),
        ),
    ensures
        given(
            j,
            how,
            Seq::empty(),
            then(may, staging(k, Stage { at, says: Stages::Each(each) }, preceded, later)),
        ),
{
    let events = |s: Setting, out: Seq<Row>| out == s.events;
    let own = then(events, stating(results::as_events(), inner, each.inner->0.at, Seq::empty()));
    let each_of = |s: Setting, found: Seq<Row>|
        results::may_give(s, results::as_events(), inner, each.inner->0.at, Seq::empty(), s.events, found);
    assert(own =~= each_of) by {
        assert forall|s: Setting, found: Seq<Row>| #[trigger]
            own(s, found) == each_of(s, found) by {
            let step = stating(results::as_events(), inner, each.inner->0.at, Seq::empty());
            if each_of(s, found) {
                assert(events(s, s.events));
                assert(step(s, s.events, found));
            }
        }
    }
    let most = match limit {
        Some((most, _)) => Some(most as nat),
        None => None,
    };
    let repeating = |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::repeats(
            s,
            k,
            field@,
            match limit {
                Some((most, _)) => Some(most as nat),
                None => None,
            },
            own,
            before,
            out,
        );
    let stage = Stage { at, says: Stages::Each(each) };
    let step = staging(k, stage, preceded, later);
    let (from, to) = (then(may, repeating), then(may, step));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let before = choose|before: Seq<Row>| #[trigger]
            may(s, before) && repeating(s, before, out);
        assert(results::repeats(s, k, field@, most, each_of, before, out));
        assert(results::gives_each(s, k, each, before, out));
        assert(step(s, before, out));
    }
    lemma_given_wider(j, how, Seq::empty(), from, to);
}

/// The tables that the filter and the stages look in are those that the search does.
pub proof fn lemma_looked(filter: Seq<(Part, ByteSpan)>, stages: Seq<Stage>, table: Text)
    requires
        filter.len() <= 1,
    ensures
        results::looks_anywhere(first_filter(filter), stages, table) <==> (exists|i: int|
            0 <= i < filter.len() && looks_in((#[trigger] filter[i]).0, table)) || exists|i: int|
            0 <= i < stages.len() && #[trigger] results::nth_looks_in(
                stages,
                first_filter(filter) is Some,
                i,
                table,
            ),
{
    if filter.len() > 0 {
        assert(filter[0] == filter[0]);
    }
}

} // verus!
