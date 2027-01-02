//! What `mv-apply` makes row by row, and what an expansion followed by the same stages makes of
//! all rows at once (#5243).
//!
//! [`lemma_applied_allows`]: of a pipeline of `where` and `extend`, every outcome of the rows
//! after `mv-expand` and the stages is one of `mv-apply`'s, where [`fits`] and
//! [`gives_back`] hold. Said of rows,
//! not of columns.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each_row};
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::meaning::Asked;
use super::meaning::Tabled;
use super::meaning::tables::expanded::{
    applied, applied_stages, applies, apply_at, apply_rows, expand_at, expanded, expands,
    given_back, names_once, outcomes, stages_of, sub_table, well_listed,
};
use super::meaning::tables::named::{gives_many, items_of, made_at, made_rows, refuses_items};
use super::meaning::tables::rows::{
    Rows, alike, alike_rows, exactly, picks, read_as, row_by_row, then,
};
use super::meaning::tables::shapes::item_types;
use super::meaning::tables::{on_row, step, where_at, where_rows};
use super::staged::after_stages;
use super::tree::{Does, Expand, Stage};

verus! {

/// What two parts of some rows give together: the first stop, else the rows of both.
pub(in crate::kql) open spec fn joined(g: Fate<Seq<Record>>, h: Fate<Seq<Record>>) -> Fate<
    Seq<Record>,
> {
    match g {
        Err(stop) => Err(stop),
        Ok(x) => match h {
            Err(stop) => Err(stop),
            Ok(y) => Ok(x + y),
        },
    }
}

/// The rows of `n + m` places are those of the first `n` and then those of the rest.
proof fn lemma_each_split(
    n: nat,
    m: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    rest: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < m ==> #[trigger] rest(i) == f(n + i),
    ensures
        each_row(n + m, f) == joined(each_row(n, f), each_row(m, rest)),
    decreases m,
{
    if m == 0 {
        if let Ok(x) = each_row(n, f) {
            assert(x + Seq::<Record>::empty() =~= x);
        }
    } else {
        let k = (m - 1) as nat;
        lemma_each_split(n, k, f, rest);
        assert(rest(m - 1) == f(n + m - 1));
        if let Ok(x) = each_row(n, f) {
            if let (Ok(y), Ok(more)) = (each_row(k, rest), rest(m - 1)) {
                assert((x + y) + more =~= x + (y + more));
            }
        }
    }
}

/// Whether what a stage makes of a row depends on that row alone: not on the rows around it,
/// which `prev` and its like read.
pub(in crate::kql) open spec fn one_row(
    at: spec_fn(Seq<Record>) -> spec_fn(int, Fate<Seq<Record>>) -> bool,
) -> bool {
    forall|a: Seq<Record>, i: int, b: Seq<Record>, j: int, g: Fate<Seq<Record>>|
        0 <= i < a.len() && 0 <= j < b.len() && a[i] == b[j] ==> (#[trigger] at(a)(i, g))
            == #[trigger] at(b)(j, g)
}

/// An outcome of such a stage over two lots of rows is one over each, together.
pub(in crate::kql) proof fn lemma_by_row_split(
    at: spec_fn(Seq<Record>) -> spec_fn(int, Fate<Seq<Record>>) -> bool,
    a: Seq<Record>,
    b: Seq<Record>,
    f: Fate<Seq<Record>>,
) -> (parts: (Fate<Seq<Record>>, Fate<Seq<Record>>))
    requires
        one_row(at),
        row_by_row((a + b).len(), at(a + b))(f),
    ensures
        row_by_row(a.len(), at(a))(parts.0),
        row_by_row(b.len(), at(b))(parts.1),
        f == joined(parts.0, parts.1),
{
    let all = a + b;
    let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
        picks(all.len(), at(all), pick, f);
    let rest = |i: int| pick(a.len() + i);
    lemma_each_split(a.len(), b.len(), pick, rest);
    let g = each_row(a.len(), pick);
    let h = each_row(b.len(), rest);
    assert forall|i: int| 0 <= i < a.len() implies at(a)(i, #[trigger] pick(i)) by {
        assert(at(all)(i, pick(i)));
        assert(all[i] == a[i]);
    }
    assert forall|i: int| 0 <= i < b.len() implies at(b)(i, #[trigger] rest(i)) by {
        assert(at(all)(a.len() + i, pick(a.len() + i)));
        assert(all[a.len() + i] == b[i]);
    }
    assert(picks(a.len(), at(a), pick, g));
    assert(picks(b.len(), at(b), rest, h));
    (g, h)
}

/// The stages of an `mv-apply` make of its start what they make of any table, where none is a
/// `sort`.
pub(in crate::kql) proof fn lemma_applied_stages(q: Asked, start: Tabled, s: Stage, n: nat)
    requires
        s.is matches Does::Apply(_, stages, _) && n <= stages@.len() && forall|i: int|
            0 <= i < n ==> !((#[trigger] stages@[i]).is is Sort),
    ensures
        s.is matches Does::Apply(_, stages, _) && applied_stages(q, start, s, n) == after_stages(
            q,
            start,
            stages@,
            n,
        ),
    decreases n,
{
    if 0 < n {
        lemma_applied_stages(q, start, s, (n - 1) as nat);
        if let Does::Apply(_, stages, _) = s.is {
            assert(!(stages@[n - 1].is is Sort));
        }
    }
}

// ------------------------------------------------------------------ the theorem
/// What a `where` or an `extend` makes of the row with each number.
pub(in crate::kql) open spec fn stage_at(q: Asked, t: Tabled, of: Stage) -> spec_fn(
    Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool {
    |rows: Seq<Record>|
        match of.is {
            Does::Where(Some(e)) => where_at(q, t, e, rows),
            _ => made_at(q, t, of, rows),
        }
}

/// Whether a stage is a `where`, or an `extend` of one value to an item, that Kusto takes.
pub(in crate::kql) open spec fn is_plain(t: Tabled, of: Stage) -> bool {
    match of.is {
        Does::Where(Some(_)) => true,
        Does::Extend(_) => !gives_many(of) && !refuses_items(t.columns, of),
        _ => false,
    }
}

/// The outcomes of the first `n` stages over a table with the expansion's columns and these
/// outcomes.
pub(in crate::kql) open spec fn from(
    q: Asked,
    t: Tabled,
    x: Expand,
    of: Seq<Stage>,
    may: Rows,
    n: nat,
) -> Rows {
    after_stages(q, Tabled { may, ..sub_table(t, x, Seq::empty()) }, of, n).may
}

/// The same over these rows.
pub(in crate::kql) open spec fn run(
    q: Asked,
    t: Tabled,
    x: Expand,
    of: Seq<Stage>,
    n: nat,
    rows: Seq<Record>,
) -> Rows {
    from(q, t, x, of, exactly(Ok(rows)), n)
}

/// The table that the stage with number `k` is said of, but for its rows.
pub(in crate::kql) open spec fn table_of(
    q: Asked,
    t: Tabled,
    x: Expand,
    of: Seq<Stage>,
    k: nat,
) -> Tabled {
    after_stages(q, sub_table(t, x, Seq::empty()), of, k)
}

/// The table with these outcomes.
pub(in crate::kql) open spec fn said_of(t: Tabled, may: Rows) -> Tabled {
    Tabled { may, ..t }
}

/// Each stage is a `where` or a plain `extend`.
#[verifier::opaque]
pub(in crate::kql) open spec fn plain_stages(
    q: Asked,
    t: Tabled,
    x: Expand,
    of: Seq<Stage>,
) -> bool {
    forall|k: int| 0 <= k < of.len() ==> is_plain(table_of(q, t, x, of, k as nat), #[trigger] of[k])
}

/// Each stage reads one row alone, whatever rows its table is said to have.
#[verifier::opaque]
pub(in crate::kql) open spec fn alone(q: Asked, t: Tabled, x: Expand, of: Seq<Stage>) -> bool {
    forall|
        k: int,
        m1: Rows,
        m2: Rows,
        a: Seq<Record>,
        i: int,
        b: Seq<Record>,
        j: int,
        g: Fate<Seq<Record>>,
    |
        0 <= k < of.len() && 0 <= i < a.len() && 0 <= j < b.len() && a[i] == b[j] ==> (
        #[trigger] stage_at(q, said_of(table_of(q, t, x, of, k as nat), m1), of[k])(a)(i, g)) == (
        #[trigger] stage_at(q, said_of(table_of(q, t, x, of, k as nat), m2), of[k])(b)(j, g))
}

/// No stage turns the rule off ([`Stop::Off`]): a stop of the run is then one and the same,
/// whichever row comes first.
#[verifier::opaque]
pub(in crate::kql) open spec fn quiet(q: Asked, t: Tabled, x: Expand, of: Seq<Stage>) -> bool {
    forall|k: int, a: Seq<Record>, i: int, g: Fate<Seq<Record>>|
        0 <= k < of.len() && 0 <= i < a.len() && #[trigger] stage_at(
            q,
            table_of(q, t, x, of, k as nat),
            of[k],
        )(a)(i, g) ==> g != Err::<Seq<Record>, Stop>(Stop::Off)
}

/// Whether there is an outcome of a stage at a row.
pub(in crate::kql) open spec fn has_at(
    at: spec_fn(int, Fate<Seq<Record>>) -> bool,
    i: int,
) -> bool {
    exists|g: Fate<Seq<Record>>| #[trigger] at(i, g)
}

/// Each stage has an outcome at each row.
#[verifier::opaque]
pub(in crate::kql) open spec fn lively(q: Asked, t: Tabled, x: Expand, of: Seq<Stage>) -> bool {
    forall|k: int, a: Seq<Record>, i: int|
        0 <= k < of.len() && 0 <= i < a.len() ==> #[trigger] has_at(
            stage_at(q, table_of(q, t, x, of, k as nat), of[k])(a),
            i,
        )
}

/// No expansion of a row turns the rule off.
#[verifier::opaque]
pub(in crate::kql) open spec fn quiet_lists(q: Asked, t: Tabled, s: Stage) -> bool {
    forall|row: Record, g: Fate<Seq<Record>>| #[trigger]
        expands(q, t, s, row, g) ==> g != Err::<Seq<Record>, Stop>(Stop::Off)
}

/// `mv-apply` gives back, of each row of the table, each row that its pipeline made of it, as
/// KQL reads it.
#[verifier::opaque]
pub(in crate::kql) open spec fn gives_back(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
) -> bool {
    forall|rows: Seq<Record>, i: int, r: Seq<Record>, made: Seq<Record>|
        (t.may)(Ok(rows)) && 0 <= i < rows.len() && #[trigger] expands(q, t, s, rows[i], Ok(r))
            && #[trigger] run(q, t, x, of, of.len(), r)(Ok(made)) ==> alike_rows(
            t.stored,
            given_back(t, x, applied_stages(q, sub_table(t, x, r), s, of.len()), rows[i], made),
            made,
        )
}

/// What the proof needs of an `mv-apply` of `t` and of stages `of`, which need not be its
/// own: of `s` it reads the lists alone. What is given back of the rows that `of` make is
/// [`gives_back`].
pub(in crate::kql) open spec fn fits(q: Asked, t: Tabled, s: Stage, of: Seq<Stage>) -> bool {
    match s.is {
        Does::Apply(x, ..) => {
            &&& well_listed(t, x)
            &&& !x.as_arrays
            &&& names_once(t.columns, x) && x.index is None
            &&& plain_stages(q, t, x, of)
            &&& alone(q, t, x, of)
            &&& quiet(q, t, x, of)
            &&& lively(q, t, x, of)
            &&& quiet_lists(q, t, s)
        },
        _ => false,
    }
}

/// The columns after some stages do not depend on the rows before them.
proof fn lemma_shapes(q: Asked, t: Tabled, x: Expand, of: Seq<Stage>, may: Rows, n: nat)
    requires
        n <= of.len(),
        plain_stages(q, t, x, of),
    ensures
        after_stages(q, Tabled { may, ..sub_table(t, x, Seq::empty()) }, of, n) == (Tabled {
            may: from(q, t, x, of, may, n),
            ..table_of(q, t, x, of, n)
        }),
    decreases n,
{
    reveal(plain_stages);
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_shapes(q, t, x, of, may, k);
        let a = table_of(q, t, x, of, k);
        let b = Tabled { may: from(q, t, x, of, may, k), ..a };
        let st = of[n - 1];
        assert(is_plain(a, st));
        if let Does::Extend(_) = st.is {
            lemma_types(q, a, b, st, items_of(st).len());
        }
    }
}

/// The types of an `extend`'s items do not depend on the rows.
pub(in crate::kql) proof fn lemma_types(q: Asked, a: Tabled, b: Tabled, s: Stage, n: nat)
    requires
        a.columns == b.columns,
        a.open == b.open,
        a.stored == b.stored,
        a.given == b.given,
    ensures
        item_types(q, a, s, n) == item_types(q, b, s, n),
    decreases n,
{
    assert(on_row(q, a, Seq::empty()) == on_row(q, b, Seq::empty()));
    if 0 < n {
        lemma_types(q, a, b, s, (n - 1) as nat);
    }
}

/// What the stage after the first `k` makes of one outcome of theirs.
pub(in crate::kql) open spec fn step_of(
    q: Asked,
    t: Tabled,
    x: Expand,
    of: Seq<Stage>,
    k: nat,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    match g {
        Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
        Ok(r) => row_by_row(r.len(), stage_at(q, table_of(q, t, x, of, k), of[k as int])(r))(f),
    }
}

/// Stages that say the same of each row make the same of rows.
proof fn lemma_same_picks(
    n: nat,
    one: spec_fn(int, Fate<Seq<Record>>) -> bool,
    two: spec_fn(int, Fate<Seq<Record>>) -> bool,
    f: Fate<Seq<Record>>,
)
    requires
        forall|i: int, g: Fate<Seq<Record>>|
            0 <= i < n ==> #[trigger] one(i, g) == #[trigger] two(i, g),
    ensures
        row_by_row(n, one)(f) == row_by_row(n, two)(f),
{
    if row_by_row(n, one)(f) {
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(n, one, pick, f);
        assert forall|i: int| 0 <= i < n implies two(i, #[trigger] pick(i)) by {
            assert(one(i, pick(i)));
        }
        assert(picks(n, two, pick, f));
    }
    if row_by_row(n, two)(f) {
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(n, two, pick, f);
        assert forall|i: int| 0 <= i < n implies one(i, #[trigger] pick(i)) by {
            assert(two(i, pick(i)));
        }
        assert(picks(n, one, pick, f));
    }
}

/// One stage more is its step over each outcome of those before it.
pub(in crate::kql) proof fn lemma_one_step(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    may: Rows,
    n: nat,
    f: Fate<Seq<Record>>,
)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        0 < n <= of.len(),
    ensures
        from(q, t, x, of, may, n)(f) == exists|g: Fate<Seq<Record>>| #[trigger]
            from(q, t, x, of, may, (n - 1) as nat)(g) && step_of(q, t, x, of, (n - 1) as nat, g, f),
{
    reveal(plain_stages);
    reveal(alone);
    let k = (n - 1) as nat;
    lemma_shapes(q, t, x, of, may, k);
    let c = table_of(q, t, x, of, k);
    let before = from(q, t, x, of, may, k);
    let a = said_of(c, before);
    let st = of[n - 1];
    assert(is_plain(c, st));
    assert forall|g: Fate<Seq<Record>>| #[trigger] before(g) implies (match g {
        Err(stop) => true,
        Ok(r) => row_by_row(r.len(), stage_at(q, a, st)(r))(f) == row_by_row(
            r.len(),
            stage_at(q, c, st)(r),
        )(f),
    }) by {
        if let Ok(r) = g {
            assert(c == said_of(c, c.may));
            assert forall|i: int, h: Fate<Seq<Record>>|
                0 <= i < r.len() implies #[trigger] stage_at(q, a, st)(r)(i, h)
                == #[trigger] stage_at(q, c, st)(r)(i, h) by {
                assert(stage_at(q, said_of(c, before), of[k as int])(r)(i, h) == stage_at(
                    q,
                    said_of(c, c.may),
                    of[k as int],
                )(r)(i, h));
            }
            lemma_same_picks(r.len(), stage_at(q, a, st)(r), stage_at(q, c, st)(r), f);
        }
    }
    let after = from(q, t, x, of, may, n);
    match st.is {
        Does::Where(Some(e)) => {
            assert(after == then(before, where_rows(q, a, e)));
            assert forall|r: Seq<Record>| #[trigger]
                where_rows(q, a, e)(r)(f) == row_by_row(r.len(), stage_at(q, a, st)(r))(f) by {}
        },
        _ => {
            assert(after == then(before, made_rows(q, a, st)));
            assert forall|r: Seq<Record>| #[trigger]
                made_rows(q, a, st)(r)(f) == row_by_row(r.len(), stage_at(q, a, st)(r))(f) by {}
        },
    }
}

/// Over rows, the outcomes of the stages are those over each outcome of the rows.
pub(in crate::kql) proof fn lemma_from(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    may: Rows,
    n: nat,
    f: Fate<Seq<Record>>,
) -> (g: Fate<Seq<Record>>)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        n <= of.len(),
        from(q, t, x, of, may, n)(f),
    ensures
        may(g),
        match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(r) => run(q, t, x, of, n, r)(f),
        },
    decreases n,
{
    if n == 0 {
        f
    } else {
        lemma_one_step(q, t, s, x, of, may, n, f);
        let k = (n - 1) as nat;
        let p = choose|p: Fate<Seq<Record>>| #[trigger]
            from(q, t, x, of, may, k)(p) && step_of(q, t, x, of, k, p, f);
        let g = lemma_from(q, t, s, x, of, may, k, p);
        if let Ok(r) = g {
            lemma_one_step(q, t, s, x, of, exactly(Ok(r)), n, f);
        }
        g
    }
}

/// A stop of some places is one of one of them, and none of a row alone.
proof fn lemma_stopped_at(n: nat, pick: spec_fn(int) -> Fate<Seq<Record>>) -> (i: int)
    requires
        each_row(n, pick) is Err,
    ensures
        0 <= i < n,
        pick(i) == Err::<Seq<Record>, Stop>(each_row(n, pick)->Err_0),
        each_row(n, pick)->Err_0 != Stop::Row,
    decreases n,
{
    if each_row((n - 1) as nat, pick) is Err {
        lemma_stopped_at((n - 1) as nat, pick)
    } else {
        n - 1
    }
}

/// Where one of some places stops the run and none turns the rule off, all stop the run.
proof fn lemma_runs(n: nat, pick: spec_fn(int) -> Fate<Seq<Record>>, i: int)
    requires
        0 <= i < n,
        pick(i) == Err::<Seq<Record>, Stop>(Stop::Run),
        forall|j: int| 0 <= j < n ==> #[trigger] pick(j) != Err::<Seq<Record>, Stop>(Stop::Off),
    ensures
        each_row(n, pick) == Err::<Seq<Record>, Stop>(Stop::Run),
    decreases n,
{
    let m = (n - 1) as nat;
    if i < m {
        lemma_runs(m, pick, i);
    } else {
        assert(pick(n - 1) == Err::<Seq<Record>, Stop>(Stop::Run));
        if each_row(m, pick) is Err {
            let j = lemma_stopped_at(m, pick);
            assert(pick(j) != Err::<Seq<Record>, Stop>(Stop::Off));
        }
    }
}

/// A step has an outcome of each outcome, and neither turns the rule off nor drops the table.
proof fn lemma_next(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    may: Rows,
    n: nat,
    p: Fate<Seq<Record>>,
) -> (f: Fate<Seq<Record>>)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        0 < n <= of.len(),
        from(q, t, x, of, may, (n - 1) as nat)(p),
    ensures
        from(q, t, x, of, may, n)(f),
        step_of(q, t, x, of, (n - 1) as nat, p, f),
{
    reveal(lively);
    let k = (n - 1) as nat;
    let f = match p {
        Err(stop) => p,
        Ok(r) => {
            let at = stage_at(q, table_of(q, t, x, of, k), of[k as int])(r);
            let pick = |i: int| choose|g: Fate<Seq<Record>>| #[trigger] at(i, g);
            assert forall|i: int| 0 <= i < r.len() implies at(i, #[trigger] pick(i)) by {
                assert(has_at(at, i));
            }
            assert(picks(r.len(), at, pick, each_row(r.len(), pick)));
            each_row(r.len(), pick)
        },
    };
    assert(step_of(q, t, x, of, k, p, f));
    lemma_one_step(q, t, s, x, of, may, n, f);
    f
}

/// The stages over rows give rows, or stop the run.
proof fn lemma_ends(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    n: nat,
    rows: Seq<Record>,
    f: Fate<Seq<Record>>,
)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        n <= of.len(),
        run(q, t, x, of, n, rows)(f),
    ensures
        f is Ok || f == Err::<Seq<Record>, Stop>(Stop::Run),
    decreases n,
{
    if 0 < n {
        reveal(quiet);
        let k = (n - 1) as nat;
        lemma_one_step(q, t, s, x, of, exactly(Ok(rows)), n, f);
        let p = choose|p: Fate<Seq<Record>>| #[trigger]
            run(q, t, x, of, k, rows)(p) && step_of(q, t, x, of, k, p, f);
        lemma_ends(q, t, s, x, of, k, rows, p);
        if let Ok(r) = p {
            let at = stage_at(q, table_of(q, t, x, of, k), of[k as int])(r);
            let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                picks(r.len(), at, pick, f);
            if f is Err {
                let i = lemma_stopped_at(r.len(), pick);
                assert(at(i, pick(i)));
            }
        }
    }
}

/// Some outcome of the stages over rows.
pub(in crate::kql) proof fn lemma_some(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    n: nat,
    rows: Seq<Record>,
) -> (f: Fate<Seq<Record>>)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        n <= of.len(),
    ensures
        run(q, t, x, of, n, rows)(f),
    decreases n,
{
    if n == 0 {
        Ok(rows)
    } else {
        let p = lemma_some(q, t, s, x, of, (n - 1) as nat, rows);
        lemma_next(q, t, s, x, of, exactly(Ok(rows)), n, p)
    }
}

/// Over two lots of rows the stages make what they make of each, together.
proof fn lemma_run_split(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    n: nat,
    a: Seq<Record>,
    b: Seq<Record>,
    f: Fate<Seq<Record>>,
) -> (parts: (Fate<Seq<Record>>, Fate<Seq<Record>>))
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        n <= of.len(),
        run(q, t, x, of, n, a + b)(f),
    ensures
        run(q, t, x, of, n, a)(parts.0),
        run(q, t, x, of, n, b)(parts.1),
        f == joined(parts.0, parts.1),
    decreases n,
{
    if n == 0 {
        (Ok(a), Ok(b))
    } else {
        let k = (n - 1) as nat;
        lemma_one_step(q, t, s, x, of, exactly(Ok(a + b)), n, f);
        let p = choose|p: Fate<Seq<Record>>| #[trigger]
            run(q, t, x, of, k, a + b)(p) && step_of(q, t, x, of, k, p, f);
        let (g, h) = lemma_run_split(q, t, s, x, of, k, a, b, p);
        lemma_ends(q, t, s, x, of, k, a, g);
        lemma_ends(q, t, s, x, of, k, b, h);
        if let (Ok(u), Ok(v)) = (g, h) {
            reveal(alone);
            let c = table_of(q, t, x, of, k);
            let at = stage_at(q, c, of[k as int]);
            assert(one_row(at)) by {
                assert(c == said_of(c, c.may));
            }
            let (fa, fb) = lemma_by_row_split(at, u, v, f);
            lemma_one_step(q, t, s, x, of, exactly(Ok(a)), n, fa);
            lemma_one_step(q, t, s, x, of, exactly(Ok(b)), n, fb);
            assert(step_of(q, t, x, of, k, g, fa));
            assert(step_of(q, t, x, of, k, h, fb));
            (fa, fb)
        } else {
            // One part has stopped the run: the other goes on as it may.
            let fa = lemma_next(q, t, s, x, of, exactly(Ok(a)), n, g);
            let fb = lemma_next(q, t, s, x, of, exactly(Ok(b)), n, h);
            lemma_ends(q, t, s, x, of, n, a, fa);
            lemma_ends(q, t, s, x, of, n, b, fb);
            (fa, fb)
        }
    }
}

/// Of no rows the stages make none.
proof fn lemma_run_empty(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    n: nat,
    f: Fate<Seq<Record>>,
)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        n <= of.len(),
        run(q, t, x, of, n, Seq::empty())(f),
    ensures
        f == Ok::<Seq<Record>, Stop>(Seq::empty()),
    decreases n,
{
    if 0 < n {
        let k = (n - 1) as nat;
        lemma_one_step(q, t, s, x, of, exactly(Ok(Seq::empty())), n, f);
        let p = choose|p: Fate<Seq<Record>>| #[trigger]
            run(q, t, x, of, k, Seq::empty())(p) && step_of(q, t, x, of, k, p, f);
        lemma_run_empty(q, t, s, x, of, k, p);
        assert(each_row::<Record>(0, |i: int| f) == Ok::<Seq<Record>, Stop>(Seq::empty()));
    }
}

proof fn lemma_same_rows(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        each_row(n, f) == each_row(n, g),
    decreases n,
{
    if 0 < n {
        lemma_same_rows((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// Over the rows that several rows expand to, the stages make what they make of each row's.
proof fn lemma_run_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    count: nat,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> (made: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        each_row(count, pick) is Ok,
        run(q, t, x, of, of.len(), each_row(count, pick)->Ok_0)(f),
    ensures
        forall|i: int|
            0 <= i < count ==> match #[trigger] pick(i) {
                Err(stop) => made(i) == Err::<Seq<Record>, Stop>(stop),
                Ok(r) => run(q, t, x, of, of.len(), r)(made(i)),
            },
        f == each_row(count, made),
    decreases count,
{
    if count == 0 {
        lemma_run_empty(q, t, s, x, of, of.len(), f);
        pick
    } else {
        let m = (count - 1) as nat;
        let done = each_row(m, pick)->Ok_0;
        let last = pick(count - 1);
        match last {
            Err(stop) => {
                let before = lemma_run_rows(q, t, s, x, of, m, pick, f);
                let made = |i: int|
                    if i == count - 1 {
                        last
                    } else {
                        before(i)
                    };
                lemma_same_rows(m, before, made);
                assert(made(count - 1) == last);
                made
            },
            Ok(more) => {
                let (g, h) = lemma_run_split(q, t, s, x, of, of.len(), done, more, f);
                lemma_ends(q, t, s, x, of, of.len(), more, h);
                let before = lemma_run_rows(q, t, s, x, of, m, pick, g);
                let made = |i: int|
                    if i == count - 1 {
                        h
                    } else {
                        before(i)
                    };
                lemma_same_rows(m, before, made);
                assert(made(count - 1) == h);
                made
            },
        }
    }
}

/// What `fits` says of the stages and of the stops.
pub(in crate::kql) proof fn lemma_parts(q: Asked, t: Tabled, s: Stage, x: Expand, of: Seq<Stage>)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
    ensures
        well_listed(t, x),
        !x.as_arrays,
        plain_stages(q, t, x, of),
        quiet_lists(q, t, s),
{
}

/// Whether two outcomes of rows are one to KQL.
pub(in crate::kql) open spec fn one_to_kql(
    stored: Map<Text, Text>,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    match g {
        Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
        Ok(a) => f matches Ok(b) && alike_rows(stored, a, b),
    }
}

/// Rows put together of parts that are one to KQL are one to it.
proof fn lemma_one_each(
    stored: Map<Text, Text>,
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < n ==> one_to_kql(stored, #[trigger] f(i), g(i)),
    ensures
        one_to_kql(stored, each_row(n, f), each_row(n, g)),
    decreases n,
{
    if 0 < n {
        let m = (n - 1) as nat;
        lemma_one_each(stored, m, f, g);
        assert(one_to_kql(stored, f(n - 1), g(n - 1)));
        if let (Ok(a), Ok(b)) = (each_row(m, f), each_row(m, g)) {
            if let (Ok(c), Ok(d)) = (f(n - 1), g(n - 1)) {
                assert forall|i: int| 0 <= i < (a + c).len() implies alike(
                    stored,
                    #[trigger] (a + c)[i],
                    (b + d)[i],
                ) by {
                    if i < a.len() {
                        assert(alike(stored, a[i], b[i]));
                    } else {
                        assert(alike(stored, c[i - a.len()], d[i - a.len()]));
                    }
                }
            }
        }
    }
}

/// What the stages make of a row's expansion, or its stop, is as KQL reads it what `mv-apply`
/// makes of the row.
#[verifier::spinoff_prover]
proof fn lemma_row_applies(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    rows: Seq<Record>,
    i: int,
    sub: Fate<Seq<Record>>,
    h: Fate<Seq<Record>>,
) -> (g: Fate<Seq<Record>>)
    requires
        s.is matches Does::Apply(y, stages, _) && y == x && stages@ == of,
        names_once(t.columns, x),
        x.index is None,
        plain_stages(q, t, x, of),
        gives_back(q, t, s, x, of),
        (t.may)(Ok(rows)),
        0 <= i < rows.len(),
        expands(q, t, s, rows[i], sub),
        match sub {
            Err(stop) => h == Err::<Seq<Record>, Stop>(stop),
            Ok(r) => run(q, t, x, of, of.len(), r)(h),
        },
    ensures
        apply_at(q, t, s, rows)(i, g),
        one_to_kql(t.stored, g, h),
{
    let n = of.len();
    match sub {
        Err(stop) => {
            assert(applies(q, t, s, rows[i], sub, h, h));
            assert(outcomes(sub, h));
            h
        },
        Ok(r) => {
            assert forall|k: int| 0 <= k < n implies !((#[trigger] of[k]).is is Sort) by {
                reveal(plain_stages);
                assert(is_plain(table_of(q, t, x, of, k as nat), of[k]));
            }
            lemma_applied_stages(q, sub_table(t, x, r), s, n);
            let made_of = applied_stages(q, sub_table(t, x, r), s, n);
            assert(stages_of(s) == n);
            assert(sub_table(t, x, r) == said_of(sub_table(t, x, Seq::empty()), exactly(Ok(r))));
            assert((made_of.may)(h));
            let g = match h {
                Err(stop) => h,
                Ok(out) => Ok(given_back(t, x, made_of, rows[i], out)),
            };
            if let Ok(out) = h {
                reveal(gives_back);
                assert(h == Ok::<Seq<Record>, Stop>(out));
                assert(alike_rows(t.stored, given_back(t, x, made_of, rows[i], out), out));
            }
            assert(applies(q, t, s, rows[i], sub, h, g));
            assert(outcomes(sub, h));
            g
        },
    }
}

/// What the stages make of each row's expansion, such that together it is what they make of all.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_made(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    rows: Seq<Record>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> (made: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, _, _) && y == x,
        (t.may)(Ok(rows)),
        g == each_row(rows.len(), pick),
        forall|i: int| 0 <= i < rows.len() ==> expands(q, t, s, rows[i], #[trigger] pick(i)),
        match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(all) => run(q, t, x, of, of.len(), all)(f),
        },
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> match #[trigger] pick(i) {
                Err(stop) => made(i) == Err::<Seq<Record>, Stop>(stop),
                Ok(r) => run(q, t, x, of, of.len(), r)(made(i)),
            },
        f == each_row(rows.len(), made),
{
    lemma_parts(q, t, s, x, of);
    let n = of.len();
    let count = rows.len();
    let made = match g {
        Ok(_) => lemma_run_rows(q, t, s, x, of, count, pick, f),
        Err(_) => |i: int|
            match pick(i) {
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
                Ok(r) => choose|h: Fate<Seq<Record>>| #[trigger] run(q, t, x, of, n, r)(h),
            },
    };
    assert forall|i: int| 0 <= i < count implies match #[trigger] pick(i) {
        Err(stop) => made(i) == Err::<Seq<Record>, Stop>(stop),
        Ok(r) => run(q, t, x, of, n, r)(made(i)),
    } by {
        if let (Err(_), Ok(r)) = (g, pick(i)) {
            let h = lemma_some(q, t, s, x, of, n, r);
        }
    }
    if g is Err {
        reveal(quiet_lists);
        let i0 = lemma_stopped_at(count, pick);
        assert(expands(q, t, s, rows[i0], pick(i0)));
        assert forall|j: int| 0 <= j < count implies #[trigger] made(j) != Err::<Seq<Record>, Stop>(
            Stop::Off,
        ) by {
            assert(expands(q, t, s, rows[j], pick(j)));
            if let Ok(r) = pick(j) {
                lemma_ends(q, t, s, x, of, n, r, made(j));
            }
        }
        assert(made(i0) == Err::<Seq<Record>, Stop>(Stop::Run));
        lemma_runs(count, made, i0);
    }
    made
}

/// Of the rows of a table: what the stages make of all that they expand to, `mv-apply` makes
/// row by row, as KQL reads it.
#[verifier::spinoff_prover]
proof fn lemma_over_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    of: Seq<Stage>,
    rows: Seq<Record>,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> (given: Fate<Seq<Record>>)
    requires
        fits(q, t, s, of),
        s.is matches Does::Apply(y, stages, _) && y == x && stages@ == of,
        gives_back(q, t, s, x, of),
        (t.may)(Ok(rows)),
        g == each_row(rows.len(), pick),
        forall|i: int| 0 <= i < rows.len() ==> expands(q, t, s, rows[i], #[trigger] pick(i)),
        match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(all) => run(q, t, x, of, of.len(), all)(f),
        },
    ensures
        row_by_row(rows.len(), apply_at(q, t, s, rows))(given),
        one_to_kql(t.stored, given, f),
{
    let n = of.len();
    let count = rows.len();
    let made = lemma_made(q, t, s, x, of, rows, pick, g, f);
    lemma_parts(q, t, s, x, of);
    let back = |i: int|
        choose|b: Fate<Seq<Record>>|
            #![trigger apply_at(q, t, s, rows)(i, b)]
            apply_at(q, t, s, rows)(i, b) && one_to_kql(t.stored, b, made(i));
    assert forall|i: int| 0 <= i < count implies apply_at(q, t, s, rows)(i, #[trigger] back(i))
        && one_to_kql(t.stored, back(i), made(i)) by {
        assert(expands(q, t, s, rows[i], pick(i)));
        let b = lemma_row_applies(q, t, s, x, of, rows, i, pick(i), made(i));
        assert(apply_at(q, t, s, rows)(i, b) && one_to_kql(t.stored, b, made(i)));
    }
    lemma_one_each(t.stored, count, back, made);
    assert(picks(count, apply_at(q, t, s, rows), back, each_row(count, back)));
    each_row(count, back)
}

/// Every outcome of `mv-expand` and the stages is one of `mv-apply`'s.
pub(in crate::kql) proof fn lemma_applied_allows(
    q: Asked,
    t: Tabled,
    s: Stage,
    f: Fate<Seq<Record>>,
)
    requires
        s.is matches Does::Apply(x, stages, _) && fits(q, t, s, stages@) && gives_back(
            q,
            t,
            s,
            x,
            stages@,
        ),
        s.is matches Does::Apply(_, stages, _) && (after_stages(
            q,
            expanded(q, t, s),
            stages@,
            stages@.len(),
        ).may)(f),
    ensures
        (applied(q, t, s).may)(f),
{
    if let Does::Apply(x, stages, _) = s.is {
        let of = stages@;
        let n = of.len();
        let may = expanded(q, t, s).may;
        lemma_parts(q, t, s, x, of);
        assert(expanded(q, t, s) == said_of(sub_table(t, x, Seq::empty()), may));
        let g = lemma_from(q, t, s, x, of, may, n, f);
        let g0 = choose|g0: Fate<Seq<Record>>| #[trigger]
            (t.may)(g0) && match g0 {
                Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => row_by_row(rows.len(), expand_at(q, t, s, rows))(g),
            };
        if let Ok(rows) = g0 {
            let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
                picks(rows.len(), expand_at(q, t, s, rows), pick, g);
            assert forall|i: int| 0 <= i < rows.len() implies expands(
                q,
                t,
                s,
                rows[i],
                #[trigger] pick(i),
            ) by {
                assert(expand_at(q, t, s, rows)(i, pick(i)));
            }
            let given = lemma_over_rows(q, t, s, x, of, rows, pick, g, f);
            assert((t.may)(g0) && row_by_row(rows.len(), apply_at(q, t, s, rows))(given));
            assert(then(t.may, apply_rows(q, t, s))(given));
            assert(read_as(t.stored, then(t.may, apply_rows(q, t, s)), given, f));
        } else {
            assert(then(t.may, apply_rows(q, t, s))(f));
            assert(read_as(t.stored, then(t.may, apply_rows(q, t, s)), f, f));
        }
    }
}

} // verus!
