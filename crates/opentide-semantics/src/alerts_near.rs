//! **Lineage** at the alert level: what the parts of a rule make of rows that
//! have the same in what the rule asks of them, in two runs that differ in
//! their events alone.

use vstd::prelude::*;

use crate::alert::*;
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::near;
#[cfg(verus_keep_ghost)]
use crate::each::*;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::heeds::*;
use crate::keys::*;
#[cfg(verus_keep_ghost)]
use crate::lineage::*;
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::{Alert as Rule, Dedup, Term};
#[cfg(verus_keep_ghost)]
use crate::near::{lemma_term, lemma_terms_by};
#[cfg(verus_keep_ghost)]
use crate::owned::*;
use crate::part::Parts;
#[cfg(verus_keep_ghost)]
use crate::part::{Part, maybe_order, set_terms, some_terms};
#[cfg(verus_keep_ghost)]
use crate::reading::*;
use crate::value::*;
use crate::words::*;

verus! {

/// Lists of tables that are near one by one.
pub open spec fn lists_near(a: Seq<Table>, b: Seq<Table>, columns: Columns) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> tables_near(#[trigger] a[i], b[i], columns)
}

/// Whether some terms of a rule read the same in two worlds, and no more of a
/// row than some columns.
pub open spec fn settled(w: World, v: World, of: Parts, columns: Columns) -> bool {
    &&& w.env == v.env
    &&& w.run.id == v.run.id
    &&& w.run.now == v.run.now
    &&& same_parts(w, v, of)
    &&& parts_heed(w, of, columns)
}

/// Terms that agree are settled, in what they ask for.
pub proof fn lemma_settled(w: World, v: World, of: Parts, columns: Columns)
    requires
        differ_in_events(w, v),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i]).0 is Term && agree(
                w,
                v,
                of[i].0,
                Columns::all(),
            ),
        own_of(of, None).within(columns),
    ensures
        settled(w, v, of, columns),
{
    hide(agree);
    hide(crate::demand::asks);
    hide(near);
    let sides = |side: Text| Columns::all();
    assert forall|i: int| 0 <= i < of.len() implies same_part(w, v, (#[trigger] of[i]).0)
        && part_heeds(w, of[i].0) by {
        let part = of[i].0;
        let x = part->Term_0;
        assert(part == Part::Term(x));
        assert(good(w, v, part, Columns::all(), sides));
        lemma_agree_self(w, part, Columns::all());
        let (columns, own) = (crate::demand::asks(part, None), own_sides(part));
        assert(good(w, w, part, columns, own));
        assert forall|at: Scope| #[trigger] term(w, x, at) == term(v, x, at) by {
            assert(scopes_near(at, at, Columns::all(), sides)) by {
                reveal(near);
            }
            lemma_term(w, v, x, at, at, Columns::all(), sides);
        }
        assert forall|a: Scope, b: Scope| #[trigger]
            scopes_near(a, b, crate::demand::asks(part, None), own_sides(part)) implies term(
            w,
            x,
            a,
        ) == term(w, x, b) by {
            lemma_term(w, w, x, a, b, columns, own);
        }
    }
    lemma_parts_heed(w, of);
    heed_more(w, of, own_of(of, None), columns);
}

/// Terms that are settled are in what they ask for.
pub proof fn settled_own(w: World, v: World, of: Parts, columns: Columns)
    requires
        settled(w, v, of, columns),
    ensures
        settled(w, v, of, own_of(of, None)),
{
    hide(crate::demand::asks);
    hide(part_heeds);
    hide(same_parts);
    heed_least(w, of, columns);
}

/// Of two lists of terms, each is.
pub proof fn settled_and(w: World, v: World, a: Parts, b: Parts, columns: Columns)
    ensures
        settled(w, v, a + b, columns) ==> settled(w, v, a, columns) && settled(w, v, b, columns),
{
    hide(same_parts);
    same_and(w, v, a, b);
    heed_and(w, a, b, columns);
}

/// Terms of a row.
pub proof fn terms_near(
    w: World,
    v: World,
    of: Seq<Term>,
    columns: Columns,
    at: Scope,
    a: Record,
    b: Record,
)
    requires
        settled(w, v, some_terms(of), columns),
        near(a, b, columns),
    ensures
        terms(w, of, Scope { row: a, ..at }) == terms(v, of, Scope { row: b, ..at }),
{
    hide(near);
    hide(same_parts);
    let (x, y) = (Scope { row: a, ..at }, Scope { row: b, ..at });
    assert forall|i: int| 0 <= i < of.len() implies term(w, #[trigger] of[i], x.part(i as nat))
        == term(v, of[i], y.part(i as nat)) by {
        same_one(w, v, some_terms(of), i);
        term_heeds(w, some_terms(of), columns, i, of[i]);
        let here = x.part(i as nat);
        lemma_heeds(crate::equation::reading(w, of[i]), columns, here, a, b);
        assert(Scope { row: a, ..here } == here);
        assert(Scope { row: b, ..here } == y.part(i as nat));
    }
    lemma_terms_by(w, v, of, x, y);
}

/// One term of a row.
pub proof fn one_term_near(
    w: World,
    v: World,
    x: Term,
    columns: Columns,
    at: Scope,
    a: Record,
    b: Record,
)
    requires
        settled(w, v, some_terms(seq![x]), columns),
        near(a, b, columns),
    ensures
        term(w, x, Scope { row: a, ..at }) == term(v, x, Scope { row: b, ..at }),
{
    hide(near);
    hide(same_parts);
    let of = some_terms(seq![x]);
    assert(of[0].0 == Part::Term(x));
    same_one(w, v, of, 0);
    term_heeds(w, of, columns, 0, x);
    lemma_heeds(crate::equation::reading(w, x), columns, at, a, b);
}

/// A term of a payload is settled when that is.
pub proof fn one_settled(w: World, v: World, of: Seq<(Text, Term)>, i: int, columns: Columns)
    requires
        settled(w, v, set_terms(of), columns),
        0 <= i < of.len(),
    ensures
        settled(w, v, some_terms(seq![of[i].1]), columns),
{
    hide(same_part);
    let one = some_terms(seq![of[i].1]);
    assert(one[0].0 == set_terms(of)[i].0);
    same_one(w, v, set_terms(of), i);
    heed_one(w, set_terms(of), one, columns, i);
}

/// The first rows of tables that are near are.
pub proof fn first_near(a: Table, b: Table, columns: Columns)
    requires
        tables_near(a, b, columns),
    ensures
        near(first_row(a), first_row(b), columns),
{
    if a.len() > 0 {
        assert(near(a[0].row, b[0].row, columns));
    }
}

/// What an alert's rows give for some terms.
pub proof fn alert_key_near(w: World, v: World, of: Seq<Term>, columns: Columns, a: Table, b: Table)
    requires
        settled(w, v, some_terms(of), columns),
        tables_near(a, b, columns),
    ensures
        alert_key(w, of, a) == alert_key(v, of, b),
{
    hide(near);
    hide(settled);
    first_near(a, b, columns);
    assert(w.run.id == v.run.id) by {
        reveal(settled);
    }
    terms_near(
        w,
        v,
        of,
        columns,
        alert_scope(w.run.id, 0, first_row(a)),
        first_row(a),
        first_row(b),
    );
}

/// The events behind tables that are near.
pub proof fn behind_near(a: Table, b: Table, columns: Columns)
    requires
        tables_near(a, b, columns),
    ensures
        behind(a) == behind(b),
    decreases a.len(),
{
    hide(near);
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies near(
            (#[trigger] x[i]).row,
            y[i].row,
            columns,
        ) && x[i].behind == y[i].behind by {
            assert(near(a[i].row, b[i].row, columns));
        }
        behind_near(x, y, columns);
        assert(near(a[a.len() - 1].row, b[a.len() - 1].row, columns));
    }
}

/// Rows put together by the events behind them.
proof fn with_events_near(a: Seq<Table>, b: Seq<Table>, s: Tuple, t: Tuple, columns: Columns)
    requires
        lists_near(a, b, columns),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).len() > 0,
        near(s.row, t.row, columns),
        s.behind == t.behind,
    ensures
        lists_near(with_events(a, s), with_events(b, t), columns),
        forall|i: int|
            0 <= i < with_events(a, s).len() ==> (#[trigger] with_events(a, s)[i]).len() > 0,
    decreases a.len(),
{
    hide(near);
    if a.len() > 0 {
        assert(tables_near(a[a.len() - 1], b[a.len() - 1], columns));
        assert(a[a.len() - 1].len() > 0);
        assert(a.last()[0].behind == b.last()[0].behind);
        assert(tables_near(a.last().push(s), b.last().push(t), columns));
        assert(lists_near(a.drop_last(), b.drop_last(), columns)) by {
            assert forall|i: int| 0 <= i < a.len() - 1 implies tables_near(
                #[trigger] a.drop_last()[i],
                b.drop_last()[i],
                columns,
            ) by {
                assert(tables_near(a[i], b[i], columns));
            }
        }
        with_events_near(a.drop_last(), b.drop_last(), s, t, columns);
    } else {
        assert(tables_near(seq![s], seq![t], columns));
    }
}

/// The same for all rows.
proof fn by_events_near(a: Table, b: Table, columns: Columns)
    requires
        tables_near(a, b, columns),
    ensures
        lists_near(by_events(a), by_events(b), columns),
        forall|i: int| 0 <= i < by_events(a).len() ==> (#[trigger] by_events(a)[i]).len() > 0,
    decreases a.len(),
{
    hide(near);
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.len() - 1 implies near(
            (#[trigger] a.drop_last()[i]).row,
            b.drop_last()[i].row,
            columns,
        ) && a.drop_last()[i].behind == b.drop_last()[i].behind by {
            assert(near(a[i].row, b[i].row, columns));
        }
        by_events_near(a.drop_last(), b.drop_last(), columns);
        assert(near(a[a.len() - 1].row, b[a.len() - 1].row, columns));
        with_events_near(
            by_events(a.drop_last()),
            by_events(b.drop_last()),
            a.last(),
            b.last(),
            columns,
        );
    }
}

/// Two answers that hold lists of tables, or stopped alike.
pub open spec fn founds_near(a: Fate<Seq<Table>>, b: Fate<Seq<Table>>, columns: Columns) -> bool {
    match (a, b) {
        (Ok(a), Ok(b)) => lists_near(a, b, columns),
        (Err(a), Err(b)) => a == b,
        _ => false,
    }
}

/// What a run's rows would raise.
pub proof fn found_near(w: World, v: World, rule: Rule, a: Table, b: Table, columns: Columns)
    requires
        settled(w, v, some_terms(rule.group_by), columns),
        tables_near(a, b, columns),
    ensures
        founds_near(found(w, rule, a), found(v, rule, b), columns),
{
    hide(near);
    hide(same_parts);
    let (op, count) = (rule.trigger.0, taken(w.env, rule.trigger.1));
    match rule.unit {
        Unit::Run => {},
        Unit::Row => {
            let alone = |t: Tuple| seq![t];
            let (x, y) = (a.map_values(alone), b.map_values(alone));
            assert forall|i: int| 0 <= i < a.len() implies tables_near(
                #[trigger] x[i],
                y[i],
                columns,
            ) by {
                assert(near(a[i].row, b[i].row, columns));
            }
        },
        Unit::Event => by_events_near(a, b, columns),
        Unit::Group => {
            let by = KeyedBy {
                terms: reads(w, rule.group_by),
                missing: MissingKey::Same,
                list: ListKey::Whole,
            };
            let at = alert_scope(w.run.id, 1, Seq::empty());
            reads_same(w, v, rule.group_by);
            reads_heed(w, rule.group_by, columns);
            grouped_near(by, columns, a, b, at, a.len());
            lemma_grouped(by, a, at, a.len());
            if let Ok(g) = grouped_by(by, a, at, a.len()) {
                let keep = |g: Group| triggers(op, g.rows.len(), count);
                let kept = g.groups.filter(keep);
                all_kept(g.groups, keep, hold_below(a.len()));
                let x = kept.map_values(|g: Group| those(a, g.rows));
                let y = kept.map_values(|g: Group| those(b, g.rows));
                assert forall|i: int| 0 <= i < kept.len() implies tables_near(
                    #[trigger] x[i],
                    y[i],
                    columns,
                ) by {
                    lemma_one(kept, hold_below(a.len()), i);
                    let rows = kept[i].rows;
                    assert forall|k: int| 0 <= k < rows.len() implies near(
                        (#[trigger] those(a, rows)[k]).row,
                        those(b, rows)[k].row,
                        columns,
                    ) && those(a, rows)[k].behind == those(b, rows)[k].behind by {
                        lemma_one(rows, crate::each::below(a.len()), k);
                        assert(near(a[rows[k]].row, b[rows[k]].row, columns));
                    }
                }
            }
        },
    }
}

/// The terms `dedup` reads.
pub open spec fn dedup_terms(dedup: Dedup) -> Parts {
    match dedup {
        Dedup::SameValues(of, _) | Dedup::Joins(_, _, of) => some_terms(of),
        _ => Seq::empty(),
    }
}

/// Whether two alerts are the same for `dedup`.
proof fn same_alert_near(
    w: World,
    v: World,
    dedup: Dedup,
    a: Table,
    b: Table,
    c: Table,
    d: Table,
    columns: Columns,
)
    requires
        settled(w, v, dedup_terms(dedup), columns),
        tables_near(a, b, columns),
        tables_near(c, d, columns),
    ensures
        same_alert(w, dedup, a, c) == same_alert(v, dedup, b, d),
{
    hide(tables_near);
    hide(settled);
    hide(alert_key);
    match dedup {
        Dedup::SameEvents(_) => {
            behind_near(a, b, columns);
            behind_near(c, d, columns);
        },
        Dedup::SameValues(of, _) | Dedup::Joins(_, _, of) => {
            alert_key_near(w, v, of, columns, a, b);
            alert_key_near(w, v, of, columns, c, d);
        },
    }
}

/// Alerts raised that are one: at the same time, with rows that are near.
pub open spec fn raised_near(a: Seq<Raised>, b: Seq<Raised>, columns: Columns) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int|
        0 <= i < a.len() ==> (#[trigger] a[i]).at == b[i].at && a[i].more == b[i].more
            && tables_near(a[i].rows, b[i].rows, columns)
}

/// The first of lists that are near are.
proof fn fewer_near(a: Seq<Table>, b: Seq<Table>, columns: Columns)
    requires
        lists_near(a, b, columns),
        a.len() > 0,
    ensures
        lists_near(a.drop_last(), b.drop_last(), columns),
        tables_near(a.last(), b.last(), columns),
{
    hide(tables_near);
    assert forall|i: int| 0 <= i < a.len() - 1 implies tables_near(
        #[trigger] a.drop_last()[i],
        b.drop_last()[i],
        columns,
    ) by {
        assert(tables_near(a[i], b[i], columns));
    }
    assert(tables_near(a[a.len() - 1], b[a.len() - 1], columns));
}

/// The alerts that are none again.
proof fn fresh_near(
    w: World,
    v: World,
    dedup: Dedup,
    r: Seq<Raised>,
    q: Seq<Raised>,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        settled(w, v, dedup_terms(dedup), columns),
        raised_near(r, q, columns),
        lists_near(a, b, columns),
    ensures
        lists_near(fresh(w, dedup, r, a), fresh(v, dedup, q, b), columns),
    decreases a.len(),
{
    hide(tables_near);
    hide(same_alert);
    hide(same_parts);
    if a.len() > 0 {
        fewer_near(a, b, columns);
        fresh_near(w, v, dedup, r, q, a.drop_last(), b.drop_last(), columns);
        let (x, y) = (fresh(w, dedup, r, a.drop_last()), fresh(v, dedup, q, b.drop_last()));
        assert forall|i: int| 0 <= i < x.len() implies same_alert(
            w,
            dedup,
            #[trigger] x[i],
            a.last(),
        ) == same_alert(v, dedup, y[i], b.last()) by {
            same_alert_near(w, v, dedup, x[i], y[i], a.last(), b.last(), columns);
        }
        assert forall|i: int| 0 <= i < r.len() implies same_alert(
            w,
            dedup,
            (#[trigger] r[i]).rows,
            a.last(),
        ) == same_alert(v, dedup, q[i].rows, b.last()) by {
            same_alert_near(w, v, dedup, r[i].rows, q[i].rows, a.last(), b.last(), columns);
        }
        assert forall|i: int| 0 <= i < y.len() implies same_alert(
            v,
            dedup,
            #[trigger] y[i],
            b.last(),
        ) == same_alert(w, dedup, x[i], a.last()) by {
            assert(tables_near(x[i], y[i], columns));
        }
        assert forall|i: int| 0 <= i < q.len() implies same_alert(
            v,
            dedup,
            (#[trigger] q[i]).rows,
            b.last(),
        ) == same_alert(w, dedup, r[i].rows, a.last()) && q[i].at == r[i].at && q[i].more
            == r[i].more by {
            assert(r[i].at == q[i].at);
        }
    }
}

/// The matches that join no open alert.
proof fn opening_near(
    w: World,
    v: World,
    dedup: Dedup,
    open: Seq<Opened>,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        settled(w, v, dedup_terms(dedup), columns),
        lists_near(a, b, columns),
    ensures
        left_near(opening(w, dedup, open, a), opening(v, dedup, open, b), columns),
    decreases a.len(),
{
    hide(tables_near);
    hide(alert_key);
    hide(joined_to);
    hide(same_parts);
    if a.len() > 0 {
        fewer_near(a, b, columns);
        opening_near(w, v, dedup, open, a.drop_last(), b.drop_last(), columns);
        if let Dedup::Joins(_, _, of) = dedup {
            alert_key_near(w, v, of, columns, a.last(), b.last());
        }
    }
}

/// The same open alerts, and matches that are near.
pub open spec fn left_near(
    a: Fate<(Seq<Opened>, Seq<Table>)>,
    b: Fate<(Seq<Opened>, Seq<Table>)>,
    columns: Columns,
) -> bool {
    match (a, b) {
        (Ok(a), Ok(b)) => a.0 == b.0 && lists_near(a.1, b.1, columns),
        (Err(a), Err(b)) => a == b,
        _ => false,
    }
}

/// `dedup`.
pub proof fn deduplicated_near(
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        rule.dedup matches Some(dedup) ==> settled(w, v, dedup_terms(dedup), columns),
        raised_near(h.raised, g.raised, columns),
        h.open == g.open,
        lists_near(a, b, columns),
    ensures
        left_near(deduplicated(w, rule, h, a), deduplicated(v, rule, g, b), columns),
{
    hide(raised_near);
    hide(settled);
    hide(fresh);
    hide(opening);
    hide(tables_near);
    if let Some(dedup) = rule.dedup {
        if dedup is Joins {
            opening_near(w, v, dedup, h.open, a, b, columns);
        } else {
            fresh_near(w, v, dedup, h.raised, g.raised, a, b, columns);
        }
    }
}

/// The keys a suppression knows an alert by.
proof fn suppressed_near(w: World, v: World, by: KeyedBy, a: Table, b: Table, columns: Columns)
    requires
        w.run.id == v.run.id,
        all_heed(by.terms, columns),
        tables_near(a, b, columns),
    ensures
        suppressed_by(w, by, a) == suppressed_by(v, by, b),
{
    hide(near);
    first_near(a, b, columns);
    read_all_near(
        by.terms,
        columns,
        alert_scope(w.run.id, 2, first_row(a)),
        first_row(a),
        first_row(b),
    );
}

/// The alerts `suppression` lets through.
proof fn unsuppressed_near(
    w: World,
    v: World,
    by: KeyedBy,
    length: int,
    r: Seq<Raised>,
    q: Seq<Raised>,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        w.run.id == v.run.id,
        w.run.now == v.run.now,
        all_heed(by.terms, columns),
        raised_near(r, q, columns),
        lists_near(a, b, columns),
    ensures
        lists_near(unsuppressed(w, by, length, r, a), unsuppressed(v, by, length, q, b), columns),
    decreases a.len(),
{
    hide(tables_near);
    hide(suppressed_by);
    hide(crate::nodes::share);
    hide(all_heed);
    if a.len() > 0 {
        fewer_near(a, b, columns);
        unsuppressed_near(w, v, by, length, r, q, a.drop_last(), b.drop_last(), columns);
        let x = unsuppressed(w, by, length, r, a.drop_last());
        let y = unsuppressed(v, by, length, q, b.drop_last());
        suppressed_near(w, v, by, a.last(), b.last(), columns);
        assert forall|i: int| 0 <= i < x.len() implies alike(w, by, #[trigger] x[i], a.last())
            == alike(v, by, y[i], b.last()) by {
            suppressed_near(w, v, by, x[i], y[i], columns);
        }
        assert forall|i: int| 0 <= i < y.len() implies alike(v, by, #[trigger] y[i], b.last())
            == alike(w, by, x[i], a.last()) by {
            assert(tables_near(x[i], y[i], columns));
        }
        assert forall|i: int| 0 <= i < r.len() implies alike(
            w,
            by,
            (#[trigger] r[i]).rows,
            a.last(),
        ) == alike(v, by, q[i].rows, b.last()) by {
            suppressed_near(w, v, by, r[i].rows, q[i].rows, columns);
        }
        assert forall|i: int| 0 <= i < q.len() implies alike(
            v,
            by,
            (#[trigger] q[i]).rows,
            b.last(),
        ) == alike(w, by, r[i].rows, a.last()) && q[i].at == r[i].at by {
            assert(r[i].at == q[i].at);
        }
    }
}

/// The same for a rule.
pub proof fn let_through_near(
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        w.env == v.env,
        w.run.id == v.run.id,
        w.run.now == v.run.now,
        rule.suppression matches Some((_, by, _)) ==> settled(w, v, some_terms(by.terms), columns),
        raised_near(h.raised, g.raised, columns),
        lists_near(a, b, columns),
    ensures
        lists_near(let_through(w, rule, h, a), let_through(v, rule, g, b), columns),
{
    hide(raised_near);
    hide(lists_near);
    hide(unsuppressed);
    hide(same_parts);
    if let Some((length, by, false)) = rule.suppression {
        keyed_same(w, v, by);
        reads_heed(w, by.terms, columns);
        assert(keyed(w, by).terms == crate::meaning::reads(w, by.terms)) by {
            reveal(keyed);
        }
        unsuppressed_near(
            w,
            v,
            keyed(w, by),
            taken(w.env, length),
            h.raised,
            g.raised,
            a,
            b,
            columns,
        );
    }
}

/// Lists one after the other.
proof fn flat_near(a: Seq<Table>, b: Seq<Table>, columns: Columns)
    requires
        lists_near(a, b, columns),
    ensures
        tables_near(a.flatten(), b.flatten(), columns),
    decreases a.len(),
{
    hide(near);
    if a.len() > 0 {
        assert(tables_near(a[0], b[0], columns));
        assert forall|i: int| 0 <= i < a.len() - 1 implies tables_near(
            #[trigger] a.drop_first()[i],
            b.drop_first()[i],
            columns,
        ) by {
            assert(tables_near(a[i + 1], b[i + 1], columns));
        }
        flat_near(a.drop_first(), b.drop_first(), columns);
        let (x, y) = (a.drop_first().flatten(), b.drop_first().flatten());
        assert(a.flatten() == a.first() + x);
        assert(b.flatten() == b.first() + y);
        assert forall|i: int| 0 <= i < (a.first() + x).len() implies near(
            (#[trigger] (a.first() + x)[i]).row,
            (b.first() + y)[i].row,
            columns,
        ) && (a.first() + x)[i].behind == (b.first() + y)[i].behind by {
            if i < a.first().len() {
                assert(near(a[0][i].row, b[0][i].row, columns));
            } else {
                assert(near(x[i - a.first().len()].row, y[i - a.first().len()].row, columns));
            }
        }
    }
}

/// What a cap raises, and what waits.
pub open spec fn capped_near(
    a: Fate<(Seq<(Table, bool)>, Seq<Table>)>,
    b: Fate<(Seq<(Table, bool)>, Seq<Table>)>,
    columns: Columns,
) -> bool {
    match (a, b) {
        (Ok(a), Ok(b)) => {
            &&& a.0.len() == b.0.len()
            &&& forall|i: int|
                0 <= i < a.0.len() ==> (#[trigger] a.0[i]).1 == b.0[i].1 && tables_near(
                    a.0[i].0,
                    b.0[i].0,
                    columns,
                )
            &&& lists_near(a.1, b.1, columns)
        },
        (Err(a), Err(b)) => a == b,
        _ => false,
    }
}

/// How many alerts count against a cap.
proof fn counted_near(
    e: Env,
    cap: crate::module::Cap,
    a: Seq<Raised>,
    b: Seq<Raised>,
    now: int,
    columns: Columns,
)
    requires
        raised_near(a, b, columns),
    ensures
        counted(e, cap, a, now) == counted(e, cap, b, now),
{
    hide(tables_near);
    if let Some(per) = taken_if(e, cap.per) {
        if per > 0 {
            let f = |r: Raised| !r.more && r.at / per == now / per;
            crate::sources::kept_pairs(a, b, f, f, |x: Raised, y: Raised| true);
        }
    }
}

/// `cap`.
#[verifier::spinoff_prover]
pub proof fn capped_are_near(
    w: World,
    v: World,
    rule: Rule,
    h: History,
    g: History,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        w.env == v.env,
        w.run.id == v.run.id,
        w.run.now == v.run.now,
        rule.cap matches Some(cap) ==> {
            &&& settled(w, v, maybe_order(cap.order), columns)
            &&& cap.order matches Some(order) ==> (may_be_any(order) ==> columns.whole)
        },
        raised_near(h.raised, g.raised, columns),
        lists_near(a, b, columns),
    ensures
        capped_near(capped(w, rule, h, a), capped(v, rule, g, b), columns),
{
    hide(near);
    hide(tables_near);
    hide(raised_near);
    hide(same_parts);
    hide(counted);
    hide(ordered);
    if let Some(cap) = rule.cap {
        counted_near(w.env, cap, h.raised, g.raised, w.run.now, columns);
        let (n, had) = (taken(w.env, cap.n), counted(w.env, cap, h.raised, w.run.now));
        let left = if had < n {
            (n - had) as nat
        } else {
            0
        };
        if now_over(a, left) {
            let head = |t: Table| Tuple { row: first_row(t), behind: Set::<Text>::empty() };
            let (s, t) = (a.map_values(head), b.map_values(head));
            assert(tables_near(s, t, columns)) by {
                reveal(tables_near);
                assert forall|i: int| 0 <= i < s.len() implies near(
                    (#[trigger] s[i]).row,
                    t[i].row,
                    columns,
                ) by {
                    assert(tables_near(a[i], b[i], columns));
                    first_near(a[i], b[i], columns);
                }
            }
            let order = match cap.order {
                Some(order) => ordering(w, order),
                None => Seq::empty(),
            };
            if let Some(order) = cap.order {
                ordering_same(w, v, order);
                ordering_heed(w, order, columns);
            }
            let at = alert_scope(w.run.id, 3, Seq::empty());
            assert(all_rows(s) =~= all_rows(t));
            all_there(s);
            ordered_near(w.env, order, columns, s, t, all_rows(s), at);
            lemma_ordered(w.env, order, s, all_rows(s), at, s.len());
            if let Ok(rows) = ordered(w.env, order, s, all_rows(s), at) {
                let x = rows.map_values(|p: Placed| a[p.row]);
                let y = rows.map_values(|p: Placed| b[p.row]);
                assert forall|i: int| 0 <= i < rows.len() implies tables_near(
                    #[trigger] x[i],
                    y[i],
                    columns,
                ) by {
                    lemma_one(rows, stand_below(s.len()), i);
                    assert(tables_near(a[rows[i].row], b[rows[i].row], columns));
                }
                let left = if left <= x.len() {
                    left as int
                } else {
                    x.len() as int
                };
                assert forall|i: int| 0 <= i < rows.len() - left implies tables_near(
                    #[trigger] x.skip(left)[i],
                    y.skip(left)[i],
                    columns,
                ) by {
                    assert(tables_near(x[left + i], y[left + i], columns));
                }
                flat_near(x.skip(left), y.skip(left), columns);
                flat_near(x, y, columns);
            }
        }
    }
}

/// Whether there are more than so many.
spec fn now_over(a: Seq<Table>, left: nat) -> bool {
    a.len() > left
}

} // verus!
