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
use crate::module::{Alert as Rule, Dedup, Keyed, Term};
#[cfg(verus_keep_ghost)]
use crate::near::lemma_term;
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

/// Terms that nothing drops read no more of a row than they did.
proof fn all_stay_heed(of: Seq<Reads>, columns: Columns)
    requires
        all_heed(of, columns),
    ensures
        all_heed(all_stay(of), columns),
{
    hide(near);
    assert forall|i: int| 0 <= i < of.len() implies heeds(#[trigger] all_stay(of)[i], columns) by {
        reveal(heeds);
        assert(heeds(of[i], columns));
        assert forall|a: Scope, row: Record| near(a.row, row, columns) implies #[trigger] stays(
            of[i],
        )(Scope { row, ..a }) == stays(of[i])(a) by {
            lemma_heeds(of[i], columns, a, a.row, row);
            assert(Scope { row: a.row, ..a } == a);
        }
    }
}

/// Nor does an order.
proof fn order_stays_heed(of: Seq<By>, columns: Columns)
    requires
        order_heeds(of, columns),
    ensures
        order_heeds(order_stays(of), columns),
{
    let read = |b: By| b.term;
    all_stay_heed(of.map_values(read), columns);
    assert(order_stays(of).map_values(read) =~= all_stay(of.map_values(read)));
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
    hide(same_parts);
    hide(all_heed);
    first_near(a, b, columns);
    reads_same(w, v, of);
    reads_heed(w, of, columns);
    all_stay_heed(reads(w, of), columns);
    read_all_near(
        all_stay(reads(w, of)),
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
        assert(tables_near(a[0], b[0], columns));
        assert(a[0].len() > 0);
        assert(a[0][0].behind == b[0][0].behind);
        assert(tables_near(a[0].push(s), b[0].push(t), columns));
        let (x, y) = (a.drop_first(), b.drop_first());
        assert(lists_near(x, y, columns)) by {
            assert forall|i: int| 0 <= i < x.len() implies tables_near(
                #[trigger] x[i],
                y[i],
                columns,
            ) by {
                assert(tables_near(a[i + 1], b[i + 1], columns));
            }
        }
        assert forall|i: int| 0 <= i < x.len() implies (#[trigger] x[i]).len() > 0 by {
            assert(a[i + 1].len() > 0);
        }
        with_events_near(x, y, s, t, columns);
        let (p, q) = (with_events(a, s), with_events(b, t));
        assert forall|i: int| 0 <= i < p.len() implies tables_near(#[trigger] p[i], q[i], columns)
            && p[i].len() > 0 by {
            if i > 0 {
                if a[0][0].behind == s.behind {
                    assert(p[i] == x[i - 1] && q[i] == y[i - 1]);
                } else {
                    assert(p[i] == with_events(x, s)[i - 1] && q[i] == with_events(y, t)[i - 1]);
                }
            }
        }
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

/// Alerts with the rows they are known by first.
pub proof fn led_near(
    w: World,
    v: World,
    rule: Rule,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        w.env == v.env,
        w.run.id == v.run.id,
        lists_near(a, b, columns),
    ensures
        lists_near(led(w, rule, a), led(v, rule, b), columns),
{
    let (x, y) = (led(w, rule, a), led(v, rule, b));
    if reads_a_row(rule) {
        let site = alert_scope(w.run.id, 6, Seq::empty()).site;
        assert forall|i: int| 0 <= i < x.len() implies tables_near(
            #[trigger] x[i],
            y[i],
            columns,
        ) by {
            assert(tables_near(a[i], b[i], columns));
            let n = a[i].len();
            let of = picked(w.env, site.at(Crumb::Row(i as nat)), n);
            assert(is_order(Seq::new(n, |k: int| k), n));
            assert(is_order(of, n));
            assert forall|k: int| 0 <= k < n implies near(
                (#[trigger] x[i][k]).row,
                y[i][k].row,
                columns,
            ) && x[i][k].behind == y[i][k].behind by {
                assert(0 <= of[k] < n);
                assert(x[i][k] == a[i][of[k]] && y[i][k] == b[i][of[k]]);
            }
        }
    }
}

/// Alerts in the order the engine picks.
pub proof fn in_turn_near(
    w: World,
    v: World,
    rule: Rule,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        w.env == v.env,
        w.run.id == v.run.id,
        lists_near(a, b, columns),
    ensures
        lists_near(in_turn(w, rule, a), in_turn(v, rule, b), columns),
{
    hide(tables_near);
    let site = alert_scope(w.run.id, 5, Seq::empty()).site;
    let of = picked(w.env, site, a.len());
    assert(is_order(Seq::new(a.len(), |i: int| i), a.len()));
    assert(is_order(of, a.len()));
    let (x, y) = (shuffled(w.env, site, a), shuffled(w.env, site, b));
    assert forall|i: int| 0 <= i < x.len() implies tables_near(#[trigger] x[i], y[i], columns) by {
        assert(0 <= of[i] < a.len());
        assert(tables_near(a[of[i]], b[of[i]], columns));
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
    t: World,
    u: World,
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
        settled(t, u, dedup_terms(dedup), columns),
        settled(w, v, dedup_terms(dedup), columns),
        tables_near(a, b, columns),
        tables_near(c, d, columns),
    ensures
        same_alert(t, w, dedup, a, c) == same_alert(u, v, dedup, b, d),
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
            alert_key_near(t, u, of, columns, a, b);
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

/// Whether some terms are settled in the runs that raised some alerts.
pub open spec fn then_settled(
    w: World,
    v: World,
    a: Seq<Raised>,
    b: Seq<Raised>,
    of: Parts,
    columns: Columns,
) -> bool {
    forall|i: int|
        0 <= i < a.len() ==> settled(found_in(w, #[trigger] a[i]), found_in(v, b[i]), of, columns)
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
    m: Seq<Table>,
    n: Seq<Table>,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        settled(w, v, dedup_terms(dedup), columns),
        raised_near(r, q, columns),
        then_settled(w, v, r, q, dedup_terms(dedup), columns),
        lists_near(m, n, columns),
        lists_near(a, b, columns),
    ensures
        lists_near(fresh(w, dedup, r, m, a), fresh(v, dedup, q, n, b), columns),
    decreases a.len(),
{
    hide(tables_near);
    hide(same_alert);
    hide(settled);
    hide(found_in);
    assert(w.env == v.env && w.run.now == v.run.now) by {
        reveal(settled);
    }
    if a.len() > 0 {
        fewer_near(a, b, columns);
        fresh_near(w, v, dedup, r, q, m, n, a.drop_last(), b.drop_last(), columns);
        let (x, y) = (fresh(w, dedup, r, m, a.drop_last()), fresh(v, dedup, q, n, b.drop_last()));
        assert forall|i: int| 0 <= i < x.len() implies same_alert(
            w,
            w,
            dedup,
            #[trigger] x[i],
            a.last(),
        ) == same_alert(v, v, dedup, y[i], b.last()) by {
            same_alert_near(w, v, w, v, dedup, x[i], y[i], a.last(), b.last(), columns);
        }
        assert forall|i: int| 0 <= i < m.len() implies same_alert(
            w,
            w,
            dedup,
            #[trigger] m[i],
            a.last(),
        ) == same_alert(v, v, dedup, n[i], b.last()) by {
            same_alert_near(w, v, w, v, dedup, m[i], n[i], a.last(), b.last(), columns);
        }
        assert forall|i: int| 0 <= i < n.len() implies same_alert(
            v,
            v,
            dedup,
            #[trigger] n[i],
            b.last(),
        ) == same_alert(w, w, dedup, m[i], a.last()) by {
            assert(tables_near(m[i], n[i], columns));
        }
        assert forall|i: int| 0 <= i < r.len() implies same_alert(
            found_in(w, #[trigger] r[i]),
            w,
            dedup,
            r[i].rows,
            a.last(),
        ) == same_alert(found_in(v, q[i]), v, dedup, q[i].rows, b.last()) by {
            let (t, u) = (found_in(w, r[i]), found_in(v, q[i]));
            same_alert_near(t, u, w, v, dedup, r[i].rows, q[i].rows, a.last(), b.last(), columns);
        }
        assert forall|i: int| 0 <= i < y.len() implies same_alert(
            v,
            v,
            dedup,
            #[trigger] y[i],
            b.last(),
        ) == same_alert(w, w, dedup, x[i], a.last()) by {
            assert(tables_near(x[i], y[i], columns));
        }
        assert forall|i: int| 0 <= i < q.len() implies same_alert(
            found_in(v, #[trigger] q[i]),
            v,
            dedup,
            q[i].rows,
            b.last(),
        ) == same_alert(found_in(w, r[i]), w, dedup, r[i].rows, a.last()) && q[i].at == r[i].at by {
            assert(r[i].at == q[i].at);
        }
    }
}

/// Whether an alert is beside another.
proof fn beside_near(
    w: World,
    v: World,
    dedup: Dedup,
    m: Seq<Table>,
    n: Seq<Table>,
    x: Seq<Table>,
    y: Seq<Table>,
    c: Table,
    d: Table,
    columns: Columns,
)
    requires
        settled(w, v, dedup_terms(dedup), columns),
        lists_near(m, n, columns),
        lists_near(x, y, columns),
        tables_near(c, d, columns),
    ensures
        beside(w, dedup, m, x, c) == beside(v, dedup, n, y, d),
{
    hide(tables_near);
    hide(same_alert);
    hide(settled);
    assert forall|i: int| 0 <= i < x.len() implies same_alert(w, w, dedup, #[trigger] x[i], c)
        == same_alert(v, v, dedup, y[i], d) by {
        same_alert_near(w, v, w, v, dedup, x[i], y[i], c, d, columns);
    }
    assert forall|i: int| 0 <= i < m.len() implies same_alert(w, w, dedup, #[trigger] m[i], c)
        == same_alert(v, v, dedup, n[i], d) by {
        same_alert_near(w, v, w, v, dedup, m[i], n[i], c, d, columns);
    }
    assert forall|i: int| 0 <= i < y.len() implies same_alert(v, v, dedup, #[trigger] y[i], d)
        == same_alert(w, w, dedup, x[i], c) by {
        assert(tables_near(x[i], y[i], columns));
    }
    assert forall|i: int| 0 <= i < n.len() implies same_alert(v, v, dedup, #[trigger] n[i], d)
        == same_alert(w, w, dedup, m[i], c) by {
        assert(tables_near(m[i], n[i], columns));
    }
}

/// The matches that join no open alert.
proof fn opening_near(
    w: World,
    v: World,
    dedup: Dedup,
    open: Seq<Opened>,
    m: Seq<Table>,
    n: Seq<Table>,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        settled(w, v, dedup_terms(dedup), columns),
        lists_near(m, n, columns),
        lists_near(a, b, columns),
    ensures
        left_near(opening(w, dedup, open, m, a), opening(v, dedup, open, n, b), columns),
    decreases a.len(),
{
    hide(tables_near);
    hide(alert_key);
    hide(joined_to);
    hide(same_parts);
    hide(beside);
    if a.len() > 0 {
        fewer_near(a, b, columns);
        opening_near(w, v, dedup, open, m, n, a.drop_last(), b.drop_last(), columns);
        if let Dedup::Joins(_, _, of) = dedup {
            alert_key_near(w, v, of, columns, a.last(), b.last());
            if let (Ok((_, x)), Ok((_, y))) = (
                opening(w, dedup, open, m, a.drop_last()),
                opening(v, dedup, open, n, b.drop_last()),
            ) {
                beside_near(w, v, dedup, m, n, x, y, a.last(), b.last(), columns);
            }
        }
    }
}

/// The alerts that are open once some are raised.
pub proof fn opened_near(
    w: World,
    v: World,
    rule: Rule,
    open: Seq<Opened>,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        w.run.now == v.run.now,
        rule.dedup matches Some(dedup) ==> settled(w, v, dedup_terms(dedup), columns),
        lists_near(a, b, columns),
    ensures
        opened_by(w, rule, open, a) == opened_by(v, rule, open, b),
{
    hide(tables_near);
    hide(alert_key);
    hide(settled);
    if let Some(Dedup::Joins(_, _, of)) = rule.dedup {
        assert forall|i: int| 0 <= i < a.len() implies alert_key(w, of, #[trigger] a[i])
            == alert_key(v, of, b[i]) by {
            assert(tables_near(a[i], b[i], columns));
            alert_key_near(w, v, of, columns, a[i], b[i]);
        }
        assert(opened_by(w, rule, open, a) =~= opened_by(v, rule, open, b));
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
        rule.dedup matches Some(dedup) ==> settled(w, v, dedup_terms(dedup), columns)
            && then_settled(w, v, h.known, g.known, dedup_terms(dedup), columns),
        raised_near(h.known, g.known, columns),
        h.open == g.open,
        lists_near(waiting(h), waiting(g), columns),
        lists_near(a, b, columns),
    ensures
        left_near(deduplicated(w, rule, h, a), deduplicated(v, rule, g, b), columns),
{
    hide(raised_near);
    hide(then_settled);
    hide(settled);
    hide(fresh);
    hide(opening);
    hide(tables_near);
    if let Some(dedup) = rule.dedup {
        if dedup is Joins {
            opening_near(w, v, dedup, h.open, waiting(h), waiting(g), a, b, columns);
        } else {
            fresh_near(w, v, dedup, h.known, g.known, waiting(h), waiting(g), a, b, columns);
        }
    }
}

/// The keys a suppression knows an alert by.
proof fn suppressed_near(w: World, v: World, by: Keyed, a: Table, b: Table, columns: Columns)
    requires
        settled(w, v, some_terms(by.terms), columns),
        tables_near(a, b, columns),
    ensures
        suppressed_by(w, keyed(w, by), a) == suppressed_by(v, keyed(v, by), b),
{
    hide(near);
    hide(same_parts);
    hide(all_heed);
    first_near(a, b, columns);
    keyed_same(w, v, by);
    reads_heed(w, by.terms, columns);
    assert(keyed(w, by).terms == crate::meaning::reads(w, by.terms)) by {
        reveal(keyed);
    }
    all_stay_heed(keyed(w, by).terms, columns);
    read_all_near(
        all_stay(keyed(w, by).terms),
        columns,
        alert_scope(w.run.id, 2, first_row(a)),
        first_row(a),
        first_row(b),
    );
}

/// Whether two alerts share one.
proof fn alike_near(
    t: World,
    u: World,
    w: World,
    v: World,
    by: Keyed,
    a: Table,
    b: Table,
    c: Table,
    d: Table,
    columns: Columns,
)
    requires
        settled(t, u, some_terms(by.terms), columns),
        settled(w, v, some_terms(by.terms), columns),
        tables_near(a, b, columns),
        tables_near(c, d, columns),
    ensures
        alike(t, w, by, a, c) == alike(u, v, by, b, d),
{
    hide(settled);
    hide(tables_near);
    hide(suppressed_by);
    suppressed_near(t, u, by, a, b, columns);
    suppressed_near(w, v, by, c, d, columns);
}

/// The alerts `suppression` lets through.
proof fn unsuppressed_near(
    w: World,
    v: World,
    by: Keyed,
    length: int,
    r: Seq<Raised>,
    q: Seq<Raised>,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        settled(w, v, some_terms(by.terms), columns),
        then_settled(w, v, r, q, some_terms(by.terms), columns),
        raised_near(r, q, columns),
        lists_near(a, b, columns),
    ensures
        lists_near(unsuppressed(w, by, length, r, a), unsuppressed(v, by, length, q, b), columns),
    decreases a.len(),
{
    hide(tables_near);
    hide(suppressed_by);
    hide(alike);
    hide(settled);
    hide(found_in);
    if a.len() > 0 {
        fewer_near(a, b, columns);
        unsuppressed_near(w, v, by, length, r, q, a.drop_last(), b.drop_last(), columns);
        let x = unsuppressed(w, by, length, r, a.drop_last());
        let y = unsuppressed(v, by, length, q, b.drop_last());
        suppressed_near(w, v, by, a.last(), b.last(), columns);
        assert(w.run.now == v.run.now) by {
            reveal(settled);
        }
        assert forall|i: int| 0 <= i < x.len() implies alike(w, w, by, #[trigger] x[i], a.last())
            == alike(v, v, by, y[i], b.last()) by {
            alike_near(w, v, w, v, by, x[i], y[i], a.last(), b.last(), columns);
        }
        assert forall|i: int| 0 <= i < y.len() implies alike(v, v, by, #[trigger] y[i], b.last())
            == alike(w, w, by, x[i], a.last()) by {
            assert(tables_near(x[i], y[i], columns));
        }
        assert forall|i: int| 0 <= i < r.len() implies alike(
            found_in(w, #[trigger] r[i]),
            w,
            by,
            r[i].rows,
            a.last(),
        ) == alike(found_in(v, q[i]), v, by, q[i].rows, b.last()) by {
            let (t, u) = (found_in(w, r[i]), found_in(v, q[i]));
            alike_near(t, u, w, v, by, r[i].rows, q[i].rows, a.last(), b.last(), columns);
        }
        assert forall|i: int| 0 <= i < q.len() implies alike(
            found_in(v, #[trigger] q[i]),
            v,
            by,
            q[i].rows,
            b.last(),
        ) == alike(found_in(w, r[i]), w, by, r[i].rows, a.last()) && q[i].at == r[i].at by {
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
        w.run.now == v.run.now,
        rule.suppression matches Some((_, by, _)) ==> settled(w, v, some_terms(by.terms), columns)
            && then_settled(w, v, h.known, g.known, some_terms(by.terms), columns),
        raised_near(h.known, g.known, columns),
        lists_near(a, b, columns),
    ensures
        lists_near(let_through(w, rule, h, a), let_through(v, rule, g, b), columns),
{
    hide(raised_near);
    hide(lists_near);
    hide(unsuppressed);
    hide(settled);
    hide(then_settled);
    if let Some((length, by, false)) = rule.suppression {
        unsuppressed_near(w, v, by, taken(w.env, length), h.known, g.known, a, b, columns);
    }
}

/// An alert has its keys, or fails to, as one like it does.
proof fn has_keys_near(w: World, v: World, rule: Rule, a: Table, b: Table, columns: Columns)
    requires
        keys_settled(w, v, rule, columns),
        tables_near(a, b, columns),
    ensures
        has_keys(w, rule, a) == has_keys(v, rule, b),
{
    hide(settled);
    hide(tables_near);
    hide(alert_key);
    hide(suppressed_by);
    if let Some(dedup) = rule.dedup {
        if let Dedup::SameValues(of, _)
        | Dedup::Joins(_, _, of) = dedup {
            alert_key_near(w, v, of, columns, a, b);
        }
    }
    if let Some((_, by, _)) = rule.suppression {
        suppressed_near(w, v, by, a, b, columns);
    }
    if let Some(per) = rule.consumes {
        alert_key_near(w, v, per, columns, a, b);
    }
}

/// Whether the terms of an alert's keys are settled.
pub open spec fn keys_settled(w: World, v: World, rule: Rule, columns: Columns) -> bool {
    &&& rule.dedup matches Some(dedup) ==> settled(w, v, dedup_terms(dedup), columns)
    &&& rule.suppression matches Some((_, by, _)) ==> settled(w, v, some_terms(by.terms), columns)
    &&& rule.consumes matches Some(per) ==> settled(w, v, some_terms(per), columns)
}

/// The same of some alerts.
pub proof fn all_keyed_near(
    w: World,
    v: World,
    rule: Rule,
    a: Seq<Table>,
    b: Seq<Table>,
    columns: Columns,
)
    requires
        keys_settled(w, v, rule, columns),
        lists_near(a, b, columns),
    ensures
        all_keyed(w, rule, a) == all_keyed(v, rule, b),
{
    hide(keys_settled);
    hide(tables_near);
    hide(has_keys);
    let f = |i: int| has_keys(w, rule, a[i]);
    let g = |i: int| has_keys(v, rule, b[i]);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] f(i) == g(i) by {
        assert(tables_near(a[i], b[i], columns));
        has_keys_near(w, v, rule, a[i], b[i], columns);
    }
    each_same(a.len(), f, g);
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
    a: Fate<(Seq<(Table, bool)>, Seq<Table>, Seq<Table>)>,
    b: Fate<(Seq<(Table, bool)>, Seq<Table>, Seq<Table>)>,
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
            &&& lists_near(a.2, b.2, columns)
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
                Some(order) => order_stays(ordering(w, order)),
                None => Seq::empty(),
            };
            if let Some(order) = cap.order {
                ordering_same(w, v, order);
                ordering_heed(w, order, columns);
                order_stays_heed(ordering(w, order), columns);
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
