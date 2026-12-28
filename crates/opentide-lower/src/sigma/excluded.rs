//! What a rule with its exclusions gives, `(C) and not 1 of opentide_exclusion_*`: the
//! events that `C` finds and that no exclusion describes.
//!
//! What a product may answer, or whether it stops, is not fixed, so each side is a set of
//! outcomes. Both are read in the searches of the compiled rule, each where it stands in the
//! compiled condition. The compiled condition is one chain of `and`: the parts of `C`, then
//! the `not` of the selector.
//!
//! What is said is of a file of one detection rule, without Sigma filters.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, Module};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::{Detection, Document, Expr, Search, What};

#[cfg(verus_keep_ghost)]
use super::detection::{
    asked_of, detections, finds_of_row, is_file, lemma_sifted_rows, reads, sifts,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, expression, finds, pattern_of, reached, search, sources, too_many};
#[cfg(verus_keep_ghost)]
use crate::exclusions::apart::lemma_named_gives;
#[cfg(verus_keep_ghost)]
use crate::exclusions::related::same_rows;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, all_of, drawn, heard, joined_all, joined_any, not_of, only, said_of, sifted, turned,
};
#[cfg(verus_keep_ghost)]
use crate::words::Dialect;

verus! {

/// Whether an expression is that of `(C) and not 1 of opentide_exclusion_*`: the parts of
/// `C`, then the `not` of the selector. `C` has one part, or the parts of its own `and`.
/// The text of the selector's pattern is left open: nothing said here depends on it.
pub(super) open spec fn excludes(whole: Expr, query: Seq<Expr>, entries: Expr) -> bool {
    &&& whole matches Expr::And(_, parts) && parts@ == query.push(parts@.last()) && (
    parts@.last() matches Expr::Not(_, denied) && *denied == entries)
}

/// What `C` may say of an event: every part of it, one operator deep.
pub(super) open spec fn found(q: Asked, searches: Seq<Search>, query: Seq<Expr>) -> May {
    all_of(Seq::new(query.len(), |i: int| expression(q, searches, query[i], 1)))
}

/// What the selector may say of an event, under the `not` of the chain.
pub(super) open spec fn described(q: Asked, searches: Seq<Search>, entries: Expr) -> May {
    expression(q, searches, entries, 2)
}

/// `a and not b`: what an event comes to where `C` comes to `a` and the selector to `b`.
pub(super) open spec fn apart(a: Fate<Truth>, b: Fate<Truth>) -> Fate<Truth> {
    joined_all(seq![a, turned(b)])
}

/// `a and not b` is true just when `a` is true and `b` is false, and it stops only as one
/// of the two does.
proof fn lemma_apart(a: Fate<Truth>, b: Fate<Truth>)
    ensures
        apart(a, b) == Ok::<Truth, Stop>(Truth::True) <==> a == Ok::<Truth, Stop>(Truth::True) && b
            == Ok::<Truth, Stop>(Truth::False),
        apart(a, b) matches Err(stop) ==> a == Err::<Truth, Stop>(stop) || b == Err::<Truth, Stop>(
            stop,
        ),
{
    let two = seq![a, turned(b)];
    let f = |i: int| two[i];
    lemma_each_two(a, turned(b), f);
    if let (Ok(x), Ok(y)) = (a, turned(b)) {
        let said = seq![x, y];
        assert(said[0] == x && said[1] == y);
        assert(all(said) == Truth::True <==> x == Truth::True && y == Truth::True);
    }
}

/// What each of two numbers is given.
proof fn lemma_each_two(a: Fate<Truth>, b: Fate<Truth>, f: spec_fn(int) -> Fate<Truth>)
    requires
        f(0) == a,
        f(1) == b,
    ensures
        each(2, f) == match a {
            Err(stop) => Err(stop),
            Ok(x) => match b {
                Err(stop) => Err(stop),
                Ok(y) => Ok(seq![x, y]),
            },
        },
{
    reveal_with_fuel(each, 3);
    if let (Ok(x), Ok(y)) = (a, b) {
        assert(Seq::<Truth>::empty().push(x).push(y) =~= seq![x, y]);
    }
}

/// `all` of one more part is `all` of what the others come to, and of it.
proof fn lemma_one_more(before: Seq<Fate<Truth>>, last: Fate<Truth>)
    ensures
        joined_all(before.push(last)) == joined_all(seq![joined_all(before), last]),
{
    let n = before.len();
    let whole = before.push(last);
    let f = |i: int| whole[i];
    let g = |i: int| before[i];
    each_same(n, f, g);
    assert(f(n as int) == last);
    let two = seq![joined_all(before), last];
    let h = |i: int| two[i];
    lemma_each_two(joined_all(before), last, h);
    if let Ok(said) = each(n, g) {
        if let Ok(t) = last {
            lemma_all_more(said, t);
        }
    }
}

/// The same of truth values.
proof fn lemma_all_more(said: Seq<Truth>, t: Truth)
    ensures
        all(said.push(t)) == all(seq![all(said), t]),
{
    let more = said.push(t);
    let two = seq![all(said), t];
    assert forall|v: Truth| #[trigger] more.contains(v) <==> said.contains(v) || t == v by {
        if said.contains(v) {
            let i = choose|i: int| 0 <= i < said.len() && said[i] == v;
            assert(more[i] == v);
        }
        if t == v {
            assert(more[said.len() as int] == v);
        }
    }
    assert forall|v: Truth| #[trigger] two.contains(v) <==> all(said) == v || t == v by {
        assert(two[0] == all(said) && two[1] == t);
    }
}

/// `all` of one part may be what the part may be.
proof fn lemma_all_of_one(one: May)
    ensures
        forall|f: Fate<Truth>| #[trigger] all_of(seq![one])(f) <==> one(f),
{
    assert forall|g: Fate<Truth>| #[trigger] joined_all(seq![g]) == g by {
        let fates = seq![g];
        let f = |i: int| fates[i];
        reveal_with_fuel(each, 2);
        assert(f(0) == g);
        if let Ok(t) = g {
            let said = seq![t];
            assert(Seq::<Truth>::empty().push(t) =~= said);
            assert(said[0] == t);
            assert(all(said) == t);
        }
    }
    assert forall|f: Fate<Truth>| #[trigger] all_of(seq![one])(f) <==> one(f) by {
        if one(f) {
            assert(drawn(seq![one], seq![f]));
            assert(joined_all(seq![f]) == f);
        }
        if all_of(seq![one])(f) {
            let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
                drawn(seq![one], fates) && f == joined_all(fates);
            assert(fates =~= seq![fates[0]]);
            assert(seq![one][0](fates[0]));
        }
    }
}

/// `all` of some parts and then the `not` of one more is `a and not b`.
proof fn lemma_denied(parts: Seq<May>, denied: May)
    ensures
        forall|f: Fate<Truth>| #[trigger]
            all_of(parts.push(not_of(denied)))(f) <==> exists|a: Fate<Truth>, b: Fate<Truth>|
                all_of(parts)(a) && denied(b) && f == #[trigger] apart(a, b),
{
    let n = parts.len() as int;
    let not_denied = not_of(denied);
    let chain = parts.push(not_denied);
    assert forall|f: Fate<Truth>| #[trigger]
        all_of(chain)(f) <==> exists|a: Fate<Truth>, b: Fate<Truth>|
            all_of(parts)(a) && denied(b) && f == #[trigger] apart(a, b) by {
        if all_of(chain)(f) {
            let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
                drawn(chain, fates) && f == joined_all(fates);
            let before = fates.drop_last();
            let last = fates.last();
            assert(fates =~= before.push(last));
            assert(drawn(parts, before)) by {
                assert forall|i: int| 0 <= i < n implies parts[i](#[trigger] before[i]) by {
                    assert(chain[i](fates[i]));
                }
            }
            assert(chain[n](fates[n]));
            assert(not_denied(last));
            let b = choose|b: Fate<Truth>| #[trigger] denied(b) && last == turned(b);
            let a = joined_all(before);
            assert(all_of(parts)(a));
            lemma_one_more(before, last);
            assert(f == apart(a, b));
        }
        if exists|a: Fate<Truth>, b: Fate<Truth>|
            all_of(parts)(a) && denied(b) && f == #[trigger] apart(a, b) {
            let (a, b) = choose|a: Fate<Truth>, b: Fate<Truth>|
                all_of(parts)(a) && denied(b) && f == #[trigger] apart(a, b);
            let before = choose|fates: Seq<Fate<Truth>>| #[trigger]
                drawn(parts, fates) && a == joined_all(fates);
            let fates = before.push(turned(b));
            assert(not_denied(turned(b)));
            assert(drawn(chain, fates)) by {
                assert forall|i: int| 0 <= i < chain.len() implies chain[i](
                    #[trigger] fates[i],
                ) by {
                    if i < n {
                        assert(parts[i](before[i]));
                    }
                }
            }
            lemma_one_more(before, turned(b));
            assert(f == joined_all(fates));
        }
    }
}

/// **The outcomes of `(C) and not 1 of opentide_exclusion_*` are `a and not b`, for every
/// outcome `a` that `C` may have and every outcome `b` that the selector may.**
///
/// So an outcome is true just when `a` is true and `b` is false, and it stops only where `a`
/// or `b` does.
pub(super) proof fn theorem_excludes(
    q: Asked,
    searches: Seq<Search>,
    whole: Expr,
    query: Seq<Expr>,
    entries: Expr,
)
    requires
        excludes(whole, query, entries),
    ensures
        forall|f: Fate<Truth>| #[trigger]
            expression(q, searches, whole, 0)(f) <==> exists|a: Fate<Truth>, b: Fate<Truth>|
                found(q, searches, query)(a) && described(q, searches, entries)(b) && f
                    == #[trigger] apart(a, b),
        forall|a: Fate<Truth>, b: Fate<Truth>| #[trigger]
            apart(a, b) == Ok::<Truth, Stop>(Truth::True) <==> a == Ok::<Truth, Stop>(Truth::True)
                && b == Ok::<Truth, Stop>(Truth::False),
        forall|a: Fate<Truth>, b: Fate<Truth>|
            #![trigger apart(a, b)]
            apart(a, b) matches Err(stop) ==> a == Err::<Truth, Stop>(stop) || b == Err::<
                Truth,
                Stop,
            >(stop),
{
    assert forall|a: Fate<Truth>, b: Fate<Truth>|
        #![trigger apart(a, b)]
        (apart(a, b) == Ok::<Truth, Stop>(Truth::True) <==> a == Ok::<Truth, Stop>(Truth::True) && b
            == Ok::<Truth, Stop>(Truth::False)) && (apart(a, b) matches Err(stop) ==> a == Err::<
            Truth,
            Stop,
        >(stop) || b == Err::<Truth, Stop>(stop)) by {
        lemma_apart(a, b);
    }
    let parts = Seq::new(query.len(), |i: int| expression(q, searches, query[i], 1));
    let denied = described(q, searches, entries);
    lemma_chain(q, searches, whole, query, entries, parts);
    lemma_denied(parts, denied);
}

/// What the chain says is its parts, and then the `not` of the selector.
proof fn lemma_chain(
    q: Asked,
    searches: Seq<Search>,
    whole: Expr,
    query: Seq<Expr>,
    entries: Expr,
    parts: Seq<May>,
)
    requires
        excludes(whole, query, entries),
        parts == Seq::new(query.len(), |i: int| expression(q, searches, query[i], 1)),
    ensures
        expression(q, searches, whole, 0) == all_of(
            parts.push(not_of(described(q, searches, entries))),
        ),
{
    let of = match whole {
        Expr::And(_, of) => of@,
        _ => Seq::empty(),
    };
    let says = Seq::new(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                expression(q, searches, of[i], 0nat + 1)
            } else {
                only(Truth::True)
            },
    );
    // The parts that the definition of an `and` asks are these.
    assert forall|other: Seq<May>|
        other.len() == says.len() && (forall|i: int|
            0 <= i < says.len() ==> #[trigger] other[i] == says[i]) implies #[trigger] all_of(other)
        == all_of(says) by {
        assert(other =~= says);
    }
    assert(expression(q, searches, whole, 0) == all_of(says));
    let denied = of.last();
    assert(expression(q, searches, denied, 1) == not_of(described(q, searches, entries)));
    assert(of.len() == query.len() + 1);
    assert(says =~= parts.push(not_of(described(q, searches, entries)))) by {
        assert forall|i: int| 0 <= i < query.len() implies #[trigger] says[i] == parts[i] by {
            assert(of[i] == query[i]);
        }
    }
}

/// Whether `a` and `b` have, for each row, an outcome that `C` may have for it and one that
/// the selector may.
pub(super) open spec fn answers(
    w: World,
    dialect: Dialect,
    searches: Seq<Search>,
    query: Seq<Expr>,
    entries: Expr,
    rows: Table,
    a: Seq<Fate<Truth>>,
    b: Seq<Fate<Truth>>,
) -> bool {
    &&& a.len() == rows.len()
    &&& b.len() == rows.len()
    &&& forall|k: int|
        0 <= k < rows.len() ==> {
            &&& found(asked_of(w, dialect, rows[k].row), searches, query)(#[trigger] a[k])
            &&& described(asked_of(w, dialect, rows[k].row), searches, entries)(b[k])
        }
}

/// `a and not b` of each row.
pub(super) open spec fn each_apart(a: Seq<Fate<Truth>>, b: Seq<Fate<Truth>>) -> Seq<Fate<Truth>> {
    Seq::new(a.len(), |k: int| apart(a[k], b[k]))
}

/// The rows whose `a` is true and whose `b` is false, in their order.
pub(super) open spec fn left(rows: Table, a: Seq<Fate<Truth>>, b: Seq<Fate<Truth>>) -> Table
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let done = left(rows.drop_last(), a.drop_last(), b.drop_last());
        if a.last() == Ok::<Truth, Stop>(Truth::True) && b.last() == Ok::<Truth, Stop>(
            Truth::False,
        ) {
            done.push(rows.last())
        } else {
            done
        }
    }
}

/// A filter by `a and not b` that does not stop gives those rows, and one that stops does
/// as `a` or `b` of a row does.
proof fn lemma_left(rows: Table, a: Seq<Fate<Truth>>, b: Seq<Fate<Truth>>)
    requires
        a.len() == rows.len(),
        b.len() == rows.len(),
    ensures
        match sifted(rows, each_apart(a, b)) {
            Ok(out) => out == left(rows, a, b),
            Err(stop) => exists|k: int|
                0 <= k < rows.len() && (#[trigger] a[k] == Err::<Truth, Stop>(stop) || b[k]
                    == Err::<Truth, Stop>(stop)),
        },
    decreases rows.len(),
{
    let said = each_apart(a, b);
    if rows.len() > 0 {
        let n = rows.len() - 1;
        lemma_left(rows.drop_last(), a.drop_last(), b.drop_last());
        assert(said.drop_last() =~= each_apart(a.drop_last(), b.drop_last()));
        assert(said.last() == apart(a[n], b[n]));
        lemma_apart(a[n], b[n]);
        match sifted(rows.drop_last(), said.drop_last()) {
            Err(stop) => {
                let k = choose|k: int|
                    0 <= k < n && (#[trigger] a.drop_last()[k] == Err::<Truth, Stop>(stop)
                        || b.drop_last()[k] == Err::<Truth, Stop>(stop));
                assert(a[k] == a.drop_last()[k] && b[k] == b.drop_last()[k]);
            },
            Ok(done) => {
                if let Err(stop) = said.last() {
                    assert(a[n] == Err::<Truth, Stop>(stop) || b[n] == Err::<Truth, Stop>(stop));
                }
            },
        }
    }
}

/// What the only condition of a rule finds, without filters and with a log source that
/// names its events, is what its expression says.
proof fn lemma_finds(q: Asked, of: Detection)
    requires
        of.conditions.of@.len() == 1,
        sources(of.logsource) is Some,
        !too_many(of, Seq::empty()),
    ensures
        forall|f: Fate<Truth>| #[trigger]
            finds(q, of, Seq::empty(), 0)(f) <==> expression(
                q,
                of.searches@,
                of.conditions.of@[0].expr,
                0,
            )(f),
{
    let own = expression(q, of.searches@, of.conditions.of@[0].expr, 0);
    lemma_all_of_one(own);
    assert(finds(q, of, Seq::empty(), 0) == all_of(seq![own])) by {
        let none = Seq::<opentide_sigma::rule::Filter>::empty();
        let theirs = none.map_values(
            |f: opentide_sigma::rule::Filter| super::meaning::filter_says(q, f),
        );
        assert(theirs =~= Seq::<May>::empty());
        assert(Seq::<May>::empty() + seq![own] + theirs =~= seq![own]);
    }
}

/// What the searches that a selector reaches may say of an event, one by one.
pub(super) open spec fn each_describes(
    q: Asked,
    searches: Seq<Search>,
    pattern: Option<String>,
) -> Seq<May> {
    reached(searches, pattern_of(pattern)).map_values(|n: int| search(q, searches[n].of, 0))
}

/// `any` is false just when each part is.
proof fn lemma_none_describes(fates: Seq<Fate<Truth>>)
    ensures
        joined_any(fates) == Ok::<Truth, Stop>(Truth::False) <==> forall|i: int|
            0 <= i < fates.len() ==> #[trigger] fates[i] == Ok::<Truth, Stop>(Truth::False),
{
    let f = |i: int| fates[i];
    lemma_each_is(fates.len(), f);
    if let Ok(said) = each(fates.len(), f) {
        assert forall|i: int| 0 <= i < fates.len() implies #[trigger] fates[i] == Ok::<Truth, Stop>(
            said[i],
        ) by {
            assert(f(i) == Ok::<Truth, Stop>(said[i]));
        }
        if any(said) == Truth::False {
            assert forall|i: int| 0 <= i < fates.len() implies #[trigger] fates[i] == Ok::<
                Truth,
                Stop,
            >(Truth::False) by {
                assert(said.contains(said[i]));
            }
        } else {
            // The part that is true or unknown.
            let v = if said.contains(Truth::True) {
                Truth::True
            } else {
                Truth::Unknown
            };
            let i = choose|i: int| 0 <= i < said.len() && said[i] == v;
            assert(fates[i] == Ok::<Truth, Stop>(v));
        }
    } else {
        let i = choose|i: int| 0 <= i < fates.len() && #[trigger] f(i) is Err;
        assert(fates[i] is Err);
    }
}

/// What each of some numbers is given, or a stop among them.
proof fn lemma_each_is(n: nat, f: spec_fn(int) -> Fate<Truth>)
    ensures
        match each(n, f) {
            Ok(said) => said.len() == n && forall|i: int|
                0 <= i < n ==> #[trigger] f(i) == Ok::<Truth, Stop>(said[i]),
            Err(stop) => exists|i: int| 0 <= i < n && #[trigger] f(i) == Err::<Truth, Stop>(stop),
        },
    decreases n,
{
    if n > 0 {
        lemma_each_is((n - 1) as nat, f);
    }
}

/// **No exclusion describes an event just when each of their searches comes to false.** The
/// outcomes of the selector are `any` of one outcome of each search that its pattern reaches.
proof fn theorem_any_describes(q: Asked, searches: Seq<Search>, entries: Expr)
    requires
        entries matches Expr::Selector { every, pattern, .. } && !every && reached(
            searches,
            pattern_of(pattern),
        ).len() > 0,
    ensures
        entries matches Expr::Selector { pattern, .. } && forall|b: Fate<Truth>| #[trigger]
            described(q, searches, entries)(b) <==> exists|fates: Seq<Fate<Truth>>| #[trigger]
                drawn(each_describes(q, searches, pattern), fates) && b == joined_any(fates),
        forall|fates: Seq<Fate<Truth>>| #[trigger]
            joined_any(fates) == Ok::<Truth, Stop>(Truth::False) <==> forall|i: int|
                0 <= i < fates.len() ==> #[trigger] fates[i] == Ok::<Truth, Stop>(Truth::False),
{
    assert forall|fates: Seq<Fate<Truth>>| #[trigger]
        joined_any(fates) == Ok::<Truth, Stop>(Truth::False) <==> forall|i: int|
            0 <= i < fates.len() ==> #[trigger] fates[i] == Ok::<Truth, Stop>(Truth::False) by {
        lemma_none_describes(fates);
    }
}

/// **The module of a rule with its exclusions, each by its name, gives the events for which
/// `C` comes to true and the selector to false, in their order, and no others.**
///
/// `m` is the module of the compiled rule, as drafted and with no pattern unread, and `n` the
/// same with the exclusions named. `documents` has one detection rule, whose one condition has
/// no aggregation, and there are no Sigma filters. The events are those of the source that the
/// filter of `m` reads, which is that of the rule's log source. Each event has one outcome `a`
/// of `C` and one `b` of the selector. The plan stops only where reading the events does, or
/// as `a` or `b` of an event does.
pub(super) proof fn theorem_excluded(
    m: Module,
    n: Module,
    dialect: Dialect,
    documents: Seq<Document>,
    document: Document,
    of: Detection,
    query: Seq<Expr>,
    entries: Expr,
)
    requires
        same_rows(m, n),
        m.plans.dom().contains("main"@),
        is_file(m.plans["main"@], dialect, documents, Seq::empty()),
        detections(documents) == seq![document],
        document.what matches What::Detection(it) && it == of,
        of.conditions.of@.len() == 1,
        of.conditions.of@[0].aggregation is None,
        excludes(of.conditions.of@[0].expr, query, entries),
        sources(of.logsource) is Some,
        !too_many(of, Seq::empty()),
    ensures
        n.plans.dom().contains("main"@),
        m.plans["main"@] matches means::Plan::Filter { input, .. } && reads(*input, of.logsource),
        forall|w: World, at: Scope|
            #![trigger table(w, n.plans["main"@], at)]
            admits(w.module, w.env) ==> match table(
                w,
                *m.plans["main"@]->Filter_input,
                at.part(0),
            ) {
                Err(stop) => table(w, n.plans["main"@], at) == Err::<Table, Stop>(stop),
                Ok(rows) => exists|a: Seq<Fate<Truth>>, b: Seq<Fate<Truth>>|
                    {
                        &&& #[trigger] answers(w, dialect, of.searches@, query, entries, rows, a, b)
                        &&& table(w, n.plans["main"@], at) == sifted(rows, each_apart(a, b))
                        &&& match table(w, n.plans["main"@], at) {
                            Ok(out) => out == left(rows, a, b),
                            Err(stop) => exists|k: int|
                                0 <= k < rows.len() && (#[trigger] a[k] == Err::<Truth, Stop>(stop)
                                    || b[k] == Err::<Truth, Stop>(stop)),
                        }
                    },
            },
{
    let main = m.plans["main"@];
    let none = Seq::<opentide_sigma::rule::Filter>::empty();
    assert(sifts(main, dialect, of, none, 0)) by {
        reveal(Seq::filter);
        assert(super::meaning::filters_for(none, document, of.logsource) =~= none);
        assert(detections(documents)[0] == document);
    }
    assert forall|w: World, at: Scope|
        #![trigger table(w, n.plans["main"@], at)]
        admits(w.module, w.env) implies match table(w, *main->Filter_input, at.part(0)) {
        Err(stop) => table(w, n.plans["main"@], at) == Err::<Table, Stop>(stop),
        Ok(rows) => exists|a: Seq<Fate<Truth>>, b: Seq<Fate<Truth>>|
            {
                &&& #[trigger] answers(w, dialect, of.searches@, query, entries, rows, a, b)
                &&& table(w, n.plans["main"@], at) == sifted(rows, each_apart(a, b))
                &&& match table(w, n.plans["main"@], at) {
                    Ok(out) => out == left(rows, a, b),
                    Err(stop) => exists|k: int|
                        0 <= k < rows.len() && (#[trigger] a[k] == Err::<Truth, Stop>(stop) || b[k]
                            == Err::<Truth, Stop>(stop)),
                }
            },
    } by {
        lemma_named_gives(m, n, "main"@, w, at);
        lemma_sifted_rows(w, main, at, dialect, of, none, 0);
        if let Ok(rows) = table(w, *main->Filter_input, at.part(0)) {
            let said = heard(w, main->Filter_condition, at.part(9), rows);
            assert(said_of(rows, finds_of_row(w, dialect, of, none, 0), said));
            let sides = |k: int|
                choose|a: Fate<Truth>, b: Fate<Truth>|
                    found(asked_of(w, dialect, rows[k].row), of.searches@, query)(a) && described(
                        asked_of(w, dialect, rows[k].row),
                        of.searches@,
                        entries,
                    )(b) && said[k] == #[trigger] apart(a, b);
            let a = Seq::new(rows.len(), |k: int| sides(k).0);
            let b = Seq::new(rows.len(), |k: int| sides(k).1);
            assert forall|k: int| 0 <= k < rows.len() implies {
                &&& found(asked_of(w, dialect, rows[k].row), of.searches@, query)(#[trigger] a[k])
                &&& described(asked_of(w, dialect, rows[k].row), of.searches@, entries)(b[k])
                &&& said[k] == apart(a[k], b[k])
            } by {
                let q = asked_of(w, dialect, rows[k].row);
                assert(finds_of_row(w, dialect, of, none, 0)(rows[k].row)(said[k]));
                lemma_finds(q, of);
                theorem_excludes(q, of.searches@, of.conditions.of@[0].expr, query, entries);
                assert(expression(q, of.searches@, of.conditions.of@[0].expr, 0)(said[k]));
            }
            assert(said =~= each_apart(a, b));
            lemma_left(rows, a, b);
            assert(answers(w, dialect, of.searches@, query, entries, rows, a, b));
        }
    }
}

} // verus!
