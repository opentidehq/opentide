//! What the parts of SPL that keep rows of a table, `search`'s window and a `where` that a
//! generating command takes, say of the rows they give.
//!
//! The proof of a part says what its plan gives in any world: the rows of the plan's input, those
//! for which the condition holds, in order. A condition is told of a row that is laid out as the
//! table's columns say; the premise [`rows_read`] is that of every row the input gives, which the
//! proof of the stage before it has to show (`held`).
//!
//! Only ghost code: a normal build has none of it.
use vstd::prelude::*;

use super::Lowering;
use super::asked::lemma_smaller;
use super::asked::{asked_holds, heard_asked};
use super::held::{asked_of, laid_out};
use super::meaning::{On, terms};
use super::meaning::{field, is_time};
use super::plain::{Asked, Asks, Pipeline, Search, When};
use super::refusals::{all_worth, halts};
use super::table::Table;
use super::times::asked_time;
use super::times::{
    asked_name, held_args, lemma_leading, lemma_leading_is, lemma_more_digits, lemma_one_digit,
    reachable, texts_of,
};
use crate::form::Value as _;
use crate::indexed::compared;
use crate::made::nodes::is_node;
use crate::told::kept;
use crate::told::{gives, plain, there, true_when};
use opentide_semantics::env::{Fate, Scope, Stop, Table as Rows};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::{digits_value, leading};
use opentide_semantics::value::{Order, texts};
use opentide_semantics::value::{Record, Text, Value as Held};
use opentide_semantics::words::Case;
use vstd::std_specs::char::is_ascii_digit;

verus! {

/// Whether a plan is a source with its name alone: the events, read by their time, over the run's
/// window.
pub(in crate::spl) open spec fn plain_source(j: formal::Json) -> bool {
    exists|name: formal::Json|
        #![trigger seq![("name"@, name)]]
        is_node(j, "source"@, seq![("name"@, name)])
}

/// Whether two plans are sources of the same events, read by an event's time.
pub(in crate::spl) open spec fn source_alike(p: means::Plan, q: means::Plan) -> bool {
    &&& p is Source
    &&& q is Source
    &&& p->Source_names == q->Source_names
    &&& p->Source_clock == means::Choice::Set(opentide_semantics::words::Clock::Time)
}

// ---- The terms of the time of indexing
/// What a term of the time of indexing asks of an event: it came at or after a start, or before
/// an end.
pub(in crate::spl) open spec fn indexed_one(on: On, one: When) -> bool {
    let bound = terms::end_of(on, asked_name(one.word@), one.value@);
    if terms::index_start(one.word@) {
        terms::at_or_after(on, "_indextime"@, bound)
    } else {
        terms::before(on, "_indextime"@, bound)
    }
}

/// Whether a bound is a time or none, which is what a test of times reads.
pub(in crate::spl) open spec fn is_bound(v: Held) -> bool {
    v is Missing || v is Time
}

/// Whether a search has a term of the time of indexing.
pub(in crate::spl) open spec fn has_index(of: Search) -> bool {
    exists|k: int| 0 <= k < of.times@.len() && terms::by_index((#[trigger] of.times@[k]).word@)
}

/// Whether what each term of the time of indexing is asked for is a time or none, and no value
/// that Splunk refuses, for which it fails the search.
pub(in crate::spl) open spec fn index_bounds(on: On, of: Search) -> bool {
    forall|k: int|
        0 <= k < of.times@.len() && terms::by_index((#[trigger] of.times@[k]).word@) ==> is_bound(
            terms::end_of(on, asked_name(of.times@[k].word@), of.times@[k].value@),
        ) && !terms::refused(on, of.times@[k].value@)
}

/// The source that a plan reads, under a filter by what was indexed.
pub(in crate::spl) open spec fn source_in(p: means::Plan) -> means::Plan {
    match p {
        means::Plan::Filter { input, .. } => *input,
        _ => p,
    }
}

/// Whether what Splunk answers for the ends of the window that only it can say is a time or
/// nothing.
pub(in crate::spl) open spec fn answers_bound(on: On, of: Search, last: bool) -> bool {
    &&& terms::window_from(on, of, last) matches Some(v) ==> is_bound(v)
    &&& terms::window_to(on, of, last) matches Some(v) ==> is_bound(v)
}

/// What the window of a source is, for a search whose run has the ends it has.
pub(in crate::spl) open spec fn window_is(
    w: World,
    on: On,
    of: Search,
    last: bool,
    win: means::Reach,
) -> bool {
    let (from, to, edges) = terms::time_ends(on, w.run, of, last);
    match win {
        means::Reach::Run => terms::window_from(on, of, last) is None && terms::window_to(
            on,
            of,
            last,
        ) is None,
        means::Reach::Between(a, b) => {
            &&& forall|sc: Scope| #[trigger] gives(w, a, sc, from) && gives(w, b, sc, to)
            &&& edges == opentide_semantics::words::Edges::RightOpen
        },
        _ => false,
    }
}

/// What the two ends that the lowering makes are: where Splunk fails the search, a start that
/// stops the run, and else the ends of the search's window.
pub(in crate::spl) open spec fn ends_are(
    w: World,
    on: On,
    of: Search,
    last: bool,
    from: Option<crate::form::Term>,
    to: Option<crate::form::Term>,
) -> bool {
    let (fv, tv, _) = terms::time_ends(on, w.run, of, last);
    if terms::window_fails(on, of, last) {
        from matches Some(t) && halts(w, t)
    } else if from is None && to is None {
        terms::window_from(on, of, last) is None && terms::window_to(on, of, last) is None
    } else {
        &&& from matches Some(t) ==> all_worth(w, t, fv)
        &&& from is None ==> fv is Missing
        &&& to matches Some(t) ==> all_worth(w, t, tv)
        &&& to is None ==> tv == opentide_semantics::meaning::time_or_missing(w.run.end)
    }
}

/// Whether a predicate is true where the term of the time of indexing asks it, for a lowering
/// that asks it of a table of events.
pub(in crate::spl) open spec fn tested_by(
    me: Lowering,
    table: Table,
    pred: crate::form::Predicate,
    one: When,
) -> bool {
    forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && asked_time(me, on, w, at, one.value@) && !terms::refused(
            on,
            one.value@,
        ) && is_bound(terms::end_of(on, asked_name(one.word@), one.value@))
            ==> #[trigger] true_when(w, pred, at, indexed_one(on, one))
}

/// A test of a time against a time, by `>=` or `<`, says which comes first.
proof fn lemma_compare_times(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    op: means::Op,
    n: int,
    b: int,
)
    requires
        op is Ge || op is Lt,
    ensures
        (opentide_semantics::test::compare(
            e,
            own,
            plain(op, Case::Exact),
            Held::Time(n),
            Held::Time(b),
        ) is True) == (if op is Ge {
            n >= b
        } else {
            n < b
        }),
{
    let p = plain(op, Case::Exact);
    let (x, y) = (Held::Time(n), Held::Time(b));
    assert(opentide_semantics::env::taken(e, p.case) == Case::Exact);
    assert(opentide_semantics::env::taken_if(e, p.convert) is None);
    assert(opentide_semantics::test::conversion(op, None::<opentide_semantics::words::As>)
        == None::<opentide_semantics::words::As>);
    assert(opentide_semantics::value::one(x) == x);
    assert(opentide_semantics::value::one(y) == y);
    assert(opentide_semantics::test::folded(Case::Exact, x) == x);
    assert(opentide_semantics::test::folded(Case::Exact, y) == y);
    assert(opentide_semantics::value::key(x) == opentide_semantics::value::Key::Time(n));
    assert(opentide_semantics::value::key(y) == opentide_semantics::value::Key::Time(b));
}

/// A time beside a time.
pub(in crate::spl) proof fn lemma_beside_times(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    n: int,
    b: int,
)
    ensures
        compared(e, own, means::Op::Ge, Held::Time(n), Held::Time(b)) == (n >= b),
        compared(e, own, means::Op::Lt, Held::Time(n), Held::Time(b)) == (n < b),
{
    lemma_beside_one(e, own, means::Op::Ge, n, b);
    lemma_beside_one(e, own, means::Op::Lt, n, b);
}

/// A time beside a time, for one operator.
proof fn lemma_beside_one(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    op: means::Op,
    n: int,
    b: int,
)
    requires
        op is Ge || op is Lt,
    ensures
        compared(e, own, op, Held::Time(n), Held::Time(b)) == (if op is Ge {
            n >= b
        } else {
            n < b
        }),
{
    lemma_compare_times(e, own, op, n, b);
    let (x, y) = (Held::Time(n), Held::Time(b));
    let p = plain(op, Case::Exact);
    assert(opentide_semantics::value::one(x) == x);
    assert(opentide_semantics::value::listed(x) =~= seq![x]);
    assert(seq![y].len() == 1);
    if opentide_semantics::test::compare(e, own, p, x, y) is True {
        assert(0 <= 0 < opentide_semantics::value::listed(opentide_semantics::value::one(x)).len());
        assert(compare_at(e, own, p, x, y, 0, 0));
    }
}

/// Whether the one value of a time and the one value of another compare as true.
spec fn compare_at(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    p: means::Test,
    x: Held,
    y: Held,
    i: int,
    j: int,
) -> bool {
    opentide_semantics::test::compare(
        e,
        own,
        p,
        opentide_semantics::value::listed(opentide_semantics::value::one(x))[i],
        seq![y][j],
    ) is True
}

/// No value beside any.
pub(in crate::spl) proof fn lemma_beside_missing(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    op: means::Op,
    b: Held,
)
    ensures
        !compared(e, own, op, Held::Missing, b),
{
}

/// What a test of the time of indexing comes to, of a time of an event or none and a bound that
/// is a time or none.
pub(in crate::spl) proof fn lemma_indexed_hold(on: On, w: World, one: When, fv: Held, bv: Held)
    requires
        on.env == w.env,
        on.own == w.module.tokenizers,
        terms::by_index(one.word@),
        fv == field(on, "_indextime"@),
        is_time(fv) || fv is Missing,
        bv == terms::end_of(on, asked_name(one.word@), one.value@),
        is_bound(bv),
    ensures
        (!there(bv) || compared(
            w.env,
            w.module.tokenizers,
            if terms::index_start(one.word@) {
                means::Op::Ge
            } else {
                means::Op::Lt
            },
            fv,
            bv,
        )) == indexed_one(on, one),
{
    if let Held::Time(b) = bv {
        if let Held::Time(n) = fv {
            lemma_beside_times(w.env, w.module.tokenizers, n, b);
        } else {
            lemma_beside_missing(
                w.env,
                w.module.tokenizers,
                if terms::index_start(one.word@) {
                    means::Op::Ge
                } else {
                    means::Op::Lt
                },
                bv,
            );
        }
    }
}

/// A test that holds for a lowering holds for one that stays as it was.
pub(in crate::spl) proof fn lemma_tested_from(
    me: Lowering,
    mid: Lowering,
    table: Table,
    pred: crate::form::Predicate,
    one: When,
)
    requires
        mid.stays(me),
        tested_by(mid, table, pred, one),
    ensures
        tested_by(me, table, pred, one),
{
    mid.lemma_stays_fits(me);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && asked_time(me, on, w, at, one.value@) && !terms::refused(
            on,
            one.value@,
        ) && is_bound(
            terms::end_of(on, asked_name(one.word@), one.value@),
        ) implies #[trigger] true_when(w, pred, at, indexed_one(on, one)) by {
        mid.lemma_stays_timely(me, on, w);
        assert(mid.fits(table, on, w, at));
    }
}

/// A word is not of both sides of the time of indexing.
pub(in crate::spl) proof fn lemma_one_side(word: Text)
    ensures
        !(terms::index_start(word) && terms::index_end(word)),
{
    reveal_strlit("_index_earliest");
    reveal_strlit("_index_latest");
    let (start, end) = ("_index_earliest"@, "_index_latest"@);
    if terms::index_start(word) && terms::index_end(word) {
        assert(word.take(start.len() as int) =~= start);
        assert(word.take(end.len() as int) =~= end);
        assert(word.take(start.len() as int)[7] == word[7]);
        assert(word.take(end.len() as int)[7] == word[7]);
        assert(start[7] == 'e' && end[7] == 'l');
    }
}

/// The two words of a window of `_time` are asked by their own names.
pub(in crate::spl) proof fn lemma_own_names()
    ensures
        asked_name("earliest"@) == "earliest"@,
        asked_name("latest"@) == "latest"@,
{
    reveal_strlit("_index_earliest");
    reveal_strlit("_index_latest");
    reveal_strlit("earliest");
    reveal_strlit("latest");
}

/// What every term of the time of indexing asks is what those that were collected ask.
pub(in crate::spl) proof fn lemma_indexed_within(
    on: On,
    times: Seq<When>,
    indexed: Seq<&When>,
    hold: Seq<bool>,
)
    requires
        hold.len() == indexed.len(),
        forall|k: int|
            0 <= k < indexed.len() ==> hold[k] == indexed_one(on, *(#[trigger] indexed[k])),
        forall|k: int|
            0 <= k < indexed.len() ==> terms::by_index((#[trigger] indexed[k]).word@) && exists|
                pos: int,
            |
                0 <= pos < times.len() && times[pos] == *indexed[k],
        forall|pos: int|
            0 <= pos < times.len() && terms::by_index((#[trigger] times[pos]).word@) ==> exists|
                k: int,
            |
                0 <= k < indexed.len() && *indexed[k] == times[pos],
    ensures
        terms::indexed_within(on, times) == (forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    if terms::indexed_within(on, times) {
        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
            let pos = choose|pos: int| 0 <= pos < times.len() && times[pos] == *indexed[k];
            assert(times[pos] == *indexed[k]);
        }
    }
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|i: int|
            0 <= i < times.len() && terms::index_start(
                (#[trigger] times[i]).word@,
            ) implies terms::at_or_after(
            on,
            "_indextime"@,
            terms::end_of(on, "_index_earliest"@, times[i].value@),
        ) by {
            let k = choose|k: int| 0 <= k < indexed.len() && *indexed[k] == times[i];
            assert(hold[k]);
            assert(indexed_one(on, *indexed[k]));
        }
        assert forall|i: int|
            0 <= i < times.len() && terms::index_end(
                (#[trigger] times[i]).word@,
            ) implies terms::before(
            on,
            "_indextime"@,
            terms::end_of(on, "_index_latest"@, times[i].value@),
        ) by {
            lemma_one_side(times[i].word@);
            let k = choose|k: int| 0 <= k < indexed.len() && *indexed[k] == times[i];
            assert(hold[k]);
            assert(indexed_one(on, *indexed[k]));
        }
    }
}

/// What the predicate that a term of the time of indexing made tells of an event.
proof fn lemma_term_tells(
    me: Lowering,
    table: Table,
    on: On,
    w: World,
    at: Scope,
    of: Search,
    one: When,
    pred: crate::form::Predicate,
    p: means::Predicate,
)
    requires
        me.fits(table, on, w, at),
        window_asked(me, on, w, of),
        index_bounds(on, of),
        terms::by_index(one.word@),
        exists|pos: int| 0 <= pos < of.times@.len() && of.times@[pos] == one,
        tested_by(me, table, pred, one),
        crate::made::says(pred.formal(), p),
    ensures
        crate::told::tells(w, p, at, indexed_one(on, one)),
{
    let pos = choose|pos: int| 0 <= pos < of.times@.len() && of.times@[pos] == one;
    assert(reachable(on, of.times@[pos].value@));
    assert(is_bound(terms::end_of(on, asked_name(one.word@), one.value@)));
    assert(asked_time(me, on, w, at, one.value@));
    assert(true_when(w, pred, at, indexed_one(on, one)));
}

/// Whether some terms are those of the time of indexing that a search has.
#[verifier::opaque]
pub(in crate::spl) open spec fn taken_from(times: Seq<When>, indexed: Seq<&When>) -> bool {
    &&& forall|k: int|
        0 <= k < indexed.len() ==> terms::by_index((#[trigger] indexed[k]).word@) && exists|
            pos: int,
        |
            0 <= pos < times.len() && times[pos] == *indexed[k]
    &&& forall|pos: int|
        0 <= pos < times.len() && terms::by_index((#[trigger] times[pos]).word@) ==> exists|k: int|
            0 <= k < indexed.len() && *indexed[k] == times[pos]
}

/// What the predicates for the terms of the time of indexing tell, as one list of conditions.
pub(in crate::spl) proof fn lemma_indexed_tells(
    me: Lowering,
    table: Table,
    of: Search,
    indexed: Seq<&When>,
    kept: Seq<crate::form::Predicate>,
    ps: Seq<means::Predicate>,
    on: On,
    w: World,
    at: Scope,
)
    requires
        me.fits(table, on, w, at),
        window_asked(me, on, w, of),
        index_bounds(on, of),
        kept.len() == indexed.len(),
        crate::made::each_says(kept, ps),
        forall|k: int|
            0 <= k < indexed.len() ==> tested_by(me, table, #[trigger] kept[k], *indexed[k]),
        taken_from(of.times@, indexed),
    ensures
        crate::told::tells(w, means::Predicate::All(ps), at, terms::indexed_within(on, of.times@)),
{
    let hold = Seq::new(ps.len(), |k: int| indexed_one(on, *indexed[k]));
    assert(terms::indexed_within(on, of.times@) == (forall|k: int|
        0 <= k < hold.len() ==> #[trigger] hold[k])) by {
        reveal(taken_from);
        lemma_indexed_within(on, of.times@, indexed, hold);
    }
    assert forall|k: int| 0 <= k < ps.len() implies crate::told::tells(
        w,
        #[trigger] ps[k],
        at,
        hold[k],
    ) by {
        assert(crate::made::says(kept[k].formal(), ps[k]));
        assert(terms::by_index(indexed[k].word@) && exists|pos: int|
            0 <= pos < of.times@.len() && of.times@[pos] == *indexed[k]) by {
            reveal(taken_from);
        }
        lemma_term_tells(me, table, on, w, at, of, *indexed[k], kept[k], ps[k]);
    }
    crate::told::lemma_all_tells(w, ps, at, hold);
}

/// What the condition that all of the predicates make tells.
pub(in crate::spl) proof fn lemma_condition_tells(
    me: Lowering,
    table: Table,
    of: Search,
    indexed: Seq<&When>,
    kept: Seq<crate::form::Predicate>,
    all: crate::form::Predicate,
    cond: means::Predicate,
)
    requires
        crate::made::says(all.formal(), cond),
        forall|c: means::Predicate| #[trigger]
            crate::made::says(all.formal(), c) ==> (c matches means::Predicate::All(ps)
                && crate::made::each_says(kept, ps)),
        kept.len() == indexed.len(),
        forall|k: int|
            0 <= k < indexed.len() ==> tested_by(me, table, #[trigger] kept[k], *indexed[k]),
        taken_from(of.times@, indexed),
    ensures
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) && window_asked(me, on, w, of) && index_bounds(on, of)
                ==> crate::told::tells(w, cond, at, terms::indexed_within(on, of.times@)),
{
    if let means::Predicate::All(ps) = cond {
        assert(crate::made::each_says(kept, ps));
        assert forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) && window_asked(me, on, w, of) && index_bounds(
                on,
                of,
            ) implies crate::told::tells(w, cond, at, terms::indexed_within(on, of.times@)) by {
            lemma_indexed_tells(me, table, of, indexed, kept, ps, on, w, at);
        }
    }
}

/// The window is what its terms are, given what the ends say.
pub(in crate::spl) proof fn lemma_window_is(
    w: World,
    on: On,
    of: Search,
    last: bool,
    win: means::Reach,
    from: Option<crate::form::Term>,
    to: Option<crate::form::Term>,
)
    requires
        ends_say(win, from, to),
        ends_are(w, on, of, last, from, to),
        !terms::window_fails(on, of, last),
        w.run.edges == opentide_semantics::words::Edges::RightOpen,
    ensures
        window_is(w, on, of, last, win),
{
    let (fv, tv, _) = terms::time_ends(on, w.run, of, last);
    if let means::Reach::Between(x, y) = win {
        assert forall|sc: Scope| #[trigger] gives(w, x, sc, fv) && gives(w, y, sc, tv) by {
            if from is Some {
                assert(crate::made::says_term(from->Some_0.formal(), x));
                assert(crate::told::worth(w, from->Some_0, sc, fv));
            } else {
                assert(gives(w, x, sc, Held::Missing));
            }
            if to is Some {
                assert(crate::made::says_term(to->Some_0.formal(), y));
                assert(crate::told::worth(w, to->Some_0, sc, tv));
            } else {
                assert(gives(w, y, sc, opentide_semantics::meaning::time_or_missing(w.run.end)));
            }
        }
    }
}

/// Where Splunk fails the search, a source with those ends stops the run.
pub(in crate::spl) proof fn lemma_window_fails(
    w: World,
    on: On,
    of: Search,
    last: bool,
    p: means::Plan,
    from: Option<crate::form::Term>,
    to: Option<crate::form::Term>,
)
    requires
        p is Source,
        ends_say(p->Source_window, from, to),
        ends_are(w, on, of, last, from, to),
        terms::window_fails(on, of, last),
    ensures
        fails(w, p),
{
    let win = p->Source_window;
    assert forall|at: Scope| #[trigger] table(w, p, at) == Err::<Rows, Stop>(Stop::Run) by {
        reveal(table);
        reveal(opentide_semantics::meaning::reached);
        if let means::Reach::Between(x, y) = win {
            assert(crate::made::says_term(from->Some_0.formal(), x));
            let own = at.part(9);
            assert(opentide_semantics::meaning::term(w, x, own.part(0)) == Err::<Held, Stop>(
                Stop::Run,
            ));
            assert(opentide_semantics::meaning::reached(
                w,
                p->Source_names,
                p->Source_clock,
                win,
                own,
            ) == Err::<Rows, Stop>(Stop::Run));
        }
    }
}

/// Whether a plan stops the run wherever it stands.
pub(in crate::spl) open spec fn fails(w: World, p: means::Plan) -> bool {
    forall|at: Scope| #[trigger] table(w, p, at) == Err::<Rows, Stop>(Stop::Run)
}

/// A filter over such a plan stops it too.
pub(in crate::spl) proof fn lemma_filter_fails(w: World, p: means::Plan)
    requires
        p matches means::Plan::Filter { input, .. } && fails(w, *input),
    ensures
        fails(w, p),
{
    assert forall|at: Scope| #[trigger] table(w, p, at) == Err::<Rows, Stop>(Stop::Run) by {
        reveal(table);
        if let means::Plan::Filter { input, .. } = p {
            assert(table(w, *input, at.part(0)) == Err::<Rows, Stop>(Stop::Run));
        }
    }
}

/// No time beside a bound that is none.
pub(in crate::spl) proof fn lemma_beside_none(
    e: opentide_semantics::env::Env,
    own: Map<Text, Text>,
    n: int,
)
    ensures
        !compared(e, own, means::Op::Lt, Held::Time(n), Held::Missing),
{
    let p = plain(means::Op::Lt, Case::Exact);
    assert(opentide_semantics::env::taken(e, p.case) == Case::Exact);
    assert(opentide_semantics::env::taken_if(e, p.convert) is None);
    assert(opentide_semantics::value::one(Held::Time(n)) == Held::Time(n));
    assert(opentide_semantics::value::listed(Held::Time(n)) =~= seq![Held::Time(n)]);
}

/// What a source's window says of the ends that were given for it: none for the run's, and for
/// a window of its own what each end is.
pub(in crate::spl) open spec fn ends_say(
    win: means::Reach,
    from: Option<crate::form::Term>,
    to: Option<crate::form::Term>,
) -> bool {
    match win {
        means::Reach::Run => from is None && to is None,
        means::Reach::Between(x, y) => {
            &&& !(from is None && to is None)
            &&& (from is Some ==> crate::made::says_term(from->Some_0.formal(), x))
            &&& (from is None ==> forall|w: World, sc: Scope| #[trigger]
                gives(w, x, sc, Held::Missing))
            &&& (to is Some ==> crate::made::says_term(to->Some_0.formal(), y))
            &&& (to is None ==> forall|w: World, sc: Scope| #[trigger]
                gives(w, y, sc, opentide_semantics::meaning::time_or_missing(w.run.end)))
        },
        _ => false,
    }
}

/// What a condition is asked of for a row that the table's plan gives.
pub(in crate::spl) open spec fn on_row(me: Lowering, table: Table, w: World, row: Record) -> On {
    asked_of(w, me.whole(), table.layout(me.elements()), row)
}

/// Whether each of some rows is laid out as the table says, and holds what a condition takes for
/// granted of it.
pub(in crate::spl) open spec fn rows_read(
    me: Lowering,
    cuts: Map<Text, Text>,
    table: Table,
    w: World,
    of: Asked,
    rows: Rows,
) -> bool {
    forall|k: int|
        0 <= k < rows.len() ==> {
            let on = on_row(me, table, w, (#[trigger] rows[k]).row);
            &&& laid_out(on)
            &&& heard_asked(cuts, on, w, of, me.loose)
        }
}

/// Whether a row has what a condition holds for, in the search that reads it.
pub(in crate::spl) open spec fn row_holds(
    me: Lowering,
    table: Table,
    w: World,
    of: Asked,
) -> spec_fn(Record) -> bool {
    |row: Record| asked_holds(on_row(me, table, w, row), of, me.loose, me.negated)
}

/// Whether a filter gives the rows of its input for which something holds, in order.
pub(in crate::spl) open spec fn keeps(
    w: World,
    p: means::Plan,
    at: Scope,
    holds: spec_fn(Record) -> bool,
) -> bool {
    p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
        w,
        *input,
        at.part(0),
    ) {
        Err(stop) => Err(stop),
        Ok(rows) => Ok::<Rows, Stop>(kept(rows, holds)),
    }
}

// ---- The columns of a `return`
/// Whether a character stands in a word of a `return` that is no field's: `$x` is the value of
/// `x`, `a=x` names a column, and a quote or a backtick makes a search.
pub(in crate::spl) open spec fn is_marker(c: char) -> bool {
    c == '$' || c == '=' || c == '"' || c == '`'
}

/// Whether a word of a `return` names a field that is no word of the window and gives no search:
/// `return 5 src` has the column `src`.
pub(in crate::spl) open spec fn plain_field(word: Text) -> bool {
    &&& forall|k: int| 0 <= k < word.len() ==> !is_marker(#[trigger] word[k])
    &&& !terms::gives_text(word)
    &&& !terms::window_word(word)
}

/// Whether a character parts the words of what a `return` is given.
pub(in crate::spl) open spec fn is_sep(c: char) -> bool {
    c == ' ' || c == ','
}

/// Where the first word of a text ends.
pub(in crate::spl) open spec fn first_sep(s: Text) -> nat
    decreases s.len(),
{
    if s.len() == 0 || is_sep(s[0]) {
        0
    } else {
        1 + first_sep(s.skip(1))
    }
}

/// Whether every word of a text, as it is split at a space or a comma, is a plain field.
pub(in crate::spl) open spec fn plain_fields(s: Text) -> bool
    decreases s.len(),
{
    let n = first_sep(s) as int;
    if n >= s.len() {
        plain_field(s)
    } else {
        plain_field(s.take(n)) && plain_fields(s.skip(n + 1))
    }
}

// ---- The terms that set the window from within a condition
/// The texts that were noted of the terms that set the window.
pub(in crate::spl) open spec fn noted(timed: Seq<(String, bool)>) -> Seq<Held> {
    timed.map_values(|p: (String, bool)| Held::Str(p.0@))
}

/// Whether the reader marks every word of the window that stands in a comparison of a
/// condition: what it takes for granted (`heard_compare`).
pub(in crate::spl) open spec fn reader_marks(of: Asked) -> bool
    decreases of,
{
    match of.asks {
        Asks::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> reader_marks(#[trigger] parts@[i]),
        Asks::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> reader_marks(#[trigger] parts@[i]),
        Asks::Not(part) => reader_marks(*part),
        Asks::Compare(c) => c.field matches Some(name) && terms::window_word(name@) ==> c.is_time,
        _ => true,
    }
}

/// What a term that holds no other sets of the window: its own text where it does.
pub(in crate::spl) proof fn lemma_inside_leaf(of: Asked)
    requires
        !(of.asks is All || of.asks is Any || of.asks is Not),
    ensures
        terms::inside_setters(of) == (if terms::sets_window(of) {
            seq![Held::Str(terms::term_text(of))]
        } else {
            Seq::<Held>::empty()
        }),
{
    assert(terms::count_inside(of) == 0);
    assert(terms::inside_first(of, 0) =~= Seq::<Held>::empty());
}

/// What a group of terms sets of the window is what its terms do, in turn.
pub(in crate::spl) proof fn lemma_inside_group(of: Asked)
    requires
        of.asks is All || of.asks is Any || of.asks is Not,
    ensures
        terms::inside_setters(of) == terms::inside_first(of, terms::count_inside(of)),
{
    assert(!terms::sets_window(of));
    assert(terms::inside_setters(of) =~= Seq::<Held>::empty() + terms::inside_first(
        of,
        terms::count_inside(of),
    ));
}

/// The terms of a group, one more.
pub(in crate::spl) proof fn lemma_inside_more(of: Asked, n: int)
    requires
        0 < n <= terms::count_inside(of),
    ensures
        terms::inside_first(of, n) == terms::inside_first(of, n - 1) + (match of.asks {
            Asks::All(parts) => terms::inside_setters(parts@[n - 1]),
            Asks::Any(parts) => terms::inside_setters(parts@[n - 1]),
            Asks::Not(part) => terms::inside_setters(*part),
            _ => Seq::<Held>::empty(),
        }),
{
    match of.asks {
        Asks::Not(_) => {
            assert(n == 1);
        },
        _ => {},
    }
}

/// A test that a term has no value is true where it has none.
pub(in crate::spl) proof fn lemma_none_when(
    w: World,
    none: crate::form::Predicate,
    of: crate::form::Term,
    at: Scope,
    v: Held,
)
    requires
        forall|p: means::Predicate| #[trigger]
            crate::made::says(none.formal(), p) ==> (p matches means::Predicate::Not(q)
                && *q matches means::Predicate::Present(x, empty) && empty == means::Choice::Set(
                false,
            ) && crate::made::says_term(of.formal(), x)),
        crate::told::worth(w, of, at, v),
    ensures
        true_when(w, none, at, !crate::told::there(v)),
{
    assert forall|p: means::Predicate| #[trigger]
        crate::made::says(none.formal(), p) implies crate::told::tells(
        w,
        p,
        at,
        !crate::told::there(v),
    ) by {
        if let means::Predicate::Not(q) = p {
            if let means::Predicate::Present(x, _) = *q {
                assert(gives(w, x, at, v));
                crate::told::lemma_not_present_tells(w, x, at, v);
            }
        }
    }
}

/// A predicate with its place is true where it is without.
pub(in crate::spl) proof fn lemma_dressed_when(
    w: World,
    whole: crate::form::Predicate,
    bare: crate::form::Predicate,
    at: Scope,
    so: bool,
)
    requires
        crate::made::dressed(whole.formal(), bare.formal()),
        true_when(w, bare, at, so),
    ensures
        true_when(w, whole, at, so),
{
    assert forall|p: means::Predicate| #[trigger]
        crate::made::says(whole.formal(), p) implies crate::told::tells(w, p, at, so) by {
        crate::made::lemma_dressed(whole.formal(), bare.formal(), p);
    }
}

/// One part more of a group is noted behind those before it.
pub(in crate::spl) proof fn lemma_noted_more(
    of: Asked,
    i: int,
    first: Seq<Held>,
    before: Seq<Held>,
    now: Seq<Held>,
)
    requires
        0 <= i < terms::count_inside(of),
        before == first + terms::inside_first(of, i),
        match of.asks {
            Asks::All(parts) => now == before + terms::inside_setters(parts@[i]),
            Asks::Any(parts) => now == before + terms::inside_setters(parts@[i]),
            _ => false,
        },
    ensures
        now == first + terms::inside_first(of, i + 1),
{
    lemma_inside_more(of, i + 1);
    assert(now =~= first + terms::inside_first(of, i + 1));
}

/// Whether a subsearch ends in a `return` of plain fields alone.
pub(in crate::spl) open spec fn returns_fields_of(of: Pipeline) -> bool {
    of.stages@.len() > 0 && ({
        let last = of.stages@.last();
        last.name@ == "return"@ && forall|i: int|
            0 <= i < last.given@.len() ==> {
                let given = #[trigger] last.given@[i];
                given.0 is None && plain_fields(given.1@)
            }
    })
}

/// Where a word ends is where a separator is, after plain characters.
pub(in crate::spl) proof fn lemma_first_sep(s: Text, n: int)
    requires
        0 <= n <= s.len(),
        forall|k: int| 0 <= k < n ==> !is_sep(#[trigger] s[k]),
        n == s.len() || is_sep(s[n]),
    ensures
        first_sep(s) as int == n,
    decreases n,
{
    if n > 0 {
        let rest = s.skip(1);
        assert forall|k: int| 0 <= k < n - 1 implies !is_sep(#[trigger] rest[k]) by {
            assert(rest[k] == s[k + 1]);
        }
        if n < s.len() {
            assert(rest[n - 1] == s[n]);
        }
        lemma_first_sep(rest, n - 1);
    }
}

/// The words of a text from `start`, where a separator ends the first.
pub(in crate::spl) proof fn lemma_piece(s: Text, start: int, end: int)
    requires
        0 <= start <= end < s.len(),
        forall|k: int| start <= k < end ==> !is_sep(#[trigger] s[k]),
        is_sep(s[end]),
    ensures
        plain_fields(s.skip(start)) == (plain_field(s.subrange(start, end)) && plain_fields(
            s.skip(end + 1),
        )),
{
    let t = s.skip(start);
    assert forall|k: int| 0 <= k < end - start implies !is_sep(#[trigger] t[k]) by {
        assert(t[k] == s[start + k]);
    }
    assert(t[end - start] == s[end]);
    lemma_first_sep(t, end - start);
    assert(t.take(end - start) =~= s.subrange(start, end));
    assert(t.skip(end - start + 1) =~= s.skip(end + 1));
}

/// The last word of a text from `start`, where no separator follows.
pub(in crate::spl) proof fn lemma_last_piece(s: Text, start: int)
    requires
        0 <= start <= s.len(),
        forall|k: int| start <= k < s.len() ==> !is_sep(#[trigger] s[k]),
    ensures
        plain_fields(s.skip(start)) == plain_field(s.subrange(start, s.len() as int)),
{
    let t = s.skip(start);
    assert forall|k: int| 0 <= k < t.len() implies !is_sep(#[trigger] t[k]) by {
        assert(t[k] == s[start + k]);
    }
    lemma_first_sep(t, t.len() as int);
    assert(t =~= s.subrange(start, s.len() as int));
}

// ---- `0`, which is no time
/// Digits that are all `0` write 0.
proof fn lemma_zero_value(v: Text, n: int)
    requires
        0 <= n <= v.len(),
        forall|k: int| 0 <= k < n ==> v[k] == '0',
    ensures
        digits_value(v.take(n)) == 0,
    decreases n,
{
    if n > 0 {
        lemma_zero_value(v, n - 1);
        assert(is_ascii_digit(v[n - 1]));
        lemma_one_digit(v, n - 1);
    } else {
        assert(v.take(0) =~= Seq::<char>::empty());
    }
}

/// Some `0` alone is the start of time.
pub(in crate::spl) proof fn lemma_zeros(v: Text)
    requires
        v.len() > 0,
        forall|k: int| 0 <= k < v.len() ==> v[k] == '0',
    ensures
        terms::all_time(v),
{
    assert forall|k: int| 0 <= k < v.len() implies is_ascii_digit(#[trigger] v[k]) by {}
    lemma_leading_is(v, v.len() as int);
    lemma_zero_value(v, v.len() as int);
    assert(v.take(v.len() as int) =~= v);
}

/// Where a character is not `0`, the text is no `0` alone.
pub(in crate::spl) proof fn lemma_not_zero(v: Text, i: int)
    requires
        0 <= i < v.len(),
        v[i] != '0',
    ensures
        !terms::all_time(v),
{
    lemma_leading(v);
    if v.len() > 0 && leading(v) == v.len() {
        assert(is_ascii_digit(v[i]));
        lemma_one_digit(v, i);
        lemma_more_digits(v, i + 1, v.len() as int);
        assert(v.take(v.len() as int) =~= v);
    }
}

// ---- The order of texts
/// A text that is not empty is its first character and the rest.
pub(in crate::spl) proof fn lemma_texts_head(a: Text, b: Text)
    requires
        a.len() > 0,
        b.len() > 0,
    ensures
        texts(a, b) == opentide_semantics::value::then(
            opentide_semantics::value::numbers(a[0] as int, b[0] as int),
            texts(a.skip(1), b.skip(1)),
        ),
{
}

/// Where one of two texts has no more, the shorter is before.
pub(in crate::spl) proof fn lemma_texts_end(a: Text, b: Text)
    requires
        a.len() == 0 || b.len() == 0,
    ensures
        texts(a, b) == opentide_semantics::value::numbers(a.len() as int, b.len() as int),
{
}

// ---- The values that a box of the window is asked
/// What the terms that stand inside the condition of a search set of the window, as the texts
/// they are written as.
pub(in crate::spl) open spec fn inside_values(of: Search) -> Seq<Held> {
    match of.terms {
        Some(terms) => terms::inside_setters(terms),
        None => Seq::empty(),
    }
}

/// The texts of some terms, as values.
pub(in crate::spl) open spec fn inside_held(inside: Seq<String>) -> Seq<Held> {
    inside.map_values(|s: String| Held::Str(s@))
}

/// What a box of the window is given is the texts of what is written, those within the condition
/// and the start of the run.
pub(in crate::spl) proof fn lemma_args_held(by: Seq<String>, inside: Seq<String>, now: int)
    ensures
        held_args(texts_of(by + inside), now) =~= (inside_held(by) + inside_held(inside)).push(
            Held::Time(now),
        ),
{
}

/// What the lowering asks of a time that a search writes: it starts at a whole second, the
/// user's time zone is known as the meaning has it, and each value is one that it reads.
pub(in crate::spl) open spec fn window_asked(me: Lowering, on: On, w: World, of: Search) -> bool {
    &&& me.timely(on, w)
    &&& terms::whole_run(on)
    &&& forall|i: int| 0 <= i < of.times@.len() ==> reachable(on, (#[trigger] of.times@[i]).value@)
}

// ---- What sets the window from within a condition
/// Whether a term sets the window is whether the texts it sets are none.
pub(in crate::spl) proof fn lemma_somewhere(of: Asked, so: spec_fn(Asked) -> bool)
    requires
        forall|p: Asked| #[trigger] so(p) == terms::sets_window(p),
    ensures
        terms::somewhere(of, so) == (terms::inside_setters(of).len() > 0),
    decreases of, terms::count_inside(of) + 1,
{
    match of.asks {
        Asks::All(parts) => {
            lemma_group_len(of, so, parts@.len() as int);
            lemma_inside_group(of);
        },
        Asks::Any(parts) => {
            lemma_group_len(of, so, parts@.len() as int);
            lemma_inside_group(of);
        },
        Asks::Not(part) => {
            lemma_group_len(of, so, 1);
            lemma_inside_group(of);
        },
        _ => {
            lemma_inside_leaf(of);
        },
    }
}

/// The same of the first terms of a group.
proof fn lemma_group_len(of: Asked, so: spec_fn(Asked) -> bool, n: int)
    requires
        of.asks is All || of.asks is Any || of.asks is Not,
        0 <= n <= terms::count_inside(of),
        forall|p: Asked| #[trigger] so(p) == terms::sets_window(p),
    ensures
        (terms::inside_first(of, n).len() > 0) == (match of.asks {
            Asks::All(parts) => exists|i: int|
                0 <= i < n && terms::somewhere(#[trigger] parts@[i], so),
            Asks::Any(parts) => exists|i: int|
                0 <= i < n && terms::somewhere(#[trigger] parts@[i], so),
            Asks::Not(part) => n >= 1 && terms::somewhere(*part, so),
            _ => false,
        }),
    decreases of, n,
{
    if n > 0 {
        lemma_group_len(of, so, n - 1);
        lemma_inside_more(of, n);
        match of.asks {
            Asks::All(parts) => {
                lemma_smaller(of, n - 1);
                lemma_somewhere(parts@[n - 1], so);
            },
            Asks::Any(parts) => {
                lemma_smaller(of, n - 1);
                lemma_somewhere(parts@[n - 1], so);
            },
            Asks::Not(part) => {
                lemma_somewhere(*part, so);
            },
            _ => {},
        }
    } else {
        assert(terms::inside_first(of, 0) =~= Seq::<Held>::empty());
    }
}

/// Where no end is Splunk's to say, the start is what the written `earliest` counts as.
pub(in crate::spl) proof fn lemma_from_is(on: On, of: Search, last: bool)
    requires
        !terms::window_replaced(of),
        !terms::tstats_unmeasured(of, last),
    ensures
        terms::window_from(on, of, last) == match terms::counting(
            of.times@,
            "earliest"@,
            last,
            of.times@.len() as int,
        ) {
            Some(v) => if !terms::all_time(v) {
                Some(terms::end_of(on, "earliest"@, v))
            } else if last {
                None
            } else {
                Some(Held::Missing)
            },
            None => None,
        },
{
}

/// The same of the end.
pub(in crate::spl) proof fn lemma_to_is(on: On, of: Search, last: bool)
    requires
        !terms::window_replaced(of),
        !terms::tstats_unmeasured(of, last),
    ensures
        terms::window_to(on, of, last) == match terms::counting(
            of.times@,
            "latest"@,
            last,
            of.times@.len() as int,
        ) {
            Some(v) => if last && terms::all_time(v) && !(terms::counting(
                of.times@,
                "earliest"@,
                last,
                of.times@.len() as int,
            ) matches Some(from) && !terms::all_time(from)) {
                Some(Held::Missing)
            } else {
                Some(terms::end_of(on, "latest"@, v))
            },
            None => match terms::counting(of.times@, "earliest"@, last, of.times@.len() as int) {
                Some(v) => if terms::all_time(v) {
                    None
                } else if last {
                    Some(Held::Missing)
                } else {
                    Some(Held::Time(on.now))
                },
                None => None,
            },
        },
{
}

/// A window is replaced where a term that is not read stands among the written ones, or where
/// some term within the condition sets one.
pub(in crate::spl) proof fn lemma_replaced(of: Search)
    ensures
        terms::window_replaced(of) == ((exists|i: int|
            0 <= i < of.times@.len() && !terms::known_word((#[trigger] of.times@[i]).word@)
                && !terms::by_index(of.times@[i].word@)) || inside_values(of).len() > 0),
{
    if let Some(t) = of.terms {
        assert forall|so: spec_fn(Asked) -> bool|
            (forall|p: Asked| #[trigger] so(p) == terms::sets_window(p)) implies terms::somewhere(
            t,
            so,
        ) == (terms::inside_setters(t).len() > 0) by {
            lemma_somewhere(t, so);
        }
    }
}

} // verus!
