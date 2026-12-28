//! `field IN (a, b*)` of a search: `field=a OR field=b`.
//!
//! The values that are numbers, texts and patterns are one test each, with all of them, and
//! the others are a predicate each. The `IN` holds where one of these does.
use vstd::prelude::*;

use super::compared::{Value, any_case, equal, loose_backslash, value};
#[cfg(verus_keep_ghost)]
use super::compared::{
    any_glob, any_number, any_text, backslashed, code_equals, code_said, heard_value, lemma_globs,
    lemma_grouped, lemma_listed_value, lemma_numbers, lemma_one_more, lemma_texts, modifier_name,
    reads_as, seen,
};
use super::expression::macro_box;
#[cfg(verus_keep_ghost)]
use super::expression::number_of;
#[cfg(verus_keep_ghost)]
use super::held;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, terms, whole_row};
use super::plain::{Among, At, Called, Given};
use super::read::is_when;
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::words::{lemma_boxed_tells, lemma_macro_tells, lemma_term_argument, macro_so};
use super::{Lowering, settled};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Op, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{box_says, lemma_dressed_term, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_any_tells, lemma_literal_tells, lemma_text_worth, says_so, tells, true_when, worth,
};
use crate::words::{As, Truth, Wildcards};
#[cfg(verus_keep_ghost)]
use crate::words::{Depends, OnFailure, Repeats};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Held};

verus! {

/// What Splunk says of a value that only it can say of, beside its field.
pub(in crate::spl) open spec fn value_says(on: On, written: Text, name: Text) -> bool {
    says_so(on.env, "search"@, seq![Held::Str(written), whole_row(on), Held::Str(name)])
}

/// Whether the lowering takes a name for a word of the window.

/// What is taken for granted of an `IN`: of each value that is written, what is taken for
/// granted of a value beside its field.
pub(in crate::spl) open spec fn heard_among(on: On, of: Among) -> bool {
    of.field matches Some(name) ==> {
        &&& !modifier_name(
            name@,
        )
        &&& of.values matches Some(values) ==> forall|i: int|
            0 <= i < values@.len() ==> ((#[trigger] values@[i]).0 matches Given::Written(w) ==> (
            terms::loose_backslash(w@) || heard_value(on, name@, w@)))
    }
}

/// What [`Lowering::among`] ensures of its predicate.
pub(in crate::spl) open spec fn among_said(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Among,
) -> bool {
    forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_among(on, of) ==> #[trigger] true_when(
            w,
            r,
            at,
            terms::among(on, of),
        )
}

/// What holds for the value at `i`.
pub(in crate::spl) open spec fn item(on: On, of: Among, i: int) -> bool {
    terms::listed_is(on, of, of.field->0@, of.values->0@[i].0)
}

pub(in crate::spl) open spec fn item_of(of: Among, i: int) -> spec_fn(On) -> bool {
    |on: On| item(on, of, i)
}

/// Whether one of the values before `k` holds.
pub(in crate::spl) open spec fn some_item(on: On, of: Among, k: int) -> bool {
    exists|i: int| 0 <= i < k && #[trigger] item(on, of, i)
}

/// Whether one of the predicates of these values holds.
pub(in crate::spl) open spec fn some_rest(on: On, of: Among, rest: Seq<int>) -> bool {
    exists|j: int| 0 <= j < rest.len() && item(on, of, #[trigger] rest[j])
}

/// A predicate that holds where `so` does, at every place that fits.
pub(in crate::spl) open spec fn said_of(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Among,
    so: spec_fn(On) -> bool,
) -> bool {
    forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_among(on, of) ==> #[trigger] true_when(w, r, at, so(on))
}

/// The parts of a list: true where one of them is.
pub(in crate::spl) proof fn lemma_some_parts(
    w: World,
    at: Scope,
    r: Predicate,
    parts: Seq<Predicate>,
    hold: Seq<bool>,
)
    requires
        parts.len() == hold.len(),
        forall|i: int| 0 <= i < parts.len() ==> true_when(w, #[trigger] parts[i], at, hold[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && crate::made::each_says(
                parts,
                ps,
            )),
    ensures
        true_when(w, r, at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    let holds = exists|i: int| 0 <= i < hold.len() && hold[i];
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(true_when(w, parts[i], at, hold[i]));
            assert(says(parts[i].formal(), ps[i]));
        }
        lemma_any_tells(w, ps, at, hold);
    }
}

/// Whether one of some truths is so.
pub(in crate::spl) open spec fn one_so(hold: Seq<bool>) -> bool {
    exists|i: int| 0 <= i < hold.len() && hold[i]
}

/// Parts of which one holds where `so` does.
pub(in crate::spl) open spec fn covered(
    w: World,
    at: Scope,
    parts: Seq<Predicate>,
    so: bool,
) -> bool {
    exists|hold: Seq<bool>|
        hold.len() == parts.len() && (forall|i: int|
            0 <= i < parts.len() ==> true_when(w, #[trigger] parts[i], at, hold[i]))
            && #[trigger] one_so(hold) == so
}

proof fn lemma_cover_more(
    w: World,
    at: Scope,
    parts: Seq<Predicate>,
    so: bool,
    more: Predicate,
    also: bool,
)
    requires
        covered(w, at, parts, so),
        true_when(w, more, at, also),
    ensures
        covered(w, at, parts.push(more), so || also),
{
    let hold = choose|hold: Seq<bool>|
        hold.len() == parts.len() && (forall|i: int|
            0 <= i < parts.len() ==> true_when(w, #[trigger] parts[i], at, hold[i]))
            && #[trigger] one_so(hold) == so;
    let all = hold.push(also);
    assert(one_so(all) == (so || also)) by {
        if one_so(all) {
            let i = choose|i: int| 0 <= i < all.len() && all[i];
            if i < hold.len() {
                assert(hold[i]);
            }
        }
        if one_so(hold) {
            let i = choose|i: int| 0 <= i < hold.len() && hold[i];
            assert(all[i]);
        }
        if also {
            assert(all[hold.len() as int]);
        }
    }
    assert forall|i: int| 0 <= i < parts.push(more).len() implies true_when(
        w,
        #[trigger] parts.push(more)[i],
        at,
        all[i],
    ) by {
        if i < parts.len() {
            assert(true_when(w, parts[i], at, hold[i]));
        }
    }
}

/// The three tests, each added where its group is not empty.
pub(in crate::spl) open spec fn added(
    before: Seq<Predicate>,
    after: Seq<Predicate>,
    some: bool,
    test: Predicate,
) -> bool {
    after == if some {
        before.push(test)
    } else {
        before
    }
}

/// The tests, each added where its group is not empty, hold where their groups do.
pub(in crate::spl) proof fn lemma_heads(
    me: Lowering,
    table: Table,
    of: Among,
    field: Term,
    ts: Seq<Text>,
    ns: Seq<Held>,
    gs: Seq<Text>,
    some: (bool, bool, bool),
    tests: (Option<Predicate>, Option<Predicate>, Option<Predicate>),
    first: Seq<Predicate>,
    second: Seq<Predicate>,
    head: Seq<Predicate>,
)
    requires
        of.field is Some,
        forall|on: On, w: World, s: Scope|
            me.fits(table, on, w, s) ==> #[trigger] worth(w, field, s, seen(on, of.field->0@)),
        some.0 == (ts.len() > 0),
        some.1 == (ns.len() > 0),
        some.2 == (gs.len() > 0),
        some.0 ==> tests.0 is Some && forall|w: World, s: Scope, u: Held| #[trigger]
            worth(w, field, s, u) ==> true_when(w, tests.0->0, s, any_text(u, ts)),
        some.1 ==> tests.1 is Some && forall|w: World, s: Scope, u: Held| #[trigger]
            worth(w, field, s, u) ==> true_when(w, tests.1->0, s, any_number(u, ns)),
        some.2 ==> tests.2 is Some && forall|w: World, s: Scope, u: Held| #[trigger]
            worth(w, field, s, u) ==> true_when(w, tests.2->0, s, any_glob(u, gs)),
        first == (if some.0 {
            seq![tests.0->0]
        } else {
            Seq::empty()
        }),
        second == (if some.1 {
            first.push(tests.1->0)
        } else {
            first
        }),
        head == (if some.2 {
            second.push(tests.2->0)
        } else {
            second
        }),
    ensures
        forall|on: On, w: World, s: Scope| #[trigger]
            me.fits(table, on, w, s) && heard_among(on, of) ==> {
                let u = seen(on, of.field->0@);
                covered(w, s, head, any_text(u, ts) || any_number(u, ns) || any_glob(u, gs))
            },
{
    assert forall|on: On, w: World, s: Scope| #[trigger]
        me.fits(table, on, w, s) && heard_among(on, of) implies ({
        let u = seen(on, of.field->0@);
        covered(w, s, head, any_text(u, ts) || any_number(u, ns) || any_glob(u, gs))
    }) by {
        let u = seen(on, of.field->0@);
        assert(worth(w, field, s, u));
        let none = Seq::<Predicate>::empty();
        assert(covered(w, s, none, false)) by {
            assert(one_so(Seq::<bool>::empty()) == false);
        }
        if some.0 {
            lemma_cover_more(w, s, none, false, tests.0->0, any_text(u, ts));
            assert(first =~= none.push(tests.0->0));
        }
        assert(covered(w, s, first, any_text(u, ts)));
        if some.1 {
            lemma_cover_more(w, s, first, any_text(u, ts), tests.1->0, any_number(u, ns));
        }
        assert(covered(w, s, second, any_text(u, ts) || any_number(u, ns)));
        if some.2 {
            lemma_cover_more(
                w,
                s,
                second,
                any_text(u, ts) || any_number(u, ns),
                tests.2->0,
                any_glob(u, gs),
            );
        }
    }
}

/// An `IN` that is Splunk's to say as a whole.
pub(in crate::spl) proof fn lemma_list_unsaid(me: Lowering, table: Table, r: Predicate, of: Among)
    requires
        of.field matches Some(name) ==> of.values is None || name@.contains('*') || terms::window_word(
            name@,
        ),
        forall|on: On, w: World, at: Scope|
            admits(w.module, w.env) && held::fits(on, w, at) ==> #[trigger] true_when(
                w,
                r,
                at,
                terms::splunk_says(on, "IN"@, of.text@),
            ),
    ensures
        among_said(me, table, r, of),
{
    hide(terms::splunk_says);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_among(on, of) implies #[trigger] true_when(
        w,
        r,
        at,
        terms::among(on, of),
    ) by {
        assert(true_when(w, r, at, terms::splunk_says(on, "IN"@, of.text@)));
        assert(terms::among(on, of) == terms::splunk_says(on, "IN"@, of.text@));
    }
}

/// A value of an `IN` as it goes into the predicate: into one of the three tests, or a
/// predicate of its own.
pub(in crate::spl) enum Taken {
    Number(Term),
    Text(Term),
    Glob(Term),
    Other(Predicate),
}

/// What is so of a value of an `IN` as it is taken: the term it gives is `t` or `v`, and it
/// holds where a value of the field is that one.
pub(in crate::spl) open spec fn taken_is(
    me: Lowering,
    table: Table,
    r: Taken,
    of: Among,
    i: int,
    t: Text,
    v: Held,
) -> bool {
    let name = of.field->0@;
    match r {
        Taken::Number(n) => {
            &&& v is Int || v is Real
            &&& forall|w: World, at: Scope| #[trigger] worth(w, n, at, v)
            &&& forall|on: On, w: World, at: Scope| #[trigger]
                me.fits(table, on, w, at) && heard_among(on, of) ==> item(on, of, i) == any_number(
                    seen(on, name),
                    seq![v],
                )
        },
        Taken::Text(x) => {
            &&& forall|w: World, at: Scope| #[trigger] worth(w, x, at, Held::Str(t))
            &&& forall|on: On, w: World, at: Scope| #[trigger]
                me.fits(table, on, w, at) && heard_among(on, of) ==> item(on, of, i) == any_text(
                    seen(on, name),
                    seq![t],
                )
        },
        Taken::Glob(x) => {
            &&& forall|w: World, at: Scope| #[trigger] worth(w, x, at, Held::Str(backslashed(t)))
            &&& forall|on: On, w: World, at: Scope| #[trigger]
                me.fits(table, on, w, at) && heard_among(on, of) ==> item(on, of, i) == any_glob(
                    seen(on, name),
                    seq![t],
                )
        },
        Taken::Other(p) => said_of(me, table, p, of, item_of(of, i)),
    }
}

/// The terms of the three tests are these texts and numbers, and the other predicates are
/// those of these values.
#[verifier::opaque]
pub(in crate::spl) open spec fn groups_are(
    me: Lowering,
    table: Table,
    of: Among,
    texts: Seq<Term>,
    numbers: Seq<Term>,
    globs: Seq<Term>,
    rest: Seq<Predicate>,
    ts: Seq<Text>,
    ns: Seq<Held>,
    gs: Seq<Text>,
    idx: Seq<int>,
) -> bool {
    &&& texts.len() == ts.len()
    &&& numbers.len() == ns.len()
    &&& globs.len() == gs.len()
    &&& rest.len() == idx.len()
    &&& forall|j: int, w: World, at: Scope|
        0 <= j < ts.len() ==> #[trigger] worth(w, texts[j], at, Held::Str(ts[j]))
    &&& forall|j: int, w: World, at: Scope|
        0 <= j < ns.len() ==> #[trigger] worth(w, numbers[j], at, ns[j])
    &&& forall|j: int| 0 <= j < ns.len() ==> (#[trigger] ns[j]) is Int || ns[j] is Real
    &&& forall|j: int, w: World, at: Scope|
        0 <= j < gs.len() ==> #[trigger] worth(w, globs[j], at, Held::Str(backslashed(gs[j])))
    &&& forall|j: int|
        0 <= j < idx.len() ==> said_of(me, table, #[trigger] rest[j], of, item_of(of, idx[j]))
}

/// One of the values before `k` holds where one of the four groups does.
#[verifier::opaque]
pub(in crate::spl) open spec fn summed(
    me: Lowering,
    table: Table,
    of: Among,
    k: int,
    ts: Seq<Text>,
    ns: Seq<Held>,
    gs: Seq<Text>,
    idx: Seq<int>,
) -> bool {
    forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(table, on, w, at) && heard_among(on, of) ==> some_item(on, of, k) == {
            let u = seen(on, of.field->0@);
            any_text(u, ts) || any_number(u, ns) || any_glob(u, gs) || some_rest(on, of, idx)
        }
}

/// What the groups are.
pub(in crate::spl) proof fn lemma_groups(
    me: Lowering,
    table: Table,
    of: Among,
    texts: Seq<Term>,
    numbers: Seq<Term>,
    globs: Seq<Term>,
    rest: Seq<Predicate>,
    ts: Seq<Text>,
    ns: Seq<Held>,
    gs: Seq<Text>,
    idx: Seq<int>,
)
    requires
        groups_are(me, table, of, texts, numbers, globs, rest, ts, ns, gs, idx),
    ensures
        forall|j: int|
            0 <= j < idx.len() ==> said_of(me, table, #[trigger] rest[j], of, item_of(of, idx[j])),
        texts.len() == ts.len(),
        numbers.len() == ns.len(),
        globs.len() == gs.len(),
        rest.len() == idx.len(),
        forall|j: int, w: World, at: Scope|
            0 <= j < ts.len() ==> #[trigger] worth(w, texts[j], at, Held::Str(ts[j])),
        forall|j: int, w: World, at: Scope|
            0 <= j < ns.len() ==> #[trigger] worth(w, numbers[j], at, ns[j]),
        forall|j: int| 0 <= j < ns.len() ==> (#[trigger] ns[j]) is Int || ns[j] is Real,
        forall|j: int, w: World, at: Scope|
            0 <= j < gs.len() ==> #[trigger] worth(w, globs[j], at, Held::Str(backslashed(gs[j]))),
{
    reveal(groups_are);
}

/// Nothing is in an empty group.
pub(in crate::spl) proof fn lemma_none_yet(me: Lowering, table: Table, of: Among)
    ensures
        summed(me, table, of, 0, Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty()),
        groups_are(
            me,
            table,
            of,
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
            Seq::empty(),
        ),
{
    reveal(summed);
    reveal(groups_are);
}

proof fn lemma_next_item(on: On, of: Among, k: int)
    requires
        0 <= k,
    ensures
        some_item(on, of, k + 1) == (some_item(on, of, k) || item(on, of, k)),
{
    if some_item(on, of, k + 1) {
        let i = choose|i: int| 0 <= i < k + 1 && #[trigger] item(on, of, i);
        if i < k {
            assert(item(on, of, i));
        }
    }
    if some_item(on, of, k) {
        let i = choose|i: int| 0 <= i < k && #[trigger] item(on, of, i);
        assert(item(on, of, i));
    }
}

proof fn lemma_next_rest(on: On, of: Among, idx: Seq<int>, k: int)
    ensures
        some_rest(on, of, idx.push(k)) == (some_rest(on, of, idx) || item(on, of, k)),
{
    let more = idx.push(k);
    if some_rest(on, of, more) {
        let j = choose|j: int| 0 <= j < more.len() && item(on, of, #[trigger] more[j]);
        if j < idx.len() {
            assert(item(on, of, idx[j]));
        }
    }
    if some_rest(on, of, idx) {
        let j = choose|j: int| 0 <= j < idx.len() && item(on, of, #[trigger] idx[j]);
        assert(item(on, of, more[j]));
    }
    if item(on, of, k) {
        assert(more[idx.len() as int] == k);
    }
}

/// The next value, put into the group that it is taken into.
pub(in crate::spl) proof fn lemma_take(
    me: Lowering,
    table: Table,
    of: Among,
    k: int,
    ts: Seq<Text>,
    ns: Seq<Held>,
    gs: Seq<Text>,
    idx: Seq<int>,
    r: Taken,
    t: Text,
    v: Held,
    texts: Seq<Term>,
    numbers: Seq<Term>,
    globs: Seq<Term>,
    rest: Seq<Predicate>,
)
    requires
        0 <= k,
        summed(me, table, of, k, ts, ns, gs, idx),
        groups_are(me, table, of, texts, numbers, globs, rest, ts, ns, gs, idx),
        taken_is(me, table, r, of, k, t, v),
    ensures
        match r {
            Taken::Number(n) => summed(me, table, of, k + 1, ts, ns.push(v), gs, idx) && groups_are(
                me,
                table,
                of,
                texts,
                numbers.push(n),
                globs,
                rest,
                ts,
                ns.push(v),
                gs,
                idx,
            ),
            Taken::Text(x) => summed(me, table, of, k + 1, ts.push(t), ns, gs, idx) && groups_are(
                me,
                table,
                of,
                texts.push(x),
                numbers,
                globs,
                rest,
                ts.push(t),
                ns,
                gs,
                idx,
            ),
            Taken::Glob(x) => summed(me, table, of, k + 1, ts, ns, gs.push(t), idx) && groups_are(
                me,
                table,
                of,
                texts,
                numbers,
                globs.push(x),
                rest,
                ts,
                ns,
                gs.push(t),
                idx,
            ),
            Taken::Other(p) => summed(me, table, of, k + 1, ts, ns, gs, idx.push(k)) && groups_are(
                me,
                table,
                of,
                texts,
                numbers,
                globs,
                rest.push(p),
                ts,
                ns,
                gs,
                idx.push(k),
            ),
        },
{
    reveal(summed);
    reveal(groups_are);
    let (mt, mn, mg, mi) = match r {
        Taken::Number(_) => (ts, ns.push(v), gs, idx),
        Taken::Text(_) => (ts.push(t), ns, gs, idx),
        Taken::Glob(_) => (ts, ns, gs.push(t), idx),
        Taken::Other(_) => (ts, ns, gs, idx.push(k)),
    };
    assert forall|on: On, w: World, at: Scope| #[trigger]
        me.fits(table, on, w, at) && heard_among(on, of) implies some_item(on, of, k + 1) == {
        let u = seen(on, of.field->0@);
        any_text(u, mt) || any_number(u, mn) || any_glob(u, mg) || some_rest(on, of, mi)
    } by {
        let u = seen(on, of.field->0@);
        lemma_next_item(on, of, k);
        lemma_one_more(u, ts, ns, t, v);
        lemma_one_more(u, gs, ns, t, v);
        lemma_next_rest(on, of, idx, k);
        if r is Other {
            let p = r->Other_0;
            assert(said_of(me, table, p, of, item_of(of, k)));
        }
    }
    assert(summed(me, table, of, k + 1, mt, mn, mg, mi));
    match r {
        Taken::Number(n) => {
            assert forall|j: int, w: World, at: Scope| 0 <= j < mn.len() implies #[trigger] worth(
                w,
                numbers.push(n)[j],
                at,
                mn[j],
            ) by {
                if j < ns.len() {
                    assert(worth(w, numbers[j], at, ns[j]));
                }
            }
        },
        Taken::Text(x) => {
            assert forall|j: int, w: World, at: Scope| 0 <= j < mt.len() implies #[trigger] worth(
                w,
                texts.push(x)[j],
                at,
                Held::Str(mt[j]),
            ) by {
                if j < ts.len() {
                    assert(worth(w, texts[j], at, Held::Str(ts[j])));
                }
            }
        },
        Taken::Glob(x) => {
            assert forall|j: int, w: World, at: Scope| 0 <= j < mg.len() implies #[trigger] worth(
                w,
                globs.push(x)[j],
                at,
                Held::Str(backslashed(mg[j])),
            ) by {
                if j < gs.len() {
                    assert(worth(w, globs[j], at, Held::Str(backslashed(gs[j]))));
                }
            }
        },
        Taken::Other(p) => {
            assert forall|j: int| 0 <= j < mi.len() implies said_of(
                me,
                table,
                #[trigger] rest.push(p)[j],
                of,
                item_of(of, mi[j]),
            ) by {
                if j < idx.len() {
                    assert(said_of(me, table, rest[j], of, item_of(of, idx[j])));
                }
            }
        },
    }
}

/// What the parts are, one for each group that is not empty and one for each other value,
/// and that one of them holds where the `IN` does.
pub(in crate::spl) proof fn lemma_together(
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Among,
    parts: Seq<Predicate>,
    head: Seq<Predicate>,
    rest: Seq<Predicate>,
    ts: Seq<Text>,
    ns: Seq<Held>,
    gs: Seq<Text>,
    idx: Seq<int>,
    values: int,
)
    requires
        of.field matches Some(name) && !name@.contains('*') && !terms::window_word(name@),
        of.values matches Some(list) && list@.len() == values,
        parts == head + rest,
        rest.len() == idx.len(),
        forall|j: int|
            0 <= j < idx.len() ==> said_of(me, table, #[trigger] rest[j], of, item_of(of, idx[j])),
        summed(me, table, of, values, ts, ns, gs, idx),
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) && heard_among(on, of) ==> {
                let u = seen(on, of.field->0@);
                covered(w, at, head, any_text(u, ts) || any_number(u, ns) || any_glob(u, gs))
            },
        forall|w: World, at: Scope, hold: Seq<bool>|
            hold.len() == parts.len() && (forall|i: int|
                0 <= i < parts.len() ==> true_when(w, #[trigger] parts[i], at, hold[i]))
                ==> #[trigger] true_when(w, r, at, one_so(hold)),
    ensures
        among_said(me, table, r, of),
{
    reveal(summed);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_among(on, of) implies #[trigger] true_when(
        w,
        r,
        at,
        terms::among(on, of),
    ) by {
        let name = of.field->0@;
        let u = seen(on, name);
        let so = any_text(u, ts) || any_number(u, ns) || any_glob(u, gs);
        assert(covered(w, at, head, so));
        let first = choose|hold: Seq<bool>|
            hold.len() == head.len() && (forall|i: int|
                0 <= i < head.len() ==> true_when(w, #[trigger] head[i], at, hold[i]))
                && #[trigger] one_so(hold) == so;
        let other = Seq::new(idx.len(), |j: int| item(on, of, idx[j]));
        let hold = first + other;
        assert forall|i: int| 0 <= i < parts.len() implies true_when(
            w,
            #[trigger] parts[i],
            at,
            hold[i],
        ) by {
            if i < head.len() {
                assert(true_when(w, head[i], at, first[i]));
            } else {
                let j = i - head.len();
                assert(said_of(me, table, rest[j], of, item_of(of, idx[j])));
                assert(true_when(w, rest[j], at, item_of(of, idx[j])(on)));
            }
        }
        assert(true_when(w, r, at, one_so(hold)));
        assert(one_so(hold) == (one_so(first) || some_rest(on, of, idx))) by {
            if one_so(hold) {
                let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                if i < first.len() {
                    assert(first[i]);
                } else {
                    assert(item(on, of, idx[i - first.len()]));
                }
            }
            if one_so(first) {
                let i = choose|i: int| 0 <= i < first.len() && first[i];
                assert(hold[i]);
            }
            if some_rest(on, of, idx) {
                let j = choose|j: int| 0 <= j < idx.len() && item(on, of, #[trigger] idx[j]);
                assert(hold[first.len() + j]);
            }
        }
        assert(some_item(on, of, values) == terms::among(on, of)) by {
            assert(!terms::no_field(name) && !terms::window_word(name));
            let list = of.values->0;
            if some_item(on, of, values) {
                let i = choose|i: int| 0 <= i < values && #[trigger] item(on, of, i);
                assert(terms::listed_is(on, of, name, list@[i].0));
            }
            if terms::among(on, of) {
                let i = choose|i: int|
                    0 <= i < list@.len() && terms::listed_is(on, of, name, (#[trigger] list@[i]).0);
                assert(item(on, of, i));
            }
        }
    }
}

/// A term with the same draft is worth the same.
proof fn lemma_same_worth(of: Term, again: Term)
    requires
        again.formal() == of.formal(),
    ensures
        forall|w: World, s: Scope, u: Held| #[trigger] worth(w, of, s, u) ==> worth(w, again, s, u),
{
    assert forall|w: World, s: Scope, u: Held| #[trigger] worth(w, of, s, u) implies worth(
        w,
        again,
        s,
        u,
    ) by {
        assert forall|x: means::Term| #[trigger] says_term(again.formal(), x) implies gives(
            w,
            x,
            s,
            u,
        ) by {
            assert(says_term(of.formal(), x));
        }
    }
}

/// The groups hold the whole list.
pub(in crate::spl) open spec fn all_grouped(
    me: Lowering,
    table: Table,
    of: Among,
    texts: Seq<Term>,
    numbers: Seq<Term>,
    globs: Seq<Term>,
    rest: Seq<Predicate>,
    values: int,
) -> bool {
    exists|ts: Seq<Text>, ns: Seq<Held>, gs: Seq<Text>, idx: Seq<int>|
        (#[trigger] groups_are(me, table, of, texts, numbers, globs, rest, ts, ns, gs, idx))
            && summed(me, table, of, values, ts, ns, gs, idx)
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// `field IN (a, b*)`.
    #[expect(
        clippy::manual_map,
        reason = "a closure would need a contract of its own"
    )]
    #[verus_spec(r =>
        ensures
            among_said(*self, *table, r, *of),
    )]
    pub(super) fn among(&self, of: &Among, at: &At, table: &Table) -> Predicate {
        let field = match &of.field {
            Some(name) => {
                if is_when(name) {
                    None
                } else {
                    match self.compared_field(name, table) {
                        Some(field) => Some((name, field)),
                        None => None,
                    }
                }
            }
            None => None,
        };
        let (Some((name, field)), Some(list)) = (field, &of.values) else {
            // At its place, so that a search in the list is kept.
            let r = list_box(of, at);
            proof! { lemma_list_unsaid(*self, *table, r, *of); }
            return r;
        };
        let groups = self.in_groups(&field, name, of, list, table);
        self.joined(&field, of, list, groups, table)
    }

    /// The parts of an `IN`: a test for each group, then the other values.
    #[expect(clippy::ptr_arg, reason = "the contract names the vector")]
    #[verus_spec(r =>
        requires
            of.field matches Some(name) && !name@.contains('*') && !terms::window_word(name@),
            of.values == Some(*list),
            forall|on: On, w: World, s: Scope|
                self.fits(*table, on, w, s) ==> #[trigger] worth(
                    w,
                    *field,
                    s,
                    seen(on, of.field->0@),
                ),
            all_grouped(*self, *table, *of, groups.0@, groups.1@, groups.2@, groups.3@,
                list@.len() as int),
        ensures
            among_said(*self, *table, r, *of),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names them")
    )]
    fn joined(
        &self,
        field: &Term,
        of: &Among,
        list: &Vec<(Given, At)>,
        groups: (Vec<Term>, Vec<Term>, Vec<Term>, Vec<Predicate>),
        table: &Table,
    ) -> Predicate {
        let (texts, numbers, globs, mut rest) = groups;
        proof_decl! {
            let ghost (ts, ns, gs, idx) = choose|
                ts: Seq<Text>,
                ns: Seq<Held>,
                gs: Seq<Text>,
                idx: Seq<int>,
            |
                (#[trigger] groups_are(*self, *table, *of, texts@, numbers@, globs@, rest@, ts, ns, gs, idx))
                    && summed(*self, *table, *of, list@.len() as int, ts, ns, gs, idx);
        }
        proof! {
            lemma_groups(*self, *table, *of, texts@, numbers@, globs@, rest@, ts, ns, gs, idx);
        }
        let mut all: Vec<Predicate> = Vec::new();
        proof_decl! {
            let ghost others = rest@;
            let ghost (given_texts, given_numbers, given_globs) = (texts@, numbers@, globs@);
        }
        let some_texts = !texts.is_empty();
        let by_texts = if some_texts {
            let again = field.again();
            proof! { lemma_same_worth(*field, again); }
            Some(texts_test(again, texts))
        } else {
            None
        };
        let some_numbers = !numbers.is_empty();
        let by_numbers = if some_numbers {
            let again = field.again();
            proof! { lemma_same_worth(*field, again); }
            Some(numbers_test(again, numbers))
        } else {
            None
        };
        let some_globs = !globs.is_empty();
        let by_globs = if some_globs {
            let again = field.again();
            proof! { lemma_same_worth(*field, again); }
            Some(globs_test(again, globs))
        } else {
            None
        };
        proof_decl! { let ghost tests = (by_texts, by_numbers, by_globs); }
        if let Some(test) = by_texts {
            all.push(test);
        }
        proof_decl! { let ghost first = all@; }
        if let Some(test) = by_numbers {
            all.push(test);
        }
        proof_decl! { let ghost second = all@; }
        if let Some(test) = by_globs {
            all.push(test);
        }
        proof_decl! { let ghost head = all@; }
        proof! {
            lemma_heads(
                *self,
                *table,
                *of,
                *field,
                ts,
                ns,
                gs,
                (some_texts, some_numbers, some_globs),
                tests,
                first,
                second,
                head,
            );
        }
        all.append(&mut rest);
        proof_decl! { let ghost parts = all@; }
        let r = one_of(all);
        proof! {
            lemma_together(
                *self,
                *table,
                r,
                *of,
                parts,
                head,
                others,
                ts,
                ns,
                gs,
                idx,
                list@.len() as int,
            );
        }
        r
    }

    /// The values of an `IN`, each in its group.
    #[expect(clippy::ptr_arg, reason = "the contract names the vector")]
    #[verus_spec(r =>
        requires
            of.field == Some(*name),
            of.values == Some(*list),
            forall|on: On, w: World, s: Scope|
                self.fits(*table, on, w, s) ==> #[trigger] worth(w, *field, s, seen(on, name@)),
        ensures
            all_grouped(*self, *table, *of, r.0@, r.1@, r.2@, r.3@, list@.len() as int),
    )]
    fn in_groups(
        &self,
        field: &Term,
        name: &String,
        of: &Among,
        list: &Vec<(Given, At)>,
        table: &Table,
    ) -> (Vec<Term>, Vec<Term>, Vec<Term>, Vec<Predicate>) {
        let mut texts: Vec<Term> = Vec::new();
        let mut numbers: Vec<Term> = Vec::new();
        let mut globs: Vec<Term> = Vec::new();
        let mut rest: Vec<Predicate> = Vec::new();
        proof_decl! {
            let ghost mut ts: Seq<Text> = Seq::empty();
            let ghost mut ns: Seq<Held> = Seq::empty();
            let ghost mut gs: Seq<Text> = Seq::empty();
            let ghost mut idx: Seq<int> = Seq::empty();
        }
        proof! { lemma_none_yet(*self, *table, *of); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= list@.len(),
                of.field == Some(*name),
                of.values == Some(*list),
                forall|on: On, w: World, s: Scope|
                    self.fits(*table, on, w, s) ==> #[trigger] worth(w, *field, s, seen(on, name@)),
                groups_are(*self, *table, *of, texts@, numbers@, globs@, rest@, ts, ns, gs, idx),
                summed(*self, *table, *of, i as int, ts, ns, gs, idx),
            decreases list@.len() - i,
        ))]
        while i < list.len() {
            let (one, place) = &list[i];
            let taken = self.taken(field, name, of, i, one, place, table);
            proof_decl! {
                let ghost (t, v) = choose|t: Text, v: Held|
                    taken_is(*self, *table, taken, *of, i as int, t, v);
                let ghost before = (texts@, numbers@, globs@, rest@);
            }
            proof! {
                lemma_take(
                    *self,
                    *table,
                    *of,
                    i as int,
                    ts,
                    ns,
                    gs,
                    idx,
                    taken,
                    t,
                    v,
                    before.0,
                    before.1,
                    before.2,
                    before.3,
                );
            }
            match taken {
                Taken::Number(n) => {
                    numbers.push(n);
                    proof! { ns = ns.push(v); }
                }
                Taken::Text(x) => {
                    texts.push(x);
                    proof! { ts = ts.push(t); }
                }
                Taken::Glob(x) => {
                    globs.push(x);
                    proof! { gs = gs.push(t); }
                }
                Taken::Other(p) => {
                    rest.push(p);
                    proof! { idx = idx.push(i as int); }
                }
            }
            i += 1;
        }
        proof! {
            assert(i == list@.len());
            assert(summed(*self, *table, *of, list@.len() as int, ts, ns, gs, idx));
            assert(groups_are(*self, *table, *of, texts@, numbers@, globs@, rest@, ts, ns, gs, idx));
            assert(all_grouped(*self, *table, *of, texts@, numbers@, globs@, rest@,
                list@.len() as int));
        }
        (texts, numbers, globs, rest)
    }

    /// The value at `i` of the list of an `IN`.
    #[expect(
        clippy::ptr_arg,
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "one arm for each kind of value, and the contract names the string"
    )]
    #[verus_spec(r =>
        requires
            of.field == Some(*name),
            of.values matches Some(list) && i < list@.len() && list@[i as int].0 == *one,
            forall|on: On, w: World, s: Scope|
                self.fits(*table, on, w, s) ==> #[trigger] worth(w, *field, s, seen(on, name@)),
        ensures
            exists|t: Text, v: Held| #[trigger] taken_is(*self, *table, r, *of, i as int, t, v),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the table")
    )]
    fn taken(
        &self,
        field: &Term,
        name: &String,
        of: &Among,
        i: usize,
        one: &Given,
        at: &At,
        table: &Table,
    ) -> Taken {
        match one {
            Given::Written(written) if !loose_backslash(written) => {
                let taken = value(written);
                proof_decl! {
                    let ghost read = taken;
                    let ghost t = code_said(written@);
                }
                match taken {
                    Value::Number(n, _) => {
                        proof_decl! { let ghost v = number_of(t)->0; }
                        let r = Taken::Number(n);
                        proof! {
                            lemma_number_taken(*self, *table, r, *of, i as int, written@, read);
                            assert(taken_is(*self, *table, r, *of, i as int, t, v));
                        }
                        r
                    }
                    Value::Text(x) => {
                        let term = Term::text(&x);
                        proof_decl! { let ghost given = term; }
                        let r = Taken::Text(term);
                        proof! {
                            assert forall|w: World, s: Scope| #[trigger]
                                worth(w, given, s, Held::Str(t)) by {
                                lemma_text_worth(w, given, s, t);
                            }
                            lemma_text_taken(*self, *table, r, *of, i as int, written@, read);
                            assert(taken_is(*self, *table, r, *of, i as int, t, Held::Missing));
                        }
                        r
                    }
                    Value::Glob(g, p) if g.as_str() != "*" => {
                        let term = Term::text(&g);
                        proof_decl! { let ghost given = term; }
                        let r = Taken::Glob(term);
                        proof! {
                            reveal_strlit("*");
                            assert(g@ != "*"@);
                            assert(g@ == backslashed(t));
                            assert forall|w: World, s: Scope| #[trigger]
                                worth(w, given, s, Held::Str(backslashed(t))) by {
                                lemma_text_worth(w, given, s, g@);
                            }
                            lemma_glob_taken(*self, *table, r, *of, i as int, written@, read);
                            assert(taken_is(*self, *table, r, *of, i as int, t, Held::Missing));
                        }
                        r
                    }
                    other => {
                        proof_decl! { let ghost tested = *field; }
                        let copy = field.again();
                        proof_decl! { let ghost copied = copy; }
                        let p = equal(copy, &other);
                        let r = Taken::Other(p);
                        proof! {
                            assert forall|on: On, w: World, s: Scope|
                                self.fits(*table, on, w, s) && heard_among(on, *of) implies #[trigger] true_when(
                                    w,
                                    p,
                                    s,
                                    item(on, *of, i as int),
                                ) by {
                                let u = seen(on, name@);
                                assert(worth(w, tested, s, u));
                                assert(worth(w, copied, s, u));
                                assert(heard_value(on, name@, written@));
                                lemma_listed_value(on, w, s, name@, read, written@);
                                assert(true_when(w, p, s, code_equals(u, read, t)));
                                assert(item(on, *of, i as int) == code_equals(u, read, t));
                            }
                            assert(taken_is(*self, *table, r, *of, i as int, t, Held::Missing));
                        }
                        r
                    }
                }
            }
            Given::Macro(called) => {
                let p = self.macro_listed(called, name);
                let r = Taken::Other(p);
                proof! {
                    lemma_box_taken(*self, *table, p, *of, i as int, |on: On|
                        terms::macro_box(on, *called, seq![Held::Str(name@)]));
                    assert(taken_is(*self, *table, r, *of, i as int, Seq::empty(), Held::Missing));
                }
                r
            }
            // A value that only Splunk can say of is one too.
            Given::Written(written) | Given::Unread(written) => {
                let p = value_unsaid(written, name, at);
                let r = Taken::Other(p);
                proof! {
                    lemma_box_taken(*self, *table, p, *of, i as int, |on: On|
                        value_says(on, written@, name@));
                    assert(taken_is(*self, *table, r, *of, i as int, Seq::empty(), Held::Missing));
                }
                r
            }
            // A list holds no list.
            Given::List => {
                let p = self.list_unsure(of);
                let r = Taken::Other(p);
                proof! {
                    lemma_box_taken(*self, *table, p, *of, i as int, |on: On|
                        terms::splunk_says(on, "IN"@, of.text@));
                    assert(taken_is(*self, *table, r, *of, i as int, Seq::empty(), Held::Missing));
                }
                r
            }
        }
    }

    /// The box of the whole `IN`, where it is a value of itself.
    #[verus_spec(r =>
        ensures
            forall|on: On, w: World, s: Scope|
                admits(w.module, w.env) && held::fits(on, w, s) ==> #[trigger] true_when(
                    w,
                    r,
                    s,
                    terms::splunk_says(on, "IN"@, of.text@),
                ),
    )]
    fn list_unsure(&self, of: &Among) -> Predicate {
        let made = unread_list(of);
        proof_decl! { let ghost kept = made; }
        let r = self.unsure(made);
        proof! { lemma_list_box(r, *of, kept, r.formal()); }
        r
    }

    /// A macro that nobody gave, as a value of an `IN`. Two fields may ask the same macro,
    /// and each has its own answer.
    #[verus_spec(r =>
        ensures
            forall|on: On, w: World, s: Scope|
                admits(w.module, w.env) && held::fits(on, w, s) ==> #[trigger] true_when(
                    w,
                    r,
                    s,
                    terms::macro_box(on, *called, seq![Held::Str(name@)]),
                ),
    )]
    fn macro_listed(&self, called: &Called, name: &str) -> Predicate {
        let text = Term::text(name);
        proof_decl! { let ghost given = text; }
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, given, s, Held::Str(name@)) by {
                lemma_text_worth(w, given, s, name@);
            }
        }
        let args = vec![Argument::Row, Argument::Of(text)];
        let made = settled(macro_box(called, args));
        proof_decl! { let ghost kept = made; }
        let r = self.unsure(made);
        proof! {
            let rest = match &called.given {
                Some(given) => seq![Held::Str(given@)],
                None => Seq::empty(),
            };
            let more = seq![Held::Str(name@)] + rest;
            assert(kept.args@[1] == Argument::Of(given));
            if called.given is Some {
                assert(kept.args@[2] == kept.args@.last());
            }
            assert forall|on: On, w: World, s: Scope|
                admits(w.module, w.env) && held::fits(on, w, s) implies #[trigger] true_when(
                w,
                r,
                s,
                terms::macro_box(on, *called, seq![Held::Str(name@)]),
            ) by {
                assert(seq![whole_row(on)] + seq![Held::Str(name@)] + rest =~= seq![whole_row(on)] + more);
                lemma_macro_tells(r, kept, more, on, w, s);
                let so = macro_so(on, kept.name@, more);
                assert(true_when(w, r, s, so));
                assert(terms::macro_box(on, *called, seq![Held::Str(name@)]) == so);
            }
        }
        r
    }
}

/// The box of an `IN`: its text and the row.
#[verus_spec(r =>
    ensures
        r.name@ == "IN"@,
        r.reads == Some(Depends::Args),
        r.same_answer == Some(Repeats::Always),
        r.on_failure == Some(OnFailure::Missing),
        r.args@.len() == 2,
        r.args@[1] == Argument::Row,
        r.args@[0] matches Argument::Of(t) && plainly(t.formal()) && forall|w: World, s: Scope|
            #[trigger] worth(w, t, s, Held::Str(of.text@)),
)]
pub(super) fn unread_list(of: &Among) -> Boxed {
    let text = Term::text(&of.text);
    proof_decl! { let ghost given = text; }
    let args = vec![Argument::Of(text), Argument::Row];
    proof! {
        assert forall|w: World, s: Scope| #[trigger] worth(w, given, s, Held::Str(of.text@)) by {
            lemma_text_worth(w, given, s, of.text@);
        }
    }
    settled(Boxed::new("IN", Why::Unresolved, args))
}

/// The box of the whole `IN`, at its place.
#[verus_spec(r =>
    ensures
        forall|on: On, w: World, s: Scope|
            admits(w.module, w.env) && held::fits(on, w, s) ==> #[trigger] true_when(
                w,
                r,
                s,
                terms::splunk_says(on, "IN"@, of.text@),
            ),
)]
fn list_box(of: &Among, at: &At) -> Predicate {
    let made = unread_list(of);
    proof_decl! { let ghost kept = made; }
    let boxed = Term::boxed(made);
    proof_decl! { let ghost bare = boxed; }
    let dressed = boxed.at(at.span, &at.via);
    proof_decl! { let ghost asked = dressed; }
    let r = Predicate::truth(dressed);
    proof! {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies (p matches means::Predicate::Truth(
            x,
        ) && (x matches means::Term::Opaque(call) && box_says(kept, call))) by {
            let x = p->Truth_0;
            lemma_dressed_term(asked.formal(), bare.formal(), x);
        }
        lemma_list_box(r, *of, kept, r.formal());
    }
    r
}

/// The box of a value that only Splunk can say of: asked with the row and the field.
#[verus_spec(r =>
    ensures
        forall|on: On, w: World, s: Scope|
            admits(w.module, w.env) && held::fits(on, w, s) ==> #[trigger] true_when(
                w,
                r,
                s,
                value_says(on, written@, name@),
            ),
)]
fn value_unsaid(written: &str, name: &str, at: &At) -> Predicate {
    let text = Term::text(written);
    let field = Term::text(name);
    proof_decl! { let ghost (given, second) = (text, field); }
    let args = vec![Argument::Of(text), Argument::Row, Argument::Of(field)];
    let made = settled(Boxed::new("search", Why::Unsupported, args));
    proof_decl! { let ghost kept = made; }
    let boxed = Term::boxed(made);
    proof_decl! { let ghost bare = boxed; }
    let dressed = boxed.at(at.span, &at.via);
    proof_decl! { let ghost asked = dressed; }
    let r = Predicate::truth(dressed);
    proof! {
        assert forall|on: On, w: World, sc: Scope|
            admits(w.module, w.env) && held::fits(on, w, sc) implies #[trigger] true_when(
                w,
                r,
                sc,
                value_says(on, written@, name@),
            ) by {
            let holds = value_says(on, written@, name@);
            let values = seq![Held::Str(written@), whole_row(on), Held::Str(name@)];
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                sc,
                holds,
            ) by {
                let x = p->Truth_0;
                lemma_dressed_term(asked.formal(), bare.formal(), x);
                let call = x->Opaque_0;
                assert(crate::made::argument_says(kept.args@[0], call.args[0]));
                assert(crate::made::argument_says(kept.args@[1], call.args[1]));
                assert(crate::made::argument_says(kept.args@[2], call.args[2]));
                lemma_text_worth(w, given, sc, written@);
                lemma_text_worth(w, second, sc, name@);
                lemma_term_argument(w, sc, kept.args@[0], call.args[0], values[0], given);
                lemma_term_argument(w, sc, kept.args@[2], call.args[2], values[2], second);
                lemma_boxed_tells(w, sc, p, call, values);
            }
        }
    }
    r
}

/// The test of all the texts of an `IN`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Held, ts: Seq<Text>|
            #![trigger worth(w, field, at, u), any_text(u, ts)]
            worth(w, field, at, u) && texts@.len() == ts.len() && ts.len() > 0 && (forall|j: int|
                0 <= j < ts.len() ==> #[trigger] worth(w, texts@[j], at, Held::Str(ts[j])))
                ==> true_when(w, r, at, any_text(u, ts)),
)]
fn texts_test(field: Term, texts: Vec<Term>) -> Predicate {
    proof_decl! { let ghost (of, given) = (field, texts@); }
    let op = Op::Eq(Some(any_case()));
    proof_decl! { let ghost asked = op; }
    let test = Predicate::test(field, op, texts, Truth::False);
    proof_decl! { let ghost first = test.formal(); }
    let r = test.converted(As::Str);
    proof! {
        assert forall|w: World, at: Scope, u: Held, ts: Seq<Text>|
            #![trigger worth(w, of, at, u), any_text(u, ts)]
            worth(w, of, at, u) && given.len() == ts.len() && ts.len() > 0 && (forall|j: int|
                0 <= j < ts.len() ==> #[trigger] worth(w, given[j], at, Held::Str(ts[j])))
            implies true_when(w, r, at, any_text(u, ts)) by {
            lemma_texts(w, at, r.formal(), first, of, given, asked, u, ts);
        }
    }
    r
}

/// The test of all the numbers of an `IN`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Held, ns: Seq<Held>|
            #![trigger worth(w, field, at, u), any_number(u, ns)]
            worth(w, field, at, u) && numbers@.len() == ns.len() && ns.len() > 0 && (forall|j: int|
                0 <= j < ns.len() ==> #[trigger] worth(w, numbers@[j], at, ns[j])) && (forall|j: int|
                0 <= j < ns.len() ==> (#[trigger] ns[j]) is Int || ns[j] is Real)
                ==> true_when(w, r, at, any_number(u, ns)),
)]
fn numbers_test(field: Term, numbers: Vec<Term>) -> Predicate {
    proof_decl! { let ghost (of, given) = (field, numbers@); }
    let op = Op::Eq(Some(any_case()));
    proof_decl! { let ghost asked = op; }
    let test = Predicate::test(field, op, numbers, Truth::False);
    proof_decl! { let ghost first = test.formal(); }
    let r = test.converted(As::Auto);
    proof! {
        assert forall|w: World, at: Scope, u: Held, ns: Seq<Held>|
            #![trigger worth(w, of, at, u), any_number(u, ns)]
            worth(w, of, at, u) && given.len() == ns.len() && ns.len() > 0 && (forall|j: int|
                0 <= j < ns.len() ==> #[trigger] worth(w, given[j], at, ns[j])) && (forall|j: int|
                0 <= j < ns.len() ==> (#[trigger] ns[j]) is Int || ns[j] is Real)
            implies true_when(w, r, at, any_number(u, ns)) by {
            assert forall|k: int| 0 <= k < ns.len() implies worth(w, #[trigger] given[k], at, ns[k])
                && (ns[k] is Int || ns[k] is Real) by {
                assert(worth(w, given[k], at, ns[k]));
            }
            lemma_numbers(w, at, r.formal(), first, of, given, asked, u, ns);
        }
    }
    r
}

/// The test of all the patterns of an `IN`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Held, gs: Seq<Text>|
            #![trigger worth(w, field, at, u), any_glob(u, gs)]
            worth(w, field, at, u) && globs@.len() == gs.len() && gs.len() > 0 && (forall|j: int|
                0 <= j < gs.len() ==> #[trigger] worth(
                    w,
                    globs@[j],
                    at,
                    Held::Str(backslashed(gs[j])),
                )) ==> true_when(w, r, at, any_glob(u, gs)),
)]
fn globs_test(field: Term, globs: Vec<Term>) -> Predicate {
    proof_decl! { let ghost (of, given) = (field, globs@); }
    let case = any_case();
    proof_decl! { let ghost op = Op::Glob(case, Wildcards::Star); }
    let test = Predicate::test(field, Op::Glob(case, Wildcards::Star), globs, Truth::False);
    proof_decl! { let ghost first = test.formal(); }
    let r = test.converted(As::Str);
    proof! {
        assert forall|w: World, at: Scope, u: Held, gs: Seq<Text>|
            #![trigger worth(w, of, at, u), any_glob(u, gs)]
            worth(w, of, at, u) && given.len() == gs.len() && gs.len() > 0 && (forall|j: int|
                0 <= j < gs.len() ==> #[trigger] worth(
                    w,
                    given[j],
                    at,
                    Held::Str(backslashed(gs[j])),
                )) implies true_when(w, r, at, any_glob(u, gs)) by {
            lemma_globs(w, at, r.formal(), first, of, given, op, u, gs);
        }
    }
    r
}

/// One of the parts, or nothing where there is none.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, hold: Seq<bool>|
            hold.len() == parts@.len() && (forall|i: int|
                0 <= i < parts@.len() ==> true_when(w, #[trigger] parts@[i], at, hold[i]))
                ==> #[trigger] true_when(w, r, at, one_so(hold)),
)]
fn one_of(parts: Vec<Predicate>) -> Predicate {
    proof_decl! { let ghost given = parts@; }
    let mut all = parts;
    match all.pop() {
        Some(one) => {
            if all.is_empty() {
                proof! {
                    assert forall|w: World, at: Scope, hold: Seq<bool>|
                        hold.len() == given.len() && (forall|i: int|
                            0 <= i < given.len() ==> true_when(w, #[trigger] given[i], at, hold[i]))
                        implies #[trigger] true_when(w, one, at, one_so(hold)) by {
                        assert(given.len() == 1 && given[0] == one);
                        assert(true_when(w, given[0], at, hold[0]));
                        assert(one_so(hold) == hold[0]) by {
                            if hold[0] {
                                assert(one_so(hold));
                            }
                        }
                    }
                }
                return one;
            }
            all.push(one);
            proof! { assert(all@ =~= given); }
            let r = Predicate::some_of(all);
            proof! {
                assert forall|w: World, at: Scope, hold: Seq<bool>|
                    hold.len() == given.len() && (forall|i: int|
                        0 <= i < given.len() ==> true_when(w, #[trigger] given[i], at, hold[i]))
                    implies #[trigger] true_when(w, r, at, one_so(hold)) by {
                    lemma_some_parts(w, at, r, given, hold);
                }
            }
            r
        }
        None => {
            let r = Predicate::literal(Truth::False);
            proof! {
                assert forall|w: World, at: Scope, hold: Seq<bool>|
                    hold.len() == given.len() && (forall|i: int|
                        0 <= i < given.len() ==> true_when(w, #[trigger] given[i], at, hold[i]))
                    implies #[trigger] true_when(w, r, at, one_so(hold)) by {
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                        w,
                        p,
                        at,
                        one_so(hold),
                    ) by {
                        lemma_literal_tells(w, Truth::False, at);
                    }
                }
            }
            r
        }
    }
}

verus! {

/// The box of an `IN` says what Splunk says of it.
proof fn lemma_list_box(r: Predicate, of: Among, made: Boxed, j: formal::Json)
    requires
        j == r.formal(),
        forall|p: means::Predicate| #[trigger]
            says(j, p) ==> (p matches means::Predicate::Truth(x) && (x matches means::Term::Opaque(
                call,
            ) && box_says(made, call))),
        made.name@ == "IN"@,
        made.reads == Some(Depends::Args),
        made.same_answer == Some(Repeats::Always),
        made.on_failure == Some(OnFailure::Missing),
        made.args@.len() == 2,
        made.args@[1] == Argument::Row,
        made.args@[0] matches Argument::Of(t) && plainly(t.formal()) && forall|w: World, s: Scope|
         #[trigger]
            worth(w, t, s, Held::Str(of.text@)),
    ensures
        forall|on: On, w: World, s: Scope|
            admits(w.module, w.env) && held::fits(on, w, s) ==> #[trigger] true_when(
                w,
                r,
                s,
                terms::splunk_says(on, "IN"@, of.text@),
            ),
{
    let t = match made.args@[0] {
        Argument::Of(t) => t,
        _ => arbitrary(),
    };
    assert forall|on: On, w: World, s: Scope|
        admits(w.module, w.env) && held::fits(on, w, s) implies #[trigger] true_when(
        w,
        r,
        s,
        terms::splunk_says(on, "IN"@, of.text@),
    ) by {
        let values = seq![Held::Str(of.text@), whole_row(on)];
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            terms::splunk_says(on, "IN"@, of.text@),
        ) by {
            let call = p->Truth_0->Opaque_0;
            assert(crate::made::argument_says(made.args@[0], call.args[0]));
            assert(crate::made::argument_says(made.args@[1], call.args[1]));
            assert(worth(w, t, s, Held::Str(of.text@)));
            lemma_term_argument(w, s, made.args@[0], call.args[0], values[0], t);
            lemma_boxed_tells(w, s, p, call, values);
        }
    }
}

/// A value that is a box of its own.
proof fn lemma_box_taken(
    me: Lowering,
    table: Table,
    p: Predicate,
    of: Among,
    i: int,
    so: spec_fn(On) -> bool,
)
    requires
        forall|on: On, w: World, s: Scope|
            admits(w.module, w.env) && held::fits(on, w, s) ==> #[trigger] true_when(
                w,
                p,
                s,
                so(on),
            ),
        forall|on: On| #[trigger] heard_among(on, of) ==> item(on, of, i) == so(on),
    ensures
        said_of(me, table, p, of, item_of(of, i)),
{
    let f = item_of(of, i);
    assert forall|on: On, w: World, s: Scope|
        me.fits(table, on, w, s) && heard_among(on, of) implies #[trigger] true_when(
        w,
        p,
        s,
        f(on),
    ) by {
        assert(true_when(w, p, s, so(on)));
        assert(item(on, of, i) == so(on));
    }
}

/// What a value that is written is, where it is compared as `code_equals` says.
proof fn lemma_item_value(on: On, w: World, s: Scope, of: Among, i: int, written: Text, read: Value)
    requires
        held::fits(on, w, s),
        heard_among(on, of),
        of.field is Some,
        of.values matches Some(list) && 0 <= i < list@.len() && (list@[i].0 matches Given::Written(
            x,
        ) && x@ == written),
        !terms::loose_backslash(written),
        reads_as(read, code_said(written), terms::quoted(written)),
    ensures
        item(on, of, i) == code_equals(seen(on, of.field->0@), read, code_said(written)),
{
    let list = of.values->0;
    assert(heard_value(on, of.field->0@, written)) by {
        assert(list@[i].0 is Written);
    }
    lemma_listed_value(on, w, s, of.field->0@, read, written);
}

/// A value that goes into the test of the numbers.
proof fn lemma_number_taken(
    me: Lowering,
    table: Table,
    r: Taken,
    of: Among,
    i: int,
    written: Text,
    read: Value,
)
    requires
        r is Number,
        read is Number,
        of.field is Some,
        of.values matches Some(list) && 0 <= i < list@.len() && (list@[i].0 matches Given::Written(
            x,
        ) && x@ == written),
        !terms::loose_backslash(written),
        reads_as(read, code_said(written), terms::quoted(written)),
    ensures
        number_of(code_said(written))->0 is Int || number_of(code_said(written))->0 is Real,
        forall|on: On, w: World, s: Scope| #[trigger]
            me.fits(table, on, w, s) && heard_among(on, of) ==> item(on, of, i) == any_number(
                seen(on, of.field->0@),
                seq![number_of(code_said(written))->0],
            ),
{
    let t = code_said(written);
    assert forall|on: On, w: World, s: Scope| #[trigger]
        me.fits(table, on, w, s) && heard_among(on, of) implies item(on, of, i) == any_number(
        seen(on, of.field->0@),
        seq![number_of(t)->0],
    ) by {
        lemma_item_value(on, w, s, of, i, written, read);
        lemma_grouped(seen(on, of.field->0@), read, t);
    }
    lemma_grouped(Held::Missing, read, t);
}

proof fn lemma_text_taken(
    me: Lowering,
    table: Table,
    r: Taken,
    of: Among,
    i: int,
    written: Text,
    read: Value,
)
    requires
        r is Text,
        read is Text,
        of.field is Some,
        of.values matches Some(list) && 0 <= i < list@.len() && (list@[i].0 matches Given::Written(
            x,
        ) && x@ == written),
        !terms::loose_backslash(written),
        reads_as(read, code_said(written), terms::quoted(written)),
    ensures
        forall|on: On, w: World, s: Scope| #[trigger]
            me.fits(table, on, w, s) && heard_among(on, of) ==> item(on, of, i) == any_text(
                seen(on, of.field->0@),
                seq![code_said(written)],
            ),
{
    let t = code_said(written);
    assert forall|on: On, w: World, s: Scope| #[trigger]
        me.fits(table, on, w, s) && heard_among(on, of) implies item(on, of, i) == any_text(
        seen(on, of.field->0@),
        seq![t],
    ) by {
        lemma_item_value(on, w, s, of, i, written, read);
        lemma_grouped(seen(on, of.field->0@), read, t);
    }
}

proof fn lemma_glob_taken(
    me: Lowering,
    table: Table,
    r: Taken,
    of: Among,
    i: int,
    written: Text,
    read: Value,
)
    requires
        r is Glob,
        read matches Value::Glob(g, _) && g@ != "*"@,
        of.field is Some,
        of.values matches Some(list) && 0 <= i < list@.len() && (list@[i].0 matches Given::Written(
            x,
        ) && x@ == written),
        !terms::loose_backslash(written),
        reads_as(read, code_said(written), terms::quoted(written)),
    ensures
        forall|on: On, w: World, s: Scope| #[trigger]
            me.fits(table, on, w, s) && heard_among(on, of) ==> item(on, of, i) == any_glob(
                seen(on, of.field->0@),
                seq![code_said(written)],
            ),
{
    let t = code_said(written);
    assert forall|on: On, w: World, s: Scope| #[trigger]
        me.fits(table, on, w, s) && heard_among(on, of) implies item(on, of, i) == any_glob(
        seen(on, of.field->0@),
        seq![t],
    ) by {
        lemma_item_value(on, w, s, of, i, written, read);
        lemma_grouped(seen(on, of.field->0@), read, t);
    }
}

} // verus!
