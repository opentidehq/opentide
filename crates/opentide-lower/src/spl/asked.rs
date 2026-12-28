//! A condition of `search` as a whole: what it takes for granted, what it holds for, and how
//! its parts are put together.
//!
//! "`NOT` keeps the row" without the field, but an order is undecided there. So a part under
//! an odd number of `NOT` is true whenever the meaning's truth is not false, and the `NOT`
//! around it drops what is undecided.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::compared::{compare_holds, compare_said, heard_compare};
#[cfg(verus_keep_ghost)]
use super::held;
#[cfg(verus_keep_ghost)]
use super::listed::{among_said, heard_among};
#[cfg(verus_keep_ghost)]
use super::meaning::{On, terms};
#[cfg(verus_keep_ghost)]
use super::plain::{Among, Asked, Asks, Called, Compare, Directive};
#[cfg(verus_keep_ghost)]
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::words::{
    directive_holds, heard_directive, heard_words, lemma_spelled_within, within, words_hold,
    words_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed, says};
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_all_tells, lemma_any_tells, lemma_literal_tells, lemma_not_tells, lemma_settle_tells,
    tells, true_when,
};
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// What is taken for granted of a condition.
pub(in crate::spl) open spec fn heard_asked(
    cuts: Map<Text, Text>,
    on: On,
    w: World,
    of: Asked,
    loose: bool,
) -> bool
    decreases of,
{
    match of.asks {
        Asks::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> heard_asked(cuts, on, w, #[trigger] parts@[i], loose),
        Asks::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> heard_asked(cuts, on, w, #[trigger] parts@[i], true),
        Asks::Not(part) => heard_asked(cuts, on, w, *part, true),
        Asks::Compare(c) => heard_compare(on, c),
        Asks::Among(among) => heard_among(on, among),
        Asks::Word(written) => written@ == "TERM()"@ || written@ == "CASE()"@ || heard_words(
            cuts,
            on,
            w,
            terms::unescaped(terms::unquoted(written@)),
            Case::Ascii,
        ),
        Asks::Directive(d) => heard_directive(cuts, on, w, d),
        // Subsearches follow: nothing is claimed of a condition that holds one.
        Asks::Rows(..) => false,
        _ => true,
    }
}

/// Whether a condition holds no subsearch, at any depth.
pub(in crate::spl) open spec fn no_rows(of: Asked) -> bool
    decreases of,
{
    match of.asks {
        Asks::All(parts) => forall|i: int| 0 <= i < parts@.len() ==> no_rows(#[trigger] parts@[i]),
        Asks::Any(parts) => forall|i: int| 0 <= i < parts@.len() ==> no_rows(#[trigger] parts@[i]),
        Asks::Not(part) => no_rows(*part),
        Asks::Rows(..) => false,
        _ => true,
    }
}

/// The meaning's truth of a condition, where `loose` says that it is not of the first search
/// outside `NOT` and `OR`.
pub(in crate::spl) open spec fn truth_at(on: On, of: Asked, loose: bool) -> Truth {
    terms::truth_of(on, of, !loose)
}

/// Whether a condition is true: under an odd number of `NOT`, whenever it is not false.
pub(in crate::spl) open spec fn asked_holds(on: On, of: Asked, loose: bool, negated: bool) -> bool {
    if negated {
        !(truth_at(on, of, loose) is False)
    } else {
        truth_at(on, of, loose) is True
    }
}

/// Whether two lowerings read a condition the same way.
pub(in crate::spl) open spec fn asks_alike(me: Lowering, of: Lowering) -> bool {
    &&& me.negated == of.negated
    &&& me.loose == of.loose
    &&& forall|table: Table, on: On, w: World, at: Scope| #[trigger]
        me.fits(table, on, w, at) == of.fits(table, on, w, at)
}

/// What [`Lowering::search_test`] ensures of its predicate.
pub(in crate::spl) open spec fn part_said(
    me: Lowering,
    cuts: Map<Text, Text>,
    table: Table,
    r: Predicate,
    of: Asked,
) -> bool {
    forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(cuts, on, w, of, me.loose)
            ==> #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated))
}

/// What is taken for granted for more cuts is taken for granted for fewer.
pub(in crate::spl) proof fn lemma_heard_within(
    less: Map<Text, Text>,
    more: Map<Text, Text>,
    on: On,
    w: World,
    of: Asked,
    loose: bool,
)
    requires
        heard_asked(more, on, w, of, loose),
        within(less, more),
    ensures
        heard_asked(less, on, w, of, loose),
    decreases of,
{
    match of.asks {
        Asks::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies heard_asked(
                less,
                on,
                w,
                #[trigger] parts@[i],
                loose,
            ) by {
                lemma_smaller(of, i);
                assert(heard_asked(more, on, w, parts@[i], loose));
                lemma_heard_within(less, more, on, w, parts@[i], loose);
            }
        },
        Asks::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies heard_asked(
                less,
                on,
                w,
                #[trigger] parts@[i],
                true,
            ) by {
                lemma_smaller(of, i);
                assert(heard_asked(more, on, w, parts@[i], true));
                lemma_heard_within(less, more, on, w, parts@[i], true);
            }
        },
        Asks::Not(part) => {
            lemma_heard_within(less, more, on, w, *part, true);
        },
        Asks::Word(written) => {
            if written@ != "TERM()"@ && written@ != "CASE()"@ {
                lemma_spelled_within(less, more, on.own);
            }
        },
        Asks::Directive(d) => {
            lemma_spelled_within(less, more, on.own);
        },
        _ => {},
    }
}

/// What is said of a part for some cuts is said for more of them.
pub(in crate::spl) proof fn lemma_part_grown(
    me: Lowering,
    less: Map<Text, Text>,
    more: Map<Text, Text>,
    table: Table,
    r: Predicate,
    of: Asked,
)
    requires
        part_said(me, less, table, r, of),
        within(less, more),
    ensures
        part_said(me, more, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            more,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        lemma_heard_within(less, more, on, w, of, me.loose);
    }
}

/// A part whose truth is decided, said by a predicate that holds where it is true.
pub(in crate::spl) proof fn lemma_said_of(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    so: spec_fn(On) -> bool,
)
    requires
        forall|on: On, w: World, at: Scope|
            me.fits(table, on, w, at) && heard_asked(cuts, on, w, of, me.loose)
                ==> #[trigger] true_when(w, r, at, so(on)),
        forall|on: On| #[trigger] truth_at(on, of, me.loose) == terms::said(so(on)),
    ensures
        part_said(me, cuts, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        assert(true_when(w, r, at, so(on)));
        assert(truth_at(on, of, me.loose) == terms::said(so(on)));
    }
}

/// How a part is written into the module says what it said.
pub(in crate::spl) proof fn lemma_part_dressed(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    bare: Predicate,
    of: Asked,
)
    requires
        part_said(me, cuts, table, bare, of),
        dressed(r.formal(), bare.formal()),
    ensures
        part_said(me, cuts, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        let holds = asked_holds(on, of, me.loose, me.negated);
        assert(true_when(w, bare, at, holds));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            holds,
        ) by {
            lemma_dressed(r.formal(), bare.formal(), p);
        }
    }
}

/// All of them: true where each is, and not false where none is false.
proof fn lemma_all_of(on: On, of: Asked, parts: Seq<Asked>, loose: bool, negated: bool)
    requires
        of.asks matches Asks::All(all) && all@ == parts,
    ensures
        asked_holds(on, of, loose, negated) == forall|i: int|
            0 <= i < parts.len() ==> #[trigger] asked_holds(on, parts[i], loose, negated),
{
    let first = !loose;
    let no = exists|i: int|
        0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], first) is False;
    let open = exists|i: int|
        0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], first) is Unknown;
    assert(truth_at(on, of, loose) == if no {
        Truth::False
    } else if open {
        Truth::Unknown
    } else {
        Truth::True
    });
    if forall|i: int|
        0 <= i < parts.len() ==> #[trigger] asked_holds(on, parts[i], loose, negated) {
        if no {
            let i = choose|i: int|
                0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], first) is False;
            assert(asked_holds(on, parts[i], loose, negated));
        }
        if !negated && open {
            let i = choose|i: int|
                0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], first) is Unknown;
            assert(asked_holds(on, parts[i], loose, negated));
        }
    } else {
        let i = choose|i: int|
            0 <= i < parts.len() && !#[trigger] asked_holds(on, parts[i], loose, negated);
    }
}

/// Any of them.
proof fn lemma_any_of(on: On, of: Asked, parts: Seq<Asked>, loose: bool, negated: bool)
    requires
        of.asks matches Asks::Any(any) && any@ == parts,
    ensures
        asked_holds(on, of, loose, negated) == exists|i: int|
            0 <= i < parts.len() && #[trigger] asked_holds(on, parts[i], true, negated),
{
    let yes = exists|i: int|
        0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], false) is True;
    let open = exists|i: int|
        0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], false) is Unknown;
    assert(truth_at(on, of, loose) == if yes {
        Truth::True
    } else if open {
        Truth::Unknown
    } else {
        Truth::False
    });
    if exists|i: int| 0 <= i < parts.len() && #[trigger] asked_holds(on, parts[i], true, negated) {
        let i = choose|i: int|
            0 <= i < parts.len() && #[trigger] asked_holds(on, parts[i], true, negated);
    } else {
        if yes {
            let i = choose|i: int|
                0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], false) is True;
            assert(asked_holds(on, parts[i], true, negated));
        }
        if negated && open {
            let i = choose|i: int|
                0 <= i < parts.len() && terms::truth_of(on, #[trigger] parts[i], false) is Unknown;
            assert(asked_holds(on, parts[i], true, negated));
        }
    }
}

/// Every one of the parts.
pub(in crate::spl) proof fn lemma_all_said(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    parts: Seq<Asked>,
    made: Seq<Predicate>,
)
    requires
        of.asks matches Asks::All(all) && all@ == parts,
        made.len() == parts.len(),
        forall|i: int|
            0 <= i < parts.len() ==> part_said(me, cuts, table, #[trigger] made[i], parts[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && crate::made::each_says(
                made,
                ps,
            )),
    ensures
        part_said(me, cuts, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        let holds = asked_holds(on, of, me.loose, me.negated);
        let hold = Seq::new(parts.len(), |i: int| asked_holds(on, parts[i], me.loose, me.negated));
        lemma_all_of(on, of, parts, me.loose, me.negated);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == holds) by {
            if holds {
                assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
                    assert(asked_holds(on, parts[i], me.loose, me.negated));
                }
            } else {
                let i = choose|i: int|
                    0 <= i < parts.len() && !#[trigger] asked_holds(
                        on,
                        parts[i],
                        me.loose,
                        me.negated,
                    );
                assert(!hold[i]);
            }
        }
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            holds,
        ) by {
            let ps = p->All_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                hold[i],
            ) by {
                assert(part_said(me, cuts, table, made[i], parts[i]));
                assert(heard_asked(cuts, on, w, parts[i], me.loose));
                assert(true_when(w, made[i], at, hold[i]));
                assert(says(made[i].formal(), ps[i]));
            }
            lemma_all_tells(w, ps, at, hold);
        }
    }
}

/// One of the parts, each of which is read as under a `NOT` or an `OR`.
pub(in crate::spl) proof fn lemma_any_said(
    cuts: Map<Text, Text>,
    me: Lowering,
    inner: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    parts: Seq<Asked>,
    made: Seq<Predicate>,
)
    requires
        of.asks matches Asks::Any(any) && any@ == parts,
        inner.loose,
        inner.negated == me.negated,
        forall|table: Table, on: On, w: World, at: Scope| #[trigger]
            inner.fits(table, on, w, at) == me.fits(table, on, w, at),
        made.len() == parts.len(),
        forall|i: int|
            0 <= i < parts.len() ==> part_said(inner, cuts, table, #[trigger] made[i], parts[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && crate::made::each_says(
                made,
                ps,
            )),
    ensures
        part_said(me, cuts, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        let holds = asked_holds(on, of, me.loose, me.negated);
        let hold = Seq::new(parts.len(), |i: int| asked_holds(on, parts[i], true, me.negated));
        lemma_any_of(on, of, parts, me.loose, me.negated);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == holds) by {
            if exists|i: int| 0 <= i < hold.len() && hold[i] {
                let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                assert(asked_holds(on, parts[i], true, me.negated));
            }
            if holds {
                let i = choose|i: int|
                    0 <= i < parts.len() && #[trigger] asked_holds(on, parts[i], true, me.negated);
                assert(hold[i]);
            }
        }
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            holds,
        ) by {
            let ps = p->Any_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                hold[i],
            ) by {
                assert(part_said(inner, cuts, table, made[i], parts[i]));
                assert(inner.fits(table, on, w, at));
                assert(heard_asked(cuts, on, w, parts[i], true));
                assert(true_when(w, made[i], at, hold[i]));
                assert(says(made[i].formal(), ps[i]));
            }
            lemma_any_tells(w, ps, at, hold);
        }
    }
}

/// `NOT`: the part is read the other way round, and what is undecided in it is dropped.
pub(in crate::spl) proof fn lemma_not_said(
    cuts: Map<Text, Text>,
    me: Lowering,
    inner: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    part: Asked,
    one: Predicate,
    settled: Predicate,
)
    requires
        of.asks matches Asks::Not(p) && *p == part,
        inner.loose,
        inner.negated == !me.negated,
        forall|table: Table, on: On, w: World, at: Scope| #[trigger]
            inner.fits(table, on, w, at) == me.fits(table, on, w, at),
        part_said(inner, cuts, table, one, part),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                one.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                settled.formal(),
                *q,
            )),
    ensures
        part_said(me, cuts, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        let held = asked_holds(on, part, true, !me.negated);
        assert(asked_holds(on, of, me.loose, me.negated) == !held);
        assert(inner.fits(table, on, w, at));
        assert(heard_asked(cuts, on, w, part, inner.loose));
        assert(true_when(w, one, at, asked_holds(on, part, inner.loose, inner.negated)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            !held,
        ) by {
            let q = *p->Not_0;
            let inside = *q->Settle_0;
            assert(says(one.formal(), inside));
            assert(tells(w, inside, at, held));
            lemma_not_tells(w, inside, at, held);
        }
    }
}

/// A part that asks nothing.
pub(in crate::spl) proof fn lemma_nothing_asked(r: Predicate)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
    ensures
        forall|w: World, at: Scope| #[trigger] true_when(w, r, at, true),
{
    assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, true) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            true,
        ) by {
            lemma_literal_tells(w, Truth::True, at);
        }
    }
}

/// A part of a list of them is smaller than the whole.
pub(in crate::spl) proof fn lemma_smaller(of: Asked, i: int)
    ensures
        match of.asks {
            Asks::All(parts) => 0 <= i < parts@.len() ==> is_smaller_than(parts@[i], of),
            Asks::Any(parts) => 0 <= i < parts@.len() ==> is_smaller_than(parts@[i], of),
            _ => true,
        },
{
}

/// What is taken for granted of a condition holds of none with a subsearch.
pub(in crate::spl) proof fn lemma_heard_no_rows(
    cuts: Map<Text, Text>,
    on: On,
    w: World,
    of: Asked,
    loose: bool,
)
    requires
        heard_asked(cuts, on, w, of, loose),
    ensures
        no_rows(of),
    decreases of,
{
    match of.asks {
        Asks::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies no_rows(#[trigger] parts@[i]) by {
                lemma_smaller(of, i);
                assert(heard_asked(cuts, on, w, parts@[i], loose));
                lemma_heard_no_rows(cuts, on, w, parts@[i], loose);
            }
        },
        Asks::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies no_rows(#[trigger] parts@[i]) by {
                lemma_smaller(of, i);
                assert(heard_asked(cuts, on, w, parts@[i], true));
                lemma_heard_no_rows(cuts, on, w, parts@[i], true);
            }
        },
        Asks::Not(part) => {
            lemma_heard_no_rows(cuts, on, w, *part, true);
        },
        _ => {},
    }
}

/// So anything may be said of one.
pub(in crate::spl) proof fn lemma_unheard(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
)
    requires
        !no_rows(of),
    ensures
        part_said(me, cuts, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        lemma_heard_no_rows(cuts, on, w, of, me.loose);
    }
}

/// What holds of a lowering that reads a condition alike holds of the other.
pub(in crate::spl) proof fn lemma_said_alike(
    cuts: Map<Text, Text>,
    me: Lowering,
    of: Lowering,
    table: Table,
    r: Predicate,
    part: Asked,
)
    requires
        asks_alike(me, of),
        part_said(me, cuts, table, r, part),
    ensures
        part_said(of, cuts, table, r, part),
{
    assert forall|on: On, w: World, at: Scope|
        of.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            part,
            of.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, part, of.loose, of.negated)) by {
        assert(me.fits(table, on, w, at));
    }
}

pub(in crate::spl) proof fn lemma_compare_part(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    c: Compare,
)
    requires
        of.asks == Asks::Compare(c),
        compare_said(me, table, r, c),
    ensures
        part_said(me, cuts, table, r, of),
{
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, asked_holds(on, of, me.loose, me.negated)) by {
        assert(heard_compare(on, c));
        assert(true_when(w, r, at, compare_holds(on, c, me.negated)));
    }
}

/// An `IN`, which is two-valued.
pub(in crate::spl) proof fn lemma_among_part(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    among: Among,
)
    requires
        of.asks == Asks::Among(among),
        among_said(me, table, r, among),
    ensures
        part_said(me, cuts, table, r, of),
{
    let so = |on: On| terms::among(on, among);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, so(on)) by {
        assert(heard_among(on, among));
        assert(true_when(w, r, at, terms::among(on, among)));
    }
    lemma_said_of(cuts, me, table, r, of, so);
}

pub(in crate::spl) proof fn lemma_macro_part(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    called: Called,
)
    requires
        of.asks == Asks::Macro(called),
        forall|on: On, w: World, at: Scope|
            admits(w.module, w.env) && held::fits(on, w, at) ==> #[trigger] true_when(
                w,
                r,
                at,
                terms::macro_says(on, called),
            ),
    ensures
        part_said(me, cuts, table, r, of),
{
    let so = |on: On| terms::macro_says(on, called);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, so(on)) by {
        assert(true_when(w, r, at, terms::macro_says(on, called)));
    }
    lemma_said_of(cuts, me, table, r, of, so);
}

pub(in crate::spl) proof fn lemma_directive_part(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    directive: Directive,
)
    requires
        of.asks == Asks::Directive(directive),
        forall|on: On, w: World, at: Scope|
            me.fits(table, on, w, at) && heard_directive(cuts, on, w, directive)
                ==> #[trigger] true_when(w, r, at, directive_holds(on, directive, me.loose)),
    ensures
        part_said(me, cuts, table, r, of),
{
    let so = |on: On| directive_holds(on, directive, me.loose);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, so(on)) by {
        assert(heard_directive(cuts, on, w, directive));
        assert(true_when(w, r, at, directive_holds(on, directive, me.loose)));
    }
    lemma_said_of(cuts, me, table, r, of, so);
}

pub(in crate::spl) proof fn lemma_unread_part(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    written: Text,
)
    requires
        of.asks matches Asks::Unread(t) && t@ == written,
        forall|on: On, w: World, at: Scope|
            admits(w.module, w.env) && held::fits(on, w, at) ==> #[trigger] true_when(
                w,
                r,
                at,
                terms::splunk_says(on, "search"@, written),
            ),
    ensures
        part_said(me, cuts, table, r, of),
{
    let so = |on: On| terms::splunk_says(on, "search"@, written);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, so(on)) by {
        assert(true_when(w, r, at, terms::splunk_says(on, "search"@, written)));
    }
    lemma_said_of(cuts, me, table, r, of, so);
}

/// `TERM()` and `CASE()` alone: nothing is heard of them, so nothing is to be shown.
pub(in crate::spl) proof fn lemma_empty_part(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    written: Text,
)
    requires
        of.asks matches Asks::Word(t) && t@ == written,
        written == "TERM()"@ || written == "CASE()"@,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
    ensures
        part_said(me, cuts, table, r, of),
{
    let so = |on: On| true;
    lemma_nothing_asked(r);
    assert forall|on: On| #[trigger] truth_at(on, of, me.loose) == terms::said(so(on)) by {
        assert(terms::word(on, written));
    }
    lemma_said_of(cuts, me, table, r, of, so);
}

pub(in crate::spl) proof fn lemma_word_part(
    cuts: Map<Text, Text>,
    me: Lowering,
    table: Table,
    r: Predicate,
    of: Asked,
    written: Text,
    word: Text,
)
    requires
        of.asks matches Asks::Word(t) && t@ == written,
        written != "TERM()"@,
        written != "CASE()"@,
        word == terms::unescaped(terms::unquoted(written)),
        words_said(me, cuts, table, r, word, false, Case::Ascii),
    ensures
        part_said(me, cuts, table, r, of),
{
    hide(terms::unescaped);
    hide(terms::unquoted);
    hide(terms::worded);
    reveal(words_said);
    let so = |on: On| words_hold(on, word, false, Case::Ascii);
    assert forall|on: On, w: World, at: Scope|
        me.fits(table, on, w, at) && heard_asked(
            cuts,
            on,
            w,
            of,
            me.loose,
        ) implies #[trigger] true_when(w, r, at, so(on)) by {
        assert(heard_words(cuts, on, w, word, Case::Ascii));
        assert(true_when(w, r, at, words_hold(on, word, false, Case::Ascii)));
    }
    assert forall|on: On| #[trigger] truth_at(on, of, me.loose) == terms::said(so(on)) by {
        assert(terms::word(on, written) == words_hold(on, word, false, Case::Ascii));
    }
    lemma_said_of(cuts, me, table, r, of, so);
}

/// The flag that was put back leaves the lowering reading as before.
pub(in crate::spl) proof fn lemma_restored(
    me: Lowering,
    read: Lowering,
    before: Lowering,
    inner: Lowering,
)
    requires
        me.negated == read.negated,
        read.negated == inner.negated,
        inner.negated == before.negated,
        me.loose == before.loose,
        forall|table: Table, on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) == read.fits(table, on, w, at),
        asks_alike(read, inner),
        forall|table: Table, on: On, w: World, at: Scope| #[trigger]
            inner.fits(table, on, w, at) == before.fits(table, on, w, at),
    ensures
        asks_alike(me, before),
{
    assert forall|table: Table, on: On, w: World, at: Scope| #[trigger]
        me.fits(table, on, w, at) == before.fits(table, on, w, at) by {
        assert(read.fits(table, on, w, at) == inner.fits(table, on, w, at));
        assert(inner.fits(table, on, w, at) == before.fits(table, on, w, at));
    }
}

/// The same where `NOT` turned the other flag and back.
pub(in crate::spl) proof fn lemma_turned_back(
    me: Lowering,
    read: Lowering,
    before: Lowering,
    inner: Lowering,
)
    requires
        inner.negated == !before.negated,
        read.negated == inner.negated,
        me.negated == !read.negated,
        me.loose == before.loose,
        forall|table: Table, on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) == read.fits(table, on, w, at),
        asks_alike(read, inner),
        forall|table: Table, on: On, w: World, at: Scope| #[trigger]
            inner.fits(table, on, w, at) == before.fits(table, on, w, at),
    ensures
        asks_alike(me, before),
{
    assert forall|table: Table, on: On, w: World, at: Scope| #[trigger]
        me.fits(table, on, w, at) == before.fits(table, on, w, at) by {
        assert(read.fits(table, on, w, at) == inner.fits(table, on, w, at));
        assert(inner.fits(table, on, w, at) == before.fits(table, on, w, at));
    }
}

} // verus!
