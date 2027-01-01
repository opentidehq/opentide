//! What a predicate of a module comes to, where true or not is too little to
//! say: a bare `not`, which turns false to true and leaves unknown as it is, and
//! a box, which can stop its row or the run.
//!
//! `comes_to` says which outcomes a predicate may have, as a set. One outcome is
//! what most have (`only`); several is what a box leaves, whose answer may differ
//! by its place. `told`'s `tells` is the set of the outcomes that are a truth
//! value and true exactly when something holds (`settled`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Reply, Scope, Stop, Table, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{filter_is, saying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{all_rows, passing, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, reply, table, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{
    as_truth, lemma_arguments, lemma_open_pred, lemma_pred, nth_argument, nth_pred, nth_term,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::test;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any, not, settle};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFailure;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub use super::argument_gives;
#[cfg(verus_keep_ghost)]
use super::{alike, gives, lemma_each, tells, there};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed};

verus! {

/// The outcomes that a predicate may have.
pub type May = spec_fn(Fate<Truth>) -> bool;

/// This one alone.
pub open spec fn only(t: Truth) -> May {
    |f: Fate<Truth>| f == Ok::<Truth, Stop>(t)
}

/// A truth value, true exactly when this holds.
pub open spec fn settled(holds: bool) -> May {
    |f: Fate<Truth>| f matches Ok(t) && (t is True <==> holds)
}

/// Whether what a predicate gives is one of these outcomes, wherever in the
/// module it stands.
#[verifier::opaque]
pub open spec fn comes_to(w: World, p: means::Predicate, at: Scope, may: May) -> bool {
    forall|here: Scope| #[trigger] alike(here, at) ==> may(pred(w, p, here))
}

/// The same of a draft's predicate, if the definition reads it at all, which
/// `seal` checks.
pub open spec fn may_be(w: World, of: Predicate, at: Scope, may: May) -> bool {
    forall|p: means::Predicate| #[trigger] says(of.formal(), p) ==> comes_to(w, p, at, may)
}

/// `tells` is one of these sets.
pub proof fn lemma_settled(w: World, p: means::Predicate, at: Scope, holds: bool)
    ensures
        tells(w, p, at, holds) <==> comes_to(w, p, at, settled(holds)),
{
    reveal(tells);
    reveal(comes_to);
    let may = settled(holds);
    if tells(w, p, at, holds) {
        assert forall|here: Scope| #[trigger] alike(here, at) implies may(pred(w, p, here)) by {}
    }
    if comes_to(w, p, at, may) {
        assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(
            t,
        ) && (t is True <==> holds)) by {
            assert(may(pred(w, p, here)));
        }
    }
}

/// What may be less may be more.
pub proof fn lemma_wider(w: World, p: means::Predicate, at: Scope, may: May, more: May)
    requires
        comes_to(w, p, at, may),
        forall|f: Fate<Truth>| #[trigger] may(f) ==> more(f),
    ensures
        comes_to(w, p, at, more),
{
    reveal(comes_to);
    assert forall|here: Scope| #[trigger] alike(here, at) implies more(pred(w, p, here)) by {
        assert(may(pred(w, p, here)));
    }
}

/// Where a draft is, and how it was written, changes nothing of what it may be.
pub proof fn lemma_dressed_may(w: World, of: Predicate, from: Predicate, at: Scope, may: May)
    requires
        dressed(of.formal(), from.formal()),
        may_be(w, from, at, may),
    ensures
        may_be(w, of, at, may),
{
    assert forall|p: means::Predicate| #[trigger] says(of.formal(), p) implies comes_to(
        w,
        p,
        at,
        may,
    ) by {
        lemma_dressed(of.formal(), from.formal(), p);
    }
}

/// One outcome tells what it is.
pub proof fn lemma_only_tells(w: World, p: means::Predicate, at: Scope, t: Truth)
    requires
        comes_to(w, p, at, only(t)),
    ensures
        tells(w, p, at, t is True),
{
    lemma_wider(w, p, at, only(t), settled(t is True));
    lemma_settled(w, p, at, t is True);
}

/// The truth values of some parts, or the first stop among them.
pub open spec fn in_order(fates: Seq<Fate<Truth>>) -> Fate<Seq<Truth>> {
    each(fates.len(), |i: int| fates[i])
}

/// Whether each part has an outcome that it may have.
pub open spec fn drawn(may: Seq<May>, fates: Seq<Fate<Truth>>) -> bool {
    &&& fates.len() == may.len()
    &&& forall|i: int| 0 <= i < may.len() ==> may[i](#[trigger] fates[i])
}

/// What `all` of these comes to.
pub open spec fn joined_all(fates: Seq<Fate<Truth>>) -> Fate<Truth> {
    match in_order(fates) {
        Ok(said) => Ok(all(said)),
        Err(stop) => Err(stop),
    }
}

/// What `any` of these comes to.
pub open spec fn joined_any(fates: Seq<Fate<Truth>>) -> Fate<Truth> {
    match in_order(fates) {
        Ok(said) => Ok(any(said)),
        Err(stop) => Err(stop),
    }
}

/// `all` of parts that may be these.
pub open spec fn all_of(may: Seq<May>) -> May {
    |f: Fate<Truth>|
        exists|fates: Seq<Fate<Truth>>| #[trigger] drawn(may, fates) && f == joined_all(fates)
}

/// `any` of parts that may be these.
pub open spec fn any_of(may: Seq<May>) -> May {
    |f: Fate<Truth>|
        exists|fates: Seq<Fate<Truth>>| #[trigger] drawn(may, fates) && f == joined_any(fates)
}

/// What the parts of a connective give, one by one.
spec fn heard_of(w: World, ps: Seq<means::Predicate>, here: Scope) -> Seq<Fate<Truth>> {
    Seq::new(ps.len(), nth_pred(w, ps, here))
}

/// Each is an outcome that its part may have.
proof fn lemma_heard_of(w: World, ps: Seq<means::Predicate>, at: Scope, here: Scope, may: Seq<May>)
    requires
        alike(here, at),
        ps.len() == may.len(),
        forall|i: int| 0 <= i < ps.len() ==> comes_to(w, #[trigger] ps[i], at, may[i]),
    ensures
        drawn(may, heard_of(w, ps, here)),
        in_order(heard_of(w, ps, here)) == each(ps.len(), nth_pred(w, ps, here)),
{
    reveal(comes_to);
    let fates = heard_of(w, ps, here);
    assert forall|i: int| 0 <= i < may.len() implies may[i](#[trigger] fates[i]) by {
        assert(comes_to(w, ps[i], at, may[i]));
        assert(alike(here.part(i as nat), at));
    }
    each_same(ps.len(), |i: int| fates[i], nth_pred(w, ps, here));
}

/// `all` comes to what its parts join to.
pub proof fn lemma_all_comes(w: World, ps: Seq<means::Predicate>, at: Scope, may: Seq<May>)
    requires
        ps.len() == may.len(),
        forall|i: int| 0 <= i < ps.len() ==> comes_to(w, #[trigger] ps[i], at, may[i]),
    ensures
        comes_to(w, means::Predicate::All(ps), at, all_of(may)),
{
    let p = means::Predicate::All(ps);
    assert forall|here: Scope| #[trigger] alike(here, at) implies all_of(may)(pred(w, p, here)) by {
        lemma_pred(w, p, here);
        lemma_heard_of(w, ps, at, here, may);
        assert(pred(w, p, here) == joined_all(heard_of(w, ps, here)));
    }
    reveal(comes_to);
}

/// `any` comes to what its parts join to.
pub proof fn lemma_any_comes(w: World, ps: Seq<means::Predicate>, at: Scope, may: Seq<May>)
    requires
        ps.len() == may.len(),
        forall|i: int| 0 <= i < ps.len() ==> comes_to(w, #[trigger] ps[i], at, may[i]),
    ensures
        comes_to(w, means::Predicate::Any(ps), at, any_of(may)),
{
    let p = means::Predicate::Any(ps);
    assert forall|here: Scope| #[trigger] alike(here, at) implies any_of(may)(pred(w, p, here)) by {
        lemma_pred(w, p, here);
        lemma_heard_of(w, ps, at, here, may);
        assert(pred(w, p, here) == joined_any(heard_of(w, ps, here)));
    }
    reveal(comes_to);
}

/// Each of these alone.
pub open spec fn onlys(ts: Seq<Truth>) -> Seq<May> {
    ts.map_values(|t: Truth| only(t))
}

/// Parts of one outcome each give those, and none stops.
proof fn lemma_drawn_only(ts: Seq<Truth>, fates: Seq<Fate<Truth>>)
    requires
        drawn(onlys(ts), fates),
    ensures
        in_order(fates) == Ok::<Seq<Truth>, Stop>(ts),
{
    let f = |i: int| fates[i];
    assert forall|i: int| 0 <= i < ts.len() implies #[trigger] f(i) == Ok::<Truth, Stop>(ts[i]) by {
        assert(onlys(ts)[i](fates[i]));
    }
    lemma_each(ts.len(), f);
    if let Ok(of) = each(ts.len(), f) {
        assert forall|i: int| 0 <= i < ts.len() implies of[i] == ts[i] by {
            assert(f(i) == Ok::<Truth, Stop>(of[i]));
        }
        assert(of =~= ts);
    }
}

/// `all` of parts of one outcome each has one.
pub proof fn lemma_all_only(w: World, ps: Seq<means::Predicate>, at: Scope, ts: Seq<Truth>)
    requires
        ps.len() == ts.len(),
        forall|i: int| 0 <= i < ps.len() ==> comes_to(w, #[trigger] ps[i], at, only(ts[i])),
    ensures
        comes_to(w, means::Predicate::All(ps), at, only(all(ts))),
{
    let may = onlys(ts);
    lemma_all_comes(w, ps, at, may);
    assert forall|f: Fate<Truth>| #[trigger] all_of(may)(f) implies only(all(ts))(f) by {
        let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
            drawn(may, fates) && f == joined_all(fates);
        lemma_drawn_only(ts, fates);
    }
    lemma_wider(w, means::Predicate::All(ps), at, all_of(may), only(all(ts)));
}

/// `any` of parts of one outcome each has one.
pub proof fn lemma_any_only(w: World, ps: Seq<means::Predicate>, at: Scope, ts: Seq<Truth>)
    requires
        ps.len() == ts.len(),
        forall|i: int| 0 <= i < ps.len() ==> comes_to(w, #[trigger] ps[i], at, only(ts[i])),
    ensures
        comes_to(w, means::Predicate::Any(ps), at, only(any(ts))),
{
    let may = onlys(ts);
    lemma_any_comes(w, ps, at, may);
    assert forall|f: Fate<Truth>| #[trigger] any_of(may)(f) implies only(any(ts))(f) by {
        let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
            drawn(may, fates) && f == joined_any(fates);
        lemma_drawn_only(ts, fates);
    }
    lemma_wider(w, means::Predicate::Any(ps), at, any_of(may), only(any(ts)));
}

/// An outcome with its truth value turned; a stop stays.
pub open spec fn turned(f: Fate<Truth>) -> Fate<Truth> {
    match f {
        Ok(t) => Ok(not(t)),
        Err(stop) => Err(stop),
    }
}

/// An outcome whose unknown is false; a stop stays.
pub open spec fn decided(f: Fate<Truth>) -> Fate<Truth> {
    match f {
        Ok(t) => Ok(settle(t)),
        Err(stop) => Err(stop),
    }
}

/// The outcomes that are one of these, turned.
pub open spec fn not_of(may: May) -> May {
    |f: Fate<Truth>| exists|g: Fate<Truth>| #[trigger] may(g) && f == turned(g)
}

/// The outcomes that are one of these, decided.
pub open spec fn settle_of(may: May) -> May {
    |f: Fate<Truth>| exists|g: Fate<Truth>| #[trigger] may(g) && f == decided(g)
}

/// A bare `not` turns what its part comes to.
pub proof fn lemma_not_comes(w: World, p: means::Predicate, at: Scope, may: May)
    requires
        comes_to(w, p, at, may),
    ensures
        comes_to(w, means::Predicate::Not(Box::new(p)), at, not_of(may)),
{
    reveal(comes_to);
    let q = means::Predicate::Not(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies not_of(may)(pred(w, q, here)) by {
        lemma_pred(w, q, here);
        assert(may(pred(w, p, here)));
    }
}

/// `settle` decides what its part comes to.
pub proof fn lemma_settle_comes(w: World, p: means::Predicate, at: Scope, may: May)
    requires
        comes_to(w, p, at, may),
    ensures
        comes_to(w, means::Predicate::Settle(Box::new(p)), at, settle_of(may)),
{
    reveal(comes_to);
    let q = means::Predicate::Settle(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies settle_of(may)(
        pred(w, q, here),
    ) by {
        lemma_pred(w, q, here);
        assert(may(pred(w, p, here)));
    }
}

/// A bare `not` of one outcome is one.
pub proof fn lemma_not_only(w: World, p: means::Predicate, at: Scope, t: Truth)
    requires
        comes_to(w, p, at, only(t)),
    ensures
        comes_to(w, means::Predicate::Not(Box::new(p)), at, only(not(t))),
{
    lemma_not_comes(w, p, at, only(t));
    lemma_wider(w, means::Predicate::Not(Box::new(p)), at, not_of(only(t)), only(not(t)));
}

/// `settle` of one outcome is one.
pub proof fn lemma_settle_only(w: World, p: means::Predicate, at: Scope, t: Truth)
    requires
        comes_to(w, p, at, only(t)),
    ensures
        comes_to(w, means::Predicate::Settle(Box::new(p)), at, only(settle(t))),
{
    lemma_settle_comes(w, p, at, only(t));
    lemma_wider(w, means::Predicate::Settle(Box::new(p)), at, settle_of(only(t)), only(settle(t)));
}

/// `settle` of a predicate that tells whether something holds is exactly that
/// truth value: never unknown and never a stop.
pub proof fn lemma_settle_exact(w: World, p: means::Predicate, at: Scope, holds: bool)
    requires
        tells(w, p, at, holds),
    ensures
        comes_to(w, means::Predicate::Settle(Box::new(p)), at, only(as_known(holds))),
{
    lemma_settled(w, p, at, holds);
    lemma_settle_comes(w, p, at, settled(holds));
    let q = means::Predicate::Settle(Box::new(p));
    assert forall|f: Fate<Truth>| #[trigger] settle_of(settled(holds))(f) implies only(
        as_known(holds),
    )(f) by {
        let g = choose|g: Fate<Truth>| #[trigger] settled(holds)(g) && f == decided(g);
    }
    lemma_wider(w, q, at, settle_of(settled(holds)), only(as_known(holds)));
}

/// Which of `n` candidates an environment takes for an open value: the first
/// where it names none of them.
pub open spec fn picked(e: Env, id: Text, n: nat) -> int {
    let nth = (e.opened)(id).nth;
    if nth < n {
        nth as int
    } else {
        0
    }
}

/// An open predicate comes to what the candidate that is taken comes to.
pub proof fn lemma_open_comes(
    w: World,
    open: means::Open<means::Predicate>,
    at: Scope,
    may: Seq<May>,
)
    requires
        may.len() > 0,
        open.candidates matches Some(of) && of.len() == may.len() && forall|i: int|
            0 <= i < of.len() ==> comes_to(w, #[trigger] of[i], at, may[i]),
    ensures
        comes_to(w, means::Predicate::Open(open), at, may[picked(w.env, open.id, may.len())]),
{
    reveal(comes_to);
    let of = open.candidates->0;
    let nth = picked(w.env, open.id, may.len());
    assert forall|here: Scope| #[trigger] alike(here, at) implies may[nth](
        pred(w, means::Predicate::Open(open), here),
    ) by {
        lemma_open_pred(w, open, here);
        assert(comes_to(w, of[nth], at, may[nth]));
    }
}

/// An open predicate with no candidates comes to the truth value it is given.
pub proof fn lemma_unlisted_comes(w: World, open: means::Open<means::Predicate>, at: Scope)
    requires
        open.candidates is None,
    ensures
        comes_to(
            w,
            means::Predicate::Open(open),
            at,
            only(as_truth((w.env.opened)(open.id).value)),
        ),
{
    reveal(comes_to);
    broadcast use lemma_open_pred;

}

/// A literal comes to itself.
pub proof fn lemma_literal_comes(w: World, t: Truth, at: Scope)
    ensures
        comes_to(w, means::Predicate::Lit(t), at, only(t)),
{
    reveal(comes_to);
    assert forall|here: Scope| #[trigger] alike(here, at) implies only(t)(
        pred(w, means::Predicate::Lit(t), here),
    ) by {
        lemma_pred(w, means::Predicate::Lit(t), here);
    }
}

/// `true` or `false`.
pub open spec fn as_known(holds: bool) -> Truth {
    if holds {
        Truth::True
    } else {
        Truth::False
    }
}

/// `present` is never unknown.
pub proof fn lemma_present_comes(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        comes_to(
            w,
            means::Predicate::Present(x, means::Choice::Set(false)),
            at,
            only(as_known(there(v))),
        ),
{
    reveal(comes_to);
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(false));
    assert forall|here: Scope| #[trigger] alike(here, at) implies only(as_known(there(v)))(
        pred(w, p, here),
    ) by {
        lemma_pred(w, p, here);
    }
}

/// `truth` of a value comes to the truth value it stands for.
pub proof fn lemma_truth_comes(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        comes_to(w, means::Predicate::Truth(x), at, only(as_truth(one(v)))),
{
    reveal(comes_to);
    reveal(gives);
    let p = means::Predicate::Truth(x);
    assert forall|here: Scope| #[trigger] alike(here, at) implies only(as_truth(one(v)))(
        pred(w, p, here),
    ) by {
        lemma_pred(w, p, here);
    }
}

/// What the truth of a box comes to when it is asked this.
pub open spec fn answered(e: Env, ask: Ask) -> Fate<Truth> {
    match reply(e, ask) {
        Reply::Gives(v) => Ok(as_truth(one(v))),
        Reply::Fails(OnFailure::Missing) => Ok(Truth::Unknown),
        Reply::Fails(OnFailure::Drop) => Err(Stop::Row),
        Reply::Fails(OnFailure::Fail) => Err(Stop::Run),
    }
}

/// What the environment answers for a box and the values of its arguments, at
/// one place or another.
pub open spec fn some_answer(e: Env, call: means::Opaque, args: Seq<Value>) -> May {
    |f: Fate<Truth>| exists|ask: Ask| #[trigger] asked(ask, call, args) && f == answered(e, ask)
}

/// Whether a box is asked this of its arguments, and has no inputs.
pub open spec fn asked(ask: Ask, call: means::Opaque, args: Seq<Value>) -> bool {
    ask.call == call && ask.args == args && ask.inputs == Seq::<Table>::empty()
}

/// The truth of a box is one of the answers the environment has for it.
pub proof fn lemma_box_comes(w: World, call: means::Opaque, at: Scope, args: Seq<Value>)
    requires
        call.args.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> argument_gives(w, #[trigger] call.args[i], at, args[i]),
    ensures
        comes_to(
            w,
            means::Predicate::Truth(means::Term::Opaque(call)),
            at,
            some_answer(w.env, call, args),
        ),
{
    let x = means::Term::Opaque(call);
    let p = means::Predicate::Truth(x);
    assert forall|here: Scope| #[trigger] alike(here, at) implies some_answer(w.env, call, args)(
        pred(w, p, here),
    ) by {
        lemma_pred(w, p, here);
        let f = nth_argument(w, call.args, here);
        lemma_arguments(w, call.args, here);
        lemma_each(args.len(), f);
        assert forall|i: int| 0 <= i < args.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
            args[i],
        ) by {
            assert(argument_gives(w, call.args[i], at, args[i]));
            assert(alike(here.part(i as nat), at));
            reveal(gives);
        }
        if let Ok(of) = each(args.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == args[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= args);
        }
        reveal(term);
        let ask = Ask { call, args, inputs: Seq::empty(), site: here.site };
        assert(asked(ask, call, args));
        assert(pred(w, p, here) == answered(w.env, ask)) by {
            reveal(reply);
        }
    }
    reveal(comes_to);
}

/// A test of any options comes to what the definition says of the values.
pub proof fn lemma_test_comes(w: World, p: means::Test, at: Scope, v: Value, values: Seq<Value>)
    requires
        gives(w, p.test, at, v),
        p.values.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> gives(w, #[trigger] p.values[i], at, values[i]),
    ensures
        comes_to(
            w,
            means::Predicate::Test(p),
            at,
            only(test(w.env, w.module.tokenizers, p, v, values)),
        ),
{
    reveal(gives);
    let q = means::Predicate::Test(p);
    let t = test(w.env, w.module.tokenizers, p, v, values);
    assert forall|here: Scope| #[trigger] alike(here, at) implies only(t)(pred(w, q, here)) by {
        lemma_pred(w, q, here);
        assert(alike(here.part(0), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
            values[i],
        ) by {
            assert(gives(w, p.values[i], at, values[i]));
            assert(alike(here.part(1).part(i as nat), at));
        }
        if let Ok(of) = each(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= values);
        }
    }
    reveal(comes_to);
}

/// What a filter gives when its predicate comes to these, row by row: "the rows
/// whose predicate is true". A row whose predicate drops it goes, and any other
/// stop is the filter's.
pub open spec fn sifted(rows: Table, said: Seq<Fate<Truth>>) -> Fate<Table>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok(Seq::empty())
    } else {
        match sifted(rows.drop_last(), said.drop_last()) {
            Err(stop) => Err(stop),
            Ok(done) => match said.last() {
                Ok(Truth::True) => Ok(done.push(rows.last())),
                Ok(_) | Err(Stop::Row) => Ok(done),
                Err(stop) => Err(stop),
            },
        }
    }
}

/// Where the predicate of each row says whether a test keeps it, the rows that are left are
/// those that the test keeps.
pub proof fn lemma_sifted_filter(
    rows: Table,
    said: Seq<Fate<Truth>>,
    keeps: spec_fn(opentide_semantics::env::Tuple) -> bool,
)
    requires
        said.len() == rows.len(),
        forall|k: int| 0 <= k < rows.len() ==> settled(keeps(#[trigger] rows[k]))(said[k]),
    ensures
        sifted(rows, said) == Ok::<Table, Stop>(rows.filter(keeps)),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let (rest, before) = (rows.drop_last(), said.drop_last());
        assert forall|k: int| 0 <= k < rest.len() implies settled(keeps(#[trigger] rest[k]))(
            before[k],
        ) by {
            assert(rest[k] == rows[k]);
        }
        lemma_sifted_filter(rest, before, keeps);
        assert(settled(keeps(rows[rows.len() - 1]))(said[rows.len() - 1]));
    } else {
        assert(rows.filter(keeps) =~= Seq::empty());
    }
}

/// Whether the predicate of each row comes to what it may for that row.
pub open spec fn said_of(rows: Table, may: spec_fn(Record) -> May, said: Seq<Fate<Truth>>) -> bool {
    &&& said.len() == rows.len()
    &&& forall|k: int| 0 <= k < rows.len() ==> may(rows[k].row)(#[trigger] said[k])
}

/// What a predicate gives for each row of a filter's input.
pub open spec fn heard(w: World, p: means::Predicate, at: Scope, rows: Table) -> Seq<Fate<Truth>> {
    Seq::new(rows.len(), |k: int| pred(w, p, at.on(k as nat, rows[k].row)))
}

/// A filter sifts the rows of its input by what its predicate comes to.
pub proof fn lemma_filter_comes(w: World, p: means::Plan, at: Scope, may: spec_fn(Record) -> May)
    requires
        p matches means::Plan::Filter { condition, .. } && forall|here: Scope| #[trigger]
            comes_to(w, condition, here, may(here.row)),
    ensures
        p matches means::Plan::Filter { input, condition } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => {
                let said = heard(w, condition, at.part(9), rows);
                said_of(rows, may, said) && table(w, p, at) == sifted(rows, said)
            },
        },
{
    if let means::Plan::Filter { input, condition } = p {
        let of = table(w, *input, at.part(0))->Ok_0;
        let each = |k: int| may(of[k].row);
        assert forall|k: int| 0 <= k < of.len() implies comes_to(
            w,
            condition,
            at.part(9).on(k as nat, (#[trigger] of[k]).row),
            each(k),
        ) by {
            let here = at.part(9).on(k as nat, of[k].row);
            assert(comes_to(w, condition, here, may(here.row)));
        }
        lemma_filter_comes_on(w, p, at, each);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let said = heard(w, condition, at.part(9), rows);
            assert forall|k: int| 0 <= k < rows.len() implies may(rows[k].row)(
                #[trigger] said[k],
            ) by {
                assert(each(k)(said[k]));
            }
        }
    }
}

/// The same of what the predicate may come to on each row that the input has, by its
/// number.
pub proof fn lemma_filter_comes_on(w: World, p: means::Plan, at: Scope, may: spec_fn(int) -> May)
    requires
        p matches means::Plan::Filter { input, condition } && (table(
            w,
            *input,
            at.part(0),
        ) matches Ok(rows) ==> forall|k: int|
            0 <= k < rows.len() ==> comes_to(
                w,
                condition,
                at.part(9).on(k as nat, (#[trigger] rows[k]).row),
                may(k),
            )),
    ensures
        p matches means::Plan::Filter { input, condition } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => {
                let said = heard(w, condition, at.part(9), rows);
                &&& said.len() == rows.len()
                &&& forall|k: int| 0 <= k < rows.len() ==> may(k)(#[trigger] said[k])
                &&& table(w, p, at) == sifted(rows, said)
            },
        },
{
    filter_is(w, p, at);
    if let means::Plan::Filter { input, condition } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let said = heard(w, condition, at.part(9), rows);
            assert forall|k: int| 0 <= k < rows.len() implies may(k)(#[trigger] said[k]) by {
                let here = at.part(9).on(k as nat, rows[k].row);
                assert(rows[k].row == here.row);
                assert(comes_to(w, condition, here, may(k)));
                reveal(comes_to);
                assert(alike(here, here));
            }
            let (all, says) = (all_rows(rows), saying(w, condition));
            let f = |k: int|
                match says(at.part(9).on(all[k] as nat, rows[all[k]].row)) {
                    Ok(Truth::True) => Ok(seq![all[k]]),
                    Ok(_) => Ok(Seq::empty()),
                    Err(stop) => Err(stop),
                };
            assert(passing(says, rows, all, at.part(9)) == each_row(rows.len(), f));
            lemma_sifted(rows, said, f, rows.len());
            assert(rows.take(rows.len() as int) =~= rows);
            assert(said.take(rows.len() as int) =~= said);
            reveal(opentide_semantics::nodes::filter);
        }
    }
}

/// The numbers of the rows that pass give those rows.
proof fn lemma_sifted(
    rows: Table,
    said: Seq<Fate<Truth>>,
    f: spec_fn(int) -> Fate<Seq<int>>,
    n: nat,
)
    requires
        n <= rows.len(),
        said.len() == rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> #[trigger] f(k) == match said[k] {
                Ok(Truth::True) => Ok(seq![k]),
                Ok(_) => Ok(Seq::empty()),
                Err(stop) => Err(stop),
            },
    ensures
        sifted(rows.take(n as int), said.take(n as int)) == match each_row(n, f) {
            Ok(of) => Ok(those(rows, of)),
            Err(stop) => Err(stop),
        },
    decreases n,
{
    if n == 0 {
        assert(those(rows, Seq::empty()) =~= Seq::empty());
    } else {
        let k = n - 1;
        lemma_sifted(rows, said, f, k as nat);
        assert(rows.take(n as int).drop_last() =~= rows.take(k));
        assert(said.take(n as int).drop_last() =~= said.take(k));
        assert(f(k) == f(n - 1));
        if let Ok(done) = each_row(k as nat, f) {
            assert(those(rows, done + seq![k]) =~= those(rows, done).push(rows[k]));
            assert(done + Seq::<int>::empty() =~= done);
        }
    }
}

} // verus!
