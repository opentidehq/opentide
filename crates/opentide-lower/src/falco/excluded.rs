//! What a rule gives beside exceptions that are added to its condition: the rows of the
//! condition's plan that none of them must hold for.
use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::truth::Truth as Said;
use opentide_semantics::value::Record;
use vstd::prelude::*;

use super::host::out;
use super::meaning::{Asked, exception_text, may_added};
use super::sift::{lemma_one_filter, sifts};
use super::{
    Definitions, Exception, all_of_them, comes, comes_so, each_of, enough, exceptions_within, fits,
    of_added, speaks_of,
};
use crate::form::{Predicate, Value as _};
use crate::made::says;
use crate::told::exact::{
    comes_to, lemma_any_comes, lemma_not_comes, lemma_settle_comes, lemma_wider,
};
use crate::told::{lemma_each, one_of};

verus! {

/// Whether none of some exceptions of a rule is past a limit of depth, and together
/// they expand no more macros than the limit.
pub closed spec fn within_exceptions(d: Definitions, exceptions: Seq<&Exception>) -> bool {
    exceptions_within(d, all_of_them(exceptions), 0)
}

/// Whether an event may stay beside some exceptions that are added to a rule, or may not:
/// it may stay where each of them may fail to hold, and may go where one may hold.
pub closed spec fn passes(w: World, d: Definitions, exceptions: Seq<&Exception>) -> spec_fn(
    Record,
) -> spec_fn(bool) -> bool {
    |row: Record|
        |b: bool|
            {
                let q = Asked { env: w.env, own: w.module.tokenizers, rule: d, row };
                if b {
                    forall|i: int|
                        0 <= i < exceptions.len() ==> may_added(
                            q,
                            *#[trigger] exceptions[i],
                            false,
                            enough(),
                        )
                } else {
                    exists|i: int|
                        0 <= i < exceptions.len() && may_added(
                            q,
                            *#[trigger] exceptions[i],
                            true,
                            enough(),
                        )
                }
            }
}

/// Whether some rows are those of others that may stay beside the exceptions, in their
/// order. It stops only where the reading of the others does.
pub open spec fn sifted_by(
    r: Result<Table, Stop>,
    of: Result<Table, Stop>,
    w: World,
    d: Definitions,
    exceptions: Seq<&Exception>,
) -> bool {
    sifts(r, of, passes(w, d, exceptions))
}

/// What one of some parts may come to.
spec fn some_of(mays: Seq<spec_fn(bool) -> bool>) -> spec_fn(bool) -> bool {
    |b: bool|
        if b {
            exists|i: int| 0 <= i < mays.len() && (#[trigger] mays[i])(true)
        } else {
            forall|i: int| 0 <= i < mays.len() ==> (#[trigger] mays[i])(false)
        }
}

/// `not` of one of some parts comes to the other of what they may.
proof fn lemma_none_comes(
    w: World,
    q: means::Predicate,
    parts: Seq<means::Predicate>,
    at: Scope,
    mays: Seq<spec_fn(bool) -> bool>,
)
    requires
        parts.len() == mays.len(),
        q == means::Predicate::Any(parts) || (parts.len() == 1 && q == parts[0]),
        forall|i: int| 0 <= i < parts.len() ==> comes_to(w, #[trigger] parts[i], at, out(mays[i])),
    ensures
        comes_to(
            w,
            means::Predicate::Not(Box::new(means::Predicate::Settle(Box::new(q)))),
            at,
            out(|b: bool| some_of(mays)(!b)),
        ),
{
    let whole = some_of(mays);
    if q == means::Predicate::Any(parts) {
        let each = Seq::new(mays.len(), |i: int| out(mays[i]));
        assert forall|i: int| 0 <= i < parts.len() implies comes_to(
            w,
            #[trigger] parts[i],
            at,
            each[i],
        ) by {}
        lemma_any_comes(w, parts, at, each);
        assert forall|f| #[trigger] crate::told::exact::any_of(each)(f) implies out(whole)(f) by {
            let fates = choose|fates| #[trigger]
                crate::told::exact::drawn(each, fates) && f == crate::told::exact::joined_any(
                    fates,
                );
            let n = fates.len();
            let at_place = |i: int| fates[i];
            lemma_each(n, at_place);
            assert forall|i: int| 0 <= i < n implies (#[trigger] at_place(i)) is Ok by {
                assert(each[i](fates[i]));
            }
            let said = crate::told::exact::in_order(fates)->Ok_0;
            assert forall|i: int| 0 <= i < n implies mays[i](#[trigger] said[i] is True) by {
                assert(at_place(i) == Ok::<Said, Stop>(said[i]));
                assert(each[i](fates[i]));
            }
            reveal(opentide_semantics::truth::any);
            if exists|i: int| 0 <= i < n && said[i] is True {
                let i = choose|i: int| 0 <= i < n && said[i] is True;
                assert(said.contains(said[i]));
                assert(mays[i](true));
            } else {
                assert(!said.contains(Said::True));
                assert forall|i: int| 0 <= i < mays.len() implies (#[trigger] mays[i])(false) by {
                    assert(mays[i](said[i] is True));
                }
            }
        }
        lemma_wider(w, q, at, crate::told::exact::any_of(each), out(whole));
    } else {
        assert(comes_to(w, parts[0], at, out(mays[0])));
        assert forall|f| #[trigger] out(mays[0])(f) implies out(whole)(f) by {
            assert forall|i: int| 0 <= i < mays.len() implies #[trigger] mays[i] == mays[0] by {}
        }
        lemma_wider(w, q, at, out(mays[0]), out(whole));
    }
    let settled = means::Predicate::Settle(Box::new(q));
    lemma_settle_comes(w, q, at, out(whole));
    assert forall|f| #[trigger] crate::told::exact::settle_of(out(whole))(f) implies out(whole)(f)
        && (f matches Ok(t) && !(t is Unknown)) by {}
    lemma_wider(
        w,
        settled,
        at,
        crate::told::exact::settle_of(out(whole)),
        |f| out(whole)(f) && (f matches Ok(t) && !(t is Unknown)),
    );
    lemma_not_comes(w, settled, at, |f| out(whole)(f) && (f matches Ok(t) && !(t is Unknown)));
    lemma_wider(
        w,
        means::Predicate::Not(Box::new(settled)),
        at,
        crate::told::exact::not_of(|f| out(whole)(f) && (f matches Ok(t) && !(t is Unknown))),
        out(|b: bool| whole(!b)),
    );
}

/// One was made or not for each exception, and one that was not made says nothing.
pub(crate) proof fn lemma_one_each(
    made: Seq<Option<Predicate>>,
    exceptions: Seq<&Exception>,
    d: Definitions,
)
    requires
        each_of(made, exceptions, d),
    ensures
        made.len() == exceptions.len(),
        forall|i: int|
            0 <= i < made.len() && (#[trigger] made[i]) is None ==> exception_text(
                *exceptions[i],
            ) is Nothing,
{
}

/// **The rows of a condition's plan, under a filter for some exceptions of a rule, are
/// sifted from those it had, in their order**: a row may stay only where no exception must
/// hold for it, and may go only where one may.
///
/// `tests` are read as what `falco` made of the exceptions, `which` says of which, and
/// `q` is any of them, or the one there is.
pub(crate) proof fn theorem_excepted(
    w: World,
    p: means::Plan,
    r: means::Plan,
    at: Scope,
    d: Definitions,
    exceptions: Seq<&Exception>,
    made: Seq<Option<Predicate>>,
    q: means::Predicate,
    named: Seq<Predicate>,
    tests: Seq<Predicate>,
    which: Seq<int>,
)
    requires
        r matches means::Plan::Filter { input, condition } && *input == p && condition
            == means::Predicate::Not(Box::new(means::Predicate::Settle(Box::new(q)))),
        one_of(q, named),
        named.len() == which.len(),
        tests.len() == which.len(),
        which.len() > 0,
        forall|k: int, s: means::Predicate|
            #![trigger says(named[k].formal(), s)]
            0 <= k < which.len() && says(named[k].formal(), s) ==> says(tests[k].formal(), s),
        each_of(made, exceptions, d),
        forall|k: int|
            0 <= k < which.len() ==> 0 <= #[trigger] which[k] < made.len()
                && made[which[k]] is Some,
        forall|i: int|
            0 <= i < made.len() && (#[trigger] made[i]) is Some ==> exists|k: int|
                0 <= k < which.len() && which[k] == i,
        forall|k: int, s: means::Predicate|
            #![trigger says(tests[k].formal(), s)]
            0 <= k < which.len() && says(tests[k].formal(), s) ==> says(
                made[which[k]]->0.formal(),
                s,
            ),
        within_exceptions(d, exceptions),
    ensures
        sifted_by(table(w, r, at), table(w, p, at.part(0)), w, d, exceptions),
{
    let may = passes(w, d, exceptions);
    let condition = r->Filter_condition;
    let parts = if which.len() == 1 {
        seq![q]
    } else {
        q->Any_0
    };
    assert(parts.len() == which.len());
    assert forall|k: int| 0 <= k < which.len() implies says(
        named[k].formal(),
        #[trigger] parts[k],
    ) by {
        if which.len() == 1 {
            assert(says(named[0].formal(), q));
        }
    }
    assert forall|here: Scope| #[trigger] comes_to(w, condition, here, out(may(here.row))) by {
        let asked = Asked { env: w.env, own: w.module.tokenizers, rule: d, row: here.row };
        let mays = Seq::new(
            which.len(),
            |k: int| |b: bool| may_added(asked, *exceptions[which[k]], b, enough()),
        );
        assert(speaks_of(asked, w, here));
        assert(fits(enough(), 0));
        assert forall|k: int| 0 <= k < parts.len() implies comes_to(
            w,
            #[trigger] parts[k],
            here,
            out(mays[k]),
        ) by {
            let i = which[k];
            assert(says(named[k].formal(), parts[k]));
            assert(says(tests[k].formal(), parts[k]));
            assert(says(made[i]->0.formal(), parts[k]));
            let one = *exceptions[i];
            assert(made[i] is Some);
            assert(comes_so(made[i]->0, d, 0, of_added(one)));
            assert(comes(w, made[i]->0, here, |b: bool| of_added(one)(asked, enough(), b)));
            assert((|b: bool| of_added(one)(asked, enough(), b)) =~= (|b: bool|
                may_added(asked, one, b, enough())));
            assert(mays[k] =~= (|b: bool| may_added(asked, *exceptions[i], b, enough())));
        }
        lemma_none_comes(w, q, parts, here, mays);
        let ghost whole = |b: bool| some_of(mays)(!b);
        assert forall|f| #[trigger] out(whole)(f) implies out(may(here.row))(f) by {
            let t = f->Ok_0;
            if t is True {
                assert forall|i: int| 0 <= i < exceptions.len() implies may_added(
                    asked,
                    *#[trigger] exceptions[i],
                    false,
                    enough(),
                ) by {
                    if made[i] is Some {
                        let k = choose|k: int| 0 <= k < which.len() && which[k] == i;
                        assert(mays[k](false));
                    } else {
                        assert(exception_text(*exceptions[i]) is Nothing);
                    }
                }
            } else {
                let k = choose|k: int| 0 <= k < mays.len() && (#[trigger] mays[k])(true);
                let i = which[k];
                assert(may_added(asked, *exceptions[i], true, enough()));
            }
        }
        lemma_wider(w, condition, here, out(|b: bool| some_of(mays)(!b)), out(may(here.row)));
    }
    lemma_one_filter(w, r, at, may);
}

} // verus!
