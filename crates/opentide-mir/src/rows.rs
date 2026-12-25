//! The rows that each of several parts gives, one after the other, against
//! what the definition gives for all of them. A part that stops with "the row
//! goes" leaves its rows out.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::scope::{Here, Scope};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::lines_of;

verus! {

/// Whether this is what the first `n` parts give together.
pub open(crate) spec fn rows_give<T>(
    w: Here,
    at: Scope,
    of: Family<Seq<T>>,
    n: nat,
    r: Result<Seq<T>, Ended>,
) -> bool {
    forall|f: World, s: Sees|
        is_here(w, at, f, s) ==> agrees(w, r, #[trigger] each_row(n, of(f, s)))
}

/// Some rows, to the definition.
pub open(crate) spec fn to_table(r: Result<Vec<Line>, Ended>) -> Result<Table, Ended> {
    match r {
        Ok(of) => Ok(lines_of(of@)),
        Err(why) => Err(why),
    }
}

/// No part gives no rows.
pub(crate) proof fn lemma_no_rows<T>(w: Here, at: Scope, of: Family<Seq<T>>)
    ensures
        rows_give(w, at, of, 0, Ok(Seq::empty())),
{
}

/// Where the first parts stop, all of them do.
pub(crate) proof fn lemma_rows_stop<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, k: nat)
    requires
        k <= n,
        each_row(k, f) is Err,
    ensures
        each_row(n, f) == each_row(k, f),
    decreases n,
{
    if k < n {
        lemma_rows_stop((n - 1) as nat, f, k);
    }
}

/// One part more gives its rows more.
pub(crate) proof fn lemma_more_rows<T>(
    w: Here,
    at: Scope,
    of: Family<Seq<T>>,
    i: nat,
    n: nat,
    found: Seq<T>,
    made: Result<Seq<T>, Ended>,
)
    requires
        i < n,
        rows_give(w, at, of, i, Ok(found)),
        gives(w, at, of, i as int, made),
    ensures
        match made {
            Ok(more) => rows_give(w, at, of, i + 1, Ok(found + more)),
            Err(Ended::Row) => rows_give(w, at, of, i + 1, Ok(found)),
            Err(why) => rows_give(w, at, of, n, Err(why)),
        },
{
    let r = match made {
        Ok(more) => Ok::<Seq<T>, Ended>(found + more),
        Err(Ended::Row) => Ok(found),
        Err(why) => Err(why),
    };
    let m = if r is Ok {
        i + 1
    } else {
        n
    };
    assert forall|f: World, s: Sees| is_here(w, at, f, s) implies agrees(
        w,
        r,
        #[trigger] each_row(m, of(f, s)),
    ) by {
        assert(agrees(w, Ok(found), each_row(i, of(f, s))));
        assert(agrees(w, made, of(f, s)(i as int)));
        if r is Err && !(r->Err_0 is Lacks) {
            assert(of(f, s)(i as int) is Err && of(f, s)(i as int) != Err::<Seq<T>, Stop>(
                Stop::Row,
            ));
            assert(each_row(i + 1, of(f, s)) is Err);
            lemma_rows_stop(n, of(f, s), i + 1);
        }
    }
}

} // verus!

/// Puts what one part gives behind the rows of those before it.
#[verus_spec(r =>
    with
        Ghost(w): Ghost<Here<'_>>,
        Ghost(at): Ghost<Scope<'_>>,
        Ghost(of): Ghost<Family<Table>>,
        Ghost(i): Ghost<nat>,
        Ghost(n): Ghost<nat>,
    requires
        i < n,
        rows_give(w, at, of, i, Ok(lines_of(old(out)@))),
        gives(w, at, of, i as int, to_table(made)),
    ensures
        match r {
            Ok(()) => rows_give(w, at, of, i + 1, Ok(lines_of(final(out)@))),
            Err(why) => rows_give(w, at, of, n, Err(why)),
        },
)]
pub(crate) fn add_rows(out: &mut Vec<Line>, made: Result<Vec<Line>, Ended>) -> Result<(), Ended> {
    proof! { lemma_more_rows(w, at, of, i, n, lines_of(out@), to_table(made)); }
    match made {
        Ok(mut more) => {
            proof! { assert(lines_of(out@ + more@) =~= lines_of(out@) + lines_of(more@)); }
            out.append(&mut more);
            Ok(())
        }
        Err(Ended::Row) => Ok(()),
        Err(why) => Err(why),
    }
}
