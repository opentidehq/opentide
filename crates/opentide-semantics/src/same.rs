//! What holds plans, predicates and terms reads the same in the canonical
//! form when each of those does: the readers of a list of them, or of one
//! with a name; and the macro that says so of a whole object.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alike::*;
#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::form::*;
use crate::json::Json;

/// Shows that an object of one kind reads the same in its canonical form:
/// which keys without a default it reads, which words, and what else it takes.
#[cfg(verus_keep_ghost)]
macro_rules! same {
    (
        $(#[$doc:meta])*
        $lemma:ident($r:ident, $q:ident, $j:ident) of [$($form:tt)*] => [$($again:tt)*],
        when [$($when:tt)*],
        keys [$($key:literal)*],
        words [$($word:ident)*],
        { $($extra:tt)* }
    ) => {
        verus! {

        $(#[$doc])*
        #[verifier::spinoff_prover]
        #[verifier::rlimit(20)]
        pub proof fn $lemma($r: Readers, $q: Readers, $j: Json)
            requires
                is_plain($j),
                agree($r, $q, below($j)),
                $($when)*,
                $($form)* is Some,
            ensures
                $($again)* == $($form)*,
        {
            $(
                reveal(free_1);
                reveal(free_2);
                reveal(free_3);
                reveal(free_4);
                reveal(free_5);
                reveal(free_6);
                reveal(free_7);
                reveal(free_8);
                lemma_free($j, $key@);
            )*
            $( lemma_words::<$word>(); )*
            lemma_simple();
            lemma_limits();
            lemma_name_lists();
            lemma_parts($r, $q, below($j));
            $($extra)*
        }

        }
    };
}
#[cfg(verus_keep_ghost)]
pub(crate) use same;

verus! {

/// Lists of plans, predicates and terms, one with a name, and one alone.
pub proof fn lemma_parts(r: Readers, q: Readers, deep: nat)
    requires
        agree(r, q, deep),
    ensures
        forall|v: Json|
            #![trigger boxed(q.plan, canonical(v))]
            fits_in(v, deep) && boxed(r.plan, v) is Some ==> boxed(q.plan, canonical(v)) == boxed(
                r.plan,
                v,
            ),
        forall|v: Json|
            #![trigger boxed(q.term, canonical(v))]
            fits_in(v, deep) && boxed(r.term, v) is Some ==> boxed(q.term, canonical(v)) == boxed(
                r.term,
                v,
            ),
        forall|v: Json|
            #![trigger boxed(q.predicate, canonical(v))]
            fits_in(v, deep) && boxed(r.predicate, v) is Some ==> boxed(q.predicate, canonical(v))
                == boxed(r.predicate, v),
        forall|v: Json|
            #![trigger all_of(canonical(v), q.plan)]
            fits_in(v, deep) && all_of(v, r.plan) is Some ==> all_of(canonical(v), q.plan)
                == all_of(v, r.plan),
        forall|v: Json|
            #![trigger all_of(canonical(v), q.term)]
            fits_in(v, deep) && all_of(v, r.term) is Some ==> all_of(canonical(v), q.term)
                == all_of(v, r.term),
        forall|v: Json|
            #![trigger all_of(canonical(v), q.predicate)]
            fits_in(v, deep) && all_of(v, r.predicate) is Some ==> all_of(canonical(v), q.predicate)
                == all_of(v, r.predicate),
        forall|v: Json|
            #![trigger pairs(canonical(v), q.term)]
            fits_in(v, deep) && pairs(v, r.term) is Some ==> pairs(canonical(v), q.term) == pairs(
                v,
                r.term,
            ),
        forall|v: Json|
            #![trigger cases(q, canonical(v))]
            fits_in(v, deep) && cases(r, v) is Some ==> cases(q, canonical(v)) == cases(r, v),
        forall|v: Json|
            #![trigger equals(q, canonical(v))]
            fits_in(v, deep) && equals(r, v) is Some ==> equals(q, canonical(v)) == equals(r, v),
        forall|v: Json|
            #![trigger rows(q, canonical(v))]
            fits_in(v, deep) && rows(r, v) is Some ==> rows(q, canonical(v)) == rows(r, v),
{
    lemma_lists(r.plan, q.plan, deep);
    lemma_lists(r.term, q.term, deep);
    lemma_lists(r.predicate, q.predicate, deep);
    assert forall|v: Json|
        #![trigger pairs(canonical(v), q.term)]
        fits_in(v, deep) && pairs(v, r.term) is Some implies pairs(canonical(v), q.term) == pairs(
        v,
        r.term,
    ) by {
        lemma_pairs(v, r.term, q.term, deep);
    }
    let case = |c: Json| two(c, r.predicate, r.term);
    let case_again = |c: Json| two(c, q.predicate, q.term);
    assert(carries(case, case_again, deep)) by {
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] case(v)) is Some implies case_again(
            canonical(v),
        ) == case(v) by {
            lemma_two(v, r.predicate, q.predicate, r.term, q.term, deep);
        }
    }
    let equal = |p: Json| two(p, r.term, r.term);
    let equal_again = |p: Json| two(p, q.term, q.term);
    assert(carries(equal, equal_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] equal(v)) is Some implies equal_again(canonical(v))
            == equal(v) by {
            lemma_two(v, r.term, q.term, r.term, q.term, deep);
        }
    }
    let row = |row: Json| all_of(row, r.term);
    let row_again = |row: Json| all_of(row, q.term);
    assert(carries(row, row_again, deep)) by {
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] row(v)) is Some implies row_again(
            canonical(v),
        ) == row(v) by {
            lemma_all(v, r.term, q.term, deep);
        }
    }
    assert forall|v: Json|
        #![trigger cases(q, canonical(v))]
        fits_in(v, deep) && cases(r, v) is Some implies cases(q, canonical(v)) == cases(r, v) by {
        lemma_all(v, case, case_again, deep);
    }
    assert forall|v: Json|
        #![trigger equals(q, canonical(v))]
        fits_in(v, deep) && equals(r, v) is Some implies equals(q, canonical(v)) == equals(
        r,
        v,
    ) by {
        lemma_all(v, equal, equal_again, deep);
    }
    assert forall|v: Json|
        #![trigger rows(q, canonical(v))]
        fits_in(v, deep) && rows(r, v) is Some implies rows(q, canonical(v)) == rows(r, v) by {
        lemma_all(v, row, row_again, deep);
    }
}

} // verus!
