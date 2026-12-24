//! An open value as the definition lists it: its `id`, and how many candidates
//! it has.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Opens, open_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;

#[cfg(verus_keep_ghost)]
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::view::*;

/// An open value: "one of several, and nobody says which".
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Opened<'a> {
    /// "Open values with the same `id` share one answer."
    pub id: &'a String,
    /// How many candidates it has; `None` for any value.
    pub many: Option<usize>,
}

verus! {

/// What it is to the definition.
pub open spec fn one_opened(of: Opened<'_>) -> (Seq<char>, Option<nat>) {
    (
        of.id@,
        match of.many {
            Some(n) => Some(n as nat),
            None => None,
        },
    )
}

/// What they are.
pub open spec fn opened(of: Seq<Opened<'_>>) -> Opens {
    of.map_values(|o: Opened<'_>| one_opened(o))
}

/// An open value as its `id` and its length.
pub open spec fn own_of<T>(open: Open<T>) -> (Seq<char>, Option<nat>) {
    (
        open.id@,
        match open.candidates {
            Some(of) => Some(of@.len()),
            None => None,
        },
    )
}

/// The one that may stand for an option.
#[verifier::opaque]
pub open spec fn own_in<T>(c: Choice<T>) -> Opens {
    match c {
        Choice::Set(_) => Seq::empty(),
        Choice::Open(open) => seq![own_of(open)],
    }
}

/// The same for an option that may be left out.
pub open spec fn own_if<T>(c: Option<Choice<T>>) -> Opens {
    match c {
        Some(c) => own_in(c),
        None => Seq::empty(),
    }
}

/// An option holds the same open value to the definition.
pub broadcast proof fn lemma_chosen<T>(c: Choice<T>)
    ensures
        #[trigger] open_in(chosen(c)) == own_in(c),
{
    reveal(open_in);
    reveal(own_in);
}

/// The same for the options whose values are not the definition's own.
pub proof fn lemma_views()
    ensures
        forall|c: Choice<Value>| #[trigger] open_in(amount_of(c)) == own_in(c),
        forall|c: Choice<i64>| #[trigger] open_in(span_of(c)) == own_in(c),
        forall|c: Choice<u64>| #[trigger] open_in(limit_of(c)) == own_in(c),
        forall|c: Choice<Vec<OrderKey>>| #[trigger] open_in(ordering_of(c)) == own_in(c),
        forall|c: Choice<String>| #[trigger] open_in(option_of(c)) == own_in(c),
{
    reveal(open_in);
    reveal(own_in);
    assert forall|c: Choice<Value>| #[trigger] open_in(amount_of(c)) == own_in(c) by {
        if let Choice::Open(o) = c {
            assert(open_amount_of(o).id == o.id@);
        }
    }
    assert forall|c: Choice<i64>| #[trigger] open_in(span_of(c)) == own_in(c) by {
        if let Choice::Open(o) = c {
            assert(open_span_of(o).id == o.id@);
        }
    }
    assert forall|c: Choice<u64>| #[trigger] open_in(limit_of(c)) == own_in(c) by {
        if let Choice::Open(o) = c {
            assert(open_limit_of(o).id == o.id@);
        }
    }
    assert forall|c: Choice<Vec<OrderKey>>| #[trigger] open_in(ordering_of(c)) == own_in(c) by {
        if let Choice::Open(o) = c {
            assert(open_ordering_of(o).id == o.id@);
        }
    }
    assert forall|c: Choice<String>| #[trigger] open_in(option_of(c)) == own_in(c) by {
        if let Choice::Open(o) = c {
            assert(open_option_of(o).id == o.id@);
        }
    }
}

/// Those of the first of several.
pub open spec fn first(of: Seq<Opens>, n: int) -> Opens {
    of.take(n).flatten()
}

/// Of none, none; and of all, all.
pub proof fn lemma_none(of: Seq<Opens>)
    ensures
        first(of, 0) == Seq::<(Seq<char>, Option<nat>)>::empty(),
        forall|n: int| n == of.len() ==> #[trigger] first(of, n) == of.flatten(),
        forall|a: Opens| #[trigger] (a + Seq::empty()) == a,
{
    assert(of.take(0) =~= Seq::empty());
    assert(of.take(of.len() as int) =~= of);
    assert forall|a: Opens| #[trigger] (a + Seq::empty()) == a by {
        assert(a + Seq::empty() =~= a);
    }
}

/// What is added to nothing is all there is, and nothing adds nothing.
pub proof fn lemma_alone(nothing: Opens)
    requires
        nothing.len() == 0,
    ensures
        forall|of: Opens| #[trigger] (nothing + of) == of,
        forall|of: Opens| #[trigger] (of + Seq::empty()) == of,
        nothing == Seq::<(Seq<char>, Option<nat>)>::empty(),
{
    assert forall|of: Opens| #[trigger] (nothing + of) == of by {
        assert(nothing + of =~= of);
    }
    assert forall|of: Opens| #[trigger] (of + Seq::empty()) == of by {
        assert(of + Seq::empty() =~= of);
    }
    assert(nothing =~= Seq::empty());
}

/// Sums of lists, however they are put together.
pub broadcast proof fn lemma_sums(a: Opens, b: Opens, c: Opens)
    ensures
        #[trigger] (a + (b + c)) == a + b + c,
{
    assert(a + (b + c) =~= a + b + c);
}

pub broadcast proof fn lemma_no_more(a: Opens)
    ensures
        #[trigger] (a + Seq::empty()) == a,
{
    assert(a + Seq::empty() =~= a);
}

/// Those of the bounds under which a module holds.
pub open spec fn each_bound(of: Seq<(Seq<char>, means::Choice<Means>)>) -> Seq<Opens> {
    of.map_values(|b: (Seq<char>, means::Choice<Means>)| open_in(b.1))
}

} // verus!
