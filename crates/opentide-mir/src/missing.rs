//! A test's missing outcome in place: what happens to a filter's row when the
//! value that one of its tests tests is missing.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_once;
pub use opentide_semantics::missing::InPlace;
#[cfg(verus_keep_ghost)]
use opentide_semantics::missing::{
    self as formal, beneath, conjunct, could_be, hits, leaves, may, may_take, of_none, one_misses,
    one_of, outcomes, when_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as at_part, At, Way};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compared_with;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{self as values, one};
use opentide_semantics::words::{Elements, Quantor};

use crate::checked::Checked;
#[cfg(verus_keep_ghost)]
use crate::gathered::{lemma_at, lemma_number, plan_roots};
use crate::heights::number_of;
use crate::module::*;
use crate::part::{Part, parts};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;
#[cfg(verus_keep_ghost)]
use crate::view::*;
#[cfg(verus_keep_ghost)]
use crate::walk::way_of;

/// Which outcomes a predicate may have.
#[verus_verify]
#[derive(Clone, Copy)]
struct Can {
    /// `true`.
    yes: bool,
    /// `false`.
    no: bool,
    /// `unknown`.
    unknown: bool,
}

/// The rest of the way to the test whose value is missing.
#[verus_verify]
#[derive(Clone, Copy)]
struct Hit<'a> {
    /// The whole way.
    way: &'a [usize],
    /// Where the rest starts.
    from: usize,
    /// Whether the test is under the part at all.
    on: bool,
}

verus! {

impl Can {
    /// Whether it may have this one.
    spec fn has(self, t: Truth) -> bool {
        match t {
            Truth::True => self.yes,
            Truth::False => self.no,
            Truth::Unknown => self.unknown,
        }
    }
}

impl Hit<'_> {
    /// The way, to the definition.
    spec fn is(self) -> Option<Way> {
        if self.on {
            Some(way_of(self.way@).skip(self.from as int))
        } else {
            None
        }
    }

    /// Whether it starts on the way.
    spec fn starts(self) -> bool {
        self.from <= self.way@.len()
    }
}

/// `any` or `all`.
spec fn joined(some: bool, said: Seq<Truth>) -> Truth {
    if some {
        any(said)
    } else {
        all(said)
    }
}

/// The same of two.
spec fn two(some: bool, a: Truth, b: Truth) -> Truth {
    let (wins, loses) = if some {
        (Truth::True, Truth::False)
    } else {
        (Truth::False, Truth::True)
    };
    if a == wins || b == wins {
        wins
    } else if a is Unknown || b is Unknown {
        Truth::Unknown
    } else {
        loses
    }
}

/// One more.
proof fn lemma_joined(some: bool, said: Seq<Truth>, more: Truth)
    ensures
        joined(some, said.push(more)) == two(some, joined(some, said), more),
        joined(some, Seq::empty()) == if some {
            Truth::False
        } else {
            Truth::True
        },
{
    let longer = said.push(more);
    assert forall|t: Truth| longer.contains(t) <==> said.contains(t) || t == more by {
        if longer.contains(t) {
            let i = choose|i: int| 0 <= i < longer.len() && longer[i] == t;
            if i < said.len() {
                assert(said[i] == t);
            }
        }
        if said.contains(t) {
            let i = choose|i: int| 0 <= i < said.len() && said[i] == t;
            assert(longer[i] == t);
        }
        assert(longer[said.len() as int] == more);
    }
}

/// What several say together is what one of them does.
proof fn lemma_one_says(some: bool, said: Seq<Truth>) -> (j: int)
    requires
        said.len() > 0,
    ensures
        0 <= j < said.len(),
        said[j] == joined(some, said),
        forall|k: int|
            0 <= k < said.len() ==> joined(some, said) == two(
                some,
                #[trigger] said[k],
                joined(some, said),
            ),
{
    let t = joined(some, said);
    assert(said.contains(said[0]));
    assert forall|k: int| 0 <= k < said.len() implies said.contains(#[trigger] said[k]) by {}
    assert(said.contains(t));
    choose|j: int| 0 <= j < said.len() && said[j] == t
}

/// Whether the first of several may say this together.
spec fn first_may(
    some: bool,
    of: Seq<means::Predicate>,
    hit: Option<Way>,
    n: int,
    t: Truth,
) -> bool {
    exists|said: Seq<Truth>| #[trigger]
        outcomes(said) && said.len() == n && t == joined(some, said) && forall|i: int|
            0 <= i < n ==> may(#[trigger] of[i], beneath(hit, i as nat), said[i])
}

/// What two may say together, one by one.
spec fn pairs(some: bool, a: Can, b: Can, t: Truth) -> bool {
    ||| a.has(Truth::True) && b.has(Truth::True) && t == two(some, Truth::True, Truth::True)
    ||| a.has(Truth::True) && b.has(Truth::False) && t == two(some, Truth::True, Truth::False)
    ||| a.has(Truth::True) && b.has(Truth::Unknown) && t == two(some, Truth::True, Truth::Unknown)
    ||| a.has(Truth::False) && b.has(Truth::True) && t == two(some, Truth::False, Truth::True)
    ||| a.has(Truth::False) && b.has(Truth::False) && t == two(some, Truth::False, Truth::False)
    ||| a.has(Truth::False) && b.has(Truth::Unknown) && t == two(some, Truth::False, Truth::Unknown)
    ||| a.has(Truth::Unknown) && b.has(Truth::True) && t == two(some, Truth::Unknown, Truth::True)
    ||| a.has(Truth::Unknown) && b.has(Truth::False) && t == two(some, Truth::Unknown, Truth::False)
    ||| a.has(Truth::Unknown) && b.has(Truth::Unknown) && t == two(
        some,
        Truth::Unknown,
        Truth::Unknown,
    )
}

/// Those are what one of each says.
proof fn lemma_pairs(some: bool, a: Can, b: Can, t: Truth)
    ensures
        pairs(some, a, b, t) <==> exists|x: Truth, y: Truth| #[trigger]
            a.has(x) && #[trigger] b.has(y) && t == two(some, x, y),
{
    hide(two);
}

/// The same of what is said to be allowed.
proof fn lemma_pairs_of(
    some: bool,
    a: Can,
    b: Can,
    one: spec_fn(Truth) -> bool,
    other: spec_fn(Truth) -> bool,
    t: Truth,
)
    requires
        forall|t: Truth| #[trigger] one(t) == a.has(t),
        forall|t: Truth| #[trigger] other(t) == b.has(t),
    ensures
        pairs(some, a, b, t) <==> exists|x: Truth, y: Truth| #[trigger]
            one(x) && #[trigger] other(y) && t == two(some, x, y),
{
    hide(two);
    hide(pairs);
    hide(Can::has);
    lemma_pairs(some, a, b, t);
    if pairs(some, a, b, t) {
        let (x, y) = choose|x: Truth, y: Truth| #[trigger]
            a.has(x) && #[trigger] b.has(y) && t == two(some, x, y);
        assert(one(x) && other(y));
    }
}

/// One more of them.
#[verifier::spinoff_prover]
proof fn lemma_first(
    some: bool,
    of: Seq<means::Predicate>,
    hit: Option<Way>,
    n: int,
    before: Can,
    own: Can,
    t: Truth,
)
    requires
        0 <= n < of.len(),
        forall|t: Truth| #[trigger] before.has(t) == first_may(some, of, hit, n, t),
        forall|t: Truth| #[trigger] own.has(t) == may(of[n], beneath(hit, n as nat), t),
    ensures
        pairs(some, before, own, t) == first_may(some, of, hit, n + 1, t),
{
    hide(may);
    hide(joined);
    hide(two);
    hide(beneath);
    hide(pairs);
    hide(Can::has);
    lemma_pairs(some, before, own, t);
    if pairs(some, before, own, t) {
        let (a, b) = choose|a: Truth, b: Truth| #[trigger]
            before.has(a) && #[trigger] own.has(b) && t == two(some, a, b);
        assert(first_may(some, of, hit, n, a));
        let said = choose|said: Seq<Truth>| #[trigger]
            outcomes(said) && said.len() == n && a == joined(some, said) && forall|i: int|
                0 <= i < n ==> may(#[trigger] of[i], beneath(hit, i as nat), said[i]);
        lemma_joined(some, said, b);
        assert(outcomes(said.push(b)));
    }
    if first_may(some, of, hit, n + 1, t) {
        let said = choose|said: Seq<Truth>| #[trigger]
            outcomes(said) && said.len() == n + 1 && t == joined(some, said) && forall|i: int|
                0 <= i < n + 1 ==> may(#[trigger] of[i], beneath(hit, i as nat), said[i]);
        let less = said.drop_last();
        assert(less.push(said[n]) =~= said);
        lemma_joined(some, less, said[n]);
        assert(outcomes(less));
        assert(may(of[n], beneath(hit, n as nat), said[n]));
        assert(before.has(joined(some, less)));
        assert(own.has(said[n]));
    }
}

/// Of none.
proof fn lemma_none(some: bool, of: Seq<means::Predicate>, hit: Option<Way>, r: Can)
    requires
        r == (Can { yes: !some, no: some, unknown: false }),
    ensures
        forall|t: Truth| #[trigger] r.has(t) == first_may(some, of, hit, 0, t),
{
    let none = Seq::<Truth>::empty();
    lemma_joined(some, none, Truth::True);
    assert(outcomes(none));
    assert forall|t: Truth| #[trigger] r.has(t) == first_may(some, of, hit, 0, t) by {
        if first_may(some, of, hit, 0, t) {
            let said = choose|said: Seq<Truth>| #[trigger]
                outcomes(said) && said.len() == 0 && t == joined(some, said);
            assert(said =~= none);
        }
    }
}

/// Whether some elements may say this together, when `marked` with one of them
/// the one whose value is missing.
spec fn elements_may(
    some: bool,
    the_one: spec_fn(Truth) -> bool,
    marked: bool,
    each: spec_fn(Truth) -> bool,
    t: Truth,
) -> bool {
    exists|said: Seq<Truth>| #[trigger]
        outcomes(said) && t == joined(some, said) && one_of(said, the_one, marked, each)
}

/// Which they are: what the one says alone, or with one other; and with no
/// such one, what one element says, or none.
proof fn lemma_elements(
    some: bool,
    the_one: spec_fn(Truth) -> bool,
    marked: bool,
    each: spec_fn(Truth) -> bool,
    t: Truth,
)
    ensures
        elements_may(some, the_one, marked, each, t) <==> if marked {
            the_one(t) || exists|a: Truth, b: Truth| #[trigger]
                the_one(a) && #[trigger] each(b) && t == two(some, a, b)
        } else {
            each(t) || t == joined(some, Seq::empty())
        },
{
    if elements_may(some, the_one, marked, each, t) {
        let said = choose|said: Seq<Truth>| #[trigger]
            outcomes(said) && t == joined(some, said) && one_of(said, the_one, marked, each);
        if said.len() > 0 {
            let j = lemma_one_says(some, said);
            if marked {
                let k = choose|k: int|
                    0 <= k < said.len() && the_one(#[trigger] said[k]) && forall|i: int|
                        0 <= i < said.len() && i != k ==> each(#[trigger] said[i]);
                assert(t == two(some, said[k], said[j]));
            }
        } else {
            assert(said =~= Seq::empty());
        }
    }
    let none = Seq::<Truth>::empty();
    assert(outcomes(none));
    assert forall|a: Truth| #[trigger] joined(some, seq![a]) == a by {
        lemma_joined(some, none, a);
        assert(none.push(a) =~= seq![a]);
    }
    if marked {
        if the_one(t) {
            assert(outcomes(seq![t]));
            assert(the_one(seq![t][0]));
        }
        if exists|a: Truth, b: Truth| #[trigger]
            the_one(a) && #[trigger] each(b) && t == two(some, a, b) {
            let (a, b) = choose|a: Truth, b: Truth| #[trigger]
                the_one(a) && #[trigger] each(b) && t == two(some, a, b);
            lemma_joined(some, seq![a], b);
            let said = seq![a].push(b);
            assert(outcomes(said));
            assert(the_one(said[0]));
        }
    } else if each(t) {
        assert(outcomes(seq![t]));
    }
}

/// Whether a value a test compares with is missing to it.
spec fn misses(v: values::Value, how: Elements) -> bool {
    match (one(v), how) {
        (values::Value::List(_), Elements::Whole) => false,
        (values::Value::List(items), Elements::Single) => items.len() > 0,
        (values::Value::List(items), _) => exists|i: int|
            0 <= i < items.len() && one(#[trigger] items[i]) is Missing,
        (v, _) => v is Missing,
    }
}

/// One of several is when it is itself.
proof fn lemma_misses(of: Seq<values::Value>, how: Elements)
    ensures
        one_misses(of, how) <==> exists|i: int| 0 <= i < of.len() && misses(#[trigger] of[i], how),
    decreases of.len(),
{
    let against = compared_with(of, how);
    if how is Whole {
        if one_misses(of, how) {
            let i = choose|i: int| 0 <= i < against.len() && (#[trigger] against[i]) is Missing;
            assert(misses(of[i], how));
        }
        if exists|i: int| 0 <= i < of.len() && misses(#[trigger] of[i], how) {
            let i = choose|i: int| 0 <= i < of.len() && misses(#[trigger] of[i], how);
            assert(against[i] is Missing);
        }
    } else if how is Single {
        if one_misses(of, how) {
            let i = choose|i: int| 0 <= i < against.len() && (#[trigger] against[i]) is Missing;
            assert(misses(of[i], how));
        }
        if exists|i: int| 0 <= i < of.len() && misses(#[trigger] of[i], how) {
            let i = choose|i: int| 0 <= i < of.len() && misses(#[trigger] of[i], how);
            assert(against[i] is Missing);
        }
    } else {
        lemma_flat_misses(of, how);
    }
}

/// The values a value stands for.
spec fn stands_for(v: values::Value) -> Seq<values::Value> {
    match one(v) {
        values::Value::List(items) => if items.len() == 0 {
            seq![values::Value::List(items)]
        } else {
            items.map_values(|v: values::Value| one(v))
        },
        v => seq![v],
    }
}

/// Where a list stands for its elements.
proof fn lemma_flat_misses(of: Seq<values::Value>, how: Elements)
    requires
        how is Any || how is All,
    ensures
        one_misses(of, how) <==> exists|i: int| 0 <= i < of.len() && misses(#[trigger] of[i], how),
    decreases of.len(),
{
    let each = |of: Seq<values::Value>| of.map_values(|v: values::Value| stands_for(v));
    assert(forall|of: Seq<values::Value>| #[trigger] compared_with(of, how) =~= each(of).flatten())
        by {
        assert forall|of: Seq<values::Value>| #[trigger]
            compared_with(of, how) =~= each(of).flatten() by {
            let own = of.map_values(
                |v: values::Value|
                    match one(v) {
                        values::Value::List(items) => if items.len() == 0 {
                            seq![values::Value::List(items)]
                        } else {
                            items.map_values(|v: values::Value| one(v))
                        },
                        v => seq![v],
                    },
            );
            assert(own =~= each(of));
        }
    }
    if of.len() == 0 {
        assert(each(of) =~= Seq::empty());
    } else {
        let less = of.drop_last();
        let last = of.last();
        lemma_flat_misses(less, how);
        assert(each(of) =~= each(less).push(stands_for(last)));
        each(less).lemma_flatten_push(stands_for(last));
        let (a, b) = (compared_with(less, how), stands_for(last));
        let whole = compared_with(of, how);
        assert(whole == a + b);
        assert(misses(last, how) <==> exists|i: int|
            0 <= i < b.len() && (#[trigger] b[i]) is Missing) by {
            if misses(last, how) {
                match one(last) {
                    values::Value::List(items) if items.len() > 0 => {
                        let i = choose|i: int|
                            0 <= i < items.len() && one(#[trigger] items[i]) is Missing;
                        assert(b[i] is Missing);
                    },
                    _ => {
                        assert(b[0] is Missing);
                    },
                }
            }
        }
        if one_misses(of, how) {
            let i = choose|i: int| 0 <= i < whole.len() && (#[trigger] whole[i]) is Missing;
            if i < a.len() {
                assert(a[i] is Missing);
                let j = choose|j: int| 0 <= j < less.len() && misses(#[trigger] less[j], how);
                assert(of[j] == less[j]);
            } else {
                assert(b[i - a.len()] is Missing);
                assert(misses(of[of.len() - 1], how));
            }
        }
        if exists|i: int| 0 <= i < of.len() && misses(#[trigger] of[i], how) {
            let j = choose|j: int| 0 <= j < of.len() && misses(#[trigger] of[j], how);
            if j < less.len() {
                assert(misses(less[j], how));
                let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Missing;
                assert(whole[i] == a[i]);
            } else {
                let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Missing;
                assert(whole[a.len() + i] == b[i]);
            }
        }
    }
}

/// Whether a list has this.
spec fn has<T>(of: Seq<T>, v: T) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == v
}

/// Whether none of the first is this.
spec fn none_is<T>(of: Seq<T>, n: int, v: T) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] of[k] != v
}

/// Whether the values of some terms may have a missing one: a value that is not
/// written may be.
spec fn may_miss(of: Seq<means::Term>, how: Elements) -> bool {
    exists|i: int|
        0 <= i < of.len() && ((#[trigger] of[i]) matches means::Term::Const(v) ==> misses(v, how))
}

/// Whether they may have none.
spec fn may_all_be(of: Seq<means::Term>, how: Elements) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches means::Term::Const(v) ==> !misses(v, how))
}

/// Those are what the terms' values may be.
proof fn lemma_values(of: Seq<means::Term>, how: Elements)
    ensures
        may_miss(of, how) <==> exists|values: Seq<values::Value>| #[trigger]
            could_be(of, values) && one_misses(values, how),
        may_all_be(of, how) <==> exists|values: Seq<values::Value>| #[trigger]
            could_be(of, values) && !one_misses(values, how),
{
    let with = |v: values::Value|
        Seq::new(
            of.len(),
            |i: int|
                match of[i] {
                    means::Term::Const(v) => v,
                    _ => v,
                },
        );
    assert forall|v: values::Value| could_be(of, #[trigger] with(v)) by {}
    assert(misses(values::Value::Missing, how));
    assert(!misses(values::Value::Bool(true), how));
    if may_miss(of, how) {
        let values = with(values::Value::Missing);
        let i = choose|i: int|
            0 <= i < of.len() && ((#[trigger] of[i]) matches means::Term::Const(v) ==> misses(
                v,
                how,
            ));
        lemma_misses(values, how);
        assert(misses(values[i], how));
    }
    if may_all_be(of, how) {
        let values = with(values::Value::Bool(true));
        lemma_misses(values, how);
        assert forall|i: int| 0 <= i < values.len() implies !misses(#[trigger] values[i], how) by {
            assert(of[i] matches means::Term::Const(v) ==> !misses(v, how));
        }
    }
    assert forall|values: Seq<values::Value>| #[trigger] could_be(of, values) implies {
        &&& one_misses(values, how) ==> may_miss(of, how)
        &&& !one_misses(values, how) ==> may_all_be(of, how)
    } by {
        lemma_misses(values, how);
        if one_misses(values, how) {
            let i = choose|i: int| 0 <= i < values.len() && misses(#[trigger] values[i], how);
            assert(of[i] matches means::Term::Const(v) ==> misses(v, how));
        } else {
            assert forall|i: int| 0 <= i < of.len() implies ((
            #[trigger] of[i]) matches means::Term::Const(v) ==> !misses(v, how)) by {
                assert(!misses(values[i], how));
            }
        }
    }
}

/// What a test with none, or with those, may leave, for one way to take a list.
spec fn leaves_so(p: means::Test, how: Elements, t: Truth) -> bool {
    ||| may_miss(p.values, how) && may_take(p.both_missing, t)
    ||| may_all_be(p.values, how) && if p.values.len() == 0 {
        exists|q: Quantor, negated: bool|
            may_take(p.matches, q) && may_take(p.negated, negated) && t == #[trigger] of_none(
                q,
                negated,
            )
    } else {
        may_take(p.missing, t)
    }
}

/// `when_missing` in those words.
proof fn lemma_when(p: means::Test, t: Truth)
    ensures
        when_missing(p, t) <==> exists|how: Elements| #[trigger]
            may_take(p.elements, how) && leaves_so(p, how, t),
{
    hide(may_take);
    hide(one_misses);
    hide(of_none);
    assert forall|how: Elements| #[trigger]
        leaves_so(p, how, t) <==> exists|values: Seq<values::Value>|
            could_be(p.values, values) && #[trigger] leaves(p, how, values, t) by {
        lemma_values(p.values, how);
        if leaves_so(p, how, t) {
            if may_miss(p.values, how) && may_take(p.both_missing, t) {
                let values = choose|values: Seq<values::Value>| #[trigger]
                    could_be(p.values, values) && one_misses(values, how);
                assert(leaves(p, how, values, t));
            } else {
                let values = choose|values: Seq<values::Value>| #[trigger]
                    could_be(p.values, values) && !one_misses(values, how);
                assert(leaves(p, how, values, t));
            }
        }
    }
    if when_missing(p, t) {
        let (how, values) = choose|how: Elements, values: Seq<values::Value>|
            may_take(p.elements, how) && could_be(p.values, values) && #[trigger] leaves(
                p,
                how,
                values,
                t,
            );
        assert(leaves_so(p, how, t));
    }
}

} // verus!

/// Whether an option may have a value.
macro_rules! may_be {
    ($(#[$doc:meta])* $name:ident, $among:ident($t:ty): $($one:pat),+) => {
        /// Whether a list has it.
        #[verus_spec(r =>
            ensures
                r == has(all@, v),
        )]
        fn $among(all: &Vec<$t>, v: $t) -> bool {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= all@.len(),
                    none_is(all@, i as int, v),
                decreases all@.len() - i,
            ))]
            while i < all.len() {
                if matches!((all[i], v), $(($one, $one))|+) {
                    proof! { assert(all@[i as int] == v); }
                    return true;
                }
                i += 1;
            }
            false
        }

        $(#[$doc])*
        #[verus_spec(r =>
            ensures
                r == may_take(chosen(*of), v),
        )]
        fn $name(of: &Choice<$t>, v: $t) -> bool {
            match of {
                Choice::Set(own) => matches!((*own, v), $(($one, $one))|+),
                Choice::Open(open) => match &open.candidates {
                    None => true,
                    Some(all) => all.len() == 0 || $among(all, v),
                },
            }
        }
    };
}

may_be! {
    /// Whether an outcome may be one.
    may_say, says_so(Truth): Truth::True, Truth::False, Truth::Unknown
}
may_be! {
    /// Whether so many may have to match.
    may_match, match_so(Quantor): Quantor::Any, Quantor::All
}
may_be! {
    /// Whether a list may be read so.
    may_read, read_so(Elements): Elements::Any, Elements::All, Elements::Single, Elements::Whole
}
may_be! {
    /// Whether a flag may be set so.
    may_flag, flags_so(bool): true, false
}

#[verus_verify]
impl Can {
    /// Every one of two.
    #[verus_spec(r =>
        ensures
            forall|t: Truth| #[trigger] r.has(t) == (self.has(t) || other.has(t)),
    )]
    fn or(self, other: Can) -> Can {
        Can {
            yes: self.yes || other.yes,
            no: self.no || other.no,
            unknown: self.unknown || other.unknown,
        }
    }

    /// What two say together, `any` or `all`.
    #[verus_spec(r =>
        ensures
            forall|t: Truth| #[trigger] r.has(t) == pairs(some, self, other, t),
    )]
    fn with(self, other: Can, some: bool) -> Can {
        let (a, b) = if some {
            (self, other)
        } else {
            (self.turned(), other.turned())
        };
        let r = Can {
            yes: (a.yes && (b.yes || b.no || b.unknown)) || (b.yes && (a.yes || a.no || a.unknown)),
            no: a.no && b.no,
            unknown: (a.unknown && (b.unknown || b.no)) || (a.no && b.unknown),
        };
        if some { r } else { r.turned() }
    }

    /// `true` for `false`, and the other way round.
    #[verus_spec(r =>
        ensures
            r.yes == self.no,
            r.no == self.yes,
            r.unknown == self.unknown,
    )]
    fn turned(self) -> Can {
        Can {
            yes: self.no,
            no: self.yes,
            unknown: self.unknown,
        }
    }
}

#[verus_verify]
impl<'a> Hit<'a> {
    /// The rest of it in the part with a number.
    #[verus_spec(r =>
        requires
            self.starts(),
        ensures
            r.starts(),
            r.is() == beneath(self.is(), i as nat),
    )]
    fn beneath(self, i: usize) -> Hit<'a> {
        let on = self.on && self.from < self.way.len() && self.way[self.from] == i;
        proof! {
            assert(way_of(self.way@).skip(self.from as int).len() == self.way@.len() - self.from);
            if self.from < self.way@.len() {
                assert(way_of(self.way@).skip(self.from as int)[0] == self.way@[self.from as int]);
                assert(way_of(self.way@).skip(self.from as int).skip(1) =~= way_of(self.way@).skip(self.from + 1));
            }
        }
        Hit {
            way: self.way,
            from: if on { self.from + 1 } else { self.from },
            on,
        }
    }
}

/// Whether a written value is missing to a test.
#[verus_spec(r =>
    ensures
        r == misses(value_of(*v), how),
)]
fn is_missing(v: &Value, how: Elements) -> bool {
    match (alone(v), how) {
        (Value::List(_), Elements::Whole) => false,
        (Value::List(items), Elements::Single) => !items.is_empty(),
        (Value::List(items), Elements::Any | Elements::All) => any_missing(items),
        (v, _) => matches!(v, Value::Missing),
    }
}

/// Whether one of some values is.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < of@.len() && one(#[trigger] crate::value::values_of(*of)[i]) is Missing,
)]
fn any_missing(of: &Vec<Value>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !(one(#[trigger] crate::value::values_of(*of)[k]) is Missing),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(crate::value::values_of(*of)[i as int] == value_of(of@[i as int])); }
        if matches!(alone(&of[i]), Value::Missing) {
            return true;
        }
        i += 1;
    }
    false
}

/// "A list of one value is that value."
#[verus_spec(r =>
    ensures
        value_of(*r) == one(value_of(*v)),
    decreases v,
)]
fn alone(v: &Value) -> &Value {
    match v {
        Value::List(items) if items.len() == 1 => {
            proof! { assert(crate::value::values_of(*items)[0] == value_of(items@[0])); }
            alone(&items[0])
        }
        _ => v,
    }
}

/// Whether the values a test compares with may have a missing one, and whether
/// they may have none.
#[verus_spec(r =>
    ensures
        r.0 == may_miss(terms_of(*of), how),
        r.1 == may_all_be(terms_of(*of), how),
)]
fn values_may(of: &Vec<Term>, how: Elements) -> (bool, bool) {
    let mut miss = false;
    let mut all_be = true;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            miss == exists|k: int| 0 <= k < i && ((#[trigger] terms_of(*of)[k]) matches means::Term::Const(v) ==> misses(v, how)),
            all_be == forall|k: int| 0 <= k < i ==> ((#[trigger] terms_of(*of)[k]) matches means::Term::Const(v) ==> !misses(v, how)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(terms_of(*of)[i as int] == term_of(of@[i as int])); }
        if let Term::Const(v) = &of[i] {
            if is_missing(v, how) {
                miss = true;
                all_be = false;
            }
        } else {
            miss = true;
        }
        i += 1;
    }
    (miss, all_be)
}

/// Which outcomes an option may have.
#[verus_spec(r =>
    ensures
        forall|t: Truth| #[trigger] r.has(t) == may_take(chosen(*of), t),
)]
fn told(of: &Choice<Truth>) -> Can {
    Can {
        yes: may_say(of, Truth::True),
        no: may_say(of, Truth::False),
        unknown: may_say(of, Truth::Unknown),
    }
}

/// Which outcomes a test that compares with nothing may have.
#[verus_spec(r =>
    ensures
        forall|t: Truth| #[trigger] r.has(t) == exists|q: Quantor, negated: bool| may_take(test_of(*p).matches, q)
            && may_take(test_of(*p).negated, negated) && t == #[trigger] of_none(q, negated),
)]
fn told_of_none(p: &Test) -> Can {
    let (any, all) = (
        may_match(&p.matches, Quantor::Any),
        may_match(&p.matches, Quantor::All),
    );
    let (so, not) = (may_flag(&p.negated, false), may_flag(&p.negated, true));
    let r = Can {
        yes: (all && so) || (any && not),
        no: (any && so) || (all && not),
        unknown: false,
    };
    proof! {
        assert(of_none(Quantor::Any, false) is False);
        assert(of_none(Quantor::Any, true) is True);
        assert(of_none(Quantor::All, false) is True);
        assert(of_none(Quantor::All, true) is False);
    }
    r
}

/// Which outcomes a test may have when its tested value is missing, for one way
/// to read a list.
#[verus_spec(r =>
    ensures
        forall|t: Truth| #[trigger] r.has(t) == (may_take(test_of(*p).elements, how) && leaves_so(test_of(*p), how, t)),
)]
fn left_so(p: &Test, how: Elements) -> Can {
    let mut r = Can {
        yes: false,
        no: false,
        unknown: false,
    };
    if !may_read(&p.elements, how) {
        return r;
    }
    let (miss, all_be) = values_may(&p.values, how);
    if miss {
        r = r.or(told(&p.both_missing));
    }
    if all_be {
        r = r.or(if p.values.is_empty() {
            told_of_none(p)
        } else {
            told(&p.missing)
        });
    }
    r
}

/// Which outcomes a test may have when its tested value is missing.
#[verus_spec(r =>
    ensures
        forall|t: Truth| #[trigger] r.has(t) == when_missing(test_of(*p), t),
)]
fn left(p: &Test) -> Can {
    let any = left_so(p, Elements::Any);
    let all = left_so(p, Elements::All);
    let single = left_so(p, Elements::Single);
    let whole = left_so(p, Elements::Whole);
    let r = any.or(all).or(single).or(whole);
    proof! {
        assert forall|t: Truth| #[trigger] r.has(t) == when_missing(test_of(*p), t) by {
            lemma_when(test_of(*p), t);
            assert(any.has(t) == (may_take(test_of(*p).elements, Elements::Any) && leaves_so(test_of(*p), Elements::Any, t)));
            assert(all.has(t) == (may_take(test_of(*p).elements, Elements::All) && leaves_so(test_of(*p), Elements::All, t)));
            assert(single.has(t) == (may_take(test_of(*p).elements, Elements::Single) && leaves_so(test_of(*p), Elements::Single, t)));
            assert(whole.has(t) == (may_take(test_of(*p).elements, Elements::Whole) && leaves_so(test_of(*p), Elements::Whole, t)));
        }
    }
    r
}

verus! {

/// What `some` or `every` may say, by what one element may.
proof fn lemma_of_elements(of: means::Predicate, hit: Option<Way>, t: Truth)
    ensures
        of matches means::Predicate::Some(_, _, p) ==> may(of, hit, t) == ((beneath(hit, 1) is None
            && t is Unknown) || elements_may(
            true,
            |t: Truth| may(*p, beneath(hit, 1), t),
            beneath(hit, 1) is Some,
            |t: Truth| may(*p, None, t),
            t,
        )),
        of matches means::Predicate::Every(_, _, p) ==> may(of, hit, t) == ((beneath(hit, 1) is None
            && t is Unknown) || elements_may(
            false,
            |t: Truth| may(*p, beneath(hit, 1), t),
            beneath(hit, 1) is Some,
            |t: Truth| may(*p, None, t),
            t,
        )),
{
    hide(any);
    hide(all);
    hide(when_missing);
}

/// What `all` and `any` may say.
proof fn lemma_of_several(of: Seq<means::Predicate>, hit: Option<Way>, t: Truth)
    ensures
        may(means::Predicate::All(of), hit, t) == first_may(false, of, hit, of.len() as int, t),
        may(means::Predicate::Any(of), hit, t) == first_may(true, of, hit, of.len() as int, t),
{
    hide(any);
    hide(all);
    hide(when_missing);
}

} // verus!

/// Which outcomes a predicate may have, whatever its other tests say.
#[verus_spec(r =>
    requires
        hit.starts(),
    ensures
        forall|t: Truth| #[trigger] r.has(t) == may(predicate_of(*p), hit.is(), t),
    decreases p, 0nat,
)]
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each kind of predicate, and its proof"
)]
fn can(p: &Predicate, hit: Hit<'_>) -> Can {
    let r = match p {
        Predicate::All(of) => {
            let r = several(of, hit, false);
            proof! {
                assert forall|t: Truth| #[trigger] r.has(t) == may(predicate_of(*p), hit.is(), t) by {
                    lemma_of_several(predicates_of(*of), hit.is(), t);
                }
            }
            r
        }
        Predicate::Any(of) => {
            let r = several(of, hit, true);
            proof! {
                assert forall|t: Truth| #[trigger] r.has(t) == may(predicate_of(*p), hit.is(), t) by {
                    lemma_of_several(predicates_of(*of), hit.is(), t);
                }
            }
            r
        }
        Predicate::Not(of) => {
            let r = can(of, hit.beneath(0));
            proof! {
                assert(r.has(Truth::True) == r.yes);
                assert(r.has(Truth::False) == r.no);
                assert(r.has(Truth::Unknown) == r.unknown);
            }
            r.turned()
        }
        Predicate::Settle(of) => {
            let r = can(of, hit.beneath(0));
            proof! {
                assert(r.has(Truth::True) == r.yes);
                assert(r.has(Truth::False) == r.no);
                assert(r.has(Truth::Unknown) == r.unknown);
            }
            Can {
                yes: r.yes,
                no: r.no || r.unknown,
                unknown: false,
            }
        }
        Predicate::Lit(own) => Can {
            yes: matches!(own, Truth::True),
            no: matches!(own, Truth::False),
            unknown: matches!(own, Truth::Unknown),
        },
        Predicate::Present(_, _) => Can {
            yes: true,
            no: true,
            unknown: false,
        },
        Predicate::Truth(_) => ANY,
        Predicate::Some(_, _, of) => {
            let r = of_elements(of, hit, true);
            proof! {
                assert forall|t: Truth| #[trigger] r.has(t) == may(predicate_of(*p), hit.is(), t) by {
                    lemma_of_elements(predicate_of(*p), hit.is(), t);
                }
            }
            r
        }
        Predicate::Every(_, _, of) => {
            let r = of_elements(of, hit, false);
            proof! {
                assert forall|t: Truth| #[trigger] r.has(t) == may(predicate_of(*p), hit.is(), t) by {
                    lemma_of_elements(predicate_of(*p), hit.is(), t);
                }
            }
            r
        }
        Predicate::Test(of) => {
            proof! { assert(way_of(hit.way@).skip(hit.from as int).len() == hit.way@.len() - hit.from); }
            if hit.on && hit.from == hit.way.len() {
                left(of)
            } else {
                ANY
            }
        }
        Predicate::Open(open) => {
            proof! { assert(predicate_of(*p) == means::Predicate::Open(open_predicate_of(*open))); }
            match &open.candidates {
                Some(of) => one_of_them(of, hit),
                None => {
                    let any = ANY;
                    proof! { assert forall|t: Truth| #[trigger] any.has(t) by {} }
                    any
                }
            }
        }
    };
    proof! {
        assert forall|t: Truth| #[trigger] r.has(t) == may(predicate_of(*p), hit.is(), t) by {
            match *p {
                Predicate::Not(of) => { assert(r.has(t) == may(predicate_of(*p), hit.is(), t)); }
                Predicate::Settle(of) => { assert(r.has(t) == may(predicate_of(*p), hit.is(), t)); }
                Predicate::Lit(own) => { assert(r.has(t) == may(predicate_of(*p), hit.is(), t)); }
                Predicate::Present(_, _) => { assert(r.has(t) == may(predicate_of(*p), hit.is(), t)); }
                Predicate::Truth(_) => { assert(r.has(t) == may(predicate_of(*p), hit.is(), t)); }
                Predicate::Test(of) => { assert(r.has(t) == may(predicate_of(*p), hit.is(), t)); }
                Predicate::Open(open) => {
                    assert(predicate_of(*p) == means::Predicate::Open(open_predicate_of(open)));
                    match open.candidates {
                        Some(of) => {
                            let all = predicates_of(of);
                            assert(open_predicate_of(open).candidates == Some(all));
                            assert(all.len() == of@.len());
                            assert(may(predicate_of(*p), hit.is(), t) == ((all.len() == 0 && t is Unknown)
                                || exists|k: int| 0 <= k < all.len()
                                    && may(#[trigger] all[k], beneath(hit.is(), k as nat), t)));
                        }
                        None => {
                            assert(open_predicate_of(open).candidates is None);
                        }
                    }
                }
                _ => { assert(r.has(t) == may(predicate_of(*p), hit.is(), t)); }
            }
        }
    }
    r
}

/// Any outcome.
#[verus_spec(
    ensures
        forall|t: Truth| #[trigger] ANY.has(t),
)]
const ANY: Can = Can {
    yes: true,
    no: true,
    unknown: true,
};

/// Which outcomes several may have together.
#[verus_spec(r =>
    requires
        hit.starts(),
    ensures
        forall|t: Truth| #[trigger] r.has(t) == first_may(some, predicates_of(*of), hit.is(), of@.len() as int, t),
    decreases of, 1nat,
)]
fn several(of: &Vec<Predicate>, hit: Hit<'_>, some: bool) -> Can {
    let mut all = Can {
        yes: !some,
        no: some,
        unknown: false,
    };
    let mut i: usize = 0;
    proof! { lemma_none(some, predicates_of(*of), hit.is(), all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            hit.starts(),
            forall|t: Truth| #[trigger] all.has(t) == first_may(some, predicates_of(*of), hit.is(), i as int, t),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let own = can(&of[i], hit.beneath(i));
        let next = all.with(own, some);
        proof! {
            assert(predicates_of(*of)[i as int] == predicate_of(of@[i as int]));
            assert forall|t: Truth| #[trigger] next.has(t)
                == first_may(some, predicates_of(*of), hit.is(), i + 1, t) by {
                lemma_first(some, predicates_of(*of), hit.is(), i as int, all, own, t);
            }
        }
        all = next;
        i += 1;
    }
    all
}

/// Which outcomes `some` or `every` may have, by those of one element.
#[verus_spec(r =>
    requires
        hit.starts(),
    ensures
        forall|t: Truth| #[trigger] r.has(t) == ((beneath(hit.is(), 1) is None && t is Unknown)
            || elements_may(some, |t: Truth| may(predicate_of(*p), beneath(hit.is(), 1), t),
                beneath(hit.is(), 1) is Some, |t: Truth| may(predicate_of(*p), None, t), t)),
    decreases p, 1nat,
)]
fn of_elements(p: &Predicate, hit: Hit<'_>, some: bool) -> Can {
    let under = hit.beneath(1);
    let others = can(
        p,
        Hit {
            way: hit.way,
            from: hit.from,
            on: false,
        },
    );
    let own = can(p, under);
    let r = if under.on {
        own.or(own.with(others, some))
    } else {
        others.or(Can {
            yes: !some,
            no: some,
            unknown: true,
        })
    };
    proof! {
        let the_one = |t: Truth| may(predicate_of(*p), beneath(hit.is(), 1), t);
        let each = |t: Truth| may(predicate_of(*p), None, t);
        assert forall|t: Truth| #[trigger] r.has(t) == ((beneath(hit.is(), 1) is None && t is Unknown)
            || elements_may(some, the_one, beneath(hit.is(), 1) is Some, each, t)) by {
            lemma_elements(some, the_one, beneath(hit.is(), 1) is Some, each, t);
            lemma_joined(some, Seq::empty(), Truth::True);
            assert(forall|a: Truth| #[trigger] the_one(a) == may(predicate_of(*p), beneath(hit.is(), 1), a));
            assert(forall|a: Truth| #[trigger] each(a) == others.has(a));
            lemma_pairs_of(some, own, others, the_one, each, t);
        }
    }
    r
}

/// Which outcomes one of several candidates may have.
#[verus_spec(r =>
    requires
        hit.starts(),
    ensures
        forall|t: Truth| #[trigger] r.has(t) == ((of@.len() == 0 && t is Unknown) || exists|i: int|
            0 <= i < of@.len() && may(#[trigger] predicates_of(*of)[i], beneath(hit.is(), i as nat), t)),
    decreases of, 1nat,
)]
fn one_of_them(of: &Vec<Predicate>, hit: Hit<'_>) -> Can {
    let mut all = Can {
        yes: false,
        no: false,
        unknown: of.is_empty(),
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            hit.starts(),
            forall|t: Truth| #[trigger] all.has(t) == ((of@.len() == 0 && t is Unknown) || exists|k: int|
                0 <= k < i && may(#[trigger] predicates_of(*of)[k], beneath(hit.is(), k as nat), t)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! { let ghost before = all; }
        let own = can(&of[i], hit.beneath(i));
        all = all.or(own);
        proof! {
            assert(predicates_of(*of)[i as int] == predicate_of(of@[i as int]));
            assert forall|t: Truth| #[trigger] all.has(t) == ((of@.len() == 0 && t is Unknown) || exists|k: int|
                0 <= k < i + 1 && may(#[trigger] predicates_of(*of)[k], beneath(hit.is(), k as nat), t)) by {
                assert(all.has(t) == (before.has(t) || own.has(t)));
                assert(own.has(t) == may(predicates_of(*of)[i as int], beneath(hit.is(), i as nat), t));
            }
        }
        i += 1;
    }
    all
}

/// Whether a way leads through predicates alone to a test.
#[verus_spec(r =>
    requires
        from <= way@.len(),
    ensures
        r == hits(predicate_of(*p), way_of(way@).skip(from as int)),
    decreases p,
)]
fn is_hit(p: &Predicate, way: &[usize], from: usize) -> bool {
    proof! {
        let rest = way_of(way@).skip(from as int);
        assert(rest.len() == way@.len() - from);
        if from < way@.len() {
            assert(rest[0] == way@[from as int]);
            assert(rest.skip(1) =~= way_of(way@).skip(from + 1));
        }
    }
    if from == way.len() {
        return matches!(p, Predicate::Test(_));
    }
    let i = way[from];
    match p {
        Predicate::All(of) | Predicate::Any(of) => {
            if i >= of.len() {
                return false;
            }
            proof! { assert(predicates_of(*of)[i as int] == predicate_of(of@[i as int])); }
            is_hit(&of[i], way, from + 1)
        }
        Predicate::Not(of) | Predicate::Settle(of) => i == 0 && is_hit(of, way, from + 1),
        Predicate::Some(_, _, of) | Predicate::Every(_, _, of) => {
            i == 1 && is_hit(of, way, from + 1)
        }
        Predicate::Open(open) => {
            proof! { assert(predicate_of(*p) == means::Predicate::Open(open_predicate_of(*open))); }
            match &open.candidates {
                Some(of) => {
                    if i >= of.len() {
                        return false;
                    }
                    proof! { assert(predicates_of(*of)[i as int] == predicate_of(of@[i as int])); }
                    is_hit(&of[i], way, from + 1)
                }
                None => false,
            }
        }
        Predicate::Lit(_) | Predicate::Present(_, _) | Predicate::Truth(_) | Predicate::Test(_) => {
            false
        }
    }
}

/// What happens to a filter's row, by the way to a test in its predicate.
#[verus_spec(r =>
    requires
        from <= way@.len(),
    ensures
        r == formal::in_place(predicate_of(*p), way_of(way@).skip(from as int)),
)]
fn in_place(p: &Predicate, way: &[usize], from: usize) -> InPlace {
    let mut p = p;
    let mut from = from;
    proof! {
        let rest = way_of(way@).skip(from as int);
        assert(rest.len() == way@.len() - from);
        if from < way@.len() {
            assert(rest[0] == way@[from as int]);
            assert(rest.skip(1) =~= way_of(way@).skip(from + 1));
        }
    }
    if let Predicate::All(of) = p {
        if from < way.len() && way[from] < of.len() {
            proof! { assert(predicates_of(*of)[way@[from as int] as int] == predicate_of(of@[way@[from as int] as int])); }
            p = &of[way[from]];
            from += 1;
        }
    }
    let r = can(
        p,
        Hit {
            way,
            from,
            on: true,
        },
    );
    proof! {
        assert(r.has(Truth::True) == r.yes);
        assert(r.has(Truth::False) == r.no);
        assert(r.has(Truth::Unknown) == r.unknown);
    }
    if !r.yes {
        InPlace::Goes
    } else if !r.no && !r.unknown {
        InPlace::Stays
    } else {
        InPlace::Depends
    }
}

verus! {

/// One step of `held`.
proof fn lemma_step(of: at_part::Part, way: Seq<usize>, i: int)
    requires
        0 <= i < way.len(),
    ensures
        formal::held(of, way_of(way).skip(i)) == {
            let rest = way_of(way).skip(i + 1);
            if way[i] >= at_part::parts(of).len() {
                None
            } else {
                match (of, at_part::parts(of)[way[i] as int].0) {
                    (
                        at_part::Part::Plan(means::Plan::Filter { .. }),
                        at_part::Part::Predicate(p),
                    ) if hits(p, rest) => Some((p, rest)),
                    (_, next) => formal::held(next, rest),
                }
            }
        },
{
    hide(at_part::parts);
    hide(hits);
    let left = way_of(way).skip(i);
    assert(left[0] == way[i]);
    assert(left.skip(1) =~= way_of(way).skip(i + 1));
}

} // verus!

/// What happens to the row of the filter that a way in a plan leads to a test
/// of.
#[verus_spec(r =>
    ensures
        match formal::held(part_of(of), way_of(way@)) {
            Some((p, hit)) => r == Some(formal::in_place(p, hit)),
            None => r is None,
        },
)]
fn held(of: Part<'_>, way: &[usize]) -> Option<InPlace> {
    let mut here = of;
    let mut i: usize = 0;
    proof! { assert(way_of(way@).skip(0) =~= way_of(way@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= way@.len(),
            formal::held(part_of(of), way_of(way@)) == formal::held(part_of(here), way_of(way@).skip(i as int)),
        decreases way@.len() - i,
    ))]
    while i < way.len() {
        let own = parts(here);
        proof! {
            lemma_step(part_of(here), way@, i as int);
            assert(owns(own@).len() == own@.len());
        }
        if way[i] >= own.len() {
            return None;
        }
        let next = own[way[i]].part;
        proof! { assert(owns(own@)[way@[i as int] as int].0 == part_of(next)); }
        if let (Part::Plan(Plan::Filter { .. }), Part::Predicate(p)) = (here, next) {
            if is_hit(p, way, i + 1) {
                return Some(in_place(p, way, i + 1));
            }
        }
        here = next;
        i += 1;
    }
    None
}

/// A test's missing outcome in place: what happens to a filter's row when the
/// value that the test at a way in a named plan tests is missing. `None` when
/// no test of a filter is there.
///
/// Each other test of the predicate, and each open value, may turn out any way,
/// whatever the rest do.
#[verus_spec(r =>
    ensures
        r == formal::missing_in_place(m@, At { plan: plan@, way: way_of(way@) }),
)]
pub fn missing_in_place(m: &Checked, plan: &str, way: &[usize]) -> Option<InPlace> {
    let plans = &m.module().plans;
    let found = number_of(plans, plan);
    proof! {
        if m@.plans.contains_key(plan@) {
            let i = lemma_number(m@, *plans, plan@);
        }
    }
    let i = found?;
    proof! {
        lemma_at(m@, *plans, i as int, way_of(way@));
        assert(plan_roots(*plans)[i as int] == part_of(Part::Plan(&plans@[i as int].1)));
    }
    held(Part::Plan(&plans[i].1), way)
}
