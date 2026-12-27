//! A correlation, as a count over a time frame or as a sequence.
//!
//! Each rule that it names gives rows. A `map` over them sets the columns a node here reads: the
//! keys, the counted values, the rule's number and, over another correlation, the time. An `expand`
//! for each key and each counted value then gives a row for each element of a list. All these
//! columns have names that start with `sigma:`, so that none is a field of an event.
//!
//! What a correlation means is `correlated`; what each part here says of the rows is `says`, and
//! that the whole finds what the correlation means is proved in [`plan`].

mod given;
mod grid;
mod meets;
mod once;
#[cfg(verus_keep_ghost)]
pub mod says;
mod sequence;
mod split;
#[cfg(verus_keep_ghost)]
mod whole;
mod windows;

use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::book::{correlation_at, deep, is_of};
#[cfg(verus_keep_ghost)]
use super::correlated::{
    asks_in_order, counts_values, fields_of, has_meaning, is_unsure, looks_near, months, seconds,
    span, wants_all,
};
use super::detection::joined;
use super::names::Names;
use super::once::names_one_twice;
#[cfg(verus_keep_ghost)]
use super::rules::read::{
    lemma_boxed_is_of, lemma_found_is_of, lemma_named_here, lemma_none_is_of, lemma_one_more_input,
    stand_for_first,
};
use super::rules::{Rules, question};
#[cfg(verus_keep_ghost)]
use super::rules::{goes_on, may_name, named_of};
use super::unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, Choice, Duration, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
use crate::session::Session;
use crate::words::{BoxRows, MissingKey};
use meets::{in_order, only_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use sequence::node::lemma_reads_open;
#[cfg(verus_keep_ghost)]
use whole::{lemma_below, lemma_counting, lemma_near};
#[cfg(verus_keep_ghost)]
use windows::lemma_kinds;

/// The column of a key.
#[verus_spec(r =>
    ensures
        r@ == says::by_column(field@),
)]
fn by(field: &str) -> String {
    let mut name = "sigma::by::".to_owned();
    name.push_str(field);
    name
}

/// The column of a counted value.
#[verus_spec(r =>
    ensures
        r@ == says::value_column(field@),
)]
fn counted(field: &str) -> String {
    let mut name = "sigma::value::".to_owned();
    name.push_str(field);
    name
}

/// The column with the number of an element of a counted value.
#[verus_spec(r =>
    ensures
        r@ == says::nth_column(field@),
)]
fn nth(field: &str) -> String {
    let mut name = "sigma:nth::".to_owned();
    name.push_str(field);
    name
}

/// When a row happened, where it may be a correlation's.
#[verus_verify]
const TIME: &str = "sigma::time";
/// The times of the first and the last event of a correlation that another one names.
#[verus_verify]
const FIRST: &str = "sigma::first";
#[verus_verify]
const LAST: &str = "sigma::last";
/// Which rule a row is of.
#[verus_verify]
const RULE: &str = "sigma::rule";

/// Why a correlation is a box.
#[verus_verify]
struct Not(&'static str, Why);

type Read<T> = Result<T, Not>;

/// A correlation with everything it needs.
#[verus_verify]
struct Whole<'c> {
    of: &'c Correlation,
    kind: &'c str,
    within: Duration,
    /// The months of the `timespan`, where its unit is one of the calendar's.
    months: Option<i64>,
    /// Whether a rule it names is a correlation.
    nested: bool,
    /// Whether another correlation names it.
    inner: bool,
}

/// The rows of a correlation with the numbers that its condition compares.
#[verus_verify]
struct Rows {
    plan: Plan,
    /// The columns of the numbers for each reading: every one of the first list, or of the second.
    counts: Vec<Vec<String>>,
}

verus! {

/// Whether a correlation is read right: what the parts of its lowering may take as given.
spec fn is_whole(of: Whole<'_>, rules: super::correlated::Rules) -> bool {
    let c = *of.of;
    &&& c.kind matches Some(kind) && kind.text@ == of.kind@
    &&& c.rules@.len() > 0
    &&& span(c) == Some(of.within.0 as int)
    &&& months(c) == match of.months {
        Some(n) => Some(n as int),
        None => None,
    }
    &&& of.nested == says::nests(rules, c)
}

/// The names of the columns of some numbers.
spec fn names_of(counts: Seq<Vec<String>>) -> Seq<Seq<Text>> {
    counts.map_values(|names: Vec<String>| names@.map_values(|name: String| name@))
}

/// The correlation that the rule at place `n` is, where it is one.
spec fn inner_of(rules: super::correlated::Rules, of: Correlation, n: int) -> Option<Correlation> {
    super::correlated::inner(rules, of, n)
}

// The three parts of [`are_once`], by names of their own: the loop of [`once_each`] takes them one
// at a time, for together their quantifiers call each other up.
/// Whether each of those kept is a word of the list.
spec fn each_is_of(once: Seq<&Word>, of: Seq<Word>) -> bool {
    forall|i: int| 0 <= i < once.len() ==> of.contains(*#[trigger] once[i])
}

/// Whether one of some words has a text.
spec fn has_text(once: Seq<&Word>, text: Seq<char>) -> bool {
    exists|j: int| 0 <= j < once.len() && (#[trigger] once[j]).text@ == text
}

/// Whether each word of the list has one of its text among those kept.
spec fn each_has_one(once: Seq<&Word>, of: Seq<Word>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> has_text(once, (#[trigger] of[i]).text@)
}

/// Whether those kept are of different texts.
spec fn all_differ(once: Seq<&Word>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < once.len() ==> (#[trigger] once[i]).text@ != (#[trigger] once[j]).text@
}

/// The three parts, unopened: what the loop keeps.
#[verifier::opaque]
spec fn so_far_once(once: Seq<&Word>, of: Seq<Word>) -> bool {
    &&& each_is_of(once, of)
    &&& each_has_one(once, of)
    &&& all_differ(once)
}

/// Whether some words are those of a list, each once by its text.
spec fn are_once(once: Seq<&Word>, of: Seq<Word>) -> bool {
    &&& forall|i: int| 0 <= i < once.len() ==> of.contains(*#[trigger] once[i])
    &&& forall|i: int|
        0 <= i < of.len() ==> exists|j: int|
            0 <= j < once.len() && (#[trigger] once[j]).text@ == (#[trigger] of[i]).text@
    &&& forall|i: int, j: int|
        0 <= i < j < once.len() ==> (#[trigger] once[i]).text@ != (#[trigger] once[j]).text@
}

/// No words are those of no list.
proof fn lemma_none_once()
    ensures
        so_far_once(Seq::empty(), Seq::empty()),
{
    reveal(so_far_once);
}

/// One word more of the list is one that a word kept is.
proof fn lemma_still_of(once: Seq<&Word>, of: Seq<Word>, word: Word)
    requires
        each_is_of(once, of),
    ensures
        each_is_of(once, of.push(word)),
{
    let all = of.push(word);
    assert forall|i: int| 0 <= i < once.len() implies all.contains(*#[trigger] once[i]) by {
        let j = choose|j: int| 0 <= j < of.len() && of[j] == *once[i];
        assert(all[j] == *once[i]);
    }
}

/// A word whose text is there already leaves those kept as they are.
proof fn lemma_still_has_one(once: Seq<&Word>, of: Seq<Word>, word: Word)
    requires
        each_has_one(once, of),
        has_text(once, word.text@),
    ensures
        each_has_one(once, of.push(word)),
{
    let all = of.push(word);
    assert forall|i: int| 0 <= i < all.len() implies has_text(once, (#[trigger] all[i]).text@) by {
        if i < of.len() {
            assert(all[i] == of[i]);
        }
    }
}

/// A word of a new text is put to those kept, and each of them is of the list.
proof fn lemma_new_is_of(once: Seq<&Word>, of: Seq<Word>, word: &Word)
    requires
        each_is_of(once, of),
    ensures
        each_is_of(once.push(word), of.push(*word)),
{
    let now = once.push(word);
    let all = of.push(*word);
    assert forall|i: int| 0 <= i < now.len() implies all.contains(*#[trigger] now[i]) by {
        if i < once.len() {
            assert(now[i] == once[i]);
            let j = choose|j: int| 0 <= j < of.len() && of[j] == *once[i];
            assert(all[j] == *once[i]);
        } else {
            assert(all[of.len() as int] == *word);
        }
    }
}

/// Each word of the list still has one of its text among those kept.
proof fn lemma_new_has_one(once: Seq<&Word>, of: Seq<Word>, word: &Word)
    requires
        each_has_one(once, of),
    ensures
        each_has_one(once.push(word), of.push(*word)),
{
    let now = once.push(word);
    let all = of.push(*word);
    assert forall|i: int| 0 <= i < all.len() implies has_text(now, (#[trigger] all[i]).text@) by {
        if i < of.len() {
            assert(all[i] == of[i]);
            assert(has_text(once, of[i].text@));
            let j = choose|j: int| 0 <= j < once.len() && (#[trigger] once[j]).text@ == of[i].text@;
            assert(now[j] == once[j]);
        } else {
            assert(now[once.len() as int] == word);
        }
    }
}

/// Those kept are still of different texts.
proof fn lemma_new_differs(once: Seq<&Word>, word: &Word)
    requires
        all_differ(once),
        !has_text(once, word.text@),
    ensures
        all_differ(once.push(word)),
{
    let now = once.push(word);
    assert forall|i: int, j: int| 0 <= i < j < now.len() implies (#[trigger] now[i]).text@ != (
    #[trigger] now[j]).text@ by {
        assert(now[i] == once[i]);
        if j < once.len() {
            assert(now[j] == once[j]);
        } else {
            assert(now[j] == word);
        }
    }
}

/// A step of [`once_each`].
proof fn lemma_next_once(once: Seq<&Word>, of: Seq<Word>, word: &Word, there: bool)
    requires
        so_far_once(once, of),
        there == has_text(once, word.text@),
    ensures
        so_far_once(
            if there {
                once
            } else {
                once.push(word)
            },
            of.push(*word),
        ),
{
    reveal(so_far_once);
    if there {
        lemma_still_of(once, of, *word);
        lemma_still_has_one(once, of, *word);
    } else {
        lemma_new_is_of(once, of, word);
        lemma_new_has_one(once, of, word);
        lemma_new_differs(once, word);
    }
}

/// What the loop kept.
proof fn lemma_all_once(once: Seq<&Word>, of: Seq<Word>)
    requires
        so_far_once(once, of),
    ensures
        are_once(once, of),
{
    reveal(so_far_once);
    assert forall|i: int| 0 <= i < of.len() implies exists|j: int|
        0 <= j < once.len() && (#[trigger] once[j]).text@ == (#[trigger] of[i]).text@ by {
        assert(has_text(once, of[i].text@));
        let j = choose|j: int| 0 <= j < once.len() && (#[trigger] once[j]).text@ == of[i].text@;
        assert(once[j].text@ == of[i].text@);
    }
    // The goal reads `of[i]` only beside one of those kept: with one of them named, the prover
    // comes to the word, and from the word to what is said of it above.
    if of.len() > 0 {
        assert(has_text(once, of[0].text@));
        let j = choose|j: int| 0 <= j < once.len() && (#[trigger] once[j]).text@ == of[0].text@;
        assert(once[j].text@ == of[0].text@);
    }
}

/// The occurrences that a plan finds are those of the rules.
proof fn lemma_plan_near(
    said: super::correlated::Rules,
    of: Correlation,
    inner: bool,
    given: Seq<Plan>,
    all: Seq<Plan>,
    r: Plan,
)
    requires
        looks_near(of),
        says::all_give_columns(said, of, given, all),
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> exists|ps: Seq<means::Plan>| #[trigger]
                says::are_plans(all, ps) && says::gives_occurrences(said, of, inner, ps, p),
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> exists|qs: Seq<means::Plan>| #[trigger]
                says::are_plans(given, qs) && says::correlates(said, of, inner, qs, p),
{
    assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies exists|
        qs: Seq<means::Plan>,
    | #[trigger]
        says::are_plans(given, qs) && says::correlates(said, of, inner, qs, p) by {
        let ps = choose|ps: Seq<means::Plan>| #[trigger]
            says::are_plans(all, ps) && says::gives_occurrences(said, of, inner, ps, p);
        let qs = lemma_below(said, of, given, all, ps);
        lemma_near(said, of, inner, qs, ps, p);
    }
}

/// The numbers that a plan finds, and the rows that pass, are those of the rules.
proof fn lemma_plan_counting(
    said: super::correlated::Rules,
    of: Correlation,
    inner: bool,
    given: Seq<Plan>,
    all: Seq<Plan>,
    joint: Plan,
    input: Plan,
    with: Plan,
    passing: Plan,
    r: Plan,
    names: Seq<Seq<opentide_semantics::value::Text>>,
)
    requires
        !looks_near(of),
        all.len() > 0,
        says::all_give_columns(said, of, given, all),
        forall|p: means::Plan| #[trigger]
            says_plan(joint.formal(), p) ==> super::detection::together(p, all),
        forall|p: means::Plan| #[trigger]
            says_plan(input.formal(), p) ==> exists|q: means::Plan| #[trigger]
                says_plan(joint.formal(), q) && says::reads_once(said, of, q, p),
        forall|p: means::Plan| #[trigger]
            says_plan(with.formal(), p) ==> exists|q: means::Plan| #[trigger]
                says_plan(input.formal(), q) && says::gives_numbers(said, of, inner, q, p, names),
        forall|p: means::Plan| #[trigger]
            says_plan(passing.formal(), p) ==> exists|q: means::Plan| #[trigger]
                says_plan(with.formal(), q) && says::gives_what_passes(of, q, p, names),
        counts_values(of) ==> forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> exists|q: means::Plan| #[trigger]
                says_plan(passing.formal(), q) && says::gives_firsts(of, q, p),
        !counts_values(of) ==> r == passing,
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> exists|qs: Seq<means::Plan>| #[trigger]
                says::are_plans(given, qs) && says::correlates(said, of, inner, qs, p),
{
    assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies exists|
        qs: Seq<means::Plan>,
    | #[trigger]
        says::are_plans(given, qs) && says::correlates(said, of, inner, qs, p) by {
        let passed = if counts_values(of) {
            choose|one: means::Plan| #[trigger]
                says_plan(passing.formal(), one) && says::gives_firsts(of, one, p)
        } else {
            p
        };
        let q = choose|q: means::Plan| #[trigger]
            says_plan(with.formal(), q) && says::gives_what_passes(of, q, passed, names);
        let read = choose|one: means::Plan| #[trigger]
            says_plan(input.formal(), one) && says::gives_numbers(said, of, inner, one, q, names);
        let all_rows = choose|one: means::Plan| #[trigger]
            says_plan(joint.formal(), one) && says::reads_once(said, of, one, read);
        let qs = lemma_counting(said, of, inner, given, all, all_rows, read, q, passed, p, names);
    }
}

} // verus!

/// The rows of a correlation; `inner` where another one names it.
#[verus_spec(r =>
    requires
        old(rules).knows(old(session).named()),
        old(rules).path().len() > 0,
        correlation_at(old(rules).documents(), old(rules).path().last()) == Some(*of),
        old(rules).documents()[old(rules).path().last()].action is None,
    ensures
        goes_on(*old(rules), old(session).named(), *final(rules), final(session).named()),
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> is_of(
                final(rules).documents(),
                named_of(final(rules).documents(), final(session).named()),
                final(rules).path(),
                *of,
                inner,
                p,
            ),
    decreases deep() + 2 - old(rules).path().len(), 2int,
)]
pub(super) fn lower(
    rules: &mut Rules<'_>,
    session: &mut Session<'_>,
    of: &Correlation,
    inner: bool,
) -> Plan {
    proof_decl! { let ghost (was, had) = (*rules, session.named()); }
    proof! { lemma_named_here(*rules, had, *of); }
    let mut inputs: Vec<Plan> = Vec::with_capacity(of.rules.len());
    let mut kept: Vec<Plan> = Vec::with_capacity(of.rules.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of.rules@.len(),
            was == *old(rules),
            goes_on(was, had, *rules, session.named()),
            forall|i: int|
                0 <= i < of.rules@.len() ==> may_name(
                    was.documents(),
                    was.path(),
                    (#[trigger] of.rules@[i]).text@,
                ),
            inputs@.len() == n,
            kept@.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] kept@[i]).formal() == inputs@[i].formal(),
            stand_for_first(
                rules.documents(),
                named_of(rules.documents(), session.named()),
                rules.path(),
                of.rules@,
                inputs@,
            ),
        decreases of.rules@.len() - n,
    ))]
    while n < of.rules.len() {
        proof_decl! { let ghost (here, so_far, parts) = (*rules, session.named(), inputs@); }
        let one = rules.reference(session, &of.rules[n]);
        proof_decl! { let ghost draft = one.formal(); }
        kept.push(one.again());
        inputs.push(one);
        proof! {
            lemma_one_more_input(
                rules.documents(),
                so_far,
                session.named(),
                rules.path(),
                of.rules@,
                parts,
                inputs@.last(),
            );
        }
        n += 1;
    }
    proof_decl! {
        let ghost (given, others) = (inputs@, kept@);
        let ghost docs = rules.documents();
        let ghost named = named_of(docs, session.named());
        let ghost path = rules.path();
    }
    let made = plan(rules.names(), session, of, inner, inputs);
    let (at, via) = (session.place(of.at), session.via());
    match made {
        Ok(plan) => {
            proof_decl! { let ghost bare = plan; }
            let r = plan.at(at, via);
            rules.has_read();
            proof! {
                lemma_found_is_of(docs, named, path, *of, inner, given, bare, r.formal());
            }
            r
        }
        Err(_) if kept.is_empty() => {
            let r = question(session, "correlation", Why::Unresolved, of.at);
            proof! {
                lemma_none_is_of(docs, named, path, *of, inner, r.formal());
            }
            r
        }
        Err(Not(name, why)) => {
            let what = Boxed::new(name, why, Vec::new());
            proof_decl! { let ghost call = what; }
            let boxed = Plan::boxed(what, kept, BoxRows::Any);
            proof_decl! { let ghost bare = boxed.formal(); }
            let r = boxed.at(at, via);
            proof! {
                lemma_boxed_is_of(docs, named, path, *of, inner, given, others, call, bare, r.formal());
            }
            r
        }
    }
}

/// The plan of a correlation over those of its rules, where it has a meaning.
#[verus_spec(r =>
    requires
        inputs@.len() == of.rules@.len(),
    ensures
        r is Ok <==> has_meaning(rules.said(), *of),
        r matches Ok(made) ==> says::finds(rules.said(), *of, inner, inputs@, made),
)]
fn plan(
    rules: &Names<'_>,
    session: &Session<'_>,
    of: &Correlation,
    inner: bool,
    inputs: Vec<Plan>,
) -> Read<Plan> {
    proof_decl! {
        let ghost said = rules.said();
        let ghost given = inputs@;
    }
    proof! { lemma_kinds(); }
    let whole = read(rules, of, inner)?;
    if whole.is_unsure(rules) {
        return Err(Not("correlation.condition", Why::Unresolved));
    }
    let steps = whole.inputs(rules, inputs)?;
    proof_decl! { let ghost all = steps@; }
    if whole.looks_near() {
        let r = whole.sequence(steps);
        proof! {
            assert(is_whole(whole, said));
            lemma_plan_near(said, *of, inner, given, all, r);
        }
        return Ok(r);
    }
    let Some(input) = joined(steps) else {
        proof! { assert(false); }
        return Err(Not("correlation", Why::Unresolved));
    };
    proof_decl! { let ghost joint = input; }
    let input = whole.once(input);
    let rows = whole.numbers(input)?;
    proof_decl! { let ghost (with, names) = (rows.plan, names_of(rows.counts@)); }
    let kept = whole.meets(session, rows)?;
    proof_decl! { let ghost passing = kept; }
    let r = if whole.kind == "value_count" {
        proof! { assert(is_whole(whole, said)); }
        whole.firsts(kept)?
    } else {
        kept
    };
    proof! {
        assert(is_whole(whole, said));
        assert((whole.kind@ == "value_count"@) == counts_values(*of));
        lemma_plan_counting(said, *of, inner, given, all, joint, input, with, passing, r, names);
    }
    Ok(r)
}

/// Whether a correlation asks for more than its condition does: for all of its rules, in order.
#[verus_spec(r =>
    ensures
        r == {
            &&& of.kind matches Some(kind) && kind.text@ == "temporal_ordered"@
            &&& of.condition matches Some(c) && asks_in_order(c, of.rules@.len() as int)
                && !wants_all(c, of.rules@.len() as int)
            &&& !is_unsure(rules.said(), *of)
        },
)]
pub(super) fn asks_for_more(rules: &Names<'_>, of: &Correlation) -> bool {
    let (Some(kind), Some(condition)) = (&of.kind, &of.condition) else {
        return false;
    };
    kind.text.as_str() == "temporal_ordered"
        && in_order(condition, of.rules.len())
        && !only_all(condition, of.rules.len())
        && !names_one_twice(rules, &of.rules)
}

/// How many seconds a unit of a `timespan` is.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => seconds(unit) == Some(n as int) && 0 < n <= 31_556_952,
            None => seconds(unit) is None,
        },
)]
const fn seconds_in(unit: char) -> Option<i64> {
    Some(match unit {
        's' => 1,
        'm' => 60,
        'h' => 3_600,
        'd' => 86_400,
        'w' => 604_800,
        // A twelfth of a mean year of the Gregorian calendar, and the year, as pySigma has them:
        // the length of a time frame that slides. A grid counts the calendar's (`months_of`).
        'M' => 2_629_746,
        'y' => 31_556_952,
        _ => return None,
    })
}

/// The `timespan` of a correlation, where it has one that is a time.
#[verus_spec(r =>
    ensures
        match r {
            Ok(within) => span(*of) == Some(within.0 as int),
            Err(_) => span(*of) is None,
        },
)]
fn within(of: &Correlation) -> Read<Duration> {
    let Some(span) = &of.timespan else {
        return Err(Not("correlation.timespan", Why::Unresolved));
    };
    let Some(seconds) = seconds_in(span.unit) else {
        return Err(Not("correlation.timespan", Why::Unsupported));
    };
    let count = span.count;
    // The most seconds that are a time, in nanoseconds.
    if count <= 0 || count > 9_223_372_036 / seconds {
        return Err(Not("correlation.timespan", Why::Unsupported));
    }
    Ok(Duration::seconds(count * seconds))
}

/// The months of a `timespan` of months or years, which a grid counts in the calendar's.
#[verus_spec(r =>
    requires
        span(*of) is Some,
    ensures
        match r {
            Some(n) => months(*of) == Some(n as int),
            None => months(*of) is None,
        },
)]
fn months_of(of: &Correlation) -> Option<i64> {
    let span = of.timespan.as_ref()?;
    match span.unit {
        'M' => Some(span.count),
        'y' => Some(12 * span.count),
        _ => None,
    }
}

/// What the parts of the lowering of a correlation start from.
#[verus_spec(r =>
    ensures
        r is Ok <==> of.kind is Some && of.unread is None && of.rules@.len() > 0 && span(*of)
            is Some,
        r matches Ok(whole) ==> is_whole(whole, rules.said()) && whole.of == of && whole.inner
            == inner,
)]
fn read<'c>(rules: &Names<'_>, of: &'c Correlation, inner: bool) -> Read<Whole<'c>> {
    let Some(kind) = &of.kind else {
        return Err(Not("correlation", Why::Unresolved));
    };
    if of.unread.is_some() || of.rules.is_empty() {
        return Err(Not("correlation", Why::Unresolved));
    }
    let within = within(of)?;
    let months = months_of(of);
    let mut nested = false;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of.rules@.len(),
            nested == exists|i: int| 0 <= i < n && #[trigger] inner_of(rules.said(), *of, i)
                is Some,
        decreases of.rules@.len() - n,
    ))]
    while n < of.rules.len() {
        let one = rules.is_correlation(&of.rules[n]);
        proof! {
            assert(one == (inner_of(rules.said(), *of, n as int) is Some));
        }
        nested = nested || one;
        n += 1;
    }
    proof! {
        let said = rules.said();
        if nested {
            let i = choose|i: int| 0 <= i < n && #[trigger] inner_of(said, *of, i) is Some;
            assert(super::correlated::inner(said, *of, i) is Some);
        }
        if says::nests(said, *of) {
            let i = choose|i: int| 0 <= i < n && #[trigger] super::correlated::inner(said, *of, i) is Some;
            assert(inner_of(said, *of, i) is Some);
        }
    }
    Ok(Whole {
        of,
        kind: kind.text.as_str(),
        within,
        months,
        nested,
        inner,
    })
}

impl Whole<'_> {
    /// The keys, each once.
    #[verus_spec(r =>
        ensures
            are_once(r@, self.of.group_by@),
    )]
    fn keys(&self) -> Vec<&Word> {
        once_each(&self.of.group_by)
    }

    /// Whether it looks for events near each other rather than counts.
    #[verus_spec(r =>
        ensures
            forall|rules: super::correlated::Rules| #[trigger] is_whole(*self, rules) ==> r
                == looks_near(*self.of),
    )]
    fn looks_near(&self) -> bool {
        let ordered = self.kind == "temporal_ordered";
        if self.kind != "temporal" && !ordered {
            return false;
        }
        match &self.of.condition {
            None => true,
            Some(of) if ordered => in_order(of, self.of.rules.len()),
            Some(of) => only_all(of, self.of.rules.len()),
        }
    }

    /// Whether nobody says what its condition counts, for its order names a rule twice.
    #[verus_spec(r =>
        requires
            is_whole(*self, rules.said()),
        ensures
            r == is_unsure(rules.said(), *self.of),
    )]
    fn is_unsure(&self, rules: &Names<'_>) -> bool {
        self.kind == "temporal_ordered"
            && self.of.condition.is_some()
            && names_one_twice(rules, &self.of.rules)
    }

    /// The fields that its condition is about, which not every type has.
    #[verus_spec(r =>
        ensures
            forall|rules: super::correlated::Rules| #[trigger] is_whole(*self, rules) ==> r@
                == fields_of(*self.of),
    )]
    fn fields(&self) -> &[Word] {
        match &self.of.condition {
            Some(of)
                if self.kind != "event_count"
                    && self.kind != "temporal"
                    && self.kind != "temporal_ordered" =>
            {
                &of.fields
            }
            _ => &[],
        }
    }

    /// The column with the time of a row.
    #[verus_spec(r =>
        ensures
            r@ == if self.nested { "sigma::time"@ } else { "$time"@ },
    )]
    fn time_column(&self) -> &'static str {
        if self.nested { TIME } else { "$time" }
    }

    /// The time of a row.
    #[verus_spec(r =>
        ensures
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Field(
                if self.nested { "sigma::time"@ } else { "$time"@ },
                None,
            ),
    )]
    fn time(&self) -> Term {
        Term::field(self.time_column(), None)
    }
}

/// Some names without repeats.
#[verus_spec(r =>
    ensures
        are_once(r@, of@),
)]
fn once_each(of: &[Word]) -> Vec<&Word> {
    proof! {
        lemma_none_once();
        assert(of@.take(0) =~= Seq::empty());
    }
    let mut all: Vec<&Word> = Vec::with_capacity(of.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of@.len(),
            so_far_once(all@, of@.take(n as int)),
        decreases of@.len() - n,
    ))]
    while n < of.len() {
        let word = &of[n];
        proof_decl! { let ghost (was, so_far) = (all@, of@.take(n as int)); }
        let there = has(&all, &word.text);
        if !there {
            all.push(word);
        }
        proof! {
            lemma_next_once(was, so_far, word, there);
            assert(of@.take(n + 1) =~= so_far.push(*word));
        }
        n += 1;
    }
    proof! {
        assert(of@.take(n as int) =~= of@);
        lemma_all_once(all@, of@);
    }
    all
}

/// Whether a text is one of some words.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < all@.len() && (#[trigger] all@[i]).text@ == text@,
)]
fn has(all: &[&Word], text: &str) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] all@[i]).text@ != text@,
        decreases all@.len() - n,
    ))]
    while n < all.len() {
        if all[n].text.as_str() == text {
            return true;
        }
        n += 1;
    }
    false
}

/// What a row without a key does.
#[verus_spec(r =>
    ensures
        exists|why: crate::form::Unknown| #[trigger]
            why.name() == "sigma:"@ + "missing_key"@ && r.formal() == crate::made::open_json(
                why,
                opentide_semantics::json::Json::List(
                    seq![MissingKey::Drop.formal(), MissingKey::Same.formal()],
                ),
            ),
        form::option::<MissingKey>(r.formal()) matches Some(c) ==> c == means::Choice::Open(
            means::Open {
                id: "sigma:"@ + "missing_key"@,
                candidates: Some(seq![MissingKey::Drop, MissingKey::Same]),
            },
        ),
)]
fn missing_key() -> Choice<MissingKey> {
    let why = unknown("missing_key");
    proof! { lemma_reads_open(why, "missing_key"@, MissingKey::Drop, MissingKey::Same); }
    Choice::open(&why, MissingKey::Drop, MissingKey::Same)
}
