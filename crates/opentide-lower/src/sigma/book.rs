//! What a file of Sigma rules, correlations and filters is lowered to: which rule a name is of,
//! which rules have their rows in `main` (those that nobody names, and those that a correlation
//! with `generate` names), and that the module has a plan for each rule that says what the rule
//! means (`detection`, `correlation`), where a correlation reads the plans of the rules it names.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use opentide_sigma::rule::{Correlation, Document, File, Filter, What, Word};
use vstd::prelude::*;

use super::correlated::{Rules, has_meaning, one_rule};
use super::correlation::says::correlates;
use super::detection::{is_rule, joins};
use super::meaning::uuid_of;
use crate::words::{Clock, Dialect};

verus! {

/// The documents of a file and of those beside it, the file's own first.
pub(super) open spec fn all_documents(own: File, others: Seq<File>) -> Seq<Document> {
    own.documents@ + others.map_values(|file: File| file.documents@).flatten()
}

/// The filters among some documents. One with `action` is a part of a collection of Sigma 1, which
/// is a question of its own.
pub(super) open spec fn filters_among(all: Seq<Document>) -> Seq<Filter> {
    all.filter(|d: Document| d.what is Filter && d.action is None).map_values(
        |d: Document|
            match d.what {
                What::Filter(of) => of,
                _ => arbitrary(),
            },
    )
}

/// What a name is looked up by: a UUID however it is written, any other text as it is.
pub open spec fn key_of(name: Text) -> Text {
    match uuid_of(name) {
        Some(digits) => digits,
        None => name,
    }
}

/// Whether a word is one that a name is of.
pub(super) open spec fn is_word(word: Option<Word>, name: Text) -> bool {
    word matches Some(word) && key_of(word.text@) == key_of(name)
}

/// Whether a document is a rule of this name: "by id or name"; a filter is none.
pub(super) open spec fn is_called(d: Document, name: Text) -> bool {
    !(d.what is Filter) && (is_word(d.id, name) || is_word(d.name, name))
}

/// The first of some documents, from one on, that is a rule of this name.
pub(super) open spec fn find_from(all: Seq<Document>, name: Text, from: nat) -> Option<int>
    decreases all.len() - from,
{
    if from >= all.len() {
        None
    } else if is_called(all[from as int], name) {
        Some(from as int)
    } else {
        find_from(all, name, from + 1)
    }
}

/// The rules that a correlation may name.
pub(super) open spec fn rules_of(all: Seq<Document>) -> Rules {
    Rules {
        find: |name: Text| find_from(all, name, 0),
        correlation: |n: int| correlation_at(all, n),
    }
}

/// The correlation that a document is, where it is one.
pub(super) open spec fn correlation_at(all: Seq<Document>, n: int) -> Option<Correlation> {
    match all[n].what {
        What::Correlation(of) => Some(of),
        _ => None,
    }
}

/// Whether one rule names another: a correlation the rules it is of.
pub(super) open spec fn names(all: Seq<Document>, n: int, other: int) -> bool {
    &&& all[n].action is None
    &&& correlation_at(all, n) matches Some(of) && exists|k: int|
        0 <= k < of.rules@.len() && find_from(all, (#[trigger] of.rules@[k]).text@, 0) == Some(
            other,
        )
}

/// Whether each of some rules names the next.
pub(super) open spec fn is_path(all: Seq<Document>, path: Seq<int>) -> bool {
    &&& forall|i: int| 0 <= i < path.len() ==> 0 <= #[trigger] path[i] < all.len()
    &&& forall|i: int|
        #![trigger path[i]]
        0 <= i && i + 1 < path.len() ==> names(all, path[i], path[i + 1])
}

/// Whether a rule is one of the first `own` that is lowered by itself where nobody names it: not a
/// filter, but where that is a part of a collection of Sigma 1.
pub(super) open spec fn is_own_rule(all: Seq<Document>, own: nat, n: int) -> bool {
    0 <= n < own && (all[n].action is Some || !(all[n].what is Filter))
}

/// Whether a rule of the file names a document.
pub(super) open spec fn is_named(all: Seq<Document>, own: nat, n: int) -> bool {
    exists|m: int| #[trigger] is_own_rule(all, own, m) && names(all, m, n)
}

/// Whether each main that a rule of the file names is one only because nothing else leads to it: no
/// path to it starts at a main that nobody names, or at one that stands before it.
pub(super) open spec fn are_needed(all: Seq<Document>, own: nat, mains: Seq<int>) -> bool {
    forall|i: int, j: int, path: Seq<int>|
        0 <= i < mains.len() && 0 <= j < mains.len() && is_named(all, own, mains[i])
            && #[trigger] is_path(all, path) && path.len() > 0 && path[0] == #[trigger] mains[j]
            && path.last() == #[trigger] mains[i] ==> is_named(all, own, mains[j]) && i <= j
}

/// Whether some rules are those that the file finds: each once and in their order, every one that
/// no rule of the file names, and so many that each rule of the file is one or is named by way of
/// one. One that a rule of the file names is among them only where it has to be.
pub(super) open spec fn are_mains(all: Seq<Document>, own: nat, mains: Seq<int>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < mains.len() ==> #[trigger] mains[i] < #[trigger] mains[j]
    &&& forall|i: int| 0 <= i < mains.len() ==> is_own_rule(all, own, #[trigger] mains[i])
    &&& forall|n: int| #[trigger]
        is_own_rule(all, own, n) && !(exists|m: int| #[trigger]
            is_own_rule(all, own, m) && names(all, m, n)) ==> mains.contains(n)
    &&& forall|n: int| #[trigger]
        is_own_rule(all, own, n) ==> exists|path: Seq<int>| #[trigger]
            is_path(all, path) && path.len() > 0 && mains.contains(path[0]) && path.last() == n
    &&& are_needed(all, own, mains)
}

/// Whether a plan reads every event there is.
pub(super) open spec fn reads_all(p: means::Plan) -> bool {
    p matches means::Plan::Source { names, clock, window } && names == seq!["*"@] && clock
        == means::Choice::Set(Clock::Time) && window is Run
}

/// Whether a plan is a question to the product: which events something finds of which nobody says
/// what it means, or which rule it is.
pub(super) open spec fn is_a_question(p: means::Plan) -> bool {
    p matches means::Plan::Filter { input, condition } && reads_all(*input) && (
    condition matches means::Predicate::Truth(of) && of is Opaque)
}

/// Whether a plan is a question to the product for the rows of a rule, over every event.
pub(super) open spec fn asks_every_event(p: means::Plan) -> bool {
    p matches means::Plan::Opaque { inputs, .. } && inputs.len() == 1 && reads_all(inputs[0])
}

/// How many correlations may name one another in a chain.
pub(super) open spec fn deep() -> int {
    16
}

/// The plans with names, in the order they were made: the name of each and the rule it is of.
pub(super) type Named = Seq<(Text, int)>;

/// Whether a plan is what a word stands for in a rule that is reached by `path`: the plan with the
/// rows of the rule it names. Where no rule has that name, it is a question about each event.
///
/// Where the rule names itself by way of others or is too deep, it is a question too. For a
/// correlation the product is asked for its rows: the correlation that names it reads their times
/// from columns that no event has, so a question about each event would find nothing, whatever the
/// product answers.
pub(super) open spec fn stands_for(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    word: Text,
    q: means::Plan,
) -> bool {
    match find_from(all, word, 0) {
        None => is_a_question(q),
        Some(n) => {
            ||| exists|k: int|
                0 <= k < named.len() && (#[trigger] named[k]).1 == n && q == (means::Plan::Ref {
                    plan: named[k].0,
                })
            ||| (path.contains(n) || path.len() > deep()) && if all[n].action is None
                && correlation_at(all, n) is Some {
                asks_every_event(q)
            } else {
                is_a_question(q)
            }
        },
    }
}

/// Whether some plans are those of the rules that a correlation names.
pub(super) open spec fn stand_for(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    of: Correlation,
    qs: Seq<means::Plan>,
) -> bool {
    &&& qs.len() == of.rules@.len()
    &&& forall|k: int|
        0 <= k < qs.len() ==> stands_for(all, named, path, of.rules@[k].text@, #[trigger] qs[k])
}

/// Whether a plan is a question over the plans of the rules that a correlation names, or, where it
/// names none, over every event.
pub(super) open spec fn asks_over(p: means::Plan, qs: Seq<means::Plan>) -> bool {
    if qs.len() == 0 {
        is_a_question(p)
    } else {
        p matches means::Plan::Opaque { inputs, .. } && inputs == qs
    }
}

/// Whether a plan is what a correlation finds in the rows of the rules it names, which was reached
/// by `path`. Where it has no meaning, it is a question over those rows.
pub(super) open spec fn is_of(
    all: Seq<Document>,
    named: Named,
    path: Seq<int>,
    of: Correlation,
    inner: bool,
    p: means::Plan,
) -> bool {
    exists|qs: Seq<means::Plan>| #[trigger]
        stand_for(all, named, path, of, qs) && if has_meaning(rules_of(all), of) {
            correlates(rules_of(all), of, inner, qs, p)
        } else {
            asks_over(p, qs)
        }
}

/// Whether a plan is what the rule `n` finds, which was reached by `path`; `inner` where a
/// correlation names it. A path has no rule twice: one that would come again is not lowered, but
/// stands as a question.
pub(super) open spec fn is_lowered(
    all: Seq<Document>,
    dialect: Dialect,
    named: Named,
    path: Seq<int>,
    n: int,
    inner: bool,
    p: means::Plan,
) -> bool {
    &&& is_path(all, path)
    &&& path.no_duplicates()
    &&& path.len() > 0
    &&& path.last() == n
    &&& if all[n].action is Some {
        is_a_question(p)
    } else {
        match all[n].what {
            What::Detection(of) => is_rule(p, dialect, all[n], of, filters_among(all)),
            What::Correlation(of) => is_of(all, named, path, of, inner, p),
            What::Filter(_) => false,
        }
    }
}

/// Whether the plans with names are what their rules find, each made of those before it.
pub(super) open spec fn are_lowered(
    all: Seq<Document>,
    dialect: Dialect,
    named: Named,
    plans: Map<Text, means::Plan>,
) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0
            && named[i].1 != named[j].1
    &&& forall|k: int|
        0 <= k < named.len() ==> {
            &&& plans.contains_key((#[trigger] named[k]).0)
            &&& named[k].0 != "main"@
            &&& exists|path: Seq<int>| #[trigger]
                is_lowered(all, dialect, named.take(k), path, named[k].1, true, plans[named[k].0])
        }
}

// ---- `main` ----
//
// The specification of correlation rules says of `generate` that it "defines if the rules referred
// from the correlation rule should be converted as stand-alone rules or if only the correlation
// query should be generated (default)". It says so of every correlation of a file, also of one that
// another correlation names.
/// Whether a document is a correlation whose `generate` counts: one of the mains, or one that they
/// name, by way of however many.
pub(super) open spec fn generates(all: Seq<Document>, mains: Seq<int>, m: int) -> bool {
    &&& exists|path: Seq<int>| #[trigger]
        is_path(all, path) && path.len() > 0 && mains.contains(path[0]) && path.last() == m
    &&& all[m].action is None
    &&& correlation_at(all, m) matches Some(of) && of.generate
}

/// Whether some rules are those whose rows `generate` adds to those of the mains: every rule that
/// such a correlation names and that is no main, each once and in the order of the documents.
pub(super) open spec fn are_raised(all: Seq<Document>, mains: Seq<int>, raised: Seq<int>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < raised.len() ==> #[trigger] raised[i] < #[trigger] raised[j]
    &&& forall|i: int|
        0 <= i < raised.len() ==> !mains.contains(#[trigger] raised[i]) && exists|m: int|
         #[trigger]
            generates(all, mains, m) && names(all, m, raised[i])
    &&& forall|m: int, n: int| #[trigger]
        generates(all, mains, m) && #[trigger] names(all, m, n) && !mains.contains(n)
            ==> raised.contains(n)
}

/// Whether no rule has a word.
pub(super) open spec fn has_no_rule(all: Seq<Document>) -> spec_fn(Word) -> bool {
    |word: Word| find_from(all, word.text@, 0) is None
}

/// How many words no rule has, in the correlations among the first `n` documents whose `generate`
/// counts.
pub(super) open spec fn without_a_rule(all: Seq<Document>, mains: Seq<int>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        without_a_rule(all, mains, (n - 1) as nat) + if generates(all, mains, n - 1) {
            correlation_at(all, n - 1)->0.rules@.filter(has_no_rule(all)).len()
        } else {
            0
        }
    }
}

/// Whether a plan is the part of `main` at `i`. First come the mains, each with its own rows. Then
/// the rules that `generate` adds, each with the rows of the one plan it has by name. Then, for
/// each word of such a correlation that no rule has, a question.
pub(super) open spec fn is_part(
    all: Seq<Document>,
    dialect: Dialect,
    named: Named,
    mains: Seq<int>,
    raised: Seq<int>,
    i: int,
    p: means::Plan,
) -> bool {
    if i < mains.len() {
        is_lowered(all, dialect, named, seq![mains[i]], mains[i], false, p)
    } else if i < mains.len() + raised.len() {
        exists|k: int|
            0 <= k < named.len() && (#[trigger] named[k]).1 == raised[i - mains.len()] && p == (
            means::Plan::Ref { plan: named[k].0 })
    } else {
        is_a_question(p)
    }
}

/// Whether a module is what a file finds, with the files beside it, where each correlation names a
/// rule once.
pub(super) open spec fn is_book(
    m: means::Module,
    dialect: Dialect,
    own: File,
    others: Seq<File>,
) -> bool {
    let all = all_documents(own, others);
    exists|named: Named, mains: Seq<int>, raised: Seq<int>|
        {
            &&& #[trigger] are_lowered(all, dialect, named, m.plans)
            &&& #[trigger] are_mains(all, own.documents@.len(), mains)
            &&& #[trigger] are_raised(all, mains, raised)
            &&& mains.len() > 0
            &&& m.plans.contains_key("main"@)
            &&& joins(
                m.plans["main"@],
                mains.len() + raised.len() + without_a_rule(all, mains, all.len()),
                |i: int, one: means::Plan| is_part(all, dialect, named, mains, raised, i, one),
            )
        }
}

// ---- a rule that a correlation names twice ----
//
// "It specified the count of different event types (Sigma rules matching)", and the schema of the
// specification has the items of `rules` unique. An id and a name can be of one rule, though.
/// Whether one of some words names the rule that a text names.
pub(super) open spec fn is_among(rules: Rules, words: Seq<Word>, name: Text) -> bool {
    exists|i: int| 0 <= i < words.len() && one_rule(rules, (#[trigger] words[i]).text@, name)
}

/// Some words but for each that names a rule which one before it names.
pub(super) open spec fn first_of_each(rules: Rules, words: Seq<Word>) -> Seq<Word>
    decreases words.len(),
{
    if words.len() == 0 {
        Seq::empty()
    } else {
        let before = first_of_each(rules, words.drop_last());
        if is_among(rules, before, words.last().text@) {
            before
        } else {
            before.push(words.last())
        }
    }
}

/// Whether the order of `rules` says something: "the events appear in the order provided in the
/// rule attribute". There a rule that comes again asks for an event of it again.
pub(super) open spec fn is_ordered(of: Correlation) -> bool {
    of.kind matches Some(kind) && kind.text@ == "temporal_ordered"@
}

/// Whether a correlation is another one that names each rule once.
pub(super) open spec fn is_once(rules: Rules, of: Correlation, once: Correlation) -> bool {
    &&& once == Correlation { rules: once.rules, ..of }
    &&& once.rules@ == if is_ordered(of) {
        of.rules@
    } else {
        first_of_each(rules, of.rules@)
    }
}

/// Whether a document is another one, but that a correlation names each rule once.
pub(super) open spec fn is_document_once(rules: Rules, of: Document, once: Document) -> bool {
    match of.what {
        What::Correlation(correlation) => {
            &&& once == Document { what: once.what, ..of }
            &&& once.what matches What::Correlation(names) && is_once(rules, correlation, names)
        },
        _ => once == of,
    }
}

/// Whether a file has the documents of another one, so changed.
pub(super) open spec fn is_file_once(rules: Rules, of: File, once: File) -> bool {
    &&& once.replaced == of.replaced
    &&& once.documents@.len() == of.documents@.len()
    &&& forall|n: int|
        0 <= n < of.documents@.len() ==> is_document_once(
            rules,
            of.documents@[n],
            #[trigger] once.documents@[n],
        )
}

/// Whether some files are others, each so changed.
pub(super) open spec fn are_files_once(rules: Rules, of: Seq<File>, once: Seq<File>) -> bool {
    &&& once.len() == of.len()
    &&& forall|n: int| 0 <= n < of.len() ==> is_file_once(rules, of[n], #[trigger] once[n])
}

/// Whether a module is what a file finds, with the files beside it, whichever rules its
/// correlations name twice.
pub(super) open spec fn finds_what_it_says(
    m: means::Module,
    dialect: Dialect,
    own: File,
    others: Seq<File>,
) -> bool {
    let rules = rules_of(all_documents(own, others));
    exists|once: File, beside: Seq<File>|
        {
            &&& #[trigger] is_file_once(rules, own, once)
            &&& #[trigger] are_files_once(rules, others, beside)
            &&& is_book(m, dialect, once, beside)
        }
}

} // verus!
