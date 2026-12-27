//! A file whose correlations name each rule once.
//!
//! A correlation counts "different event types (Sigma rules matching)", and the schema of the
//! specification has its `rules` unique. One that names a rule twice, by its name and its id say, is
//! read as if it named it once, before anything is made of it. What that means is
//! `book::is_once`, and that it is what is done here is proved.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Correlation, Document, File, What, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::book::{
    all_documents, are_files_once, first_of_each, is_among, is_document_once, is_file_once,
    is_ordered, rules_of,
};
#[cfg(verus_keep_ghost)]
use super::correlated::{Rules, one_rule};
#[cfg(verus_keep_ghost)]
use super::names::files_of;
use super::names::{Names, Who};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// Whether some flags say of each word whether one before it names the same rule.
spec fn are_repeats(rules: Rules, words: Seq<Word>, flags: Seq<bool>) -> bool {
    &&& flags.len() == words.len()
    &&& forall|i: int|
        0 <= i < flags.len() ==> #[trigger] flags[i] == is_among(
            rules,
            first_of_each(rules, words.take(i)),
            words[i].text@,
        )
}

/// Whether some flags are those of a document's rules.
spec fn are_flags(rules: Rules, of: Document, flags: Seq<bool>) -> bool {
    of.what matches What::Correlation(of) ==> are_repeats(rules, of.rules@, flags)
}

/// Whether some flags are those of each of some documents.
spec fn are_all_flags(rules: Rules, of: Seq<Document>, flags: Seq<Vec<bool>>) -> bool {
    &&& flags.len() == of.len()
    &&& forall|n: int| 0 <= n < of.len() ==> are_flags(rules, of[n], (#[trigger] flags[n])@)
}

} // verus!

/// Whether one of some words, each beside whom it is of, names a rule.
#[verus_spec(r =>
    with
        Ghost(rules): Ghost<Rules>,
        Ghost(name): Ghost<Text>,
    requires
        who.is_of(rules, name),
        whos@.len() == words@.len(),
        forall|i: int| 0 <= i < whos@.len() ==> (#[trigger] whos@[i]).is_of(rules, words@[i].text@),
    ensures
        r == exists|i: int|
            0 <= i < words@.len() && one_rule(rules, (#[trigger] words@[i]).text@, name),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof reads the words")
)]
fn is_one(words: &[&Word], whos: &[Who], who: &Who) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= words@.len(),
            who.is_of(rules, name),
            whos@.len() == words@.len(),
            forall|i: int|
                0 <= i < whos@.len() ==> (#[trigger] whos@[i]).is_of(rules, words@[i].text@),
            forall|i: int| 0 <= i < k ==> !one_rule(rules, (#[trigger] words@[i]).text@, name),
        decreases words@.len() - k,
    ))]
    while k < whos.len() {
        let same = whos[k].is(who);
        proof! {
            assert(whos@[k as int].is_of(rules, words@[k as int].text@));
            assert(same == one_rule(rules, words@[k as int].text@, name));
        }
        if same {
            return true;
        }
        k += 1;
    }
    false
}

/// Whether each of some words names a rule that one before it names.
#[verus_spec(r =>
    ensures
        are_repeats(names.said(), words@, r@),
)]
fn repeats(names: &Names<'_>, words: &[Word]) -> Vec<bool> {
    proof_decl! { let ghost said = names.said(); }
    let mut flags: Vec<bool> = Vec::with_capacity(words.len());
    let mut kept: Vec<&Word> = Vec::new();
    let mut whos: Vec<Who> = Vec::new();
    let mut n = 0;
    proof! {
        assert(words@.take(0) =~= Seq::empty());
        assert(kept@.map_values(|w: &Word| *w) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            said == names.said(),
            n <= words@.len(),
            flags@.len() == n,
            forall|i: int|
                0 <= i < n ==> #[trigger] flags@[i] == is_among(
                    said,
                    first_of_each(said, words@.take(i)),
                    words@[i].text@,
                ),
            kept@.map_values(|w: &Word| *w) == first_of_each(said, words@.take(n as int)),
            whos@.len() == kept@.len(),
            forall|i: int|
                0 <= i < whos@.len() ==> (#[trigger] whos@[i]).is_of(said, kept@[i].text@),
        decreases words@.len() - n,
    ))]
    while n < words.len() {
        let word = &words[n];
        let who = names.who(&word.text);
        proof_with!(Ghost(said), Ghost(word.text@));
        let there = is_one(&kept, &whos, &who);
        proof! {
            let so_far = words@.take(n as int);
            let before = first_of_each(said, so_far);
            assert(words@.take(n + 1) =~= so_far.push(*word));
            assert(so_far.push(*word).drop_last() =~= so_far);
            assert forall|i: int| 0 <= i < kept@.len() implies *kept@[i] == #[trigger] before[i] by {
                assert(kept@.map_values(|w: &Word| *w)[i] == *kept@[i]);
            }
            if there {
                let i = choose|i: int|
                    0 <= i < kept@.len() && one_rule(
                        said,
                        (#[trigger] kept@[i]).text@,
                        word.text@,
                    );
                assert(before[i] == *kept@[i]);
            }
            if is_among(said, before, word.text@) {
                let i = choose|i: int|
                    0 <= i < before.len() && one_rule(
                        said,
                        (#[trigger] before[i]).text@,
                        word.text@,
                    );
                assert(before[i] == *kept@[i]);
            }
            assert(there == is_among(said, before, word.text@));
        }
        flags.push(there);
        if !there {
            proof_decl! { let ghost before = kept@; }
            kept.push(word);
            whos.push(who);
            proof! {
                assert(kept@.map_values(|w: &Word| *w) =~= before.map_values(|w: &Word| *w).push(
                    *word,
                ));
            }
        }
        n += 1;
    }
    flags
}

/// Whether some words name a rule twice.
#[verus_spec(r =>
    ensures
        r == super::correlated::names_one_twice(names.said(), words@),
)]
pub(super) fn names_one_twice(names: &Names<'_>, words: &[Word]) -> bool {
    proof_decl! { let ghost said = names.said(); }
    let mut before: Vec<&Word> = Vec::with_capacity(words.len());
    let mut whos: Vec<Who> = Vec::with_capacity(words.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            said == names.said(),
            n <= words@.len(),
            before@.len() == n,
            whos@.len() == n,
            forall|i: int| 0 <= i < n ==> *#[trigger] before@[i] == words@[i],
            forall|i: int|
                0 <= i < n ==> (#[trigger] whos@[i]).is_of(said, before@[i].text@),
            forall|i: int, j: int|
                0 <= i < j < n ==> !one_rule(
                    said,
                    (#[trigger] words@[i]).text@,
                    (#[trigger] words@[j]).text@,
                ),
        decreases words@.len() - n,
    ))]
    while n < words.len() {
        let word = &words[n];
        let who = names.who(&word.text);
        proof_with!(Ghost(said), Ghost(word.text@));
        let there = is_one(&before, &whos, &who);
        if there {
            proof! {
                let i = choose|i: int|
                    0 <= i < before@.len() && one_rule(
                        said,
                        (#[trigger] before@[i]).text@,
                        word.text@,
                    );
                assert(one_rule(said, words@[i].text@, words@[n as int].text@));
            }
            return true;
        }
        proof! {
            assert forall|i: int| 0 <= i < n implies !one_rule(
                said,
                (#[trigger] words@[i]).text@,
                words@[n as int].text@,
            ) by {
                assert(*before@[i] == words@[i]);
            }
        }
        before.push(word);
        whos.push(who);
        n += 1;
    }
    false
}

/// Some words but for those that name a rule again.
#[verus_spec(r =>
    with
        Ghost(rules): Ghost<Rules>,
    requires
        are_repeats(rules, words@, flags@),
    ensures
        r@ == first_of_each(rules, words@),
)]
#[expect(
    clippy::explicit_counter_loop,
    reason = "the words are moved, and Verus does not read `enumerate`"
)]
fn without(words: Vec<Word>, flags: &[bool]) -> Vec<Word> {
    proof_decl! { let ghost all = words@; }
    let mut kept: Vec<Word> = Vec::with_capacity(words.len());
    let mut n = 0;
    proof! { assert(all.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            n == iter.index(),
            are_repeats(rules, all, flags@),
            kept@ == first_of_each(rules, all.take(n as int)),
    ))]
    for word in words {
        proof! {
            let so_far = all.take(n as int);
            assert(all.take(n + 1) =~= so_far.push(word));
            assert(so_far.push(word).drop_last() =~= so_far);
        }
        if !flags[n] {
            kept.push(word);
        }
        n += 1;
    }
    proof! { assert(all.take(n as int) =~= all); }
    kept
}

/// For each of some documents that is a correlation, whether each of its rules is named again.
#[verus_spec(r =>
    ensures
        are_all_flags(names.said(), documents@, r@),
)]
fn flags_of(names: &Names<'_>, documents: &[Document]) -> Vec<Vec<bool>> {
    let mut all: Vec<Vec<bool>> = Vec::with_capacity(documents.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= documents@.len(),
            all@.len() == n,
            forall|i: int|
                0 <= i < n ==> are_flags(names.said(), documents@[i], (#[trigger] all@[i])@),
        decreases documents@.len() - n,
    ))]
    while n < documents.len() {
        let flags = match &documents[n].what {
            What::Correlation(of) => repeats(names, &of.rules),
            _ => Vec::new(),
        };
        all.push(flags);
        n += 1;
    }
    all
}

/// The places in `rules` that are left out, each with the number of its document.
// unproved(pending #5454)
#[verus_verify(external_body)]
fn left(documents: &[Document], flags: &[Vec<bool>]) -> Vec<(usize, ByteSpan)> {
    let mut places = Vec::new();
    for (n, (document, flags)) in documents.iter().zip(flags).enumerate() {
        if let What::Correlation(of) = &document.what
            && of
                .kind
                .as_ref()
                .is_none_or(|kind| kind.text != "temporal_ordered")
        {
            let again = of.rules.iter().zip(flags).filter(|(_, again)| **again);
            places.extend(again.map(|(rule, _)| (n, rule.at)));
        }
    }
    places
}

/// A document that, where it is a correlation, names each rule once.
#[verus_spec(r =>
    with
        Ghost(rules): Ghost<Rules>,
    requires
        are_flags(rules, of, flags@),
    ensures
        is_document_once(rules, of, r),
)]
fn document(of: Document, flags: &[bool]) -> Document {
    let Document {
        at,
        title,
        id,
        name,
        action,
        what,
    } = of;
    let what = match what {
        What::Correlation(of) => {
            let ordered = match &of.kind {
                Some(kind) => kind.text.as_str() == "temporal_ordered",
                None => false,
            };
            proof! { assert(ordered == is_ordered(of)); }
            if ordered {
                What::Correlation(of)
            } else {
                proof_with!(Ghost(rules));
                let once = without(of.rules, flags);
                What::Correlation(Correlation { rules: once, ..of })
            }
        }
        other => other,
    };
    Document {
        at,
        title,
        id,
        name,
        action,
        what,
    }
}

/// A file whose correlations name each rule once.
#[verus_spec(r =>
    with
        Ghost(rules): Ghost<Rules>,
    requires
        are_all_flags(rules, of.documents@, flags@),
    ensures
        is_file_once(rules, of, r),
)]
fn file(of: File, flags: &[Vec<bool>]) -> File {
    let File {
        documents,
        replaced,
    } = of;
    proof_decl! { let ghost given = documents@; }
    let mut all: Vec<Document> = Vec::with_capacity(documents.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            all@.len() == iter.index(),
            are_all_flags(rules, given, flags@),
            forall|i: int|
                0 <= i < all@.len() ==> is_document_once(rules, given[i], #[trigger] all@[i]),
    ))]
    for one in documents {
        let n = all.len();
        proof! { assert(are_flags(rules, given[n as int], flags@[n as int]@)); }
        proof_with!(Ghost(rules));
        let one = document(one, &flags[n]);
        all.push(one);
    }
    File {
        documents: all,
        replaced,
    }
}

/// What [`files`] makes.
#[verus_verify]
pub(super) struct Once<'n> {
    pub own: File,
    pub others: Vec<(&'n str, File)>,
    /// The places in the file that say a rule again, each with the number of its document.
    pub left: Vec<(usize, ByteSpan)>,
}

/// A file and those beside it, whose correlations name each rule once.
#[verus_spec(r =>
    ensures
        is_file_once(rules_of(all_documents(own, files_of(others@))), own, r.own),
        are_files_once(
            rules_of(all_documents(own, files_of(others@))),
            files_of(others@),
            files_of(r.others@),
        ),
)]
pub(super) fn files<'n>(own: File, others: Vec<(&'n str, File)>) -> Once<'n> {
    proof_decl! {
        let ghost rules = rules_of(all_documents(own, files_of(others@)));
        let ghost given = others@;
    }
    let mut beside: Vec<Vec<Vec<bool>>> = Vec::with_capacity(others.len());
    let names = Names::new(&own, &others);
    let flags = flags_of(&names, &own.documents);
    let left = left(&own.documents, &flags);
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= others@.len(),
            others@ == given,
            names.said() == rules,
            beside@.len() == n,
            forall|i: int|
                0 <= i < n ==> are_all_flags(rules, given[i].1.documents@, (#[trigger] beside@[i])@),
        decreases others@.len() - n,
    ))]
    while n < others.len() {
        beside.push(flags_of(&names, &others[n].1.documents));
        n += 1;
    }
    proof_with!(Ghost(rules));
    let own = file(own, &flags);
    let mut all: Vec<(&'n str, File)> = Vec::with_capacity(others.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            all@.len() == iter.index(),
            beside@.len() == given.len(),
            forall|i: int|
                0 <= i < given.len() ==> are_all_flags(
                    rules,
                    given[i].1.documents@,
                    (#[trigger] beside@[i])@,
                ),
            forall|i: int|
                0 <= i < all@.len() ==> is_file_once(rules, given[i].1, (#[trigger] all@[i]).1),
    ))]
    for (name, other) in others {
        let n = all.len();
        proof! { assert(are_all_flags(rules, given[n as int].1.documents@, beside@[n as int]@)); }
        proof_with!(Ghost(rules));
        let once = file(other, &beside[n]);
        all.push((name, once));
    }
    Once {
        own,
        others: all,
        left,
    }
}
