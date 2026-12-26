//! A file whose correlations name each rule once.
//!
//! A correlation counts "different event types (Sigma rules matching)", and the schema of the
//! specification has its `rules` unique. One that names a rule twice, by its name and its id say, is
//! read as if it named it once, before anything is made of it. What that means is
//! `book::is_once`, and that it is what is done here is proved.
use opentide_sigma::rule::{Correlation, Document, File, What, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::book::{
    all_documents, are_files_once, first_of_each, is_among, is_document_once, is_file_once,
    is_ordered, rules_of,
};
#[cfg(verus_keep_ghost)]
use super::correlated::{Rules, one_rule};
use super::names::Names;
#[cfg(verus_keep_ghost)]
use super::names::files_of;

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

/// Whether each of some words names a rule that one before it names.
#[verus_spec(r =>
    ensures
        are_repeats(names.said(), words@, r@),
)]
fn repeats(names: &Names<'_>, words: &[Word]) -> Vec<bool> {
    proof_decl! { let ghost said = names.said(); }
    let mut flags: Vec<bool> = Vec::with_capacity(words.len());
    let mut kept: Vec<&Word> = Vec::new();
    let mut found: Vec<Option<usize>> = Vec::new();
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
            found@.len() == kept@.len(),
            forall|i: int|
                0 <= i < found@.len() ==> match #[trigger] found@[i] {
                    Some(at) => (said.find)(kept@[i].text@) == Some(at as int),
                    None => (said.find)(kept@[i].text@) is None,
                },
        decreases words@.len() - n,
    ))]
    while n < words.len() {
        let word = &words[n];
        let at = names.find(&word.text);
        let mut there = false;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= kept@.len(),
                found@.len() == kept@.len(),
                there == exists|i: int|
                    0 <= i < k && one_rule(
                        said,
                        (#[trigger] kept@[i]).text@,
                        word.text@,
                    ),
                match at {
                    Some(at) => (said.find)(word.text@) == Some(at as int),
                    None => (said.find)(word.text@) is None,
                },
                forall|i: int|
                    0 <= i < found@.len() ==> match #[trigger] found@[i] {
                        Some(at) => (said.find)(kept@[i].text@) == Some(at as int),
                        None => (said.find)(kept@[i].text@) is None,
                    },
            decreases kept@.len() - k,
        ))]
        while k < kept.len() {
            let same = match (found[k], at) {
                (Some(one), Some(other)) => one == other,
                (None, None) => kept[k].text == word.text,
                _ => false,
            };
            proof! {
                assert(same == one_rule(said, kept@[k as int].text@, word.text@));
            }
            there = there || same;
            k += 1;
        }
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
            found.push(at);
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

/// Some words but for those that name a rule again.
#[verus_spec(r =>
    with
        Ghost(rules): Ghost<Rules>,
    requires
        are_repeats(rules, words@, flags@),
    ensures
        r@ == first_of_each(rules, words@),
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
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            n == iter.index(),
            all@.len() == n,
            are_all_flags(rules, given, flags@),
            forall|i: int| 0 <= i < n ==> is_document_once(rules, given[i], #[trigger] all@[i]),
    ))]
    for one in documents {
        proof! { assert(are_flags(rules, given[n as int], flags@[n as int]@)); }
        proof_with!(Ghost(rules));
        let one = document(one, &flags[n]);
        all.push(one);
        n += 1;
    }
    File {
        documents: all,
        replaced,
    }
}

/// A file and those beside it, whose correlations name each rule once.
#[verus_spec(r =>
    ensures
        is_file_once(rules_of(all_documents(own, files_of(others@))), own, r.0),
        are_files_once(
            rules_of(all_documents(own, files_of(others@))),
            files_of(others@),
            files_of(r.1@),
        ),
)]
pub(super) fn files<'n>(own: File, others: Vec<(&'n str, File)>) -> (File, Vec<(&'n str, File)>) {
    proof_decl! {
        let ghost rules = rules_of(all_documents(own, files_of(others@)));
        let ghost given = others@;
    }
    let mut beside: Vec<Vec<Vec<bool>>> = Vec::with_capacity(others.len());
    let names = Names::new(&own, &others);
    let flags = flags_of(&names, &own.documents);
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
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            n == iter.index(),
            all@.len() == n,
            beside@.len() == given.len(),
            forall|i: int|
                0 <= i < given.len() ==> are_all_flags(
                    rules,
                    given[i].1.documents@,
                    (#[trigger] beside@[i])@,
                ),
            forall|i: int| 0 <= i < n ==> is_file_once(rules, given[i].1, (#[trigger] all@[i]).1),
    ))]
    for (name, other) in others {
        proof! { assert(are_all_flags(rules, given[n as int].1.documents@, beside@[n as int]@)); }
        proof_with!(Ghost(rules));
        let once = file(other, &beside[n]);
        all.push((name, once));
        n += 1;
    }
    (own, all)
}
