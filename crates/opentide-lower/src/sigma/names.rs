//! The documents of a file and of those beside it, by the names that a correlation has for them.
//!
//! What a name is of is `book::find_from`, and which rules a file finds is `book::are_mains`:
//! what is here is proved to answer so.
use opentide_sigma::rule::{Correlation, Document, File, What, Word};
use vstd::hash_map::StringHashMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::book::{all_documents, are_mains, filters_among, find_from, key_of, names, rules_of};
#[cfg(verus_keep_ghost)]
use super::correlated;
use super::detection::{Added, uuid};
#[cfg(verus_keep_ghost)]
use super::detection::bare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// The files beside a file, without their names.
pub(super) open spec fn files_of(others: Seq<(&str, File)>) -> Seq<File> {
    others.map_values(|f: (&str, File)| f.1)
}

} // verus!

/// What a rule is looked up by, when a correlation names it: the UUID that a text writes, else the
/// text. An id and a name are looked up alike.
#[verus_spec(r =>
    ensures
        r@ == key_of(text@),
)]
fn key(text: &str) -> String {
    match detection::uuid(text) {
        Some(digits) => digits,
        None => text.to_owned(),
    }
}

/// The filters of the file and of its context, in their order.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        bare(r@) == filters_among(all_documents(*own, files_of(others@))),
)]
pub(super) fn filters<'r>(own: &'r File, others: &'r [(&'r str, File)]) -> Vec<Added<'r>> {
    let own = own.documents.iter().map(|d| (d, None));
    let others = others
        .iter()
        .flat_map(|(name, file)| file.documents.iter().map(|d| (d, Some(*name))));
    own.chain(others)
        // One with `action` is a part of a collection of Sigma 1, which is one box.
        .filter_map(|(document, file)| match &document.what {
            What::Filter(of) if document.action.is_none() => Some(Added {
                of,
                at: document.at,
                name: format!("filter::{}", titled(document)),
                file,
            }),
            _ => None,
        })
        .collect()
}

/// What a person calls a document.
// unproved(no-promise): what a person calls a document
fn titled(document: &Document) -> &str {
    let title = document.title.as_ref().or(document.id.as_ref());
    title.map_or("", |t| t.text.as_str())
}

/// The documents of a file and of those beside it.
#[verus_verify]
pub(super) struct Names<'r> {
    /// Each document, the file's own first, and for one of the context the name of its file.
    all: Vec<(&'r Document, Option<&'r str>)>,
    /// How many are the file's own.
    own: usize,
    /// Which document a name is of, by the [`key`] of its id and of its name: the first.
    by_name: StringHashMap<usize>,
}

verus! {

impl Names<'_> {
    /// The documents, the file's own first.
    pub(super) closed spec fn documents(self) -> Seq<Document> {
        self.all@.map_values(|d: (&Document, Option<&str>)| *d.0)
    }

    /// How many are the file's own.
    pub(super) closed spec fn count(self) -> nat {
        self.own as nat
    }

    /// The rules that a correlation may name, as its meaning has them.
    pub(super) open spec fn said(self) -> correlated::Rules {
        rules_of(self.documents())
    }
}

} // verus!

#[verus_verify]
impl<'r> Names<'r> {
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r.documents() == all_documents(*own, files_of(others@)),
            r.count() == own.documents@.len(),
    )]
    pub(super) fn new(own: &'r File, others: &'r [(&'r str, File)]) -> Self {
        let mut all: Vec<_> = own.documents.iter().map(|d| (d, None)).collect();
        for (name, file) in others {
            all.extend(file.documents.iter().map(|d| (d, Some(*name))));
        }
        let mut by_name = StringHashMap::new();
        for (n, (document, _)) in all.iter().enumerate() {
            if matches!(document.what, What::Filter(_)) {
                continue;
            }
            for word in [&document.id, &document.name].into_iter().flatten() {
                let key = key(&word.text);
                if !by_name.contains_key(&key) {
                    by_name.insert(key, n);
                }
            }
        }
        Self {
            all,
            own: own.documents.len(),
            by_name,
        }
    }

    /// How many documents there are.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == self.documents().len(),
    )]
    pub(super) fn len(&self) -> usize {
        self.all.len()
    }

    /// A document, and for one of the context the name of its file.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            match r {
                Some((document, file)) => n < self.documents().len() && *document
                    == self.documents()[n as int] && (file is None <==> n < self.count()),
                None => n >= self.documents().len(),
            },
    )]
    pub(super) fn document(&self, n: usize) -> Option<(&'r Document, Option<&'r str>)> {
        self.all.get(n).copied()
    }

    /// The rule that a text names.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            match r {
                Some(n) => n < self.documents().len() && find_from(self.documents(), name@, 0)
                    == Some(n as int),
                None => find_from(self.documents(), name@, 0) is None,
            },
    )]
    pub(super) fn find(&self, name: &str) -> Option<usize> {
        self.by_name.get(&key(name)).copied()
    }

    /// The rules that one names, where it is a correlation.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|other: int| #[trigger]
                names(self.documents(), n as int, other) <==> exists|i: int|
                    0 <= i < r@.len() && #[trigger] r@[i] == other,
    )]
    fn named_by(&self, n: usize) -> Vec<usize> {
        let mut found = Vec::new();
        if let Some((document, _)) = self.document(n)
            && document.action.is_none()
            && let What::Correlation(of) = &document.what
        {
            for word in &of.rules {
                found.extend(self.find(&word.text));
            }
        }
        found
    }

    /// The file's rules that no correlation of it names. Of those that only name each other, the
    /// first is one too, so that every rule of the file is reached.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            are_mains(self.documents(), self.count(), r@.map_values(|n: usize| n as int)),
    )]
    pub(super) fn mains(&self) -> Vec<usize> {
        let own: Vec<usize> = (self.all.iter().take(self.own).enumerate())
            .filter(|(_, (d, _))| {
                // A filter is of the rules it is for, but where it is a part of a collection of
                // Sigma 1 nobody says what it is.
                d.action.is_some() || !matches!(d.what, What::Filter(_))
            })
            .map(|(n, _)| n)
            .collect();
        let mut named = vec![false; self.all.len()];
        for n in &own {
            for other in self.named_by(*n) {
                named[other] = true;
            }
        }
        let mut mains: Vec<usize> = own.iter().copied().filter(|n| !named[*n]).collect();
        let mut reached = vec![false; self.all.len()];
        let mut next = mains.clone();
        let mut rest = own.into_iter();
        loop {
            while let Some(n) = next.pop() {
                if !reached[n] {
                    reached[n] = true;
                    next.extend(self.named_by(n));
                }
            }
            let Some(n) = rest.find(|n| !reached[*n]) else {
                break;
            };
            mains.push(n);
            next.push(n);
        }
        mains.sort_unstable();
        mains
    }

    /// Whether what a correlation names is one itself.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == ((self.said().find)(word.text@) matches Some(n) && (self.said().correlation)(n)
                is Some),
    )]
    pub(super) fn is_correlation(&self, word: &Word) -> bool {
        self.correlation(word).is_some()
    }

    /// The correlation that a name is of.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            match r {
                Some(of) => (self.said().find)(word.text@) matches Some(n) && (
                self.said().correlation)(n) == Some(*of),
                None => (self.said().find)(word.text@) matches Some(n) ==> (
                self.said().correlation)(n) is None,
            },
    )]
    pub(super) fn correlation(&self, word: &Word) -> Option<&'r Correlation> {
        let (document, _) = self.document(self.find(&word.text)?)?;
        match &document.what {
            What::Correlation(of) => Some(of),
            _ => None,
        }
    }

    /// Whether two names are of one rule.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == correlated::one_rule(self.said(), one@, other@),
    )]
    pub(super) fn same(&self, one: &str, other: &str) -> bool {
        one == other || self.find(one).is_some_and(|n| Some(n) == self.find(other))
    }
}
