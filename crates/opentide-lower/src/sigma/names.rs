//! The documents of a file and of those beside it, by the names that a correlation has for them.
//!
//! What a name is of is `book::find_from`, and which rules a file finds is `book::are_mains`:
//! what is here is proved to answer so.
use opentide_sigma::rule::{Correlation, Document, File, What, Word};
use vstd::hash_map::StringHashMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::book::{
    all_documents, are_mains, filters_among, find_from, is_own_rule, is_path, key_of, names,
    rules_of,
};
#[cfg(verus_keep_ghost)]
use super::correlated;
#[cfg(verus_keep_ghost)]
use super::detection::bare;
use super::detection::{Added, uuid};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::Filter;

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
    match uuid(text) {
        Some(digits) => digits,
        None => text.to_owned(),
    }
}

/// Each document of a file and of those beside it, the file's own first, and for one of the
/// context the name of its file.
#[verus_spec(r =>
    ensures
        bodies(r@) == all_documents(*own, files_of(others@)),
        own.documents@.len() <= r@.len(),
        forall|i: int|
            0 <= i < r@.len() ==> ((#[trigger] r@[i]).1 is None <==> i < own.documents@.len()),
)]
fn every<'r>(own: &'r File, others: &'r [(&'r str, File)]) -> Vec<(&'r Document, Option<&'r str>)> {
    let mut all: Vec<(&'r Document, Option<&'r str>)> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= own.documents@.len(),
            all@.len() == n,
            bodies(all@) == own.documents@.take(n as int),
            forall|i: int| 0 <= i < n ==> (#[trigger] all@[i]).1 is None,
        decreases own.documents@.len() - n,
    ))]
    while n < own.documents.len() {
        all.push((&own.documents[n], None));
        n += 1;
        proof! { assert(bodies(all@) =~= own.documents@.take(n as int)); }
    }
    proof_decl! { let ghost beside = files_of(others@).map_values(|file: File| file.documents@); }
    proof! {
        assert(own.documents@.take(n as int) =~= own.documents@);
        assert(beside.take(0).flatten() =~= Seq::<Document>::empty());
        assert(bodies(all@) =~= own.documents@ + beside.take(0).flatten());
    }
    let mut f = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            f <= others@.len(),
            beside == files_of(others@).map_values(|file: File| file.documents@),
            bodies(all@) == own.documents@ + beside.take(f as int).flatten(),
            own.documents@.len() <= all@.len(),
            forall|i: int|
                0 <= i < all@.len() ==> ((#[trigger] all@[i]).1 is None <==> i
                    < own.documents@.len()),
        decreases others@.len() - f,
    ))]
    while f < others.len() {
        let (name, file) = &others[f];
        proof_decl! { let ghost before = bodies(all@); }
        let mut d = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                d <= file.documents@.len(),
                bodies(all@) == before + file.documents@.take(d as int),
                own.documents@.len() <= all@.len(),
                forall|i: int|
                    0 <= i < all@.len() ==> ((#[trigger] all@[i]).1 is None <==> i
                        < own.documents@.len()),
            decreases file.documents@.len() - d,
        ))]
        while d < file.documents.len() {
            proof_decl! { let ghost so_far = all@; }
            all.push((&file.documents[d], Some(*name)));
            proof! {
                assert(bodies(all@) =~= bodies(so_far).push(file.documents@[d as int]));
                assert(file.documents@.take(d + 1) =~= file.documents@.take(d as int).push(
                    file.documents@[d as int],
                ));
            }
            d += 1;
            proof! { assert(bodies(all@) =~= before + file.documents@.take(d as int)); }
        }
        f += 1;
        proof! {
            assert(file.documents@.take(d as int) =~= file.documents@);
            assert(beside.take(f as int) =~= beside.take(f - 1).push(file.documents@));
            beside.take(f - 1).lemma_flatten_push(file.documents@);
            assert(bodies(all@) =~= own.documents@ + beside.take(f as int).flatten());
        }
    }
    proof! { assert(beside.take(f as int) =~= beside); }
    all
}

/// The filters of the file and of its context, in their order.
#[verus_spec(r =>
    ensures
        bare(r@) == filters_among(all_documents(*own, files_of(others@))),
)]
pub(super) fn filters<'r>(own: &'r File, others: &'r [(&'r str, File)]) -> Vec<Added<'r>> {
    let all = every(own, others);
    let mut found: Vec<Added<'r>> = Vec::new();
    let mut n = 0;
    proof! {
        lemma_no_filters(bodies(all@).take(0));
        assert(bare(found@) =~= Seq::<Filter>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            bare(found@) == filters_among(bodies(all@).take(n as int)),
        decreases all@.len() - n,
    ))]
    while n < all.len() {
        let (document, file) = all[n];
        proof_decl! { let ghost before = found@; }
        proof! {
            assert(bodies(all@).take(n + 1) =~= bodies(all@).take(n as int).push(*document));
            lemma_filters_push(bodies(all@).take(n as int), *document);
        }
        // One with `action` is a part of a collection of Sigma 1, which is one box.
        match &document.what {
            What::Filter(of) if document.action.is_none() => {
                found.push(Added {
                    of,
                    at: document.at,
                    name: filter_name(document),
                    file,
                });
                proof! { assert(bare(found@) =~= bare(before).push(*of)); }
            }
            _ => {}
        }
        n += 1;
    }
    proof! { assert(bodies(all@).take(n as int) =~= bodies(all@)); }
    found
}

/// What a filter is called among the parts of a rule.
// unproved(no-promise): a name for a person to read
#[verus_verify]
fn filter_name(document: &Document) -> String {
    let mut name = "filter::".to_owned();
    name.push_str(titled(document));
    name
}

/// What a person calls a document.
// unproved(no-promise): what a person calls a document
#[verus_verify]
fn titled(document: &Document) -> &str {
    match &document.title {
        Some(title) => title.text.as_str(),
        None => match &document.id {
            Some(id) => id.text.as_str(),
            None => "",
        },
    }
}

/// The numbers whose flag is set, in their order.
#[verus_spec(r =>
    ensures
        are_listed(r@, flags@, flags@.len() as int),
)]
fn set_flags(flags: &[bool]) -> Vec<usize> {
    let mut list: Vec<usize> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= flags@.len(),
            are_listed(list@, flags@, n as int),
        decreases flags@.len() - n,
    ))]
    while n < flags.len() {
        proof_decl! { let ghost before = list@; }
        if flags[n] {
            list.push(n);
        }
        proof! { lemma_listed_step(before, list@, flags@, n); }
        n += 1;
    }
    list
}

/// Keeps which document a word is of, where no document before it has the word's key.
#[verus_spec(
    requires
        old(by_name).well_formed(),
    ensures
        final(by_name).well_formed(),
        final(by_name)@ == noted(old(by_name)@, Some(*word), n),
)]
fn note(by_name: &mut StringHashMap<usize>, word: &Word, n: usize) {
    let key = key(&word.text);
    if !by_name.contains_key(&key) {
        by_name.insert(key, n);
    }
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

#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::elidable_lifetime_names, reason = "Verus asks the type invariant for the name")
)]
impl<'r> Names<'r> {
    /// The documents, the file's own first.
    pub(super) closed spec fn documents(self) -> Seq<Document> {
        bodies(self.all@)
    }

    /// How many are the file's own.
    pub(super) closed spec fn count(self) -> nat {
        self.own as nat
    }

    /// The rules that a correlation may name, as its meaning has them.
    pub(super) open spec fn said(self) -> correlated::Rules {
        rules_of(self.documents())
    }

    /// The file's own are the first documents, the only ones without the name of a file, and
    /// what is kept of a name is what it is of.
    #[verifier::type_invariant]
    spec fn holds(self) -> bool {
        &&& self.by_name.well_formed()
        &&& self.own <= self.all@.len()
        &&& forall|i: int|
            0 <= i < self.all@.len() ==> ((#[trigger] self.all@[i]).1 is None <==> i < self.own)
        &&& forall|name: Text| #[trigger]
            find_from(bodies(self.all@), name, 0) == found(self.by_name@, key_of(name))
    }
}

} // verus!
#[verus_verify]
impl<'r> Names<'r> {
    #[verus_spec(r =>
        ensures
            r.documents() == all_documents(*own, files_of(others@)),
            r.count() == own.documents@.len(),
    )]
    pub(super) fn new(own: &'r File, others: &'r [(&'r str, File)]) -> Self {
        let all = every(own, others);
        let mut by_name: StringHashMap<usize> = StringHashMap::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= all@.len(),
                by_name.well_formed(),
                are_firsts(by_name@, bodies(all@), n as int),
            decreases all@.len() - n,
        ))]
        while n < all.len() {
            let (document, _) = all[n];
            proof_decl! { let ghost before = by_name@; }
            if !matches!(document.what, What::Filter(_)) {
                if let Some(id) = &document.id {
                    note(&mut by_name, id, n);
                }
                if let Some(name) = &document.name {
                    note(&mut by_name, name, n);
                }
            }
            proof! { lemma_firsts_step(before, by_name@, bodies(all@), n); }
            n += 1;
        }
        proof! { lemma_firsts_find(by_name@, bodies(all@)); }
        Self {
            all,
            own: own.documents.len(),
            by_name,
        }
    }

    /// How many documents there are.
    #[verus_spec(r =>
        ensures
            r == self.documents().len(),
    )]
    pub(super) fn len(&self) -> usize {
        self.all.len()
    }

    /// A document, and for one of the context the name of its file.
    #[verus_spec(r =>
        ensures
            match r {
                Some((document, file)) => n < self.documents().len() && *document
                    == self.documents()[n as int] && (file is None <==> n < self.count()),
                None => n >= self.documents().len(),
            },
    )]
    pub(super) fn document(&self, n: usize) -> Option<(&'r Document, Option<&'r str>)> {
        proof! { use_type_invariant(self); }
        if n < self.all.len() {
            Some(self.all[n])
        } else {
            None
        }
    }

    /// The rule that a text names.
    #[verus_spec(r =>
        ensures
            match r {
                Some(n) => n < self.documents().len() && find_from(self.documents(), name@, 0)
                    == Some(n as int),
                None => find_from(self.documents(), name@, 0) is None,
            },
    )]
    pub(super) fn find(&self, name: &str) -> Option<usize> {
        proof! {
            use_type_invariant(self);
            lemma_find_from(self.documents(), name@, 0);
        }
        self.by_name.get(&key(name)).copied()
    }

    /// The rules that one names, where it is a correlation.
    #[verus_spec(r =>
        requires
            n < self.documents().len(),
        ensures
            forall|other: int| #[trigger]
                names(self.documents(), n as int, other) <==> exists|i: int|
                    0 <= i < r@.len() && #[trigger] r@[i] == other,
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] < self.documents().len(),
    )]
    fn named_by(&self, n: usize) -> Vec<usize> {
        let mut found: Vec<usize> = Vec::new();
        let Some((document, _)) = self.document(n) else {
            return found;
        };
        if document.action.is_some() {
            return found;
        }
        let What::Correlation(of) = &document.what else {
            return found;
        };
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= of.rules@.len(),
                forall|i: int|
                    0 <= i < found@.len() ==> #[trigger] found@[i] < self.documents().len(),
                forall|i: int|
                    0 <= i < found@.len() ==> exists|j: int|
                        0 <= j < k && find_from(self.documents(), (#[trigger] of.rules@[j]).text@, 0)
                            == Some(#[trigger] found@[i] as int),
                forall|j: int|
                    0 <= j < k ==> (find_from(self.documents(), (#[trigger] of.rules@[j]).text@, 0)
                        matches Some(other) ==> exists|i: int|
                        0 <= i < found@.len() && #[trigger] found@[i] == other),
            decreases of.rules@.len() - k,
        ))]
        while k < of.rules.len() {
            proof_decl! { let ghost before = found@; }
            let other = self.find(&of.rules[k].text);
            if let Some(other) = other {
                found.push(other);
            }
            k += 1;
            proof! {
                assert forall|i: int| 0 <= i < found@.len() implies exists|j: int|
                    0 <= j < k && find_from(self.documents(), (#[trigger] of.rules@[j]).text@, 0)
                        == Some(#[trigger] found@[i] as int) by {
                    if i < before.len() {
                        assert(found@[i] == before[i]);
                    } else {
                        assert(find_from(self.documents(), of.rules@[k - 1].text@, 0) == Some(
                            found@[i] as int,
                        ));
                    }
                }
                assert forall|j: int| 0 <= j < k implies (find_from(
                    self.documents(),
                    (#[trigger] of.rules@[j]).text@,
                    0,
                ) matches Some(other) ==> exists|i: int|
                    0 <= i < found@.len() && #[trigger] found@[i] == other) by {
                    if let Some(to) = find_from(self.documents(), of.rules@[j].text@, 0) {
                        if j < k - 1 {
                            let i = choose|i: int|
                                0 <= i < before.len() && #[trigger] before[i] == to;
                            assert(found@[i] == to);
                        } else {
                            assert(found@[before.len() as int] == to);
                        }
                    }
                }
            }
        }
        proof! {
            assert forall|other: int| #[trigger]
                names(self.documents(), n as int, other) <==> exists|i: int|
                    0 <= i < found@.len() && #[trigger] found@[i] == other by {
                if names(self.documents(), n as int, other) {
                    let j = choose|j: int|
                        0 <= j < of.rules@.len() && find_from(
                            self.documents(),
                            (#[trigger] of.rules@[j]).text@,
                            0,
                        ) == Some(other);
                    assert(find_from(self.documents(), of.rules@[j].text@, 0) == Some(other));
                }
            }
        }
        found
    }

    /// Whether a document of the file is lowered by itself where nobody names it. A filter is of
    /// the rules it is for, but where it is a part of a collection of Sigma 1 nobody says what it
    /// is.
    #[verus_spec(r =>
        requires
            n < self.count(),
        ensures
            r == is_own_rule(self.documents(), self.count(), n as int),
    )]
    fn is_own_rule(&self, n: usize) -> bool {
        proof! { use_type_invariant(self); }
        let (document, _) = self.all[n];
        document.action.is_some() || !matches!(document.what, What::Filter(_))
    }

    /// Marks a rule and each that it names, by way of however many.
    #[verus_spec(
        requires
            from < self.documents().len(),
            old(reached)@.len() == self.documents().len(),
            is_closed(self.documents(), old(reached)@),
        ensures
            final(reached)@.len() == self.documents().len(),
            is_closed(self.documents(), final(reached)@),
            final(reached)@[from as int],
            forall|i: int|
                0 <= i < old(reached)@.len() && old(reached)@[i] ==> #[trigger] final(reached)@[i],
            forall|i: int|
                0 <= i < final(reached)@.len() && #[trigger] final(reached)@[i] ==> old(reached)@[i]
                    || reaches(self.documents(), from as int, i),
    )]
    fn reach(&self, from: usize, reached: &mut [bool]) {
        proof_decl! {
            let ghost all = self.documents();
            let ghost start = reached@;
        }
        let mut next: Vec<usize> = Vec::new();
        next.push(from);
        proof! { lemma_walk_start(all, start, from, next@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all == self.documents(),
                from < all.len(),
                is_walk(all, start, from as int, reached@, next@),
            ensures
                next@.len() == 0,
            decreases unmarked(reached@), next@.len(),
        ))]
        while !next.is_empty() {
            proof_decl! {
                let ghost waited = next@;
                let ghost marked = reached@;
            }
            let Some(n) = next.pop() else {
                break;
            };
            proof! {
                assert(next@ =~= waited.drop_last());
                if marked[n as int] {
                    lemma_walk_skip(all, start, from as int, marked, waited);
                }
            }
            if !reached[n] {
                reached[n] = true;
                let mut more = self.named_by(n);
                proof_decl! { let ghost named = more@; }
                next.append(&mut more);
                proof! {
                    assert forall|other: int| #[trigger]
                        names(all, n as int, other) <==> waits(named, other) by {}
                    lemma_walk_visit(all, start, from as int, marked, waited, named);
                    assert(reached@ =~= marked.update(n as int, true));
                }
            }
        }
        proof! { lemma_walk_end(all, start, from as int, reached@, next@); }
    }

    /// Which documents a rule of the file names.
    #[verus_spec(r =>
        ensures
            r@.len() == self.documents().len(),
            forall|other: int|
                0 <= other < r@.len() ==> #[trigger] r@[other] == is_named(
                    self.documents(),
                    self.count(),
                    other,
                ),
    )]
    fn named(&self) -> Vec<bool> {
        proof! { use_type_invariant(self); }
        proof_decl! { let ghost all = self.documents(); }
        let mut named = vec![false; self.all.len()];
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all == self.documents(),
                n <= self.count(),
                self.own == self.count(),
                self.own <= all.len(),
                named@.len() == all.len(),
                forall|other: int|
                    0 <= other < named@.len() ==> #[trigger] named@[other] == is_named(
                        all,
                        n as nat,
                        other,
                    ),
            decreases self.own - n,
        ))]
        while n < self.own {
            proof_decl! { let ghost before = named@; }
            if self.is_own_rule(n) {
                let others = self.named_by(n);
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= others@.len(),
                        named@.len() == all.len(),
                        forall|i: int|
                            0 <= i < others@.len() ==> #[trigger] others@[i] < all.len(),
                        forall|other: int|
                            0 <= other < named@.len() ==> #[trigger] named@[other] == (before[other]
                                || waits(others@.take(k as int), other)),
                    decreases others@.len() - k,
                ))]
                while k < others.len() {
                    proof_decl! { let ghost marked = named@; }
                    let other = others[k];
                    named[other] = true;
                    k += 1;
                    proof! {
                        assert(others@.take(k as int) =~= others@.take(k - 1).push(other));
                        assert forall|o: int| 0 <= o < named@.len() implies #[trigger] named@[o] == (
                        before[o] || waits(others@.take(k as int), o)) by {
                            lemma_waits_push(others@.take(k - 1), other, o);
                        }
                    }
                }
                proof! { assert(others@.take(k as int) =~= others@); }
            }
            proof! {
                assert forall|other: int| 0 <= other < named@.len() implies #[trigger] named@[other]
                    == is_named(all, (n + 1) as nat, other) by {
                    lemma_named_step(all, n as nat, other);
                }
            }
            n += 1;
        }
        named
    }

    /// Marks the rules of the file that none of it names, and all that they name. The first
    /// flags are those of these rules, the second those of all that is marked.
    #[verus_spec(r =>
        requires
            named@.len() == self.documents().len(),
            forall|other: int|
                0 <= other < named@.len() ==> #[trigger] named@[other] == is_named(
                    self.documents(),
                    self.count(),
                    other,
                ),
        ensures
            r.0@.len() == self.documents().len(),
            r.1@.len() == self.documents().len(),
            is_closed(self.documents(), r.1@),
            are_marks(self.documents(), self.count(), r.0@, r.1@),
            are_late(self.documents(), self.count(), r.0@, r.1@, 0),
            forall|i: int|
                0 <= i < self.count() && is_own_rule(self.documents(), self.count(), i) && !is_named(
                    self.documents(),
                    self.count(),
                    i,
                ) ==> #[trigger] r.0@[i],
    )]
    fn walk_unnamed(&self, named: &[bool]) -> (Vec<bool>, Vec<bool>) {
        proof! { use_type_invariant(self); }
        proof_decl! {
            let ghost all = self.documents();
            let ghost own = self.count();
        }
        let mut main = vec![false; self.all.len()];
        let mut reached = vec![false; self.all.len()];
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all == self.documents(),
                own == self.count(),
                self.own == own,
                own <= all.len(),
                n <= own,
                named@.len() == all.len(),
                forall|other: int|
                    0 <= other < named@.len() ==> #[trigger] named@[other] == is_named(
                        all,
                        own,
                        other,
                    ),
                main@.len() == all.len(),
                reached@.len() == all.len(),
                is_closed(all, reached@),
                are_marks(all, own, main@, reached@),
                forall|i: int| 0 <= i < all.len() && #[trigger] main@[i] ==> !is_named(all, own, i),
                forall|i: int|
                    0 <= i < n && is_own_rule(all, own, i) && !is_named(all, own, i)
                        ==> #[trigger] main@[i],
            decreases own - n,
        ))]
        while n < self.own {
            if self.is_own_rule(n) && !named[n] {
                proof_decl! {
                    let ghost mains = main@;
                    let ghost marked = reached@;
                }
                main[n] = true;
                self.reach(n, &mut reached);
                proof! { lemma_marks_step(all, own, mains, marked, reached@, n as int); }
            }
            n += 1;
        }
        (main, reached)
    }

    /// Of the rules of the file that are not marked yet, which only name each other, marks of each
    /// such knot the first, and all that it names.
    #[verus_spec(r =>
        requires
            main@.len() == self.documents().len(),
            reached@.len() == self.documents().len(),
            is_closed(self.documents(), reached@),
            are_marks(self.documents(), self.count(), main@, reached@),
            are_late(self.documents(), self.count(), main@, reached@, 0),
            forall|i: int|
                0 <= i < self.count() && is_own_rule(self.documents(), self.count(), i) && !is_named(
                    self.documents(),
                    self.count(),
                    i,
                ) ==> #[trigger] main@[i],
        ensures
            r.0@.len() == self.documents().len(),
            r.1@.len() == self.documents().len(),
            are_marks(self.documents(), self.count(), r.0@, r.1@),
            are_late(self.documents(), self.count(), r.0@, r.1@, self.count() as int),
            forall|i: int|
                0 <= i < self.count() && is_own_rule(self.documents(), self.count(), i) && !is_named(
                    self.documents(),
                    self.count(),
                    i,
                ) ==> #[trigger] r.0@[i],
            forall|i: int|
                0 <= i < self.count() && is_own_rule(self.documents(), self.count(), i)
                    ==> #[trigger] r.1@[i],
    )]
    fn walk_knots(&self, mut main: Vec<bool>, mut reached: Vec<bool>) -> (Vec<bool>, Vec<bool>) {
        proof! { use_type_invariant(self); }
        proof_decl! {
            let ghost all = self.documents();
            let ghost own = self.count();
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all == self.documents(),
                own == self.count(),
                self.own == own,
                own <= all.len(),
                n <= own,
                main@.len() == all.len(),
                reached@.len() == all.len(),
                is_closed(all, reached@),
                are_marks(all, own, main@, reached@),
                forall|i: int|
                    0 <= i < own && is_own_rule(all, own, i) && !is_named(all, own, i)
                        ==> #[trigger] main@[i],
                forall|i: int| 0 <= i < n && is_own_rule(all, own, i) ==> #[trigger] reached@[i],
                are_late(all, own, main@, reached@, n as int),
            decreases own - n,
        ))]
        while n < self.own {
            proof_decl! {
                let ghost mains = main@;
                let ghost marked = reached@;
            }
            proof! {
                if !(is_own_rule(all, own, n as int) && !reached@[n as int]) {
                    lemma_late_skip(all, own, main@, reached@, n as int);
                }
            }
            if self.is_own_rule(n) && !reached[n] {
                main[n] = true;
                self.reach(n, &mut reached);
                proof! {
                    lemma_marks_step(all, own, mains, marked, reached@, n as int);
                    lemma_late_step(all, own, mains, marked, reached@, n as int);
                }
            }
            n += 1;
        }
        (main, reached)
    }

    /// The file's rules that no correlation of it names. Of those that only name each other, the
    /// first is one too, so that every rule of the file is reached.
    #[verus_spec(r =>
        ensures
            are_mains(self.documents(), self.count(), r@.map_values(|n: usize| n as int)),
            are_needed(self.documents(), self.count(), r@.map_values(|n: usize| n as int)),
    )]
    pub(super) fn mains(&self) -> Vec<usize> {
        proof! { use_type_invariant(self); }
        let named = self.named();
        let (main, reached) = self.walk_unnamed(&named);
        // The flags of the rules that are found, and of all that is reached.
        let walked = self.walk_knots(main, reached);
        let mains = set_flags(&walked.0);
        proof! {
            lemma_are_mains(self.documents(), self.count(), walked.0@, walked.1@, mains@);
            lemma_are_needed(self.documents(), self.count(), walked.0@, walked.1@, mains@);
        }
        mains
    }

    /// Whether what a correlation names is one itself.
    #[verus_spec(r =>
        ensures
            r == ((self.said().find)(word.text@) matches Some(n) && (self.said().correlation)(n)
                is Some),
    )]
    pub(super) fn is_correlation(&self, word: &Word) -> bool {
        self.correlation(word).is_some()
    }

    /// The correlation that a name is of.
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
    #[verus_spec(r =>
        ensures
            r == correlated::one_rule(self.said(), one@, other@),
    )]
    pub(super) fn same(&self, one: &str, other: &str) -> bool {
        if one == other {
            return true;
        }
        match (self.find(one), self.find(other)) {
            (Some(one), Some(other)) => one == other,
            _ => false,
        }
    }
}

verus! {

/// The documents without the names of their files.
pub(super) open spec fn bodies(all: Seq<(&Document, Option<&str>)>) -> Seq<Document> {
    all.map_values(|d: (&Document, Option<&str>)| *d.0)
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

/// One rule more of the file adds what it names.
proof fn lemma_named_step(all: Seq<Document>, n: nat, other: int)
    ensures
        is_named(all, n + 1, other) <==> is_named(all, n, other) || is_own_rule(
            all,
            n + 1,
            n as int,
        ) && names(all, n as int, other),
{
    if is_named(all, n + 1, other) {
        let m = choose|m: int| #[trigger] is_own_rule(all, n + 1, m) && names(all, m, other);
        if m < n {
            assert(is_own_rule(all, n, m));
        }
    }
    if is_named(all, n, other) {
        let m = choose|m: int| #[trigger] is_own_rule(all, n, m) && names(all, m, other);
        assert(is_own_rule(all, n + 1, m));
    }
}

/// Whether a filter adds nothing to what there is of an empty list.
proof fn lemma_no_filters(all: Seq<Document>)
    requires
        all.len() == 0,
    ensures
        filters_among(all) == Seq::<Filter>::empty(),
{
    reveal(Seq::filter);
    assert(filters_among(all) =~= Seq::<Filter>::empty());
}

/// The filters among some documents and one more.
proof fn lemma_filters_push(all: Seq<Document>, d: Document)
    ensures
        d.what matches What::Filter(of) ==> (d.action is None ==> filters_among(all.push(d))
            == filters_among(all).push(of)),
        !(d.what is Filter && d.action is None) ==> filters_among(all.push(d)) == filters_among(
            all,
        ),
{
    let is = |d: Document| d.what is Filter && d.action is None;
    all.lemma_filter_push(d, is);
    match d.what {
        What::Filter(of) if d.action is None => {
            assert(filters_among(all.push(d)) =~= filters_among(all).push(of));
        },
        _ => {},
    }
}

/// Whether a word is there and has this key.
spec fn is_keyed(word: Option<Word>, key: Text) -> bool {
    word matches Some(word) && key_of(word.text@) == key
}

/// Whether a document is a rule that is looked up by this key.
spec fn has_key(d: Document, key: Text) -> bool {
    !(d.what is Filter) && (is_keyed(d.id, key) || is_keyed(d.name, key))
}

/// What is kept of the keys once a word of a document has been seen.
spec fn noted(by: Map<Seq<char>, usize>, word: Option<Word>, n: usize) -> Map<Seq<char>, usize> {
    match word {
        Some(word) if !by.contains_key(key_of(word.text@)) => by.insert(key_of(word.text@), n),
        _ => by,
    }
}

/// What a map has under a key.
spec fn found(by: Map<Seq<char>, usize>, key: Text) -> Option<int> {
    if by.contains_key(key) {
        Some(by[key] as int)
    } else {
        None
    }
}

/// Whether a map has, for each key of the first `n` documents and no other, the first of them that
/// has it.
spec fn are_firsts(by: Map<Seq<char>, usize>, all: Seq<Document>, n: int) -> bool {
    &&& forall|key: Text| #[trigger]
        by.contains_key(key) ==> {
            &&& by[key] < n
            &&& has_key(all[by[key] as int], key)
            &&& forall|j: int| 0 <= j < by[key] ==> !has_key(#[trigger] all[j], key)
        }
    &&& forall|j: int, key: Text|
        0 <= j < n && #[trigger] has_key(all[j], key) ==> by.contains_key(key)
}

/// One document more keeps [`are_firsts`].
proof fn lemma_firsts_step(
    by: Map<Seq<char>, usize>,
    after: Map<Seq<char>, usize>,
    all: Seq<Document>,
    n: usize,
)
    requires
        are_firsts(by, all, n as int),
        n < all.len(),
        after == if all[n as int].what is Filter {
            by
        } else {
            noted(noted(by, all[n as int].id, n), all[n as int].name, n)
        },
    ensures
        are_firsts(after, all, n + 1),
{
    let d = all[n as int];
    assert forall|key: Text|
        (#[trigger] after.contains_key(key) <==> by.contains_key(key) || has_key(d, key)) && (
        after.contains_key(key) ==> after[key] == if by.contains_key(key) {
            by[key]
        } else {
            n
        }) by {}
    assert forall|key: Text| #[trigger] after.contains_key(key) implies {
        &&& after[key] < n + 1
        &&& has_key(all[after[key] as int], key)
        &&& forall|j: int| 0 <= j < after[key] ==> !has_key(#[trigger] all[j], key)
    } by {
        if !by.contains_key(key) {
            assert forall|j: int| 0 <= j < n implies !has_key(#[trigger] all[j], key) by {}
        }
    }
    assert forall|j: int, key: Text|
        0 <= j < n + 1 && #[trigger] has_key(all[j], key) implies after.contains_key(key) by {
        if j < n {
            assert(by.contains_key(key));
        }
    }
}

/// [`find_from`] is the first from there that has the name's key.
proof fn lemma_find_from(all: Seq<Document>, name: Text, from: nat)
    ensures
        match find_from(all, name, from) {
            Some(i) => from <= i < all.len() && has_key(all[i], key_of(name)) && forall|j: int|
                from <= j < i ==> !has_key(#[trigger] all[j], key_of(name)),
            None => forall|j: int|
                from <= j < all.len() ==> !has_key(#[trigger] all[j], key_of(name)),
        },
    decreases all.len() - from,
{
    if from < all.len() {
        lemma_find_from(all, name, from + 1);
    }
}

/// What is kept of all documents is what [`find_from`] finds.
proof fn lemma_firsts_find(by: Map<Seq<char>, usize>, all: Seq<Document>)
    requires
        are_firsts(by, all, all.len() as int),
    ensures
        forall|name: Text| #[trigger] find_from(all, name, 0) == found(by, key_of(name)),
{
    assert forall|name: Text| #[trigger] find_from(all, name, 0) == found(by, key_of(name)) by {
        lemma_find_from(all, name, 0);
        let key = key_of(name);
        match find_from(all, name, 0) {
            Some(i) => {
                assert(has_key(all[i], key));
                assert(by.contains_key(key));
                assert(has_key(all[by[key] as int], key));
            },
            None => {
                if by.contains_key(key) {
                    assert(has_key(all[by[key] as int], key));
                }
            },
        }
    }
}

/// Whether a flag is there and set.
spec fn is_marked(flags: Seq<bool>, n: int) -> bool {
    0 <= n < flags.len() && flags[n]
}

/// Whether a number is one of a list.
spec fn waits(next: Seq<usize>, n: int) -> bool {
    exists|k: int| 0 <= k < next.len() && #[trigger] next[k] == n
}

proof fn lemma_waits_push(next: Seq<usize>, one: usize, n: int)
    ensures
        waits(next.push(one), n) <==> waits(next, n) || n == one,
{
    if waits(next, n) {
        let k = choose|k: int| 0 <= k < next.len() && #[trigger] next[k] == n;
        assert(next.push(one)[k] == n);
    }
    if n == one {
        assert(next.push(one)[next.len() as int] == n);
    }
}

/// How many flags are not set.
spec fn unmarked(flags: Seq<bool>) -> nat
    decreases flags.len(),
{
    if flags.len() == 0 {
        0
    } else {
        unmarked(flags.drop_last()) + if flags.last() {
            0nat
        } else {
            1nat
        }
    }
}

proof fn lemma_unmarked_set(flags: Seq<bool>, n: int)
    requires
        0 <= n < flags.len(),
        !flags[n],
    ensures
        unmarked(flags.update(n, true)) < unmarked(flags),
    decreases flags.len(),
{
    let after = flags.update(n, true);
    if n == flags.len() - 1 {
        assert(after.drop_last() =~= flags.drop_last());
    } else {
        assert(after.drop_last() =~= flags.drop_last().update(n, true));
        lemma_unmarked_set(flags.drop_last(), n);
    }
}

/// Whether some path leads from one document to another.
spec fn reaches(all: Seq<Document>, from: int, to: int) -> bool {
    exists|path: Seq<int>| #[trigger]
        is_path(all, path) && path.len() > 0 && path[0] == from && path.last() == to
}

proof fn lemma_reaches_itself(all: Seq<Document>, n: int)
    requires
        0 <= n < all.len(),
    ensures
        reaches(all, n, n),
{
    let path = seq![n];
    assert(is_path(all, path));
}

proof fn lemma_reaches_step(all: Seq<Document>, from: int, n: int, other: int)
    requires
        reaches(all, from, n),
        names(all, n, other),
        0 <= other < all.len(),
    ensures
        reaches(all, from, other),
{
    let path = choose|path: Seq<int>| #[trigger]
        is_path(all, path) && path.len() > 0 && path[0] == from && path.last() == n;
    let on = path.push(other);
    assert forall|i: int| 0 <= i < on.len() implies 0 <= #[trigger] on[i] < all.len() by {
        if i < path.len() {
            assert(on[i] == path[i]);
        }
    }
    assert forall|i: int| 0 <= i && i + 1 < on.len() implies names(
        all,
        #[trigger] on[i],
        on[i + 1],
    ) by {
        assert(on[i] == path[i]);
        if i + 1 < path.len() {
            assert(on[i + 1] == path[i + 1]);
        }
    }
    assert(is_path(all, on));
}

/// Whether what a marked rule names is marked.
spec fn is_closed(all: Seq<Document>, reached: Seq<bool>) -> bool {
    forall|i: int, other: int|
        0 <= i < reached.len() && reached[i] && #[trigger] names(all, i, other) ==> is_marked(
            reached,
            other,
        )
}

/// A path from a marked rule ends at one.
proof fn lemma_closed_path(all: Seq<Document>, reached: Seq<bool>, path: Seq<int>)
    requires
        is_closed(all, reached),
        reached.len() == all.len(),
        is_path(all, path),
        path.len() > 0,
        reached[path[0]],
    ensures
        reached[path.last()],
    decreases path.len(),
{
    if path.len() > 1 {
        let before = path.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies 0 <= #[trigger] before[i]
            < all.len() by {
            assert(before[i] == path[i]);
        }
        assert forall|i: int| 0 <= i && i + 1 < before.len() implies names(
            all,
            #[trigger] before[i],
            before[i + 1],
        ) by {
            assert(before[i] == path[i]);
            assert(before[i + 1] == path[i + 1]);
        }
        lemma_closed_path(all, reached, before);
        let k = path.len() - 2;
        assert(names(all, path[k], path[k + 1]));
        assert(0 <= path[k] < all.len());
    }
}

/// Whether the mains so far are rules of the file that are marked, and each marked document is on a
/// path from one.
spec fn are_marks(all: Seq<Document>, own: nat, main: Seq<bool>, reached: Seq<bool>) -> bool {
    &&& forall|i: int|
        0 <= i < main.len() && #[trigger] main[i] ==> is_own_rule(all, own, i) && reached[i]
    &&& forall|i: int|
        0 <= i < reached.len() && #[trigger] reached[i] ==> exists|m: int|
            is_marked(main, m) && #[trigger] reaches(all, m, i)
}

/// One main more, with what it reaches, keeps [`are_marks`].
proof fn lemma_marks_step(
    all: Seq<Document>,
    own: nat,
    main: Seq<bool>,
    before: Seq<bool>,
    after: Seq<bool>,
    n: int,
)
    requires
        are_marks(all, own, main, before),
        is_own_rule(all, own, n),
        0 <= n < main.len(),
        main.len() == all.len(),
        before.len() == all.len(),
        after.len() == all.len(),
        after[n],
        forall|i: int| 0 <= i < before.len() && before[i] ==> #[trigger] after[i],
        forall|i: int|
            0 <= i < after.len() && #[trigger] after[i] ==> before[i] || reaches(all, n, i),
    ensures
        are_marks(all, own, main.update(n, true), after),
{
    let on = main.update(n, true);
    assert forall|i: int| 0 <= i < on.len() && #[trigger] on[i] implies is_own_rule(all, own, i)
        && after[i] by {
        if i != n {
            assert(main[i]);
        }
    }
    assert forall|i: int| 0 <= i < after.len() && #[trigger] after[i] implies exists|m: int|
        is_marked(on, m) && #[trigger] reaches(all, m, i) by {
        if before[i] {
            let m = choose|m: int| is_marked(main, m) && #[trigger] reaches(all, m, i);
            assert(is_marked(on, m));
        } else {
            assert(is_marked(on, n));
        }
    }
}

/// Whether each main that a rule names stands before `n`, and is on no path from a main that nobody
/// names or that stands before it.
spec fn are_late(
    all: Seq<Document>,
    own: nat,
    main: Seq<bool>,
    reached: Seq<bool>,
    n: int,
) -> bool {
    &&& forall|i: int| 0 <= i < main.len() && #[trigger] main[i] && is_named(all, own, i) ==> i < n
    &&& forall|i: int, j: int|
        is_marked(main, i) && is_marked(main, j) && is_named(all, own, i) && #[trigger] reaches(
            all,
            j,
            i,
        ) ==> is_named(all, own, j) && i <= j
}

/// A document that is no new main keeps [`are_late`].
proof fn lemma_late_skip(all: Seq<Document>, own: nat, main: Seq<bool>, reached: Seq<bool>, n: int)
    requires
        are_late(all, own, main, reached, n),
    ensures
        are_late(all, own, main, reached, n + 1),
{
}

/// A new main that nothing before led to keeps [`are_late`].
proof fn lemma_late_step(
    all: Seq<Document>,
    own: nat,
    main: Seq<bool>,
    before: Seq<bool>,
    after: Seq<bool>,
    n: int,
)
    requires
        are_late(all, own, main, before, n),
        are_marks(all, own, main, before),
        is_closed(all, before),
        0 <= n < main.len(),
        main.len() == all.len(),
        before.len() == all.len(),
        is_own_rule(all, own, n),
        !before[n],
        forall|i: int|
            0 <= i < own && is_own_rule(all, own, i) && !is_named(all, own, i)
                ==> #[trigger] main[i],
        own <= all.len(),
    ensures
        are_late(all, own, main.update(n, true), after, n + 1),
{
    let on = main.update(n, true);
    // Nobody names `n` only where it is a main already, and so marked.
    assert(is_named(all, own, n)) by {
        if !is_named(all, own, n) {
            assert(main[n]);
        }
    }
    assert forall|i: int| 0 <= i < on.len() && #[trigger] on[i] && is_named(all, own, i) implies i
        < n + 1 by {
        if i != n {
            assert(main[i]);
        }
    }
    assert forall|i: int, j: int|
        is_marked(on, i) && is_marked(on, j) && is_named(all, own, i) && #[trigger] reaches(
            all,
            j,
            i,
        ) implies is_named(all, own, j) && i <= j by {
        if j != n {
            assert(main[j]);
            if i == n {
                let path = choose|path: Seq<int>| #[trigger]
                    is_path(all, path) && path.len() > 0 && path[0] == j && path.last() == i;
                lemma_closed_path(all, before, path);
            } else {
                assert(is_marked(main, i) && is_marked(main, j));
            }
        } else if i != n {
            assert(main[i]);
        }
    }
}

/// Whether a list has the numbers below `n` whose flag is set, each once and in their order.
spec fn are_listed(list: Seq<usize>, flags: Seq<bool>, n: int) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < list.len() ==> #[trigger] list[i] < #[trigger] list[j]
    &&& forall|i: int|
        0 <= i < list.len() ==> #[trigger] list[i] < n && is_marked(flags, list[i] as int)
    &&& forall|m: int| 0 <= m < n && #[trigger] is_marked(flags, m) ==> waits(list, m)
}

proof fn lemma_listed_step(list: Seq<usize>, after: Seq<usize>, flags: Seq<bool>, n: usize)
    requires
        are_listed(list, flags, n as int),
        n < flags.len(),
        after == if flags[n as int] {
            list.push(n)
        } else {
            list
        },
    ensures
        are_listed(after, flags, n + 1),
{
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies #[trigger] after[i]
        < #[trigger] after[j] by {
        assert(after[i] == list[i]);
        if j < list.len() {
            assert(after[j] == list[j]);
        }
    }
    assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] < n + 1 && is_marked(
        flags,
        after[i] as int,
    ) by {
        if i < list.len() {
            assert(after[i] == list[i]);
        }
    }
    assert forall|m: int| 0 <= m < n + 1 && #[trigger] is_marked(flags, m) implies waits(
        after,
        m,
    ) by {
        if m < n {
            assert(waits(list, m));
        }
        if flags[n as int] {
            lemma_waits_push(list, n, m);
        }
    }
}

/// The marks of the two walks are those of [`are_mains`].
proof fn lemma_are_mains(
    all: Seq<Document>,
    own: nat,
    main: Seq<bool>,
    reached: Seq<bool>,
    list: Seq<usize>,
)
    requires
        own <= all.len(),
        main.len() == all.len(),
        reached.len() == all.len(),
        are_marks(all, own, main, reached),
        forall|i: int|
            0 <= i < own && is_own_rule(all, own, i) && !is_named(all, own, i)
                ==> #[trigger] main[i],
        forall|i: int| 0 <= i < own && is_own_rule(all, own, i) ==> #[trigger] reached[i],
        are_listed(list, main, main.len() as int),
    ensures
        are_mains(all, own, list.map_values(|n: usize| n as int)),
{
    let mains = list.map_values(|n: usize| n as int);
    lemma_listed_all(all, main, list);
    assert forall|i: int, j: int| 0 <= i < j < mains.len() implies #[trigger] mains[i]
        < #[trigger] mains[j] by {
        assert(list[i] < list[j]);
    }
    assert forall|i: int| 0 <= i < mains.len() implies is_own_rule(
        all,
        own,
        #[trigger] mains[i],
    ) by {
        assert(is_marked(main, list[i] as int));
    }
    assert forall|n: int| #[trigger]
        is_own_rule(all, own, n) && !(exists|m: int| #[trigger]
            is_own_rule(all, own, m) && names(all, m, n)) implies mains.contains(n) by {
        assert(!is_named(all, own, n));
        assert(main[n]);
        assert(is_marked(main, n));
    }
    assert forall|n: int| #[trigger] is_own_rule(all, own, n) implies exists|path: Seq<int>|
     #[trigger]
        is_path(all, path) && path.len() > 0 && mains.contains(path[0]) && path.last() == n by {
        assert(reached[n]);
        let m = choose|m: int| is_marked(main, m) && #[trigger] reaches(all, m, n);
        assert(mains.contains(m));
        lemma_path_of(all, m, n);
    }
}

/// A number whose flag is set is one of the list.
proof fn lemma_listed_all(all: Seq<Document>, flags: Seq<bool>, list: Seq<usize>)
    requires
        are_listed(list, flags, flags.len() as int),
    ensures
        forall|m: int| #[trigger]
            is_marked(flags, m) ==> list.map_values(|n: usize| n as int).contains(m),
{
    let mains = list.map_values(|n: usize| n as int);
    assert forall|m: int| #[trigger] is_marked(flags, m) implies mains.contains(m) by {
        assert(waits(list, m));
        let k = choose|k: int| 0 <= k < list.len() && #[trigger] list[k] == m;
        assert(mains[k] == m);
    }
}

proof fn lemma_path_of(all: Seq<Document>, from: int, to: int)
    requires
        reaches(all, from, to),
    ensures
        exists|path: Seq<int>| #[trigger]
            is_path(all, path) && path.len() > 0 && path[0] == from && path.last() == to,
{
}

/// The marks of the two walks are those of [`are_needed`].
proof fn lemma_are_needed(
    all: Seq<Document>,
    own: nat,
    main: Seq<bool>,
    reached: Seq<bool>,
    list: Seq<usize>,
)
    requires
        are_late(all, own, main, reached, own as int),
        are_listed(list, main, main.len() as int),
    ensures
        are_needed(all, own, list.map_values(|n: usize| n as int)),
{
    let mains = list.map_values(|n: usize| n as int);
    assert forall|i: int, j: int, path: Seq<int>|
        0 <= i < mains.len() && 0 <= j < mains.len() && is_named(all, own, mains[i])
            && #[trigger] is_path(all, path) && path.len() > 0 && path[0] == #[trigger] mains[j]
            && path.last() == #[trigger] mains[i] implies is_named(all, own, mains[j]) && i
        <= j by {
        assert(is_marked(main, list[i] as int));
        assert(is_marked(main, list[j] as int));
        assert(reaches(all, mains[j], mains[i]));
        assert(mains[i] <= mains[j]);
        if j < i {
            assert(list[j] < list[i]);
        }
    }
}

/// What a walk from one rule keeps: each that waits or is marked is on a path from it or was marked
/// before, and what a marked rule names is marked or waits.
spec fn is_walk(
    all: Seq<Document>,
    start: Seq<bool>,
    from: int,
    reached: Seq<bool>,
    next: Seq<usize>,
) -> bool {
    &&& reached.len() == all.len()
    &&& start.len() == all.len()
    &&& forall|k: int|
        0 <= k < next.len() ==> #[trigger] next[k] < all.len() && reaches(all, from, next[k] as int)
    &&& forall|i: int| 0 <= i < start.len() && start[i] ==> #[trigger] reached[i]
    &&& forall|i: int|
        0 <= i < reached.len() && #[trigger] reached[i] ==> start[i] || reaches(all, from, i)
    &&& forall|i: int, other: int|
        0 <= i < reached.len() && reached[i] && #[trigger] names(all, i, other) ==> is_marked(
            reached,
            other,
        ) || waits(next, other)
    &&& is_marked(reached, from) || waits(next, from)
}

proof fn lemma_walk_start(all: Seq<Document>, start: Seq<bool>, from: usize, next: Seq<usize>)
    requires
        from < all.len(),
        start.len() == all.len(),
        is_closed(all, start),
        next == Seq::<usize>::empty().push(from),
    ensures
        is_walk(all, start, from as int, start, next),
{
    lemma_reaches_itself(all, from as int);
    assert(next[0] == from);
}

/// A rule that waits and is marked already is taken off the list.
proof fn lemma_walk_skip(
    all: Seq<Document>,
    start: Seq<bool>,
    from: int,
    reached: Seq<bool>,
    waited: Seq<usize>,
)
    requires
        is_walk(all, start, from, reached, waited),
        waited.len() > 0,
        is_marked(reached, waited.last() as int),
    ensures
        is_walk(all, start, from, reached, waited.drop_last()),
{
    let next = waited.drop_last();
    assert(waited =~= next.push(waited.last()));
    assert forall|other: int| waits(waited, other) implies waits(next, other) || other
        == waited.last() by {
        lemma_waits_push(next, waited.last(), other);
    }
    assert forall|k: int| 0 <= k < next.len() implies #[trigger] next[k] < all.len() && reaches(
        all,
        from,
        next[k] as int,
    ) by {
        assert(next[k] == waited[k]);
    }
}

/// A rule that waits and is not marked is, and all that it names wait.
proof fn lemma_walk_visit(
    all: Seq<Document>,
    start: Seq<bool>,
    from: int,
    reached: Seq<bool>,
    waited: Seq<usize>,
    named: Seq<usize>,
)
    requires
        is_walk(all, start, from, reached, waited),
        waited.len() > 0,
        !reached[waited.last() as int],
        forall|other: int| #[trigger]
            names(all, waited.last() as int, other) <==> waits(named, other),
        forall|i: int| 0 <= i < named.len() ==> #[trigger] named[i] < all.len(),
    ensures
        is_walk(
            all,
            start,
            from,
            reached.update(waited.last() as int, true),
            waited.drop_last() + named,
        ),
        unmarked(reached.update(waited.last() as int, true)) < unmarked(reached),
{
    let n = waited.last() as int;
    let rest = waited.drop_last();
    let next = rest + named;
    let marked = reached.update(n, true);
    assert(waited[waited.len() - 1] < all.len() && reaches(all, from, n));
    lemma_unmarked_set(reached, n);
    assert forall|k: int| 0 <= k < next.len() implies #[trigger] next[k] < all.len() && reaches(
        all,
        from,
        next[k] as int,
    ) by {
        if k < rest.len() {
            assert(next[k] == waited[k]);
        } else {
            let j = k - rest.len();
            let other = named[j] as int;
            assert(next[k] == named[j]);
            assert(waits(named, other));
            assert(names(all, n, other));
            assert(named[j] < all.len());
            lemma_reaches_step(all, from, n, other);
        }
    }
    assert(waited =~= rest.push(waited.last()));
    assert forall|other: int| waits(waited, other) || waits(named, other) implies waits(next, other)
        || other == n by {
        lemma_waits_push(rest, waited.last(), other);
        lemma_waits_add(rest, named, other);
    }
    assert forall|i: int, other: int|
        0 <= i < marked.len() && marked[i] && #[trigger] names(all, i, other) implies is_marked(
        marked,
        other,
    ) || waits(next, other) by {
        if i == n {
            assert(waits(named, other));
        } else {
            assert(reached[i]);
        }
    }
}

/// A walk that nothing waits in leaves what a marked rule names marked.
proof fn lemma_walk_end(
    all: Seq<Document>,
    start: Seq<bool>,
    from: int,
    reached: Seq<bool>,
    next: Seq<usize>,
)
    requires
        is_walk(all, start, from, reached, next),
        next.len() == 0,
    ensures
        is_closed(all, reached),
        is_marked(reached, from),
{
    assert forall|i: int, other: int|
        0 <= i < reached.len() && reached[i] && #[trigger] names(all, i, other) implies is_marked(
        reached,
        other,
    ) by {
        assert(!waits(next, other));
    }
    assert(!waits(next, from));
}

proof fn lemma_waits_add(one: Seq<usize>, other: Seq<usize>, n: int)
    ensures
        waits(one + other, n) <==> waits(one, n) || waits(other, n),
{
    let both = one + other;
    if waits(one, n) {
        let k = choose|k: int| 0 <= k < one.len() && #[trigger] one[k] == n;
        assert(both[k] == n);
    }
    if waits(other, n) {
        let k = choose|k: int| 0 <= k < other.len() && #[trigger] other[k] == n;
        assert(both[one.len() + k] == n);
    }
    if waits(both, n) {
        let k = choose|k: int| 0 <= k < both.len() && #[trigger] both[k] == n;
        if k < one.len() {
            assert(one[k] == n);
        } else {
            assert(other[k - one.len()] == n);
        }
    }
}

} // verus!
