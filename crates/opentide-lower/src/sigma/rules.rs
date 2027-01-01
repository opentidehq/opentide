//! A file of Sigma rules, correlations and filters: a plan for each rule that is named, and `main`
//! for those that nobody names and those that a correlation with `generate` names.
//!
//! What is proved: the module is the one that `book` says, whatever the rules are and however the
//! correlations name each other.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Document, File, What, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(super) mod read;

#[cfg(verus_keep_ghost)]
use super::book::{
    Named, all_documents, are_mains, are_raised, asks_every_event, deep, find_from,
    finds_what_it_says, is_a_question, is_book, is_lowered, is_own_rule, is_path, stands_for,
    without_a_rule,
};
use super::correlation;
#[cfg(verus_keep_ghost)]
use super::detection::detections;
use super::detection::{self, Added};
#[cfg(verus_keep_ghost)]
use super::detection::{bare, is_file};
#[cfg(verus_keep_ghost)]
use super::holds_no_rule;
#[cfg(verus_keep_ghost)]
use super::names::files_of;
use super::names::{Names, filters, nones};
use super::notes::{Note, left_out, tell_all, unread_of};
use super::{boxed, everything, once};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, Plan, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::session::{Lowered, Refused, Session};
use crate::words::{BoxRows, Dialect};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use read::{
    all_parts, are_main_parts, lemma_asked_read, lemma_book, lemma_found, lemma_no_mains,
    lemma_one_more_part, lemma_one_more_plan, lemma_ref_read,
};

/// How many correlations may name one another in a chain. Past it, the next is a box.
#[verus_verify]
const DEEP: usize = 16;

/// The rules of a file, and what is made of them so far.
#[verus_verify]
pub(super) struct Rules<'r> {
    dialect: Dialect,
    filters: &'r [Added<'r>],
    /// Every document, by its names.
    names: &'r Names<'r>,
    /// Of each document, the name of the plan that has its rows.
    plans: Vec<Option<String>>,
    /// The correlations being lowered, outermost first.
    open: Vec<usize>,
    /// Of each document, whether it was lowered.
    used: Vec<bool>,
    /// The correlations that have a plan which is no box.
    read: Vec<usize>,
}

verus! {

/// The plans that a session has names for, each with the rule it is of. A plan has the name that
/// a correlation has for its rule, after `rule::`.
pub(super) open spec fn named_of(all: Seq<Document>, plans: Seq<(Text, formal::Json)>) -> Named {
    plans.map_values(
        |m: (Text, formal::Json)|
            (
                m.0,
                match find_from(all, m.0.skip("rule::"@.len() as int), 0) {
                    Some(n) => n,
                    None => -1,
                },
            ),
    )
}

/// Whether each of the plans is what its rule finds, made of those before it.
pub(super) open spec fn all_lowered(
    all: Seq<Document>,
    dialect: Dialect,
    plans: Seq<(Text, formal::Json)>,
) -> bool {
    let named = named_of(all, plans);
    &&& forall|i: int, j: int|
        0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0
            && named[i].1 != named[j].1
    &&& forall|k: int|
        0 <= k < named.len() ==> {
            &&& (#[trigger] plans[k]).0.len() >= "rule::"@.len()
            &&& plans[k].0.take("rule::"@.len() as int) == "rule::"@
            &&& 0 <= named[k].1 < all.len()
            &&& forall|p: means::Plan| #[trigger]
                says_plan(plans[k].1, p) ==> exists|path: Seq<int>| #[trigger]
                    is_lowered(all, dialect, named.take(k), path, named[k].1, true, p)
        }
}

#[expect(
    clippy::elidable_lifetime_names,
    reason = "what uses the name is ghost, which a normal build has none of"
)]
impl<'r> Rules<'r> {
    /// The documents by their names.
    pub(super) closed spec fn by_names(self) -> Names<'r> {
        *self.names
    }

    /// The documents.
    pub(super) open spec fn documents(self) -> Seq<Document> {
        self.by_names().documents()
    }

    /// Whose regular expressions they have.
    pub(super) closed spec fn regexes(self) -> Dialect {
        self.dialect
    }

    /// The correlations being lowered, outermost first.
    pub(super) closed spec fn path(self) -> Seq<int> {
        self.open@.map_values(|n: usize| n as int)
    }

    /// Whether a plan of the session has the rows of a rule.
    pub(super) closed spec fn has(self, n: int) -> bool {
        0 <= n < self.plans@.len() && self.plans@[n] is Some
    }

    /// Whether it knows the plans that the session has names for, and each is what its rule finds.
    pub(super) closed spec fn knows(self, plans: Seq<(Text, formal::Json)>) -> bool {
        let named = named_of(self.documents(), plans);
        &&& all_lowered(self.documents(), self.dialect, plans)
        &&& super::book::filters_among(self.documents()) == bare(self.filters@)
        &&& is_path(self.documents(), self.path())
        &&& self.path().no_duplicates()
        &&& self.open@.len() <= deep() + 1
        &&& self.plans@.len() == self.documents().len()
        &&& self.used@.len() == self.documents().len()
        &&& forall|n: int|
            0 <= n < self.plans@.len() ==> match #[trigger] self.plans@[n] {
                Some(name) => exists|k: int|
                    0 <= k < named.len() && #[trigger] named[k] == (name@, n),
                None => forall|k: int| 0 <= k < named.len() ==> (#[trigger] named[k]).1 != n,
            }
    }
}

/// The documents that a list has.
pub(super) open spec fn numbers(list: Seq<usize>) -> Seq<int> {
    list.map_values(|n: usize| n as int)
}

/// Whether all of some documents are detection rules and filters.
pub(super) open spec fn is_alone(of: Seq<Document>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).action is None && !(of[i].what is Correlation)
}

/// Whether a word is one that the rule being lowered names, or no rule is.
pub(super) open spec fn may_name(all: Seq<Document>, path: Seq<int>, word: Text) -> bool {
    path.len() > 0 ==> (find_from(all, word, 0) matches Some(n) ==> super::book::names(
        all,
        path.last(),
        n,
    ))
}

/// A rule that the last of a path names can be put to it.
proof fn lemma_path_on(all: Seq<Document>, path: Seq<int>, word: Text, n: int)
    requires
        is_path(all, path),
        may_name(all, path, word),
        find_from(all, word, 0) == Some(n),
    ensures
        is_path(all, path.push(n)),
{
    lemma_found(all, word, 0);
    let on = path.push(n);
    assert forall|i: int| 0 <= i < on.len() implies 0 <= #[trigger] on[i] < all.len() by {
        if i < path.len() {
            assert(on[i] == path[i]);
        }
    }
    assert forall|i: int| #![trigger on[i]] 0 <= i && i + 1 < on.len() implies super::book::names(
        all,
        on[i],
        on[i + 1],
    ) by {
        assert(on[i] == path[i]);
        if i + 1 < path.len() {
            assert(on[i + 1] == path[i + 1]);
        }
    }
}

/// Whether a session has what it had, and perhaps more plans; the rules are the same.
pub(super) open spec fn goes_on(
    before: Rules<'_>,
    had: Seq<(Text, formal::Json)>,
    after: Rules<'_>,
    has: Seq<(Text, formal::Json)>,
) -> bool {
    &&& after.knows(has)
    &&& after.regexes() == before.regexes()
    &&& after.path() == before.path()
    &&& after.by_names() == before.by_names()
    &&& forall|n: int| #[trigger] before.path().contains(n) ==> after.has(n) == before.has(n)
    &&& had.is_prefix_of(has)
}

} // verus!

/// The module of a file with those beside it.
///
/// # Errors
///
/// When it has no rule, or [`Refused::Long`] where there is no module of it.
#[verus_spec(r =>
    requires
        s.named().len() == 0,
    ensures
        r matches Err(why) ==> why is Empty || why is Long,
        r matches Err(why) ==> why is Empty ==> holds_no_rule(own),
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> if is_alone(own.documents@) {
            it.module@.plans.dom().contains("main"@) && is_file(
                it.module@.plans["main"@],
                dialect,
                own.documents@,
                super::book::filters_among(all_documents(own, files_of(others@))),
            )
        } else {
            finds_what_it_says(it.module@, dialect, own, files_of(others@))
        },
)]
pub(super) fn file(
    s: Session<'_>,
    dialect: Dialect,
    own: File,
    others: Vec<(&str, File)>,
) -> Result<Lowered, Refused> {
    proof_decl! { let ghost given = own; }
    if detection::alone(&own.documents) {
        let mut s = s;
        let filters = filters(&own, &others);
        let all = each_of(&own.documents);
        tell_all(&mut s, left_out(&own.documents, &all, &filters));
        let r = detection::rules(s, dialect, &own.documents, &filters);
        proof! {
            if r is Err && r->Err_0 is Empty {
                broadcast use vstd::seq_lib::group_filter_ensures;
                assert forall|i: int| 0 <= i < given.documents@.len() implies (
                #[trigger] given.documents@[i]).action is None && given.documents@[i].what is Filter by {
                    if given.documents@[i].what is Detection {
                        assert(detections(given.documents@).contains(given.documents@[i]));
                    }
                }
            }
        }
        return r;
    }
    let once = once::files(own, others);
    let r = book(s, dialect, &once.own, &once.others, &once.left);
    proof! {
        if r is Err && r->Err_0 is Empty {
            let all = all_documents(once.own, files_of(once.others@));
            assert forall|i: int| 0 <= i < given.documents@.len() implies (
            #[trigger] given.documents@[i]).action is None && given.documents@[i].what is Filter by {
                assert(all[i] == once.own.documents@[i]);
                assert(!is_own_rule(all, once.own.documents@.len(), i));
            }
        }
    }
    r
}

/// The module of a file with a correlation, where each names a rule once. `left` is the places that
/// name one again.
#[verus_spec(r =>
    requires
        s.named().len() == 0,
    ensures
        r matches Err(why) ==> why is Empty || why is Long,
        // `Empty` where no document of the file is a rule that is lowered by itself.
        r matches Err(why) ==> why is Empty ==> forall|n: int|
            !#[trigger] is_own_rule(
                all_documents(*own, files_of(others@)),
                own.documents@.len(),
                n,
            ),
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> is_book(
            it.module@,
            dialect,
            *own,
            files_of(others@),
        ),
)]
fn book(
    s: Session<'_>,
    dialect: Dialect,
    own: &File,
    others: &[(&str, File)],
    left: &[(usize, ByteSpan)],
) -> Result<Lowered, Refused> {
    let mut s = s;
    let filters = filters(own, others);
    let names = Names::new(own, others);
    let mut rules = Rules::new(&names, &filters, dialect);
    let mains = names.mains();
    proof_decl! {
        let ghost start = rules;
        let ghost docs = names.documents();
        let ghost found = mains@.map_values(|n: usize| n as int);
    }
    proof! {
        assert(own.documents@.len() <= docs.len());
        assert(start.path().len() == 0);
    }
    proof_with!(Ghost(own.documents@.len()));
    let plans = rules.parts(&mut s, &mains);
    proof_decl! {
        let ghost raised = choose|raised: Seq<int>| #[trigger]
            are_main_parts(docs, dialect, named_of(docs, s.named()), found, raised, plans@);
        assert(found == numbers(mains@));
    }
    proof_decl! {
        let ghost parts = plans@;
        let ghost had = s.named();
    }
    let Some(main) = detection::joined(plans) else {
        proof! {
            assert(found.len() == 0);
            assert forall|n: int|
                !#[trigger] is_own_rule(
                    all_documents(*own, files_of(others@)),
                    own.documents@.len(),
                    n,
                ) by {
                if is_own_rule(docs, own.documents@.len(), n) {
                    let path = choose|path: Seq<int>| #[trigger]
                        is_path(docs, path) && path.len() > 0 && found.contains(path[0])
                            && path.last() == n;
                    assert(found.contains(path[0]));
                }
            }
        }
        return Err(Refused::Empty);
    };
    tell_all(&mut s, rules.left_out(&own.documents, left));
    proof_decl! { let ghost last = main.formal(); }
    let r = s.finish_boxing(main);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
            if found.len() == 0 {
                lemma_no_mains(docs, found, raised, docs.len());
            }
            lemma_book(
                r->Ok_0.module@,
                dialect,
                *own,
                files_of(others@),
                had,
                found,
                raised,
                parts,
                last,
            );
        }
    }
    r
}

#[verus_verify]
impl<'r> Rules<'r> {
    #[verus_spec(r =>
        requires
            super::book::filters_among(names.documents()) == bare(filters@),
        ensures
            r.knows(Seq::empty()),
            r.documents() == names.documents(),
            r.regexes() == dialect,
            r.path() == Seq::<int>::empty(),
            r.by_names() == *names,
    )]
    fn new(names: &'r Names<'r>, filters: &'r [Added<'r>], dialect: Dialect) -> Self {
        let r = Self {
            dialect,
            filters,
            names,
            plans: nones(names.len()),
            open: Vec::new(),
            used: vec![false; names.len()],
            read: Vec::new(),
        };
        proof! {
            assert(r.path() =~= Seq::<int>::empty());
            assert(named_of(r.documents(), Seq::empty()) =~= Seq::empty());
        }
        r
    }

    /// The documents, by their names.
    #[verus_spec(r =>
        ensures
            *r == self.by_names(),
    )]
    pub(super) fn names(&self) -> &'r Names<'r> {
        self.names
    }

    /// The correlation being lowered has a plan which is no box.
    #[verus_spec(
        ensures
            final(self).by_names() == old(self).by_names(),
            final(self).regexes() == old(self).regexes(),
            final(self).path() == old(self).path(),
            forall|n: int| #[trigger] final(self).has(n) == old(self).has(n),
            forall|plans: Seq<(Text, formal::Json)>|
                old(self).knows(plans) ==> #[trigger] final(self).knows(plans),
    )]
    pub(super) fn has_read(&mut self) {
        if let Some(&n) = self.open.last() {
            self.read.push(n);
        }
    }

    /// The parts of `main`: the rows of the mains, then the rows of each rule that `generate`
    /// adds, then a question for each word of those correlations that no rule has.
    #[verus_spec(r =>
        with
            Ghost(own): Ghost<nat>,
        requires
            old(self).knows(old(session).named()),
            old(self).path().len() == 0,
            are_mains(old(self).documents(), own, mains@.map_values(|n: usize| n as int)),
            own <= old(self).documents().len(),
        ensures
            goes_on(*old(self), old(session).named(), *final(self), final(session).named()),
            exists|raised: Seq<int>| #[trigger]
                are_main_parts(
                    final(self).documents(),
                    final(self).regexes(),
                    named_of(final(self).documents(), final(session).named()),
                    numbers(mains@),
                    raised,
                    r@,
                ),
    )]
    #[expect(clippy::too_many_lines, reason = "most are its proof")]
    fn parts(&mut self, session: &mut Session<'_>, mains: &[usize]) -> Vec<Plan> {
        proof_decl! {
            let ghost (start, had) = (*self, session.named());
            let ghost docs = self.documents();
            let ghost found = mains@.map_values(|n: usize| n as int);
        }
        proof! {
            assert forall|i: int| 0 <= i < mains@.len() implies is_own_rule(
                docs,
                own,
                (#[trigger] mains@[i]) as int,
            ) by {
                assert(found[i] == mains@[i]);
            }
        }
        let beside = self.names.raised(mains);
        proof_decl! {
            let ghost raised = choose|raised: Seq<int>| #[trigger]
                are_raised(docs, found, raised) && beside@.len() == raised.len() + without_a_rule(
                    docs,
                    found,
                    docs.len(),
                ) && (forall|i: int|
                    0 <= i < beside@.len() ==> find_from(docs, (#[trigger] beside@[i]).text@, 0)
                        == if i < raised.len() {
                        Some(raised[i])
                    } else {
                        None
                    });
        }
        let mut plans: Vec<Plan> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= mains@.len(),
                goes_on(start, had, *self, session.named()),
                start.documents() == docs,
                start.path().len() == 0,
                own <= docs.len(),
                found == mains@.map_values(|n: usize| n as int),
                forall|j: int|
                    0 <= j < mains@.len() ==> is_own_rule(docs, own, (#[trigger] mains@[j]) as int),
                plans@.len() == i,
                all_parts(
                    docs,
                    start.regexes(),
                    named_of(docs, session.named()),
                    found,
                    raised,
                    plans@,
                ),
            decreases mains@.len() - i,
        ))]
        while i < mains.len() {
            proof_decl! { let ghost (so_far, parts) = (session.named(), plans@); }
            let n = mains[i];
            proof! {
                assert(is_own_rule(docs, own, mains@[i as int] as int));
                assert(self.path() =~= Seq::<int>::empty());
                assert(self.path().push(n as int) =~= seq![n as int]);
            }
            let one = self.rows(session, n, false);
            plans.push(one);
            proof! {
                lemma_one_more_part(
                    docs,
                    start.regexes(),
                    so_far,
                    session.named(),
                    found,
                    raised,
                    parts,
                    one,
                );
            }
            i += 1;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= beside@.len(),
                goes_on(start, had, *self, session.named()),
                start.documents() == docs,
                start.path().len() == 0,
                found.len() == mains@.len(),
                raised.len() <= beside@.len(),
                forall|i: int|
                    0 <= i < beside@.len() ==> find_from(docs, (#[trigger] beside@[i]).text@, 0)
                        == if i < raised.len() {
                        Some(raised[i])
                    } else {
                        None
                    },
                plans@.len() == mains@.len() + j,
                all_parts(
                    docs,
                    start.regexes(),
                    named_of(docs, session.named()),
                    found,
                    raised,
                    plans@,
                ),
            decreases beside@.len() - j,
        ))]
        while j < beside.len() {
            proof_decl! { let ghost (so_far, parts) = (session.named(), plans@); }
            proof! { assert(self.path() =~= Seq::<int>::empty()); }
            let one = self.reference(session, beside[j]);
            plans.push(one);
            proof! {
                assert(find_from(docs, beside@[j as int].text@, 0) == if j < raised.len() {
                    Some(raised[j as int])
                } else {
                    None
                });
                lemma_one_more_part(
                    docs,
                    start.regexes(),
                    so_far,
                    session.named(),
                    found,
                    raised,
                    parts,
                    one,
                );
            }
            j += 1;
        }
        proof! {
            assert(are_main_parts(
                docs,
                start.regexes(),
                named_of(docs, session.named()),
                numbers(mains@),
                raised,
                plans@,
            ));
        }
        plans
    }

    /// The rows of a rule; `inner` where another one names it.
    #[verus_spec(r =>
        requires
            old(self).knows(old(session).named()),
            old(self).path().len() <= deep(),
            n < old(self).documents().len(),
            !(old(self).documents()[n as int].what is Filter)
                || old(self).documents()[n as int].action is Some,
            is_path(old(self).documents(), old(self).path().push(n as int)),
            old(self).path().push(n as int).no_duplicates(),
        ensures
            goes_on(*old(self), old(session).named(), *final(self), final(session).named()),
            forall|p: means::Plan| #[trigger]
                says_plan(r.formal(), p) ==> is_lowered(
                    final(self).documents(),
                    final(self).regexes(),
                    named_of(final(self).documents(), final(session).named()),
                    old(self).path().push(n as int),
                    n as int,
                    inner,
                    p,
                ),
            // A rule that is being lowered gets no plan of its own meanwhile.
            final(self).has(n as int) == old(self).has(n as int),
        decreases deep() + 2 - old(self).path().len(), 0int,
    )]
    fn rows(&mut self, session: &mut Session<'_>, n: usize, inner: bool) -> Plan {
        let Some((document, _)) = self.names.document(n) else {
            return everything();
        };
        proof_decl! { let ghost (was, had) = (*self, session.named()); }
        self.used[n] = true;
        if let Some(action) = &document.action {
            // A collection of Sigma 1: what its documents have in common is not in each.
            let mut name = "action: ".to_owned();
            name.push_str(&action.text);
            return question(session, &name, Why::Unsupported, document.at);
        }
        match &document.what {
            What::Detection(of) => {
                detection::detection(session, self.dialect, document, of, self.filters)
            }
            What::Correlation(of) => {
                self.open.push(n);
                proof_decl! { let ghost here = *self; }
                proof! {
                    assert(here.path() =~= was.path().push(n as int));
                    assert(here.path()[was.path().len() as int] == n);
                    assert(here.knows(had));
                }
                let plan = correlation::lower(self, session, of, inner);
                proof_decl! { let ghost after = *self; }
                self.open.pop();
                proof! {
                    assert(after.path() == here.path());
                    assert(self.path() =~= after.path().drop_last());
                    assert(here.path().drop_last() =~= was.path());
                    assert(here.path().contains(n as int));
                    assert forall|m: int| #[trigger] was.path().contains(m) implies self.has(m)
                        == was.has(m) by {
                        let i = choose|i: int| 0 <= i < was.path().len() && was.path()[i] == m;
                        assert(here.path()[i] == m);
                        assert(here.path().contains(m));
                        assert(after.has(m) == here.has(m));
                    }
                    assert(self.knows(session.named()));
                }
                plan
            }
            What::Filter(_) => everything(),
        }
    }

    /// The rows of a rule that another one names.
    #[verus_spec(r =>
        requires
            old(self).knows(old(session).named()),
            may_name(old(self).documents(), old(self).path(), word.text@),
        ensures
            goes_on(*old(self), old(session).named(), *final(self), final(session).named()),
            forall|p: means::Plan| #[trigger]
                says_plan(r.formal(), p) ==> stands_for(
                    final(self).documents(),
                    named_of(final(self).documents(), final(session).named()),
                    final(self).path(),
                    word.text@,
                    p,
                ),
        decreases deep() + 2 - old(self).path().len(), 1int,
    )]
    #[expect(clippy::too_many_lines, reason = "most are its proof")]
    pub(super) fn reference(&mut self, session: &mut Session<'_>, word: &Word) -> Plan {
        proof_decl! { let ghost (was, had) = (*self, session.named()); }
        let mut name = "rule::".to_owned();
        name.push_str(&word.text);
        let found = self.names.find(&word.text);
        let n = match found {
            Some(n) if !self.open.contains(&n) && self.open.len() <= DEEP => n,
            _ => {
                // The rule names itself by way of others or is too deep, or no rule has the name.
                let why = if found.is_some() {
                    Why::Unsupported
                } else {
                    Why::Unresolved
                };
                let correlation = match found {
                    Some(n) => matches!(
                        self.names.document(n),
                        Some((document, _)) if document.action.is_none()
                            && matches!(document.what, What::Correlation(_))
                    ),
                    None => false,
                };
                // What names a correlation reads columns of its rows, which no event has.
                let r = if correlation {
                    asked_rows(session, &name, why, word.at)
                } else {
                    question(session, &name, why, word.at)
                };
                proof! {
                    if let Some(n) = found {
                        if self.open@.len() <= DEEP {
                            assert(self.open@.contains(n));
                            let i = choose|i: int| 0 <= i < self.open@.len() && self.open@[i] == n;
                            assert(self.path()[i] == n);
                            assert(self.path().contains(n as int));
                        }
                    }
                }
                return r;
            }
        };
        proof! {
            lemma_found(self.documents(), word.text@, 0);
            assert(!was.path().contains(n as int)) by {
                if was.path().contains(n as int) {
                    let i = choose|i: int| 0 <= i < was.path().len() && was.path()[i] == n;
                    assert(self.open@[i] == n);
                }
            }
        }
        if let Some(plan) = &self.plans[n] {
            let r = Plan::named(plan);
            proof! {
                let docs = self.documents();
                let named = named_of(docs, had);
                let k = choose|k: int| 0 <= k < named.len() && #[trigger] named[k] == (plan@, n as int);
                assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies stands_for(
                    docs,
                    named,
                    self.path(),
                    word.text@,
                    p,
                ) by {
                    lemma_ref_read(r.formal(), plan@, p);
                    assert(named[k].1 == n);
                }
            }
            return r;
        }
        // Several places may read the plan, so it is in no expansion but that of its own file.
        let call = session.place(word.at);
        let around = session.step_out(0);
        let file = match self.names.document(n) {
            Some((_, file)) => file,
            None => None,
        };
        if let Some(file) = file {
            session.enter(&name, call, file);
            session.used(name.clone());
        }
        proof! {
            // Nothing names the rule yet, so it is not among those being lowered.
            assert(is_path(self.documents(), self.path().push(n as int))) by {
                lemma_path_on(self.documents(), self.path(), word.text@, n as int);
            }
        }
        let plan = self.rows(session, n, true);
        if file.is_some() {
            session.leave();
        }
        session.step_in(around);
        proof_decl! { let ghost (here, so_far, made) = (*self, session.named(), plan.formal()); }
        self.plans[n] = Some(name.clone());
        let r = session.plan(&name, plan, false);
        proof! {
            let docs = self.documents();
            let (before, after) = (named_of(docs, so_far), named_of(docs, session.named()));
            assert(!here.has(n as int));
            assert forall|k: int| 0 <= k < so_far.len() implies (#[trigger] before[k]).1 != n by {
                assert(here.plans@[n as int] is None);
            }
            lemma_one_more_plan(
                docs,
                self.dialect,
                so_far,
                name@,
                made,
                word.text@,
                n as int,
                was.path().push(n as int),
            );
            let last = before.len() as int;
            assert(after[last] == (name@, n as int));
            assert(before.is_prefix_of(after));
            assert forall|m: int| 0 <= m < self.plans@.len() implies match #[trigger] self.plans@[m] {
                Some(of) => exists|k: int| 0 <= k < after.len() && #[trigger] after[k] == (of@, m),
                None => forall|k: int| 0 <= k < after.len() ==> (#[trigger] after[k]).1 != m,
            } by {
                if m != n {
                    assert(self.plans@[m] == here.plans@[m]);
                    match here.plans@[m] {
                        Some(of) => {
                            let k = choose|k: int|
                                0 <= k < before.len() && #[trigger] before[k] == (of@, m);
                            assert(after[k] == before[k]);
                        },
                        None => {
                            assert forall|k: int| 0 <= k < after.len() implies (
                            #[trigger] after[k]).1 != m by {
                                if k < last {
                                    assert(after[k] == before[k]);
                                }
                            }
                        },
                    }
                }
            }
            assert(self.knows(session.named()));
            assert forall|m: int| #[trigger] was.path().contains(m) implies self.has(m) == was.has(m) by {
                assert(here.has(m) == was.has(m));
                assert(m != n);
            }
            assert(had.is_prefix_of(session.named()));
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies stands_for(
                docs,
                after,
                self.path(),
                word.text@,
                p,
            ) by {
                lemma_ref_read(r.formal(), name@, p);
                assert(after[last].1 == n);
            }
        }
        r
    }

    /// What the module leaves out of the file, and why. `left` is the places in its `rules` that
    /// name a rule again, each with the number of its document.
    // unproved(pending #5454)
    #[verus_verify(external_body)]
    fn left_out(&self, own: &[Document], left: &[(usize, ByteSpan)]) -> Vec<Note> {
        let mut used = Vec::new();
        for n in 0..self.names.len() {
            if let Some((document, _)) = self.names.document(n)
                && self.used[n]
            {
                used.push(document);
            }
        }
        let mut notes = left_out(own, &used, self.filters);
        for (document, used) in own.iter().zip(&self.used) {
            if !used && !matches!(document.what, What::Filter(_)) {
                let why = "only a rule that is a box names this rule";
                notes.push(Note::Left(document.at, why));
            }
        }
        // Of a box the whole correlation is asked.
        for &n in &self.read {
            if let Some(What::Correlation(of)) = own.get(n).map(|document| &document.what) {
                let more = correlation::asks_for_more(self.names, of);
                notes.extend(unread_of(of, more));
            }
        }
        for &(n, at) in left {
            if self.read.contains(&n) {
                notes.push(Note::Left(at, "`rules` names this rule before"));
            }
        }
        notes
    }
}

/// A question to the product in place of the rows of a rule, about every event.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> is_a_question(p),
)]
pub(super) fn question(session: &Session<'_>, name: &str, why: Why, at: ByteSpan) -> Plan {
    let all = everything();
    proof_decl! { let ghost of = all.formal(); }
    let r = boxed(session, name, why, all, at);
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies is_a_question(
            p,
        ) by {
            let events = p->Filter_input;
            assert(says_plan(of, *events));
        }
    }
    r
}

/// The rows that the product answers in place of those of a correlation, asked over every event.
/// Unlike those of a [`question`], they can have the columns that what names the correlation reads.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> asks_every_event(p),
)]
fn asked_rows(session: &Session<'_>, name: &str, why: Why, at: ByteSpan) -> Plan {
    let what = Boxed::new(name, why, Vec::new());
    let every = vec![everything()];
    proof_decl! { let ghost (call, inputs) = (what, every@); }
    let asked = Plan::boxed(what, every, BoxRows::Any);
    proof_decl! { let ghost bare = asked.formal(); }
    let r = asked.at(session.place(at), session.via());
    proof! { lemma_asked_read(inputs, call, bare, r.formal()); }
    r
}

/// Each of some documents.
#[verus_spec]
fn each_of(documents: &[Document]) -> Vec<&Document> {
    let mut all = Vec::with_capacity(documents.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= documents@.len(),
        decreases documents@.len() - n,
    ))]
    while n < documents.len() {
        all.push(&documents[n]);
        n += 1;
    }
    all
}
