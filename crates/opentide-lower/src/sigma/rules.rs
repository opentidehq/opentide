//! A file of Sigma rules, correlations and filters: a plan for each rule that is named, and `main`
//! for those that nobody names.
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
    Named, all_documents, are_mains, deep, find_from, is_a_question, is_book, is_lowered,
    is_own_rule, is_path, raises, stands_for,
};
use super::correlation;
use super::detection::{self, Added};
#[cfg(verus_keep_ghost)]
use super::detection::{bare, is_file};
#[cfg(verus_keep_ghost)]
use super::names::files_of;
use super::names::{Names, filters};
use super::notes::tell_left_out;
use super::{boxed, everything};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::session::{Lowered, Refused, Session};
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use read::{
    all_raise, lemma_book, lemma_found, lemma_lowered_wider, lemma_named_grows,
    lemma_one_more_main, lemma_one_more_plan, lemma_ref_read, lemma_stands_wider, lemma_union_read,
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
/// When it has no rule, or its text is too long.
#[verus_spec(r =>
    requires
        s.named().len() == 0,
    ensures
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> if is_alone(own.documents@) {
            it.module@.plans.dom().contains("main"@) && is_file(
                it.module@.plans["main"@],
                dialect,
                own.documents@,
                super::book::filters_among(all_documents(*own, files_of(others@))),
            )
        } else {
            is_book(it.module@, dialect, *own, files_of(others@))
        },
)]
pub(super) fn file(
    s: Session<'_>,
    dialect: Dialect,
    own: &File,
    others: &[(&str, File)],
) -> Result<Lowered, Refused> {
    let mut s = s;
    let filters = filters(own, others);
    if detection::alone(&own.documents) {
        let all = each_of(&own.documents);
        tell_left_out(&mut s, &own.documents, &all, &filters);
        return detection::rules(s, dialect, &own.documents, &filters);
    }
    let names = Names::new(own, others);
    let mut rules = Rules::new(&names, &filters, dialect);
    let mains = names.mains();
    let mut plans: Vec<Plan> = Vec::new();
    let mut i = 0;
    proof_decl! {
        let ghost start = rules;
        let ghost docs = names.documents();
        let ghost found = mains@.map_values(|n: usize| n as int);
    }
    proof! {
        assert(own.documents@.len() <= docs.len());
        assert(start.path().len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= mains@.len(),
            goes_on(start, Seq::empty(), rules, s.named()),
            start.documents() == docs,
            start.regexes() == dialect,
            start.path().len() == 0,
            found == mains@.map_values(|n: usize| n as int),
            are_mains(docs, own.documents@.len(), found),
            own.documents@.len() <= docs.len(),
            plans@.len() == i,
            all_raise(
                docs,
                dialect,
                named_of(docs, s.named()),
                found,
                plans@,
            ),
        decreases mains@.len() - i,
    ))]
    while i < mains.len() {
        proof_decl! { let ghost (so_far, parts) = (s.named(), plans@); }
        let n = mains[i];
        proof! { assert(is_own_rule(docs, own.documents@.len(), found[i as int])); }
        let one = rules.alerts(&mut s, n);
        plans.push(one);
        proof! {
            lemma_one_more_main(docs, dialect, so_far, s.named(), found, parts, plans@.last());
        }
        i += 1;
    }
    proof_decl! {
        let ghost parts = plans@;
        let ghost had = s.named();
    }
    let Some(main) = detection::joined(plans) else {
        return Err(Refused::Empty);
    };
    rules.leave_out_unused(&mut s, &own.documents);
    proof_decl! { let ghost last = main.formal(); }
    let r = s.finish_boxing(main);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
            lemma_book(r->Ok_0.module@, dialect, *own, files_of(others@), had, found, parts, last);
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
            plans: names_none(names.len()),
            open: Vec::new(),
            used: vec![false; names.len()],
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

    /// The rows a rule of the file raises, with those of the rules it says raise theirs too.
    #[verus_spec(r =>
        requires
            old(self).knows(old(session).named()),
            old(self).path().len() == 0,
            n < old(self).documents().len(),
            !(old(self).documents()[n as int].what is Filter)
                || old(self).documents()[n as int].action is Some,
        ensures
            goes_on(*old(self), old(session).named(), *final(self), final(session).named()),
            forall|p: means::Plan| #[trigger]
                says_plan(r.formal(), p) ==> raises(
                    final(self).documents(),
                    final(self).regexes(),
                    named_of(final(self).documents(), final(session).named()),
                    n as int,
                    p,
                ),
    )]
    #[expect(clippy::too_many_lines, reason = "most are its proof")]
    fn alerts(&mut self, session: &mut Session<'_>, n: usize) -> Plan {
        proof_decl! { let ghost (was, had) = (*self, session.named()); }
        let plan = self.rows(session, n, false);
        proof! { assert(was.path().push(n as int) =~= seq![n as int]); }
        let Some((document, _)) = self.names.document(n) else {
            return plan;
        };
        let What::Correlation(of) = &document.what else {
            return plan;
        };
        if document.action.is_some() || !of.generate {
            return plan;
        }
        let mut all = vec![plan];
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= of.rules@.len(),
                goes_on(was, had, *self, session.named()),
                was.path() == Seq::<int>::empty(),
                all@.len() == k + 1,
                forall|p: means::Plan| #[trigger]
                    says_plan(all@[0].formal(), p) ==> is_lowered(
                        self.documents(),
                        self.regexes(),
                        named_of(self.documents(), session.named()),
                        seq![n as int],
                        n as int,
                        false,
                        p,
                    ),
                forall|i: int, q: means::Plan|
                    0 <= i < k && #[trigger] says_plan(all@[i + 1].formal(), q) ==> stands_for(
                        self.documents(),
                        named_of(self.documents(), session.named()),
                        Seq::empty(),
                        of.rules@[i].text@,
                        q,
                    ),
            decreases of.rules@.len() - k,
        ))]
        while k < of.rules.len() {
            proof_decl! {
                let ghost (here, so_far, parts) = (*self, session.named(), all@);
            }
            all.push(self.reference(session, &of.rules[k]));
            proof! {
                let docs = self.documents();
                let (less, more) = (named_of(docs, so_far), named_of(docs, session.named()));
                lemma_named_grows(docs, so_far, session.named());
                assert(all@[0] == parts[0]);
                assert forall|p: means::Plan| #[trigger]
                    says_plan(all@[0].formal(), p) implies is_lowered(
                    docs,
                    self.regexes(),
                    more,
                    seq![n as int],
                    n as int,
                    false,
                    p,
                ) by {
                    lemma_lowered_wider(
                        docs,
                        self.regexes(),
                        less,
                        more,
                        seq![n as int],
                        n as int,
                        false,
                        p,
                    );
                }
                assert forall|i: int, q: means::Plan|
                    0 <= i < k + 1 && #[trigger] says_plan(all@[i + 1].formal(), q) implies stands_for(
                    docs,
                    more,
                    Seq::empty(),
                    of.rules@[i].text@,
                    q,
                ) by {
                    if i < k {
                        assert(all@[i + 1] == parts[i + 1]);
                        lemma_stands_wider(docs, less, more, Seq::empty(), of.rules@[i].text@, q);
                    }
                }
            }
            k += 1;
        }
        proof_decl! { let ghost parts = all@; }
        let r = Plan::union(all);
        proof! {
            let docs = self.documents();
            let named = named_of(docs, session.named());
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies raises(
                docs,
                self.regexes(),
                named,
                n as int,
                p,
            ) by {
                lemma_union_read(r.formal(), parts, p);
                let inputs = p->Union_inputs;
                assert(says_plan(parts[0].formal(), inputs[0]));
                assert forall|i: int| 0 <= i < of.rules@.len() implies stands_for(
                    docs,
                    named,
                    Seq::empty(),
                    (#[trigger] of.rules@[i]).text@,
                    inputs[i + 1],
                ) by {
                    assert(says_plan(parts[i + 1].formal(), inputs[i + 1]));
                }
            }
        }
        r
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
                let r = question(session, &name, why, word.at);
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

    /// Says of each rule of the file that is not in the module why.
    // unproved(pending #5454)
    #[verus_verify(external_body)]
    #[verus_spec(
        ensures
            final(session).named() == old(session).named(),
    )]
    fn leave_out_unused(&self, session: &mut Session<'_>, own: &[Document]) {
        let mut used = Vec::new();
        for n in 0..self.names.len() {
            if let Some((document, _)) = self.names.document(n)
                && self.used[n]
            {
                used.push(document);
            }
        }
        tell_left_out(session, own, &used, self.filters);
        for (document, used) in own.iter().zip(&self.used) {
            if !used && !matches!(document.what, What::Filter(_)) {
                session.leave_out(document.at, "only a rule that is a box names this rule");
            }
        }
    }
}

/// No name for any of so many documents.
#[verus_spec(r =>
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> (#[trigger] r@[i]) is None,
)]
fn names_none(n: usize) -> Vec<Option<String>> {
    let mut all = Vec::with_capacity(n);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@.len() <= n,
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]) is None,
        decreases n - all@.len(),
    ))]
    while all.len() < n {
        all.push(None);
    }
    all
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
