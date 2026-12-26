//! A file of Sigma rules, correlations and filters: a plan for each rule that is named, and `main`
//! for those that nobody names.
//!
//! What is proved: the module is the one that `book` says, whatever the rules are and however the
//! correlations name each other.
use opentide_sigma::rule::{Document, File, What, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::book::{
    Named, all_documents, asks_over, deep, find_from, is_book, is_lowered, is_path, raises,
    rules_of, stand_for, stands_for,
};
#[cfg(verus_keep_ghost)]
use super::correlated::has_meaning;
use super::correlation;
#[cfg(verus_keep_ghost)]
use super::correlation::says::correlates;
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
pub(super) open spec fn named_of(
    all: Seq<Document>,
    plans: Seq<(Text, formal::Json)>,
) -> Named {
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
            &&& (#[trigger] plans[k]).0.len() > "rule::"@.len()
            &&& plans[k].0.take("rule::"@.len() as int) == "rule::"@
            &&& 0 <= named[k].1 < all.len()
            &&& forall|p: means::Plan| #[trigger]
                says_plan(plans[k].1, p) ==> exists|path: Seq<int>| #[trigger]
                    is_lowered(all, dialect, named.take(k), path, named[k].1, true, p)
        }
}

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
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).action is None && !(
    of[i].what is Correlation)
}

/// Whether a word is one that the rule being lowered names, or no rule is.
pub(super) open spec fn may_name(all: Seq<Document>, path: Seq<int>, word: Text) -> bool {
    path.len() > 0 ==> (find_from(all, word, 0) matches Some(n) ==> super::book::names(
        all,
        path.last(),
        n,
    ))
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
#[verus_verify(external_body)]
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
        let all: Vec<&Document> = own.documents.iter().collect();
        tell_left_out(&mut s, &own.documents, &all, &filters);
        return detection::rules(s, dialect, &own.documents, &filters);
    }
    let names = Names::new(own, others);
    let mut rules = Rules::new(&names, &filters, dialect);
    let mut plans: Vec<Plan> = Vec::new();
    for n in names.mains() {
        plans.push(rules.alerts(&mut s, n));
    }
    let Some(main) = detection::joined(plans) else {
        return Err(Refused::Empty);
    };
    rules.leave_out_unused(&mut s, &own.documents);
    s.finish_boxing(main)
}

#[verus_verify]
impl<'r> Rules<'r> {
    #[verus_verify(external_body)]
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
        Self {
            dialect,
            filters,
            names,
            plans: names_none(names.len()),
            open: Vec::new(),
            used: vec![false; names.len()],
        }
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
    #[verus_verify(external_body)]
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
    fn alerts(&mut self, session: &mut Session<'_>, n: usize) -> Plan {
        let plan = self.rows(session, n, false);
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
        for word in &of.rules {
            all.push(self.reference(session, word));
        }
        Plan::union(all)
    }

    /// The rows of a rule; `inner` where another one names it.
    #[verus_verify(external_body)]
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
    )]
    fn rows(&mut self, session: &mut Session<'_>, n: usize, inner: bool) -> Plan {
        let Some((document, _)) = self.names.document(n) else {
            return everything();
        };
        self.used[n] = true;
        if let Some(action) = &document.action {
            // A collection of Sigma 1: what its documents have in common is not in each.
            let name = format!("action: {}", action.text);
            return boxed(session, &name, Why::Unsupported, everything(), document.at);
        }
        match &document.what {
            What::Detection(of) => {
                detection::detection(session, self.dialect, document, of, self.filters)
            }
            What::Correlation(of) => {
                self.open.push(n);
                let plan = correlation::lower(self, session, of, inner);
                self.open.pop();
                plan
            }
            What::Filter(_) => everything(),
        }
    }

    /// The rows of a rule that another one names.
    #[verus_verify(external_body)]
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
    )]
    pub(super) fn reference(&mut self, session: &mut Session<'_>, word: &Word) -> Plan {
        let mut name = "rule::".to_owned();
        name.push_str(&word.text);
        let found = self.names.find(&word.text);
        let n = match found {
            Some(n) if !self.open.contains(&n) && self.open.len() <= DEEP => n,
            Some(_) => return boxed(session, &name, Why::Unsupported, everything(), word.at),
            None => return boxed(session, &name, Why::Unresolved, everything(), word.at),
        };
        if let Some(plan) = &self.plans[n] {
            return Plan::named(plan);
        }
        // Several places may read the plan, so it is in no expansion but that of its own file.
        let call = session.place(word.at);
        let around = session.step_out(0);
        let file = self.names.document(n).and_then(|(_, file)| file);
        if let Some(file) = file {
            session.enter(&name, call, file);
            session.used(name.clone());
        }
        let plan = self.rows(session, n, true);
        if file.is_some() {
            session.leave();
        }
        session.step_in(around);
        self.plans[n] = Some(name.clone());
        session.plan(&name, plan, false)
    }

    /// Says of each rule of the file that is not in the module why.
    // unproved(pending #5454)
    #[verus_verify(external_body)]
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
fn names_none(n: usize) -> Vec<Option<String>> {
    let mut all = Vec::with_capacity(n);
    all.resize(n, None);
    all
}
