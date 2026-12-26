//! Sigma: detection rules, correlations and filters.
//!
//! What each part means, and what the specification leaves to the product a rule is converted to,
//! is the profile, `data/catalogs/sigma/mir/`. The code here is its `code` rows:
//!
//! | Module | Lowers |
//! | --- | --- |
//! | `value` | the characters of a value, and the modifiers that rewrite them |
//! | `keywords` | a list of keywords |
//! | `field` | an entry of a search |
//! | `search` | a condition over the search identifiers |
//! | `detection` | a rule with its filters, and a file of such rules |
//! | `correlation` | counts and sequences of the events of other rules |
//!
//! A file is lowered whole: its rules that no other one names are what it finds.
//!
//! `detection` is proved. Verus: out of scope (rule 4) for what else is here, reading the files,
//! the names of rules and correlations: it reads what `opentide-sigma` made of a `rowan` tree; that
//! a module keeps its rule is `seal`'s, proved
mod absent;
#[cfg(verus_keep_ghost)]
mod book;
mod column;
mod comes;
#[cfg(verus_keep_ghost)]
pub mod correlated;
mod correlation;
mod detection;
mod entry;
mod field;
mod given;
mod keywords;
mod kinds;
mod like;
#[cfg(verus_keep_ghost)]
pub mod meaning;
pub mod modifier;
mod notes;
mod other;
mod search;
mod size;
mod sort;
mod test;
mod value;
mod what;

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use opentide_core::ByteSpan;
use opentide_sigma::Dialect;
use opentide_sigma::rule::{self, Document, File, What, Word};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::profile::Profile;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::words::Clock;
use crate::words::Dialect as Regex;
use detection::Added;
use notes::{tell_document, tell_left_out};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

/// How many correlations may name one another in a chain. Past it, the next is a box.
const DEEP: usize = 16;

/// Sigma's profile.
#[must_use]
#[expect(
    clippy::expect_used,
    reason = "the profile compiled in (data/catalogs/sigma/mir): a bad one fails the tests, never a user's rule"
)]
pub fn profile() -> &'static Profile {
    static PROFILE: OnceLock<Profile> = OnceLock::new();
    PROFILE.get_or_init(|| {
        Profile::read(&[opentide_dataset::text!(
            "data/catalogs/sigma/mir/profile.toml"
        )])
        .expect("Sigma's profile")
    })
}

/// What a rule needs besides its own text.
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'c> {
    /// Whose Sigma it is: this decides how regular expressions are read.
    pub dialect: Dialect,
    /// Other Sigma files, each with a name for messages: the rules that a correlation names, and
    /// the filters for this one.
    pub files: &'c [(&'c str, &'c str)],
}

/// Lowers a Sigma file.
///
/// # Errors
///
/// When it does not parse, or has no rule to run.
// unproved(pending #5248): correlations, whose plans have no contract yet
pub fn lower(source: &str, context: &Context<'_>) -> Result<Lowered, Refused> {
    let own = rule::read(source, context.dialect)
        .map_err(|(at, says)| Refused::Syntax(Some(at), says))?;
    // A file of the context that does not parse gives no definition, so what names its rules is a
    // box.
    let others: Vec<(&str, File)> = context
        .files
        .iter()
        .filter_map(|(name, text)| Some((*name, rule::read(text, context.dialect).ok()?)))
        .collect();
    let mut session = Session::new(profile(), source);
    for at in &own.replaced {
        session.leave_out(*at, "a key written twice has its last value");
    }
    for document in &own.documents {
        tell_document(&mut session, document);
    }
    let filters = filters(&own, &others);
    if detection::alone(&own.documents) {
        let all: Vec<&Document> = own.documents.iter().collect();
        tell_left_out(&mut session, &own.documents, &all, &filters);
        return detection::rules(session, regexes(context.dialect), &own.documents, &filters);
    }
    let mut rules = Rules::new(&own, &others, &filters, context.dialect);
    let mains = rules.mains();
    if mains.is_empty() {
        return Err(Refused::Empty);
    }
    let mut plans: Vec<Plan> = mains
        .into_iter()
        .map(|n| rules.alerts(&mut session, n))
        .collect();
    rules.leave_out_unused(&mut session, &own.documents);
    let main = match (plans.pop(), plans.is_empty()) {
        (Some(one), true) => one,
        (last, _) => {
            plans.extend(last);
            Plan::union(plans)
        }
    };
    session.finish_boxing(main)
}

/// The filters of the file and of its context, in their order.
// unproved(pending #5248): correlations, whose plans have no contract yet
fn filters<'r>(own: &'r File, others: &'r [(&'r str, File)]) -> Vec<Added<'r>> {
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

/// Whose regular expressions a dialect has: "The supported flavor is PCRE", and HarfangLab's
/// engine is written in Rust.
// unproved(vendor): which engine reads a product's patterns
fn regexes(of: Dialect) -> Regex {
    match of {
        Dialect::Standard => Regex::Pcre,
        Dialect::HarfangLab => Regex::Rust,
    }
}

/// What a rule is looked up by, when a correlation names it: the UUID that a text writes, else the
/// text. An id and a name are looked up alike.
#[verus_spec(r =>
    ensures
        r@ == match meaning::uuid_of(text@) {
            Some(digits) => digits,
            None => text@,
        },
)]
fn key(text: &str) -> String {
    match detection::uuid(text) {
        Some(digits) => digits,
        None => text.to_owned(),
    }
}

/// A rule that a document gives, by its place among all.
type Id = usize;

/// The documents of the file and its context.
#[verus_verify(external_body)]
struct Rules<'r> {
    dialect: Regex,
    filters: &'r [Added<'r>],
    /// Each document, and for one of the context the name of its file.
    all: Vec<(&'r Document, Option<&'r str>)>,
    /// By the [`key`] of its id and of its name: the file's own first.
    by_name: HashMap<String, Id>,
    /// The plan that has the rows of a rule.
    plans: HashMap<Id, String>,
    /// The correlations being lowered, outermost first.
    open: Vec<Id>,
    /// The rules of the file that were lowered.
    used: HashSet<Id>,
}

verus! {

impl Rules<'_> {
    /// The rules that a correlation may name, as its meaning has them.
    pub uninterp spec fn said(self) -> correlated::Rules;
}

} // verus!

impl<'r> Rules<'r> {
    // unproved(pending #5248): correlations, whose plans have no contract yet
    fn new(
        own: &'r File,
        others: &'r [(&'r str, File)],
        filters: &'r [Added<'r>],
        dialect: Dialect,
    ) -> Self {
        let mut all: Vec<_> = own.documents.iter().map(|d| (d, None)).collect();
        for (name, file) in others {
            all.extend(file.documents.iter().map(|d| (d, Some(*name))));
        }
        let mut by_name = HashMap::new();
        for (n, (document, _)) in all.iter().enumerate() {
            if matches!(document.what, What::Filter(_)) {
                continue;
            }
            for word in [&document.id, &document.name].into_iter().flatten() {
                by_name.entry(key(&word.text)).or_insert(n);
            }
        }
        Self {
            dialect: regexes(dialect),
            filters,
            all,
            by_name,
            plans: HashMap::new(),
            open: Vec::new(),
            used: HashSet::new(),
        }
    }

    fn document(&self, n: Id) -> Option<(&'r Document, Option<&'r str>)> {
        self.all.get(n).copied()
    }

    /// The file's rules that no correlation of it names. Of those that only name each other, the
    /// first is one too, so that every rule of the file is reached.
    fn mains(&self) -> Vec<Id> {
        let own: Vec<Id> = self
            .all
            .iter()
            .enumerate()
            .filter(|(_, (d, file))| {
                // A filter is of the rules it is for, but where it is a part of a collection of
                // Sigma 1 nobody says what it is.
                file.is_none() && (d.action.is_some() || !matches!(d.what, What::Filter(_)))
            })
            .map(|(n, _)| n)
            .collect();
        let named: HashSet<Id> = own.iter().flat_map(|n| self.names(*n)).collect();
        let mut mains: Vec<Id> = own.iter().copied().filter(|n| !named.contains(n)).collect();
        let mut reached = HashSet::new();
        let mut next = mains.clone();
        let mut rest = own.into_iter();
        loop {
            while let Some(n) = next.pop() {
                if reached.insert(n) {
                    next.extend(self.names(n));
                }
            }
            let Some(n) = rest.find(|n| !reached.contains(n)) else {
                break;
            };
            mains.push(n);
            next.push(n);
        }
        mains.sort_unstable();
        mains
    }

    /// The rules that one names, where it is a correlation.
    // unproved(pending #5248): correlations, whose plans have no contract yet
    fn names(&self, n: Id) -> impl Iterator<Item = Id> + '_ {
        let of = self
            .document(n)
            .and_then(|(document, _)| match &document.what {
                What::Correlation(of) if document.action.is_none() => Some(&of.rules),
                _ => None,
            });
        of.into_iter()
            .flatten()
            .filter_map(|word| self.find(&word.text))
    }

    /// The rule that a text names.
    fn find(&self, name: &str) -> Option<Id> {
        self.by_name.get(&key(name)).copied()
    }

    /// The rows a rule of the file raises, with those of the rules it says raise theirs too.
    fn alerts(&mut self, session: &mut Session<'_>, n: Id) -> Plan {
        let plan = self.rows(session, n);
        let Some((
            Document {
                what: What::Correlation(of),
                ..
            },
            _,
        )) = self.document(n)
        else {
            return plan;
        };
        if !of.generate {
            return plan;
        }
        let mut all = vec![plan];
        for word in &of.rules {
            all.push(self.reference(session, word));
        }
        Plan::union(all)
    }

    /// The rows of a rule.
    // unproved(pending #5248): correlations, whose plans have no contract yet
    fn rows(&mut self, session: &mut Session<'_>, n: Id) -> Plan {
        let Some((document, _)) = self.document(n) else {
            return everything();
        };
        self.used.insert(n);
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
                let plan = correlation::lower(self, session, of);
                self.open.pop();
                plan
            }
            What::Filter(_) => everything(),
        }
    }

    /// The rows of a rule that another one names.
    // unproved(pending #5248): correlations, whose plans have no contract yet
    fn reference(&mut self, session: &mut Session<'_>, word: &Word) -> Plan {
        let name = format!("rule::{}", word.text);
        let found = self.find(&word.text);
        let Some(n) = found.filter(|n| !self.open.contains(n) && self.open.len() <= DEEP) else {
            let why = if found.is_some() {
                Why::Unsupported
            } else {
                Why::Unresolved
            };
            return boxed(session, &name, why, everything(), word.at);
        };
        if let Some(plan) = self.plans.get(&n) {
            return Plan::named(plan);
        }
        // Several places may read the plan, so it is in no expansion but that of its own file.
        let call = session.place(word.at);
        let around = session.step_out(0);
        let file = self.document(n).and_then(|(_, file)| file);
        if let Some(file) = file {
            session.enter(&name, call, file);
            session.used(name.clone());
        }
        let plan = self.rows(session, n);
        if file.is_some() {
            session.leave();
        }
        session.step_in(around);
        self.plans.insert(n, name.clone());
        session.plan(&name, plan, false)
    }

    /// Whether what a correlation names is a rule that has rows of single events.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == ((self.said().find)(word.text@) matches Some(n) && (self.said().correlation)(n)
                is Some),
    )]
    fn is_correlation(&self, word: &Word) -> bool {
        self.find(&word.text)
            .and_then(|n| self.document(n))
            .is_some_and(|(d, _)| matches!(d.what, What::Correlation(_)))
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
    fn correlation(&self, word: &Word) -> Option<&'r rule::Correlation> {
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
    fn same(&self, one: &str, other: &str) -> bool {
        one == other || self.find(one).is_some_and(|n| Some(n) == self.find(other))
    }

    /// Says of each rule of the file that is not in the module why.
    // unproved(pending #5454)
    fn leave_out_unused(&self, session: &mut Session<'_>, own: &[Document]) {
        let used: Vec<&Document> = (self.all.iter().enumerate())
            .filter(|(n, _)| self.used.contains(n))
            .map(|(_, (document, _))| *document)
            .collect();
        tell_left_out(session, own, &used, self.filters);
        for (n, (document, file)) in self.all.iter().enumerate() {
            if file.is_none()
                && !self.used.contains(&n)
                && !matches!(document.what, What::Filter(_))
            {
                session.leave_out(document.at, "only a rule that is a box names this rule");
            }
        }
    }
}

/// Every event there is.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (
            p matches means::Plan::Source { names, clock, window } && names == seq!["*"@]
                && clock == means::Choice::Set(Clock::Time) && window is Run),
)]
fn everything() -> Plan {
    let all = vec!["*".to_owned()];
    let r = Plan::source(&all);
    proof! { assert(all@.map_values(|n: String| n@) =~= seq!["*"@]); }
    r
}

/// The rows of a plan that something nobody defined keeps.
fn boxed(session: &Session<'_>, name: &str, why: Why, input: Plan, at: ByteSpan) -> Plan {
    let term = Term::boxed(Boxed::new(name, why, vec![Argument::Row]));
    let (at, via) = (session.place(at), session.via());
    input
        .filter(Predicate::truth(term.at(at, via)).at(at, via))
        .at(at, via)
}

/// Why a value is open.
#[verus_spec(r =>
    ensures
        r.name() == "sigma:"@ + name@,
)]
fn unknown(name: &str) -> Unknown {
    let mut id = "sigma:".to_owned();
    id.push_str(name);
    Unknown::new(&id, &because(name))
}

/// What the profile says of it.
// Trusted, with no claim: a sentence of the profile, for a person.
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    profile().unknown(name).reason
}
