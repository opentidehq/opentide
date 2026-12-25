//! Sigma: detection rules, correlations and filters.
//!
//! What each part means, and what the specification leaves to the product a rule is converted to,
//! is the profile, `data/catalogs/sigma/mir/`. The code here is its `code` rows:
//!
//! | Module | Lowers |
//! | --- | --- |
//! | `value` | the characters of a value, and the modifiers that rewrite them |
//! | `field` | an entry of a search, and keywords |
//! | `search` | a condition over the search identifiers |
//! | `correlation` | counts and sequences of the events of other rules |
//!
//! A file is lowered whole: its rules that no other one names are what it finds.
//!
//! Verus: out of scope (rule 4): it reads what `opentide-sigma` made of a `rowan` tree; that a
//! module keeps its rule is `seal`'s, proved

mod absent;
mod column;
mod comes;
mod correlation;
mod entry;
mod field;
mod given;
mod keywords;
mod kinds;
mod like;
#[cfg(verus_keep_ghost)]
pub mod meaning;
pub mod modifier;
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
use opentide_sigma::rule::{self, Detection, Document, File, Filter, Logsource, What, Word};

use vstd::prelude::*;

use crate::form::{Argument, Boxed, Plan, Predicate, Term, Unknown, Why};
use crate::profile::Profile;
use crate::session::{Lowered, Refused, Session};
use search::{Searches, tell, tell_search};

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
    let mut rules = Rules::new(&own, &others, context.dialect);
    let mut session = Session::new(profile(), source);
    for at in &own.replaced {
        session.leave_out(*at, "a key written twice has its last value");
    }
    let mains = rules.mains();
    if mains.is_empty() {
        return Err(Refused::Empty);
    }
    for document in &own.documents {
        tell_document(&mut session, document);
    }
    let mut plans: Vec<Plan> = mains
        .into_iter()
        .map(|n| rules.alerts(&mut session, n))
        .collect();
    rules.leave_out_unused(&mut session);
    let main = match (plans.pop(), plans.is_empty()) {
        (Some(one), true) => one,
        (last, _) => {
            plans.extend(last);
            Plan::union(plans)
        }
    };
    session.finish_boxing(main)
}

/// Tells the session what the file's text has: each condition and correlation is a stage, and each
/// operator a connective.
fn tell_document(session: &mut Session<'_>, document: &Document) {
    if document.action.is_some() {
        // It is one box.
        session.stage(document.at);
        return;
    }
    let (searches, conditions) = match &document.what {
        What::Detection(of) => (&of.searches, &of.conditions),
        What::Filter(of) => (&of.searches, &of.conditions),
        What::Correlation(of) => {
            session.stage(of.at);
            return;
        }
    };
    for search in searches {
        tell_search(session, &search.of);
    }
    for condition in &conditions.of {
        session.stage(condition.at);
        tell(session, &condition.expr);
    }
}

/// A rule that a document gives, by its place among all.
type Id = usize;

/// The documents of the file and its context.
struct Rules<'r> {
    dialect: Dialect,
    /// Each document, and for one of the context the name of its file.
    all: Vec<(&'r Document, Option<&'r str>)>,
    /// By id and by name: the file's own first.
    by_name: HashMap<&'r str, Id>,
    /// The plan that has the rows of a rule.
    plans: HashMap<Id, String>,
    /// The correlations being lowered, outermost first.
    open: Vec<Id>,
    /// The rules of the file that were lowered, and the filters that one had.
    used: HashSet<Id>,
}

impl<'r> Rules<'r> {
    fn new(own: &'r File, others: &'r [(&'r str, File)], dialect: Dialect) -> Self {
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
                by_name.entry(word.text.as_str()).or_insert(n);
            }
        }
        Self {
            dialect,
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
            .filter(|(_, (d, file))| file.is_none() && !matches!(d.what, What::Filter(_)))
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
    fn names(&self, n: Id) -> impl Iterator<Item = Id> + '_ {
        let of = self
            .document(n)
            .and_then(|(document, _)| match &document.what {
                What::Correlation(of) if document.action.is_none() => Some(&of.rules),
                _ => None,
            });
        of.into_iter()
            .flatten()
            .filter_map(|word| self.by_name.get(word.text.as_str()).copied())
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
            What::Detection(of) => self.detection(session, document, of),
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
    fn reference(&mut self, session: &mut Session<'_>, word: &Word) -> Plan {
        let name = format!("rule::{}", word.text);
        let found = self.by_name.get(word.text.as_str()).copied();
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
    fn is_correlation(&self, word: &Word) -> bool {
        self.by_name
            .get(word.text.as_str())
            .and_then(|n| self.document(*n))
            .is_some_and(|(d, _)| matches!(d.what, What::Correlation(_)))
    }

    /// The correlation that a name is of.
    fn correlation(&self, word: &Word) -> Option<&'r rule::Correlation> {
        let (document, _) = self.document(*self.by_name.get(word.text.as_str())?)?;
        match &document.what {
            What::Correlation(of) => Some(of),
            _ => None,
        }
    }

    /// Whether two names are of one rule.
    fn same(&self, one: &str, other: &str) -> bool {
        one == other
            || self
                .by_name
                .get(one)
                .is_some_and(|n| Some(n) == self.by_name.get(other))
    }

    fn detection(
        &mut self,
        session: &mut Session<'_>,
        document: &'r Document,
        of: &'r Detection,
    ) -> Plan {
        if let Some(at) = of.logsource.definition {
            session.leave_out(at, "what must be configured for the log to exist, in words");
        }
        if let Some(at) = of.timeframe {
            session.leave_out(at, "only the aggregations of Sigma 1 read a time frame");
        }
        let source = source(&of.logsource).map(|names| {
            let plan = Plan::source(&names);
            match of.logsource.at {
                Some(at) => plan.at(session.place(at), session.via()),
                None => plan,
            }
        });
        let source = source.unwrap_or_else(|| {
            let at = of.logsource.at.unwrap_or(document.at);
            boxed(session, "logsource", Why::Unresolved, everything(), at)
        });
        let mut searches = Searches::new(&of.searches);
        let mut plans: Vec<Plan> = of
            .conditions
            .of
            .iter()
            .map(|condition| self.condition(session, &mut searches, source.again(), condition))
            .collect();
        if plans.is_empty() {
            let at = of.conditions.at.unwrap_or(document.at);
            plans.push(boxed(session, "condition", Why::Unresolved, source, at));
        }
        searches.leave_out_unused(session);
        let plan = match (plans.pop(), plans.is_empty()) {
            (Some(one), true) => one,
            (last, _) => {
                plans.extend(last);
                Plan::union(plans)
            }
        };
        self.filtered(session, document, &of.logsource, plan)
    }

    fn condition(
        &self,
        session: &mut Session<'_>,
        searches: &mut Searches<'_>,
        input: Plan,
        condition: &rule::Condition,
    ) -> Plan {
        let meets = searches.expr(session, self.dialect, &condition.expr);
        let plan = input
            .filter(meets)
            .at(session.place(condition.at), session.via());
        let Some(at) = condition.aggregation else {
            return plan;
        };
        let of = Boxed::new("aggregation", Why::Unsupported, Vec::new());
        Plan::boxed(of, vec![plan], crate::words::BoxRows::Any).at(session.place(at), session.via())
    }

    /// A rule's rows without those that a filter for it leaves out.
    fn filtered(
        &mut self,
        session: &mut Session<'_>,
        document: &Document,
        logsource: &Logsource,
        mut plan: Plan,
    ) -> Plan {
        for n in 0..self.all.len() {
            let Some((of, file)) = self.document(n) else {
                continue;
            };
            let What::Filter(filter) = &of.what else {
                continue;
            };
            if !covers(&filter.logsource, logsource) || !is_for(filter, document) {
                continue;
            }
            self.used.insert(n);
            let title = of
                .title
                .as_ref()
                .or(of.id.as_ref())
                .map_or("", |t| t.text.as_str());
            let name = format!("filter::{title}");
            // One of another file is around the whole rule.
            if let Some(file) = file {
                session.enter(&name, document.at, file);
                session.used(name.clone());
            } else {
                session.enter(&name, filter.at, "query");
            }
            let mut searches = Searches::new(&filter.searches);
            if filter.conditions.of.is_empty() {
                let at = filter.conditions.at.unwrap_or(filter.at);
                plan = boxed(session, &name, Why::Unresolved, plan, at);
            }
            for condition in &filter.conditions.of {
                plan = self.condition(session, &mut searches, plan, condition);
                plan = session.eased(plan);
            }
            searches.leave_out_unused(session);
            session.leave();
        }
        plan
    }

    /// Says of each document of the file that is not in the module why.
    fn leave_out_unused(&self, session: &mut Session<'_>) {
        for (n, (document, file)) in self.all.iter().enumerate() {
            if file.is_some() || self.used.contains(&n) {
                continue;
            }
            let why = if matches!(document.what, What::Filter(_)) {
                "a filter for none of these rules"
            } else {
                "only a rule that is a box names this rule"
            };
            session.leave_out(document.at, why);
        }
    }
}

/// Whether a filter's log source is that of a rule, or a wider one.
fn covers(filter: &Logsource, rule: &Logsource) -> bool {
    let text = |of: &Option<Word>| of.as_ref().map(|w| w.text.clone());
    [
        (&filter.category, &rule.category),
        (&filter.product, &rule.product),
        (&filter.service, &rule.service),
    ]
    .into_iter()
    .all(|(filter, rule)| filter.is_none() || text(filter) == text(rule))
}

fn is_for(filter: &Filter, document: &Document) -> bool {
    filter.rules.as_ref().is_none_or(|rules| {
        rules.iter().any(|rule| {
            [&document.id, &document.name]
                .into_iter()
                .flatten()
                .any(|word| word.text == rule.text)
        })
    })
}

/// Every event there is.
fn everything() -> Plan {
    Plan::source(&["*".to_owned()])
}

/// The rows of a plan that something nobody defined keeps.
fn boxed(session: &Session<'_>, name: &str, why: Why, input: Plan, at: ByteSpan) -> Plan {
    let term = Term::boxed(Boxed::new(name, why, vec![Argument::Row]));
    let (at, via) = (session.place(at), session.via());
    input
        .filter(Predicate::truth(term.at(at, via)).at(at, via))
        .at(at, via)
}

/// The categories of the taxonomy that are others taken together: Sysmon's events 12, 13 and 14.
const WIDER: [(&str, &str, &[&str]); 1] = [(
    "windows",
    "registry_event",
    &[
        "registry_add",
        "registry_delete",
        "registry_set",
        "registry_rename",
    ],
)];

/// The sources a log source names; `None` for one that names none, or one that a source's name
/// cannot have.
fn source(of: &Logsource) -> Option<Vec<String>> {
    let parts = [&of.product, &of.category, &of.service];
    if parts.iter().all(|p| p.is_none()) {
        return None;
    }
    let fits = |text: &str| !text.is_empty() && !text.contains('*') && !text.contains("::");
    if !parts.iter().copied().flatten().all(|w| fits(&w.text)) {
        return None;
    }
    if of.product.as_ref().is_some_and(|p| p.text.starts_with('-')) {
        return None;
    }
    let text = |of: &Option<Word>| {
        of.as_ref()
            .map_or_else(|| "*".to_owned(), |w| w.text.clone())
    };
    let (product, category, service) = (text(&of.product), text(&of.category), text(&of.service));
    let mut names = vec![format!("{product}::{category}::{service}")];
    for (of, wide, narrow) in WIDER {
        if product == of && category == wide {
            names.extend(narrow.iter().map(|c| format!("{product}::{c}::{service}")));
        }
    }
    Some(names)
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
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    profile().unknown(name).reason
}
