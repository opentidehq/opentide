//! KQL as Microsoft Sentinel and Defender run it (#4518).
//!
//! What each operator and function means is in the profile,
//! `data/catalogs/kql/mir/`, measured on Microsoft's own Kusto engine where the
//! documentation is silent. What is here reads the tree, follows names and types,
//! and puts the plans together.
//!
//! One rule runs through all of it: a value of type `string` is never missing. An
//! absent string is `""` in KQL, so it is made one directly above the source, and
//! again above each node that can make a value missing; every function that gives a
//! string gives `""` where it has none. A test on a string so has no missing side.
//!
//! `read` makes the parser's tree into plain data (`tree`), and the lowering
//! reads that and the text alone.
//!
//! Verus: pending #5243

mod aggregate;
mod arithmetic;
mod calling;
mod calls;
mod compared;
mod convert;
mod copies;
mod kinds;
mod literal;
#[cfg(verus_keep_ghost)]
pub(super) mod meaning;
mod outline;
mod parse;
mod read;
mod scalar;
mod searched;
mod tabular;
mod texts;
mod tree;
mod types;

use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::OnceLock;

use opentide_core::ByteSpan;
use opentide_kql::{Catalog, CatalogRef, Dialect};
use opentide_mir::{Json, Kind as Is};

use crate::form::{Argument as BoxArgument, Boxed, Plan, Term, Why, under};
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
use crate::words::{Dir, Place};
use copies::Copies;
use kinds::Kinds;
use tree::{Expr, Let};
use types::{Columns, Table, Type};

/// The most expansions inside one another: Kusto's functions do not call
/// themselves, so a deeper one is a mistake.
const MOST_EXPANSIONS: usize = 40;

/// The most functions and values expanded in one query. Two calls in each of
/// thirty functions are a thousand million.
const MOST_CALLS: usize = 2_000;

/// The most expressions and tables inside one another. Each of them takes stack,
/// of which a host may give little, and a module has no room for more.
const MOST_LEVELS: usize = 40;

/// The profile's texts.
fn texts() -> [&'static str; 2] {
    [
        opentide_dataset::text!("data/catalogs/kql/mir/profile.toml"),
        opentide_dataset::text!("data/catalogs/kql/mir/functions.toml"),
    ]
}

/// KQL's profile.
///
/// # Errors
///
/// What is wrong with its texts; a test says that nothing is.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: OnceLock<Result<Profile, Wrong>> = OnceLock::new();
    PROFILE.get_or_init(|| Profile::read(&texts())).as_ref()
}

/// A query as a module, its tables and columns those of a product.
///
/// # Errors
///
/// When it does not parse, or has no query.
pub fn lower(source: &str, dialect: Dialect) -> Result<Lowered, Refused> {
    lower_for(source, dialect, &[])
}

/// [`lower`] for a rule whose alert level reads some columns of the result: they
/// count as columns that the query names, so that a text among them is `""` where
/// an event has none, as it is on the platform.
///
/// # Errors
///
/// As [`lower`].
pub fn lower_for(source: &str, dialect: Dialect, reads: &[&str]) -> Result<Lowered, Refused> {
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.to_string()))?;
    let catalog = Catalog::for_workspace(dialect, source);
    let mut session = Session::new(profile, source);
    let query = read::query(&mut session, source, dialect, &catalog)?;
    let mut names = query.names.clone();
    names.extend(reads.iter().map(|name| (*name).to_owned()));
    Kql::new(session, source, catalog, names).lower(&query)
}

/// How deep an expression may nest, and how much of one there may be: what is
/// past either is a box, so that the rest of the query keeps its meaning. A
/// module nests 64 deep, and its plans take some of that.
const DEEPEST: usize = 45;
const LARGEST: usize = 20_000;

/// Whether an expression is within both.
fn fits(of: &Json) -> bool {
    let mut left = LARGEST;
    let mut level = vec![of];
    for _ in 0..=DEEPEST {
        if level.is_empty() {
            return true;
        }
        let Some(rest) = left.checked_sub(level.len()) else {
            return false;
        };
        left = rest;
        level = level
            .into_iter()
            .flat_map(|one| match &one.kind {
                Is::List(items) => items.iter().collect(),
                Is::Object(members) => members.iter().map(|(_, item)| item).collect(),
                _ => Vec::new(),
            })
            .collect();
    }
    level.is_empty()
}

/// Whether a name of a query is of something that reads the order of the rows.
fn reads_order(names: &BTreeSet<String>) -> bool {
    names.iter().any(|name| {
        matches!(name.as_str(), "take" | "limit" | "scan" | "prev" | "next")
            || ["make_list", "make_set", "makelist", "makeset", "row_"]
                .iter()
                .any(|start| name.starts_with(start))
    })
}

/// A lowering of one query.
struct Kql<'q> {
    s: Session<'q>,
    source: &'q str,
    catalog: CatalogRef,
    /// Every name the query writes: which columns of a table it can read.
    names: BTreeSet<String>,
    /// The names its `let`s bind.
    bound: BTreeSet<String>,
    /// Whether something may read the order of the rows.
    ordered: bool,
    calls: usize,
    /// How many expressions and tables this one is inside.
    level: usize,
    plans: usize,
    /// The places of the `let`s something uses.
    used: BTreeSet<usize>,
    /// Every `let`, by the name it binds.
    lets: Vec<(String, ByteSpan)>,
    /// What the numbers of the query stand for now ([`tree::Stands::Given`]).
    given: Vec<(usize, Held)>,
    /// In how many expansions a `let` of a function stands, by where it is
    /// written; the query's own stand in none.
    depths: Vec<(usize, usize)>,
    /// What a `let` of a table became at its first use, by where it is written.
    made: Vec<(usize, Made)>,
    /// The values that an answer did not depend on where they were read.
    ignored: Vec<Ignored>,
}

/// A value that an answer does not depend on. Another call of the function it
/// is in may read it, which only the whole module says.
struct Ignored {
    /// The place that its part of a module has.
    at: ByteSpan,
    /// The same with the parentheses around it.
    outer: ByteSpan,
    because: &'static str,
}

/// What a parameter of a function, or a name that `as` gives, stands for.
enum Held {
    /// An argument.
    Value(Term, Type),
    /// A table that is made already.
    Rows(Plan, Columns, bool),
}

/// What a `let` of a table became.
struct Made {
    plan: String,
    columns: Columns,
    open: bool,
    order: Vec<(String, Dir, Place)>,
    split: Vec<(String, String)>,
    copies: Copies,
}

impl<'q> Kql<'q> {
    fn new(s: Session<'q>, source: &'q str, catalog: CatalogRef, names: BTreeSet<String>) -> Self {
        Self {
            s,
            source,
            catalog,
            ordered: reads_order(&names),
            names,
            bound: BTreeSet::new(),
            calls: 0,
            level: 0,
            plans: 0,
            used: BTreeSet::new(),
            lets: Vec::new(),
            given: Vec::new(),
            depths: Vec::new(),
            made: Vec::new(),
            ignored: Vec::new(),
        }
    }

    /// The query's module.
    fn lower(mut self, query: &tree::Query) -> Result<Lowered, Refused> {
        self.bound.extend(query.parameters.iter().cloned());
        self.declare(&query.own, 0);
        for at in &query.before {
            self.s
                .leave_out(*at, "a rule's rows are those of its last query");
        }
        let table = self.tabular(&query.body);
        let table = Self::unordered(table);
        self.unused();
        self.say_ignored(&table.plan);
        self.s.finish_boxing(table.plan)
    }

    /// The `let`s of the query, or of a function that is entered, which stand in
    /// so many expansions. None of them is made yet.
    fn declare(&mut self, lets: &[Rc<Let>], depth: usize) {
        for one in lets {
            let at = one.at.start;
            self.lets.push((one.name.clone(), one.at));
            self.bound.insert(one.name.clone());
            self.made.retain(|(of, _)| *of != at);
            if depth > 0 {
                match self.depths.iter_mut().find(|(of, _)| *of == at) {
                    Some(entry) => entry.1 = depth,
                    None => self.depths.push((at, depth)),
                }
            }
        }
    }

    fn depth(&self, of: &Let) -> usize {
        let at = of.at.start;
        let found = self.depths.iter().find(|(one, _)| *one == at);
        found.map_or(0, |(_, depth)| *depth)
    }

    fn made_of(&self, of: &Let) -> Option<&Made> {
        let at = of.at.start;
        let found = self.made.iter().find(|(one, _)| *one == at);
        found.map(|(_, made)| made)
    }

    fn held(&self, number: usize) -> Option<&Held> {
        let found = self.given.iter().find(|(one, _)| *one == number);
        found.map(|(_, held)| held)
    }

    fn give(&mut self, number: usize, held: Held) {
        match self.given.iter_mut().find(|(one, _)| *one == number) {
            Some(entry) => entry.1 = held,
            None => self.given.push((number, held)),
        }
    }

    /// What answers whether a name or a call is of a table.
    fn kinds<R>(&self, ask: impl FnOnce(Kinds<'_>) -> R) -> R {
        let is_table_given = |number| matches!(self.held(number), Some(Held::Rows(..)));
        ask(Kinds {
            catalog: &self.catalog,
            is_table_given: &is_table_given,
        })
    }

    /// Says that a `let` is used.
    fn uses(&mut self, at: ByteSpan) {
        self.used.insert(at.start);
    }

    /// The arguments of a box for a part that is not lowered: its text, the
    /// `let`s it reads, of which its text has the names alone, and in the body of
    /// a function the calls, which say what its parameters are.
    fn whole_text(&mut self, at: ByteSpan) -> Vec<BoxArgument> {
        let text = self.source.get(at.start..at.end);
        let text = text.unwrap_or_default();
        let mut of = vec![BoxArgument::Of(Term::text(text))];
        of.extend(self.definitions(text, at.start));
        for call in self.s.via() {
            let Some(at) = call.at else { continue };
            let text = self.called(at);
            if !text.is_empty() {
                let call = Term::boxed(Boxed::new("call", Why::Unsupported, text));
                of.push(BoxArgument::Of(call.at(at, &[])));
            }
        }
        of
    }

    /// The text of a call, for a box that has the function's name alone. A name
    /// that is no call says no more.
    fn called(&self, at: ByteSpan) -> Vec<BoxArgument> {
        let text = self.source.get(at.start..at.end).unwrap_or_default();
        let call = text
            .ends_with(')')
            .then(|| BoxArgument::Of(Term::text(text)));
        call.into_iter().collect()
    }

    /// The `let`s that a text reads, of those that end before a place, and the
    /// ones that these read: each a box with its text.
    fn definitions(&mut self, text: &str, before: usize) -> Vec<BoxArgument> {
        let source = self.source;
        let word = |c: char| c.is_alphanumeric() || c == '_';
        let mut found: Vec<ByteSpan> = Vec::new();
        let mut parts = vec![(text, before)];
        while let Some((text, before)) = parts.pop() {
            let words: BTreeSet<&str> = text.split(|c| !word(c)).collect();
            for (name, at) in &self.lets {
                let named = words.contains(name.as_str())
                    || (!name.chars().all(word) && text.contains(name.as_str()));
                if named && at.end <= before && !found.contains(at) {
                    found.push(*at);
                    parts.push((source.get(at.start..at.end).unwrap_or_default(), at.start));
                }
            }
        }
        found.sort_by_key(|at| at.start);
        let of = found.into_iter().map(|at| {
            self.uses(at);
            let text = source.get(at.start..at.end).unwrap_or_default();
            let text = vec![BoxArgument::Of(Term::text(text))];
            let of = Term::boxed(Boxed::new("let", Why::Unsupported, text));
            BoxArgument::Of(of.at(self.s.place(at), self.s.via()))
        });
        of.collect()
    }

    /// Says which `let`s nothing uses.
    fn unused(&mut self) {
        for (_, at) in std::mem::take(&mut self.lets) {
            if !self.used.contains(&at.start) {
                self.s.leave_out(at, "nothing uses this `let`");
            }
        }
    }

    /// An answer does not depend on a value, whatever is in it: the expression,
    /// and the arguments and `let`s that its names stand for.
    fn ignore(&mut self, of: &Expr, value: &Term, because: &'static str) {
        let mut others = Vec::new();
        places_outside(value.draft(), of.outer, &mut others);
        self.ignored.push(Ignored {
            at: of.at,
            outer: of.outer,
            because,
        });
        self.ignored.extend(others.into_iter().map(|at| Ignored {
            at,
            outer: at,
            because,
        }));
    }

    /// Says which of the ignored values no part of the module has.
    fn say_ignored(&mut self, main: &Plan) {
        if self.ignored.is_empty() {
            return;
        }
        let mut kept = BTreeSet::new();
        for plan in self.s.drafts().chain([main.draft()]) {
            places(plan, &mut kept);
        }
        for one in std::mem::take(&mut self.ignored) {
            if !kept.contains(&(one.at.start, one.at.end)) {
                self.s.leave_out(one.outer, one.because);
            }
        }
    }

    /// Whether one more expansion fits.
    fn may_expand(&mut self) -> bool {
        self.calls += 1;
        has_room(self.calls, self.s.expansions())
    }

    /// A number for a plan that has no name.
    fn number(&mut self) -> usize {
        self.plans += 1;
        self.plans
    }

    /// The text of a part.
    fn text(&self, at: ByteSpan) -> &str {
        self.source.get(at.start..at.end).unwrap_or_default()
    }

    /// A table with no columns known.
    fn nowhere(plan: Plan) -> Table {
        Table::new(plan, Vec::new(), true)
    }
}

/// The parts of a part of a module: neither the value of a constant nor the
/// expansions around it, whose places are those of names.
fn parts(of: &Json) -> Vec<&Json> {
    match &of.kind {
        Is::List(items) => items.iter().collect(),
        Is::Object(members) => {
            let members = members
                .iter()
                .filter(|(key, _)| key != "const" && key != "via");
            members.map(|(_, item)| item).collect()
        }
        _ => Vec::new(),
    }
}

/// Where a part of a module says it is.
fn place_of(of: &Json) -> Option<(usize, usize)> {
    let Is::List(at) = &under(of, "at")?.kind else {
        return None;
    };
    match at.as_slice() {
        [from, to] => match (&from.kind, &to.kind) {
            (Is::Int(from), Is::Int(to)) => {
                Some((usize::try_from(*from).ok()?, usize::try_from(*to).ok()?))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Every place that a part of a plan says it is at.
fn places(of: &Json, into: &mut BTreeSet<(usize, usize)>) {
    into.extend(place_of(of));
    for part in parts(of) {
        places(part, into);
    }
}

/// The places in a value that are not inside this one, nor inside each other.
fn places_outside(of: &Json, inside: ByteSpan, into: &mut Vec<ByteSpan>) {
    let within = match place_of(of) {
        Some((from, to)) if from < inside.start || inside.end < to => {
            let at = ByteSpan::new(from, to);
            into.push(at);
            at
        }
        _ => inside,
    };
    for part in parts(of) {
        places_outside(part, within, into);
    }
}

/// Whether an expansion fits that is one of so many `calls` and stands in so
/// many others. The levels of the tree stop every chain the grammar can write
/// today before the second number does: it holds whatever the grammar becomes.
const fn has_room(calls: usize, expansions: usize) -> bool {
    calls < MOST_CALLS && expansions < MOST_EXPANSIONS
}

#[cfg(test)]
mod tests {
    use super::{MOST_CALLS, MOST_EXPANSIONS, has_room};

    #[test]
    fn an_expansion_has_room_below_both_limits_only() {
        assert!(has_room(MOST_CALLS - 1, MOST_EXPANSIONS - 1));
        assert!(!has_room(MOST_CALLS, MOST_EXPANSIONS - 1));
        assert!(!has_room(MOST_CALLS - 1, MOST_EXPANSIONS));
    }
}
