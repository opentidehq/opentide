//! SPL as modules of the MIR (#4519).
//!
//! What Splunk means is in the profile, `data/catalogs/spl/mir/*.toml`: a row
//! for each command, function, option and macro of the catalogue, with the page
//! or the question to Splunk 10.6.1 that it rests on. `read` makes the search a
//! tree of plain data, `plain`, and this code reads that and puts the parts
//! together.
//!
//! `search` and `where` are two grammars. Both have connectives of two values,
//! so every `NOT` settles what it negates; and every test here gives `false`
//! where it is undecided.

mod aggregates;
mod columns;
mod compared;
mod cuts;
mod expression;
#[cfg(verus_keep_ghost)]
mod held;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod place;
mod plain;
mod read;
mod search;
mod stages;
mod statistics;
mod table;
mod time;
#[cfg(verus_keep_ghost)]
mod times;

use std::sync::LazyLock;

use crate::form::{Argument, Boxed, Choice, Limit, Plan, Predicate, Term, Why};
use crate::profile::{Lowers, Profile};
use crate::session::{Lowered, Refused, Session};
use opentide_core::splunk_macros::{Catalogue, Expanded, MacroWorkspace, Tenant, expand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use plain::Pipeline;
use table::Table;
use vstd::prelude::*;

#[expect(
    clippy::expect_used,
    reason = "the texts are compiled in, and a test reads them"
)]
static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/spl/mir/profile.toml"),
        opentide_dataset::text!("data/catalogs/spl/mir/functions.toml"),
        opentide_dataset::text!("data/catalogs/spl/mir/aggregates.toml"),
        opentide_dataset::text!("data/catalogs/spl/mir/commands.toml"),
        opentide_dataset::text!("data/catalogs/spl/mir/options.toml"),
        opentide_dataset::text!("data/catalogs/spl/mir/macros.toml"),
    ])
    .expect("the SPL profile reads")
});

/// What Splunk's language means.
#[must_use]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// The macros a tenant has.
#[derive(Clone, Copy)]
pub struct Macros<'c> {
    /// Those of the workspace and of the tenants' snapshots.
    pub workspace: &'c MacroWorkspace,
    /// The tenant the search runs on.
    pub tenant: &'c Tenant,
    /// The macros of Splunk's own apps, by name, with the numbers of arguments
    /// they take.
    pub catalogue: Catalogue<'c>,
}

/// What is known beside the search's text.
#[derive(Default, Clone, Copy)]
pub struct Context<'c> {
    /// The macros. Without them each call is a box.
    pub macros: Option<Macros<'c>>,
    /// The time zone of the user the search runs as (`Europe/Paris`), which
    /// says where a day begins. Without it that is open, as it is with a text
    /// that is no name of the IANA database.
    pub zone: Option<&'c str>,
}

/// A search as a module.
///
/// # Errors
///
/// When the text is no search.
// unproved(pending #5244)
pub fn lower(source: &str, context: &Context<'_>) -> Result<Lowered, Refused> {
    let written = opentide_spl::syntax_tree(source)
        .ok_or_else(|| Refused::Syntax(None, "Splunk does not read this search".to_owned()))?;
    let expanded = context
        .macros
        .map(|m| expand(source, m.workspace, m.tenant, m.catalogue))
        .filter(|e| !e.pieces.is_empty());
    // A definition that makes no search of the text leaves the calls as they are.
    let read = expanded.and_then(|e| opentide_spl::syntax_tree(&e.text).map(|tree| (tree, e)));
    match &read {
        Some((tree, expanded)) => whole(source, tree, Some(expanded), context),
        None => whole(source, &written, None, context),
    }
}

// unproved(pending #5244)
fn whole<'q>(
    source: &'q str,
    tree: &opentide_spl::SyntaxNode,
    expanded: Option<&'q Expanded>,
    context: &Context<'_>,
) -> Result<Lowered, Refused> {
    let mut session = Session::new(&PROFILE, source);
    let Some(pipeline) = read::query(tree, expanded) else {
        return Err(Refused::Empty);
    };
    read::outline(tree, expanded, &mut session);
    for piece in expanded.iter().flat_map(|e| &e.pieces) {
        if let Some(name) = piece.chain.last() {
            session.used(format!("macro::{name}"));
        }
    }
    let zone = context.zone.filter(|zone| crate::zone::is_name(zone));
    if let Some(zone) = zone {
        session.used(format!("zone::{zone}"));
    }
    let mut lowering = Lowering {
        session,
        read: expanded.map_or(source, |e| &e.text),
        zone: zone.map(str::to_owned),
        plans: 0,
        element: None,
        noted: Vec::new(),
        negated: false,
        loose: false,
        timed: Vec::new(),
    };
    let table = lowering.pipeline(&pipeline);
    lowering.session.finish_boxing(table.plan)
}

/// One search at work.
#[verus_verify]
pub struct Lowering<'q> {
    session: Session<'q>,
    /// The text that was read: the search with its macros expanded.
    read: &'q str,
    zone: Option<String>,
    plans: usize,
    /// The list field that `mvfilter` or `mvmap` goes through, and what its
    /// element is called.
    element: Option<(String, String)>,
    noted: Vec<&'static str>,
    /// Whether an odd number of `NOT` stand around the terms being read.
    negated: bool,
    /// Whether a `TERM` read here may find what the phrase does: one of a stage after the
    /// first, or under a `NOT` or an `OR`.
    loose: bool,
    /// What sets the window from within the condition being read, as it is written: a term in a
    /// group or a branch, or a subsearch that gives one. Whether it surely does: a subsearch
    /// whose columns are not all known only may, which matters beside a window that is written.
    timed: Vec<(String, bool)>,
}

verus! {

impl Lowering<'_> {
    /// The name in the search that stands for the element a list function looks at,
    /// with the element's own.
    pub closed spec fn elements(self) -> Map<Text, Text> {
        match self.element {
            Some((field, element)) => Map::empty().insert(field@, element@),
            None => Map::empty(),
        }
    }

    /// What does not change in the whole search.
    pub closed spec fn whole(self) -> held::Whole {
        held::Whole {
            zone: match self.zone {
                Some(zone) => Some(zone@),
                None => None,
            },
            read: self.read@,
        }
    }

    /// Whether what a condition or a value is asked of is what the lowering has at
    /// hand: these columns, the element it looks at, and a row that holds them.
    pub open spec fn fits(self, table: Table, on: meaning::On, w: World, at: Scope) -> bool {
        &&& on.cols == table.layout(self.elements())
        &&& on.zone == self.whole().zone
        &&& on.read == self.whole().read
        &&& held::fits(on, w, at)
    }
}

} // verus!
impl Lowering<'_> {
    /// Every stage, one after the other.
    // unproved(pending #5244)
    fn pipeline(&mut self, of: &Pipeline) -> Table {
        let negated = std::mem::take(&mut self.negated);
        let loose = std::mem::take(&mut self.loose);
        let timed = std::mem::take(&mut self.timed);
        let mut table = Table::nothing();
        for (i, stage) in of.stages.iter().enumerate() {
            let made = self.stage(stage, table, i == 0);
            table = made.table;
            if let Some(why) = made.left_out {
                self.session.leave_out(stage.at.span, why);
            } else {
                table.plan = table.plan.at(stage.at.span, &stage.at.via);
            }
            table.plan = self.session.eased(table.plan);
        }
        self.negated = negated;
        self.loose = loose;
        self.timed = timed;
        table
    }

    /// What is told once of a whole module.
    // unproved(pending #5244)
    fn note(&mut self, name: &'static str, max: u32, reason: &str) {
        if !self.noted.contains(&name) {
            self.noted.push(name);
            self.session
                .bound(name, Limit::by(crate::form::From::Engine, max), reason);
        }
    }

    /// The significant digits Splunk keeps, where a number may have some.
    fn digits(&mut self) {
        self.note(
            "significant digits",
            17,
            "Splunk rounds what it computes from a number written with a decimal point to that \
             number's significant digits (2.5*1.11 is 2.8), and the module does not. Whole numbers \
             are the same.",
        );
    }

    /// The box a row of the profile asks for, or one that says nothing more.
    // unproved(pending #5244)
    fn boxed(&self, of: &str, name: &str, args: Vec<Argument>) -> Boxed {
        match self.session.profile.row(of, name).map(|r| &r.lowers) {
            Some(Lowers::Box(signature)) => signature.of(name, args),
            _ => Boxed::new(name, Why::Unsupported, args),
        }
    }

    fn unsure(&self, of: Boxed) -> Predicate {
        Predicate::truth(Term::boxed(of))
    }

    fn zone(&self) -> Choice<&'static str> {
        Choice::any(&self.session.profile.unknown("zone"))
    }

    /// A call of a format function with the user's zone.
    // unproved(pending #5244)
    fn zoned(&self, term: Term) -> Term {
        match &self.zone {
            Some(zone) => term.with("zone", zone.as_str()),
            None => term.with("zone", self.zone()),
        }
    }

    // unproved(pending #5244)
    fn fresh(&mut self, what: &str) -> String {
        self.plans += 1;
        format!("{what}::{}", self.plans)
    }
}

/// What a stage makes.
struct Made {
    table: Table,
    /// Why the module does not have the stage, where it does not.
    left_out: Option<&'static str>,
}

impl From<Table> for Made {
    fn from(table: Table) -> Self {
        Self {
            table,
            left_out: None,
        }
    }
}

fn plan(names: &[String]) -> Plan {
    Plan::source(names)
}
