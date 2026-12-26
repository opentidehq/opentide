//! SPL as modules of the MIR (#4519).
//!
//! What Splunk means is in the profile, `data/catalogs/spl/mir/*.toml`: a row
//! for each command, function, option and macro of the catalogue, with the page
//! or the question to Splunk 10.6.1 that it rests on. This code reads the tree
//! and puts the parts together.
//!
//! `search` and `where` are two grammars. Both have connectives of two values,
//! so every `NOT` settles what it negates; and every test here gives `false`
//! where it is undecided.
//!
//! Verus: out of scope (rule 4): it walks a `rowan` tree; `crate::seal` checks
//! what it makes

mod aggregates;
mod expression;
mod place;
#[expect(dead_code, reason = "the lowering moves onto it next (#5244)")]
mod plain;
mod search;
mod stages;
mod statistics;
mod table;
mod time;
mod tree;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_core::splunk_macros::{Catalogue, Expanded, MacroWorkspace, Tenant, expand};
use opentide_spl::SyntaxNode as Node;

use crate::form::{Argument, Boxed, Choice, Limit, Plan, Predicate, Term, Via, Why};
use crate::profile::{Lowers, Profile};
use crate::session::{Lowered, Refused, Session};
use place::Places;
use table::Table;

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

fn whole(
    source: &str,
    tree: &Node,
    expanded: Option<&Expanded>,
    context: &Context<'_>,
) -> Result<Lowered, Refused> {
    let places = Places(expanded);
    let mut session = Session::new(&PROFILE, source);
    let Some(pipeline) = tree.children().find(|n| n.children().next().is_some()) else {
        return Err(Refused::Empty);
    };
    tree::outline(tree, &places, &mut session);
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
        places,
        zone: zone.map(str::to_owned),
        plans: 0,
        element: None,
        noted: Vec::new(),
        negated: false,
    };
    let table = lowering.pipeline(&pipeline);
    lowering.session.finish_boxing(table.plan)
}

/// One search at work.
struct Lowering<'q> {
    session: Session<'q>,
    places: Places<'q>,
    zone: Option<String>,
    plans: usize,
    /// The list field that `mvfilter` or `mvmap` goes through, and what its
    /// element is called.
    element: Option<(String, String)>,
    noted: Vec<&'static str>,
    /// Whether an odd number of `NOT` stand around the terms being read.
    negated: bool,
}

type At = (ByteSpan, Vec<Via>);

impl Lowering<'_> {
    fn at(&self, range: (usize, usize)) -> At {
        (self.places.span(range), self.places.via(range))
    }

    fn place(&self, of: &Node) -> At {
        self.at(tree::at(of))
    }

    /// Every stage, one after the other.
    fn pipeline(&mut self, of: &Node) -> Table {
        let negated = std::mem::take(&mut self.negated);
        let mut table = Table::nothing();
        for (i, stage) in of.children().enumerate() {
            let (span, via) = self.place(&stage);
            let made = self.stage(&stage, table, i == 0);
            table = made.table;
            if let Some(why) = made.left_out {
                self.session.leave_out(span, why);
            } else {
                table.plan = table.plan.at(span, &via);
            }
            table.plan = self.session.eased(table.plan);
        }
        self.negated = negated;
        table
    }

    /// What is told once of a whole module.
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
    fn zoned(&self, term: Term) -> Term {
        match &self.zone {
            Some(zone) => term.with("zone", zone.as_str()),
            None => term.with("zone", self.zone()),
        }
    }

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
