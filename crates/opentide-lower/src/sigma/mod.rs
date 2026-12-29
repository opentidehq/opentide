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
//! | `names` | which rule a correlation names, and which rules nobody names |
//! | `once` | a correlation that names a rule twice, as one that names it once |
//! | `rules` | a file with correlations: a plan for each rule |
//! | `correlation` | counts and sequences of the events of other rules |
//!
//! A file is lowered whole: its rules that no other one names are what it finds.
//!
//! All of these are proved: a rule against `meaning`, a correlation against `correlated`, a file
//! against `book`. Verus: out of scope (rule 4) for what else is here, reading the files: it hands
//! on what `opentide-sigma` made of a `rowan` tree; that a module keeps its rule is `seal`'s, proved
mod absent;
#[cfg(verus_keep_ghost)]
mod book;
#[cfg(verus_keep_ghost)]
mod book_rows;
mod column;
mod comes;
#[cfg(verus_keep_ghost)]
pub mod correlated;
mod correlation;
mod detection;
mod entry;
#[cfg(verus_keep_ghost)]
mod excluded;
mod field;
mod given;
mod keywords;
mod kinds;
pub(crate) mod like;
#[cfg(verus_keep_ghost)]
pub mod meaning;
pub mod modifier;
mod names;
mod notes;
mod once;
mod other;
mod rules;
mod search;
mod size;
mod sort;
mod test;
mod value;
mod what;

use std::sync::OnceLock;

use opentide_core::ByteSpan;
use opentide_sigma::Dialect;
use opentide_sigma::rule::{self, File};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed, lemma_dressed_plan, lemma_dressed_term, says_plan};
use crate::profile::Profile;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::words::Clock;
use crate::words::Dialect as Regex;
use notes::tell_document;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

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
// unproved(library): reads the files; `rules::file` is proved of what `opentide-sigma` made of them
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
    rules::file(session, regexes(context.dialect), own, others)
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
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> (p matches means::Plan::Filter { input: of, condition }
                && says_plan(input.formal(), *of) && (condition matches means::Predicate::Truth(x)
                && x is Opaque)),
)]
fn boxed(session: &Session<'_>, name: &str, why: Why, input: Plan, at: ByteSpan) -> Plan {
    let term = Term::boxed(Boxed::new(name, why, vec![Argument::Row]));
    let (at, via) = (session.place(at), session.via());
    proof_decl! { let ghost bare = term.formal(); }
    let term = term.at(at, via);
    proof_decl! { let ghost placed = term.formal(); }
    let truth = Predicate::truth(term);
    proof_decl! { let ghost said = truth.formal(); }
    let truth = truth.at(at, via);
    proof_decl! { let ghost (of, meets) = (input.formal(), truth.formal()); }
    let filter = input.filter(truth);
    proof_decl! { let ghost sifted = filter.formal(); }
    let r = filter.at(at, via);
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
            p matches means::Plan::Filter { input: events, condition }
                && says_plan(of, *events) && (condition matches means::Predicate::Truth(x)
                && x is Opaque)) by {
            lemma_dressed_plan(r.formal(), sifted, p);
            let condition = p->Filter_condition;
            lemma_dressed(meets, said, condition);
            let x = condition->Truth_0;
            lemma_dressed_term(placed, bare, x);
        }
    }
    r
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
