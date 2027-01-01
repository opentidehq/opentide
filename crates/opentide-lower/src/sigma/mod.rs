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
//! against `book`, and `lower` says it of the texts it is given. The one trusted step is `parsed`:
//! what `opentide-sigma` makes of the `rowan` tree of a file. That a module keeps its rule is
//! `seal`'s, proved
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
use book::{all_documents, filters_among, finds_what_it_says};
#[cfg(verus_keep_ghost)]
use detection::is_file;
#[cfg(verus_keep_ghost)]
use names::files_of;
#[cfg(verus_keep_ghost)]
use rules::is_alone;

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
// unproved(library): std reads it when it is first asked for
#[must_use]
#[verus_verify(external_body)]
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
/// When it does not parse, or has no rule to run, and with [`Refused::Long`]
/// where there is no module of it to say places in.
#[verus_spec(r =>
    ensures
        // It refuses only a file that does not parse, one with no rule of its own, and one
        // of which there is no module to say places in (the error `Long`).
        r matches Err(why) ==> tree_of(source@, context.dialect) is None || why is Empty || why is Long,
        r matches Err(why) ==> why is Empty ==> (tree_of(source@, context.dialect) matches Some(
            own,
        ) ==> holds_no_rule(own)),
        tree_of(source@, context.dialect) is None ==> r is Err,
        tree_of(source@, context.dialect) matches Some(own) ==> (r matches Ok(it)
            ==> it.as_drafted && it.unread@.len() == 0 ==> says_of_file(
            it.module@,
            context.dialect,
            own,
            trees_of(context.files@, context.dialect),
        )),
)]
pub fn lower(source: &str, context: &Context<'_>) -> Result<Lowered, Refused> {
    let own = parsed(source, context.dialect)?;
    let others = beside(context.files, context.dialect);
    let mut session = Session::new(profile(), source);
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            session.named().len() == 0,
    ))]
    for at in &own.replaced {
        session.leave_out(*at, "a key written twice has its last value");
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            session.named().len() == 0,
    ))]
    for document in &own.documents {
        tell_document(&mut session, document);
    }
    rules::file(session, regexes(context.dialect), own, others)
}

/// What a file says, as `opentide-sigma` reads it.
// unproved(library): `opentide_sigma::rule` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(file) => tree_of(source@, dialect) == Some(file),
            Err(_) => tree_of(source@, dialect) is None,
        },
)]
fn parsed(source: &str, dialect: Dialect) -> Result<File, Refused> {
    rule::read(source, dialect).map_err(|(at, says)| Refused::Syntax(Some(at), says))
}

/// What the files of the context say, each with its name, in their order. One that does not
/// parse gives no definition, so what names its rules is a box.
#[verus_spec(r =>
    ensures
        files_of(r@) == trees_of(files@, dialect),
)]
fn beside<'c>(files: &[(&'c str, &'c str)], dialect: Dialect) -> Vec<(&'c str, File)> {
    let mut others: Vec<(&'c str, File)> = Vec::new();
    let mut i = 0;
    proof! { assert(files_of(others@) =~= trees_of(files@.take(0), dialect)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= files@.len(),
            files_of(others@) == trees_of(files@.take(i as int), dialect),
        decreases files@.len() - i,
    ))]
    while i < files.len() {
        let (name, text) = files[i];
        proof_decl! { let ghost before = others@; }
        proof! { assert(files@.take(i + 1).drop_last() =~= files@.take(i as int)); }
        if let Ok(file) = parsed(text, dialect) {
            others.push((name, file));
            proof! { assert(files_of(others@) =~= files_of(before).push(file)); }
        }
        i += 1;
    }
    proof! { assert(files@.take(files@.len() as int) =~= files@); }
    others
}

/// Whose regular expressions a dialect has: "The supported flavor is PCRE", and HarfangLab's
/// engine is written in Rust.
#[verus_spec(r =>
    ensures
        r == regexes_of(of),
)]
fn regexes(of: Dialect) -> Regex {
    match of {
        Dialect::Standard => Regex::Pcre,
        Dialect::HarfangLab => Regex::Rust,
    }
}

verus! {

/// Whether a file has no rule of its own: each of its documents is a filter, and no part of
/// a collection of Sigma 1.
pub open spec fn holds_no_rule(own: File) -> bool {
    forall|i: int|
        0 <= i < own.documents@.len() ==> (#[trigger] own.documents@[i]).action is None
            && own.documents@[i].what is Filter
}

/// What `opentide_sigma::rule` reads a text as: `None` where it does not parse.
pub uninterp spec fn tree_of(source: Seq<char>, dialect: Dialect) -> Option<File>;

/// Whose regular expressions a dialect has.
spec fn regexes_of(of: Dialect) -> Regex {
    match of {
        Dialect::Standard => Regex::Pcre,
        Dialect::HarfangLab => Regex::Rust,
    }
}

/// The files of a context that parse, as they are read, in their order.
pub closed spec fn trees_of(files: Seq<(&str, &str)>, dialect: Dialect) -> Seq<File>
    decreases files.len(),
{
    if files.len() == 0 {
        Seq::empty()
    } else {
        let before = trees_of(files.drop_last(), dialect);
        match tree_of(files.last().1@, dialect) {
            Some(file) => before.push(file),
            None => before,
        }
    }
}

/// What the module of a file says, with the files beside it: a file of detection rules and
/// filters finds what any of its rules does, and one with a correlation what `book` says.
pub closed spec fn says_of_file(
    m: means::Module,
    dialect: Dialect,
    own: File,
    others: Seq<File>,
) -> bool {
    if is_alone(own.documents@) {
        &&& m.plans.dom().contains("main"@)
        &&& is_file(
            m.plans["main"@],
            regexes_of(dialect),
            own.documents@,
            filters_among(all_documents(own, others)),
        )
    } else {
        finds_what_it_says(m, regexes_of(dialect), own, others)
    }
}

} // verus!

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
