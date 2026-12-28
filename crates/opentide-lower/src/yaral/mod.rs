//! YARA-L 2.0 (Google Security Operations rules and searches), lowered as its
//! profile writes it (`data/catalogs/yaral/mir/`).
//!
//! The module's `main` is the query text: the events section as each event
//! variable's input (absent fields as zero values, repeated fields unnested),
//! the joins between them, `match` as a group, and `condition` as a filter
//! above it. A rule's schedule is not in it.
//!
//! What the query says is read from the plain tree of [`opentide_yaral::reading`].
//!
//! Verus: pending #5246

mod absent;
mod aggs;
mod boxes;
mod catalogue;
mod clauses;
mod columns;
mod compare;
mod exists;
mod expr;
mod fields;
#[cfg(verus_keep_ghost)]
mod fits;
mod funcs;
mod kinds;
mod lists;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod named;
mod numbers;
mod patterns;
mod plans;
mod quantify;
mod query;
mod setup;
mod shape;
#[cfg(verus_keep_ghost)]
mod spelled;
mod tail;
mod times;
mod variables;
mod words;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{self, Change, File, Kind, Part};
use vstd::prelude::*;

use kinds::Typed;
use named::{Named, Names};
use query::Stage;

#[cfg(verus_keep_ghost)]
use fits::{input_from, input_of};

use crate::form::{Aggregate, Argument, Boxed, Plan, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
use crate::words::BoxRows;

/// How deep in an expression a lowering goes. A module may nest 400 deep, and
/// past this a part is a box.
pub(super) const NEST: u32 = 10;

/// The profile, read once.
///
/// # Errors
///
/// What is wrong with its text, which the census test holds to nothing.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
        Profile::read(&[
            opentide_dataset::text!("data/catalogs/yaral/mir/profile.toml"),
            opentide_dataset::text!("data/catalogs/yaral/mir/functions.toml"),
        ])
    });
    PROFILE.as_ref()
}

/// Where the parts of an expression are read from.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Ctx {
    /// Below the joins, on one input.
    Below(usize),
    /// In the `where` of the join that adds an input.
    Where { right: usize },
    /// Above the joins.
    Above,
    /// Above the group: keys, aggregates and outcomes.
    Grouped,
}

/// A placeholder variable of `events`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Default)]
pub(super) struct Placeholder {
    /// The inputs that have it, in the order the query gives it to them, but
    /// those that may have no event last.
    inputs: Vec<usize>,
    /// The condition that gave it to each of them.
    by: BTreeMap<usize, usize>,
    /// Whether a function makes it, so that its zero value is not dropped.
    made: bool,
    /// The zero value of the field that it or an equal variable is, where a test
    /// can name it.
    zero: Option<fields::Zero>,
    /// Its type. Of several, the first of [`Typed`]: the order of the lines has
    /// no meaning.
    typed: Option<Typed>,
    /// Whether only events that may be absent have it, and a definition of it can
    /// have a value without them, which something reads.
    apart: bool,
}

/// A field that `match` groups by.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Matched {
    /// Its event variable, or `""`.
    of: String,
    /// Its path.
    path: String,
    /// The column of the groups that has its value.
    column: String,
}

/// One query at work: a rule, a search, or a stage of one.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Lowering<'a, 'q> {
    session: &'a mut Session<'q>,
    profile: &'static Profile,
    /// Whether it is Search, where comparisons of text may ignore case and
    /// there is no zero filter.
    search: bool,
    inputs: Vec<fields::Input>,
    placeholders: Named<Placeholder>,
    /// The stages before this one.
    stages: &'a Named<Stage>,
    /// The outcome names, and the types of those lowered so far.
    outcomes: Names,
    defined: Named<Typed>,
    /// The inputs a detection may have no event of.
    optional: BTreeSet<usize>,
    /// What `setup` does to the graph that an input reads.
    setup: Vec<(usize, &'a Change)>,
    /// Whether the result has a row for each event, with its outcomes, and no
    /// groups.
    rows: bool,
    /// The names `match` groups by.
    keys: Names,
    /// Whether it is a named stage, whose rows a later one reads.
    staged: bool,
    /// The fields `match` groups by.
    matched: Vec<Matched>,
    /// The aggregates of the outcome being lowered, when it has any.
    aggregating: Option<Vec<Aggregate>>,
    /// How many columns this has named for itself.
    made: usize,
    /// The counts `condition` reads, by the variable counted.
    counts: Vec<(String, Aggregate)>,
    /// Where the `any` or `all` of a path stands, and the element that stands
    /// for the path.
    quantified: Option<(ByteSpan, Term)>,
}

impl<'a, 'q> Lowering<'a, 'q> {
    // unproved(no-decision): it sets the members
    fn new(session: &'a mut Session<'q>, search: bool, stages: &'a Named<Stage>) -> Self {
        let profile = session.profile;
        Self {
            session,
            profile,
            search,
            inputs: Vec::new(),
            placeholders: Named::default(),
            outcomes: Names::default(),
            defined: Named::default(),
            stages,
            optional: BTreeSet::new(),
            setup: Vec::new(),
            rows: false,
            keys: Names::default(),
            staged: false,
            matched: Vec::new(),
            aggregating: None,
            made: 0,
            counts: Vec::new(),
            quantified: None,
        }
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The input of an event variable, a table (`%name`) or `""`, the bare
    /// fields.
    #[verus_spec(r =>
        ensures
            match r {
                Some(i) => input_of(*self, name@) == Some(i as int) && i < self.inputs@.len(),
                None => input_of(*self, name@) is None,
            },
    )]
    fn input_named(&self, name: &str) -> Option<usize> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                input_of(*self, name@) == input_from(self.inputs@, name@, i as int),
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if self.inputs[i].var.as_str() == name {
                return Some(i);
            }
            i += 1;
        }
        None
    }
}

/// A part and the parts in it: each before what is in it, in the query's order.
///
/// The names of arguments and the variables of fields' paths are no parts of
/// their own, and a column right under `in` is left out: `in` reads the column,
/// not a row of its table. A loop, as a chain of `and` may be of any length.
// unproved(pending #5246)
pub(super) fn walk(part: &Part) -> impl Iterator<Item = &Part> {
    let mut todo = vec![part];
    std::iter::from_fn(move || {
        let one = todo.pop()?;
        let from = todo.len();
        under(one, &mut todo);
        // The first of them is taken next.
        if let Some(new) = todo.get_mut(from..) {
            new.reverse();
        }
        Some(one)
    })
}

/// Puts the parts right under a part at the end of `out`, in their order.
// unproved(pending #5246)
fn under<'p>(part: &'p Part, out: &mut Vec<&'p Part>) {
    match &part.is {
        Kind::And(of)
        | Kind::Or(of)
        | Kind::If(of)
        | Kind::Of(_, of)
        | Kind::Array(of)
        | Kind::Broken(of)
        | Kind::Deep(of, _) => out.extend(of),
        Kind::Not(of) | Kind::Minus(of) | Kind::Each(_, of) => out.push(of),
        Kind::Compare(left, _, right, _) => out.extend([left.as_ref(), right.as_ref()]),
        Kind::In(left, _, right, _) => {
            let column = |side: &Part| matches!(side.is, Kind::Column(..));
            // `(%t.c) in %l`: a column in parentheses is not right under `in`.
            // What is right under it begins where it does.
            if !(column(left) && left.at.start == part.at.start) {
                out.push(left);
            }
            // The parser takes no parentheses on the right.
            if !column(right) {
                out.push(right);
            }
        }
        Kind::Math(first, rest) => {
            out.push(first);
            out.extend(rest.iter().map(|(_, part)| part));
        }
        Kind::Call(call) => out.extend(call.args.iter().filter_map(|a| a.value.as_ref())),
        Kind::Write(write) => out.extend(write.args.iter().filter_map(|a| a.value.as_ref())),
        Kind::Field(_)
        | Kind::Column(..)
        | Kind::Variable(_)
        | Kind::Count(_)
        | Kind::Bound(_)
        | Kind::Word(_)
        | Kind::List(_)
        | Kind::Text(_)
        | Kind::Regex(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_) => {}
    }
}

/// The module of a rule or a search.
///
/// # Errors
///
/// When the text does not parse, has no query, or is too long.
// unproved(pending #5246)
pub fn lower(query: &str) -> Result<Lowered, Refused> {
    let Ok(profile) = profile() else {
        return Err(Refused::Empty);
    };
    let (root, error) = opentide_yaral::tree_and_first_error(query);
    if let Some(((start, end), says)) = error {
        return Err(Refused::Syntax(Some(ByteSpan::new(start, end)), says));
    }
    let File { rules, search } = reading::read(root);
    let mut session = Session::new(profile, query);
    let mut stages: Named<Stage> = Named::default();
    let main = match (rules.as_slice(), &search) {
        ([], None) => return Err(Refused::Empty),
        // `$name` of a later stage, or of the query, would name either.
        ([], Some(search)) if plans::twice(search.stages.iter().map(|(name, _)| name.clone())) => {
            whole("yaral.stage", "two stages of one name", query.len())
        }
        ([parts], None) => {
            if query::is_empty(parts) {
                return Err(Refused::Empty);
            }
            query::assemble(&mut Lowering::new(&mut session, false, &stages), parts).0
        }
        ([], Some(search)) => {
            for (name, parts) in &search.stages {
                let mut lowering = Lowering::new(&mut session, true, &stages);
                lowering.staged = true;
                let (plan, made) = query::assemble(&mut lowering, parts);
                let at = parts.at;
                session.stage(at);
                let plan = plan.at(session.place(at), session.via());
                session.plan(&format!("stage::{name}"), plan, false);
                stages.insert(name.clone(), made);
            }
            let parts = &search.query;
            if query::is_empty(parts) {
                return Err(Refused::Empty);
            }
            query::assemble(&mut Lowering::new(&mut session, true, &stages), parts).0
        }
        // Several rules, or a rule with a search beside it, are not one query.
        _ => whole("yaral", query, query.len()),
    };
    session.finish_boxing(main)
}

/// The box a whole text of `length` bytes is, with what it says of it.
// unproved(pending #5246)
fn whole(name: &str, says: &str, length: usize) -> Plan {
    let of = Boxed::new(name, Why::Unsupported, vec![Argument::Of(Term::text(says))]);
    Plan::boxed(of, Vec::new(), BoxRows::Any).at(ByteSpan::new(0, length), &[])
}
