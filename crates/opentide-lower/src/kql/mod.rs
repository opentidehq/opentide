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
//! What is proved: the module of a whole query (`Kql::lower`) gives only rows that KQL's
//! meaning allows (`sourced::answers`), for a table of the workspace and the stages that
//! `staged::covers_stage` names; the other sources and stages come next.
//!
//! Verus: pending #5243

#[cfg(verus_keep_ghost)]
mod abreast;
mod aggregate;
#[cfg(verus_keep_ghost)]
mod among_list;
#[cfg(verus_keep_ghost)]
mod among_rows;
#[cfg(verus_keep_ghost)]
mod anew;
#[cfg(verus_keep_ghost)]
mod applied_all;
#[cfg(verus_keep_ghost)]
mod applied_last;
#[cfg(verus_keep_ghost)]
mod applied_list;
#[cfg(verus_keep_ghost)]
mod applied_plan;
#[cfg(verus_keep_ghost)]
mod applied_project;
#[cfg(verus_keep_ghost)]
mod applied_project_plan;
#[cfg(verus_keep_ghost)]
mod applied_rows;
#[cfg(verus_keep_ghost)]
mod applied_sparse;
mod applied_term;
#[cfg(verus_keep_ghost)]
mod applied_where;
mod arithmetic;
#[cfg(verus_keep_ghost)]
mod around;
mod as_list;
#[cfg(verus_keep_ghost)]
mod beside;
#[cfg(verus_keep_ghost)]
mod called;
mod calling;
#[cfg(verus_keep_ghost)]
mod calling_tables;
mod calls;
#[cfg(verus_keep_ghost)]
mod captured;
#[cfg(verus_keep_ghost)]
mod cast;
mod choosing;
#[cfg(verus_keep_ghost)]
mod chosen_values;
mod compared;
#[cfg(verus_keep_ghost)]
mod computed;
#[cfg(verus_keep_ghost)]
mod computed_plan;
mod convert;
mod copies;
#[cfg(verus_keep_ghost)]
mod counted;
#[cfg(verus_keep_ghost)]
mod cut;
#[cfg(verus_keep_ghost)]
mod datatable;
#[cfg(verus_keep_ghost)]
mod distinct;
mod element;
#[cfg(verus_keep_ghost)]
mod extended;
mod first;
#[cfg(verus_keep_ghost)]
mod found;
#[cfg(verus_keep_ghost)]
mod found_alone;
#[cfg(verus_keep_ghost)]
mod frame;
#[cfg(verus_keep_ghost)]
mod grouped;
#[cfg(verus_keep_ghost)]
mod hidden;
mod json_path;
#[cfg(verus_keep_ghost)]
mod kept;
#[cfg(verus_keep_ghost)]
mod keyed_stage;
mod kinds;
#[cfg(verus_keep_ghost)]
mod limited;
mod list_slice;
#[cfg(verus_keep_ghost)]
mod listed;
mod literal;
#[cfg(verus_keep_ghost)]
mod matched;
#[cfg(verus_keep_ghost)]
pub(super) mod meaning;
#[cfg(verus_keep_ghost)]
mod member;
#[cfg(verus_keep_ghost)]
mod minus;
#[cfg(verus_keep_ghost)]
mod naming;
#[cfg(verus_keep_ghost)]
mod narrowed;
#[cfg(verus_keep_ghost)]
mod ordered;
mod outline;
mod own;
#[cfg(verus_keep_ghost)]
mod paired;
mod parse;
mod parted;
#[cfg(verus_keep_ghost)]
mod patterned;
#[cfg(verus_keep_ghost)]
mod picked;
#[cfg(verus_keep_ghost)]
mod placed;
#[cfg(verus_keep_ghost)]
mod printed;
#[cfg(verus_keep_ghost)]
mod projected;
#[cfg(verus_keep_ghost)]
mod ranged;
mod read;
#[cfg(verus_keep_ghost)]
mod renamed;
mod reparsed;
mod rows;
#[cfg(verus_keep_ghost)]
mod runs;
mod scalar;
#[cfg(verus_keep_ghost)]
mod scalars;
#[cfg(verus_keep_ghost)]
mod scanned;
mod searched;
#[cfg(verus_keep_ghost)]
mod shared_columns;
mod shown;
#[cfg(verus_keep_ghost)]
mod sorted;
#[cfg(verus_keep_ghost)]
mod sourced;
#[cfg(verus_keep_ghost)]
mod spread;
#[cfg(verus_keep_ghost)]
mod staged;
mod stands;
#[cfg(verus_keep_ghost)]
mod starred;
#[cfg(verus_keep_ghost)]
mod sure;
mod tabular;
#[cfg(verus_keep_ghost)]
mod tagged;
mod texts;
#[cfg(verus_keep_ghost)]
mod texts_held;
mod told_calls;
mod told_times;
#[cfg(verus_keep_ghost)]
mod topped;
mod tree;
#[cfg(verus_keep_ghost)]
mod typed_names;
mod types;
#[cfg(verus_keep_ghost)]
mod united;
#[cfg(verus_keep_ghost)]
mod unnamed;
#[cfg(verus_keep_ghost)]
mod unnamed_stages;
#[cfg(verus_keep_ghost)]
mod unordered;
#[cfg(verus_keep_ghost)]
mod worded;
mod wording;
#[cfg(verus_keep_ghost)]
mod wrong_plans;

use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::OnceLock;

use vstd::prelude::*;

use opentide_core::ByteSpan;
use opentide_kql::{Catalog, CatalogRef, Dialect};
use opentide_mir::{Json, Kind as Is};

use crate::form::{Argument as BoxArgument, Boxed, Plan, Term, Why, under};
use crate::profile::{Profile, Wrong};
#[cfg(verus_keep_ghost)]
use crate::session::is_named;
use crate::session::{Lowered, Refused, Session};
use crate::words::{BoxRows, Dir, Place};
use copies::Copies;
#[cfg(verus_keep_ghost)]
use frame::reads_alike;
#[cfg(verus_keep_ghost)]
use frame::{declares_tables, last_held};
#[cfg(verus_keep_ghost)]
use keyed_stage::{all_harmless, all_texts, is_text, lemma_named_harmless};
use kinds::Kinds;
#[cfg(verus_keep_ghost)]
use sorted::order_is_read;
#[cfg(verus_keep_ghost)]
use sourced::{answers, lemma_answers, names_of_query};
use tree::{Expr, Let, Of};
use types::{Columns, Table, Type};

/// The most expansions inside one another: Kusto's functions do not call
/// themselves, so a deeper one is a mistake.
const MOST_EXPANSIONS: usize = 40;

/// The most functions and values expanded in one query. Two calls in each of
/// thirty functions are a thousand million.
const MOST_CALLS: usize = 2_000;

/// The most expressions and tables inside one another. Each of them takes stack,
/// of which a host may give little, and a module has no room for more.
#[verus_verify]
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
    names.extend(reads.iter().map(|name| crate::esql::value::stored(name)));
    let told = names.difference(&query.made).cloned().collect();
    match Kql::new(session, source, catalog, names, told).lower(&query) {
        Some(lowered) => lowered,
        None => one_box(profile, source, dialect),
    }
}

/// A query whose names stand for too much ([`MOST_WORK`]), as one box with its text.
fn one_box(profile: &'static Profile, source: &str, dialect: Dialect) -> Result<Lowered, Refused> {
    let mut session = Session::new(profile, source);
    outline::draw(&mut session, &read::parsed(source, dialect)?);
    let text = vec![BoxArgument::Of(Term::text(source))];
    let of = Boxed::new("kql", Why::Unsupported, text);
    let at = ByteSpan::new(0, source.len());
    session.too_large(at);
    session.finish(Plan::boxed(of, Vec::new(), BoxRows::Any).at(at, &[]))
}

/// How deep an expression may nest, and how much of one there may be: what is
/// past either is a box, so that the rest of the query keeps its meaning. A
/// module nests 64 deep, and its plans take some of that.
#[verus_verify]
pub(crate) const DEEPEST: usize = 45;
const LARGEST: usize = 20_000;

/// How much may be made while the names of a query are followed, in parts of a
/// module. Each use of a name makes what it stands for again, so thirty `let`s
/// that each read the one before twice are a thousand million parts. What goes
/// through several functions counts in each. Past this the query is one box. The
/// largest of the corpora makes 8,080.
#[verus_verify]
const MOST_WORK: usize = 2_000_000;

/// How much it is to look for the columns of a table among those found before it.
// unproved(no-promise): a count that a limit reads
#[verus_verify(external_body)]
fn looked_up(columns: usize, found: usize) -> usize {
    columns * found.max(columns).div_ceil(64)
}

/// How many plans have a name, and how many parts those after the first `counted` have.
// unproved(no-promise): a count that a limit reads
#[verus_verify(external_body)]
fn plans_after(s: &Session<'_>, counted: usize) -> (usize, usize) {
    let parts: Vec<usize> = s.drafts().skip(counted).map(parts_in).collect();
    (counted + parts.len(), parts.into_iter().sum())
}

/// How many parts something has, a long text counted as several.
// unproved(no-promise): a count that a limit reads
#[verus_verify(external_body)]
fn parts_in(of: &Json) -> usize {
    let mut seen = 0;
    let mut next = vec![of];
    while let Some(one) = next.pop() {
        seen += 1;
        match &one.kind {
            Is::List(items) => next.extend(items),
            Is::Object(members) => next.extend(members.iter().map(|(_, item)| item)),
            Is::Str(text) => seen += text.len() / 64,
            _ => {}
        }
    }
    seen
}

/// Whether an expression is within [`DEEPEST`] and [`LARGEST`].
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
// unproved(pending #5243): that no other function or stage reads it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == order_is_read(names_of_query(*names)),
)]
fn reads_order(names: &BTreeSet<String>) -> bool {
    names.iter().any(|name| {
        matches!(
            name.as_str(),
            "take" | "limit" | "scan" | "prev" | "next" | "toscalar"
        ) || ["make_list", "make_set", "makelist", "makeset", "row_"]
            .iter()
            .any(|start| name.starts_with(start))
    })
}

/// The catalogue that a query is read against, opaque to the proof: it only answers
/// whether a name is a table, a function or a column, which no contract reads.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCatalogRef(CatalogRef);

/// A lowering of one query.
#[verus_verify]
struct Kql<'q> {
    s: Session<'q>,
    source: &'q str,
    catalog: Rc<CatalogRef>,
    /// Every name the query writes: which columns of a table it can read.
    names: Rc<BTreeSet<String>>,
    /// Those of them that say that a table which the catalogue does not know in full has such a
    /// column: all but [`tree::Query::made`].
    told: Rc<BTreeSet<String>>,
    /// The names its `let`s bind.
    bound: BTreeSet<String>,
    /// Whether something may read the order of the rows.
    ordered: bool,
    calls: usize,
    /// The parts made for the names followed so far ([`MOST_WORK`]).
    work: usize,
    /// How many of the plans with a name are counted in it.
    counted: usize,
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
#[verus_verify]
struct Ignored {
    /// The place that its part of a module has.
    at: ByteSpan,
    /// The same with the parentheses around it.
    outer: ByteSpan,
    because: &'static str,
}

/// What a parameter of a function, or a name that `as` gives, stands for.
#[verus_verify]
enum Held {
    /// An argument.
    Value(Term, Type),
    /// A table that is made already, the order of its rows, and the lists that its columns have.
    Rows(Plan, Columns, bool, Vec<(String, Dir, Place)>, Copies),
}

/// What a `let` of a table became.
#[verus_verify]
struct Made {
    plan: String,
    columns: Columns,
    open: bool,
    order: Vec<(String, Dir, Place)>,
    split: Vec<(String, String)>,
    copies: Copies,
}

#[verus_verify]
impl<'q> Kql<'q> {
    #[verus_spec(r =>
        ensures
            r.s == s,
            *r.catalog == catalog,
            *r.names == names,
            *r.told == told,
            r.ordered == order_is_read(names_of_query(names)),
            r.level == 0,
            r.work == 0,
            r.made@.len() == 0,
    )]
    fn new(
        s: Session<'q>,
        source: &'q str,
        catalog: CatalogRef,
        names: BTreeSet<String>,
        told: BTreeSet<String>,
    ) -> Self {
        Self {
            s,
            source,
            catalog: Rc::new(catalog),
            ordered: reads_order(&names),
            names: Rc::new(names),
            told: Rc::new(told),
            bound: BTreeSet::new(),
            calls: 0,
            work: 0,
            counted: 0,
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

    /// The query's module; none where its names stand for too much.
    #[verus_spec(r =>
        ensures
            r matches Some(r) ==> answers(self, *query, r),
    )]
    fn lower(self, query: &tree::Query) -> Option<Result<Lowered, Refused>> {
        let mut k = self;
        bind_all(&mut k.bound, &query.parameters);
        k.declare(&query.own, 0);
        k.leave_out_all(queries_before(&query.before));
        proof_decl! { let ghost begun = k; }
        let table = k.tabular(&query.body);
        proof_decl! { let ghost from = table; }
        let table = Self::unordered(table);
        if k.is_too_much() {
            return None;
        }
        proof_decl! { let ghost (done, made) = (k, table); }
        let nothing = lets_unused(&mut k.lets, &k.used);
        k.leave_out_all(nothing);
        let apart = ignored_apart(&k.s, &table.plan, &mut k.ignored);
        k.leave_out_all(apart);
        let r = k.s.finish_boxing(table.plan);
        proof! { lemma_answers(self, begun, done, from, made, *query, r); }
        Some(r)
    }

    /// Leaves out some parts of the query, each with why.
    #[verus_spec(
        ensures
            *final(self) == (Kql { s: final(self).s, ..*old(self) }),
            final(self).s.named() == old(self).s.named(),
            final(self).s.large() == old(self).s.large(),
            final(self).s.cuts() == old(self).s.cuts(),
            final(self).s.follows() == old(self).s.follows(),
    )]
    fn leave_out_all(&mut self, parts: Vec<(ByteSpan, &'static str)>) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                *self == (Kql { s: self.s, ..*old(self) }),
                self.s.named() == old(self).s.named(),
                self.s.large() == old(self).s.large(),
                self.s.cuts() == old(self).s.cuts(),
                self.s.follows() == old(self).s.follows(),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            let (at, because) = parts[i];
            self.s.leave_out(at, because);
            i += 1;
        }
    }

    /// The `let`s of the query, or of a function that is entered, which stand in
    /// so many expansions. None of them is made yet.
    #[verus_spec(
        ensures
            final(self).s == old(self).s,
            final(self).work >= old(self).work,
            final(self).given == old(self).given,
            final(self).level == old(self).level,
            final(self).catalog == old(self).catalog,
            final(self).names == old(self).names,
            final(self).told == old(self).told,
            final(self).ordered == old(self).ordered,
            old(self).made@.len() == 0 || !declares_tables(lets@) ==> final(self).made
                == old(self).made,
    )]
    fn declare(&mut self, lets: &[Rc<Let>], depth: usize) {
        self.takes(work_of_lets(lets, &self.depths));
        bind_lets(lets, &mut self.lets, &mut self.bound);
        if !self.made.is_empty() && has_tables(lets) {
            forget_lets(lets, &mut self.made);
        }
        set_depths(lets, depth, &mut self.depths);
    }
}

/// A name with a number after it.
// unproved(no-promise): which name a plan has is for a person; that no other has it is proved
#[verus_verify(external_body)]
fn numbered(name: &str, number: usize) -> String {
    format!("{name}::{number}")
}

/// The names of the query's parameters are bound.
// unproved(no-promise): which names are bound only says what a box is told of
#[verus_verify(external_body)]
fn bind_all(bound: &mut BTreeSet<String>, names: &[String]) {
    bound.extend(names.iter().cloned());
}

/// The queries before the last, which a rule does not run for its rows.
// unproved(no-promise): what is left out is for a person
#[verus_verify(external_body)]
fn queries_before(of: &[ByteSpan]) -> Vec<(ByteSpan, &'static str)> {
    let because = "a rule's rows are those of its last query";
    of.iter().map(|at| (*at, because)).collect()
}

/// What it takes to go through some `let`s: each looks for itself among those before it.
// unproved(no-promise): a count that a limit reads
#[verus_verify(external_body)]
fn work_of_lets(lets: &[Rc<Let>], depths: &[(usize, usize)]) -> usize {
    let among = depths.len() + lets.len();
    lets.len() * (1 + among / 8)
}

/// The names of some `let`s are bound.
// unproved(no-promise): which `let`s there are only says what a box is told of
#[verus_verify(external_body)]
fn bind_lets(lets: &[Rc<Let>], all: &mut Vec<(String, ByteSpan)>, bound: &mut BTreeSet<String>) {
    for one in lets {
        all.push((one.name.clone(), one.at));
        bound.insert(one.name.clone());
    }
}

/// Whether some `let`s stand for another thing than a value: only those are made once.
#[verus_spec(r =>
    ensures
        r == declares_tables(lets@),
)]
fn has_tables(lets: &[Rc<Let>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= lets@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] lets@[k]).of is Value,
        decreases lets@.len() - i,
    ))]
    while i < lets.len() {
        if !matches!(lets[i].of, Of::Value(_)) {
            proof! { assert(!(lets@[i as int].of is Value)); }
            return true;
        }
        i += 1;
    }
    false
}

/// What some `let`s became before is not what they are now.
// unproved(pending #5243): a table of a `let` that several places read
#[verus_verify(external_body)]
fn forget_lets(lets: &[Rc<Let>], made: &mut Vec<(usize, Made)>) {
    for one in lets {
        made.retain(|(of, _)| *of != one.at.start);
    }
}

/// In how many expansions some `let`s stand.
// unproved(pending #5243): the functions of the query
#[verus_verify(external_body)]
fn set_depths(lets: &[Rc<Let>], depth: usize, depths: &mut Vec<(usize, usize)>) {
    if depth == 0 {
        return;
    }
    for one in lets {
        let at = one.at.start;
        match depths.iter_mut().find(|(of, _)| *of == at) {
            Some(entry) => entry.1 = depth,
            None => depths.push((at, depth)),
        }
    }
}

/// The `let`s that nothing uses.
// unproved(no-promise): what is left out is for a person
#[verus_verify(external_body)]
fn lets_unused(
    lets: &mut Vec<(String, ByteSpan)>,
    used: &BTreeSet<usize>,
) -> Vec<(ByteSpan, &'static str)> {
    std::mem::take(lets)
        .into_iter()
        .filter(|(_, at)| !used.contains(&at.start))
        .map(|(_, at)| (at, "nothing uses this `let`"))
        .collect()
}

/// The ignored values that no part of the module has.
// unproved(no-promise): what is left out is for a person
#[verus_verify(external_body)]
fn ignored_apart(
    s: &Session<'_>,
    main: &Plan,
    ignored: &mut Vec<Ignored>,
) -> Vec<(ByteSpan, &'static str)> {
    if ignored.is_empty() {
        return Vec::new();
    }
    let mut kept = BTreeSet::new();
    for plan in s.drafts().chain([main.draft()]) {
        places(plan, &mut kept);
    }
    std::mem::take(ignored)
        .into_iter()
        .filter(|one| !kept.contains(&(one.at.start, one.at.end)))
        .map(|one| (one.outer, one.because))
        .collect()
}

impl Kql<'_> {
    /// What answers whether a name or a call is of a table.
    fn kinds<R>(&self, ask: impl FnOnce(Kinds<'_>) -> R) -> R {
        let is_table_given = |number| matches!(self.held(number), Some(Held::Rows(..)));
        ask(Kinds {
            catalog: &self.catalog,
            is_table_given: &is_table_given,
        })
    }

    /// An answer does not depend on a value ([`leave_unread`]).
    fn ignore(&mut self, of: &Expr, value: &Term, because: &'static str) {
        leave_unread(&mut self.ignored, of, value, because);
    }

    /// The text of a part.
    fn text(&self, at: ByteSpan) -> &str {
        self.source.get(at.start..at.end).unwrap_or_default()
    }
}

#[verus_verify]
impl Kql<'_> {
    /// Counts what is made for a name.
    #[verus_spec(
        ensures
            *final(self) == (Kql { work: final(self).work, ..*old(self) }),
            final(self).work >= old(self).work,
    )]
    fn takes(&mut self, parts: usize) {
        self.work = self.work.saturating_add(parts);
    }

    /// What a number of the query stands for: what it was given last.
    #[verus_spec(r =>
        ensures
            match r {
                Some(held) => last_held(self.given@, number as nat) == Some(*held),
                None => last_held(self.given@, number as nat) is None,
            },
    )]
    fn held(&self, number: usize) -> Option<&Held> {
        let mut i = self.given.len();
        proof! { assert(self.given@.take(i as int) =~= self.given@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.given@.len(),
                last_held(self.given@, number as nat) == last_held(self.given@.take(i as int), number as nat),
            decreases i,
        ))]
        while i > 0 {
            i -= 1;
            proof! { assert(self.given@.take(i as int + 1).drop_last() =~= self.given@.take(i as int)); }
            if self.given[i].0 == number {
                return Some(&self.given[i].1);
            }
        }
        None
    }

    /// A number of the query stands for something from here on.
    #[verus_spec(
        ensures
            *final(self) == (Kql { given: final(self).given, ..*old(self) }),
            final(self).given@ == old(self).given@.push((number, held)),
    )]
    fn give(&mut self, number: usize, held: Held) {
        self.given.push((number, held));
    }

    /// Counts the columns of a table that are looked for, one after another,
    /// among those found before it and its own.
    #[verus_spec(
        ensures
            *final(self) == (Kql { work: final(self).work, ..*old(self) }),
            final(self).work >= old(self).work,
    )]
    fn takes_looked_up(&mut self, columns: usize, found: usize) {
        self.takes(looked_up(columns, found));
    }

    /// Says that a `let` is used.
    #[verus_spec(
        ensures
            *final(self) == (Kql { used: final(self).used, ..*old(self) }),
    )]
    fn uses(&mut self, at: ByteSpan) {
        let one = vec![at];
        use_all(&mut self.used, one.as_slice());
    }

    /// Whether one more expansion fits.
    #[verus_spec(
        ensures
            *final(self) == (Kql { calls: final(self).calls, ..*old(self) }),
    )]
    fn may_expand(&mut self) -> bool {
        self.calls = self.calls.saturating_add(1);
        has_room(self.calls, self.s.expansions())
    }

    /// In how many expansions a `let` stands.
    // unproved(no-promise): what a part says of the expansions it is in is for a person
    #[verus_verify(external_body)]
    fn depth(&self, of: &Let) -> usize {
        let at = of.at.start;
        let found = self.depths.iter().find(|(one, _)| *one == at);
        found.map_or(0, |(_, depth)| *depth)
    }

    /// A table with no columns known.
    #[verus_spec]
    fn nowhere(plan: Plan) -> Table {
        Table::new(plan, Vec::new(), true)
    }

    /// A number for a plan that has no name.
    #[verus_spec(
        ensures
            *final(self) == (Kql { plans: final(self).plans, ..*old(self) }),
    )]
    fn number(&mut self) -> usize {
        self.plans = self.plans.saturating_add(1);
        self.plans
    }

    /// Whether a plan of the module has this name already, or will have it.
    #[verus_spec(r =>
        ensures
            r == (is_named(self.s.named(), name@) || name@ == "main"@),
    )]
    fn is_taken(&self, name: &str) -> bool {
        self.s.has_plan(name) || name == "main"
    }

    /// A name for a plan: this one, or this one with a number where another plan has it.
    /// Where that is taken too, which no query is known to do, the query is said to be too
    /// large, since two plans of one name would be one.
    #[verus_spec(r =>
        ensures
            *final(self) == (Kql { s: final(self).s, plans: final(self).plans, ..*old(self) }),
            final(self).s.named() == old(self).s.named(),
            final(self).s.follows() == old(self).s.follows(),
            final(self).s.large().len() >= old(self).s.large().len(),
            final(self).s.large().len() == old(self).s.large().len() ==> !is_named(
                old(self).s.named(),
                r@,
            ) && r@ != "main"@,
    )]
    fn free_name(&mut self, name: String, at: ByteSpan) -> String {
        if !self.is_taken(&name) {
            return name;
        }
        let other = numbered(&name, self.number());
        if self.is_taken(&other) {
            self.s.too_large(at);
        }
        other
    }

    /// Counts the parts of what a name stands for.
    #[verus_spec(
        ensures
            final(self).work >= old(self).work,
            final(self).s == old(self).s,
            reads_alike(*old(self), *final(self)),
    )]
    fn takes_all_of(&mut self, made: &Json) {
        proof_decl! { let ghost was = *self; }
        self.takes_plans();
        proof_decl! { let ghost mid = *self; }
        if !self.is_too_much() {
            self.takes(parts_in(made));
        }
        proof! {
            assert(sourced::hand(*self) == sourced::hand(mid));
            assert forall|u: meaning::Asked| sourced::at_hand(sourced::hand(was), u)
                implies #[trigger] sourced::at_hand(sourced::hand(*self), u) by {
                assert(sourced::at_hand(sourced::hand(mid), u));
            }
        }
    }

    /// Counts the plans that got a name since the last time. What reads one has
    /// only its name.
    #[verus_spec(
        ensures
            final(self).work >= old(self).work,
            final(self).s == old(self).s,
            reads_alike(*old(self), *final(self)),
    )]
    fn takes_plans(&mut self) {
        let (plans, parts) = plans_after(&self.s, self.counted);
        self.counted = plans;
        self.takes(parts);
    }

    /// Whether too much was made. Nothing of the module is kept then, so what is
    /// left of the query is not lowered.
    #[verus_spec(r =>
        ensures
            r == (self.work >= MOST_WORK),
    )]
    const fn is_too_much(&self) -> bool {
        self.work >= MOST_WORK
    }

    /// The arguments of a box for a part that is not lowered: its text, the
    /// `let`s it reads, of which its text has the names alone, and in the body of
    /// a function the calls, which say what its parameters are.
    #[verus_spec(r =>
        ensures
            final(self).work >= old(self).work,
            final(self).s == old(self).s,
            reads_alike(*old(self), *final(self)),
            all_harmless(r@),
    )]
    fn whole_text(&mut self, at: ByteSpan) -> Vec<BoxArgument> {
        let text = text_in(self.source, at);
        let whole = Term::text(text);
        proof! { assert(is_text(whole)); }
        let mut of = vec![BoxArgument::Of(whole)];
        let mut definitions = self.definitions(text, at.start);
        of.append(&mut definitions);
        let mut calls = self.calls_around();
        of.append(&mut calls);
        of
    }

    /// The calls that a part of a function's body is in, each with its text.
    #[verus_spec(r =>
        ensures
            all_harmless(r@),
    )]
    fn calls_around(&self) -> Vec<BoxArgument> {
        let mut of = Vec::new();
        let around = self.s.via();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= around@.len(),
                all_harmless(of@),
            decreases around@.len() - i,
        ))]
        while i < around.len() {
            if let Some(at) = around[i].at {
                let text = self.called(at);
                if !text.is_empty() {
                    let of_call = Boxed::new("call", Why::Unsupported, text);
                    proof_decl! { let ghost said = of_call; }
                    let bare = Term::boxed(of_call);
                    proof_decl! { let ghost call = bare; }
                    let placed = bare.at(at, &[]);
                    proof! { lemma_named_harmless(said, call, placed); }
                    of.push(BoxArgument::Of(placed));
                }
            }
            i += 1;
        }
        of
    }

    /// The text of a call, for a box that has the function's name alone. A name
    /// that is no call says no more.
    #[verus_spec(r =>
        ensures
            all_texts(r@),
    )]
    fn called(&self, at: ByteSpan) -> Vec<BoxArgument> {
        let text = text_in(self.source, at);
        let length = text.unicode_len();
        if length > 0 && text.get_char(length - 1) == ')' {
            let whole = Term::text(text);
            proof! { assert(is_text(whole)); }
            vec![BoxArgument::Of(whole)]
        } else {
            Vec::new()
        }
    }

    /// The `let`s that a text reads, of those that end before a place, and the
    /// ones that these read: each a box with its text.
    #[verus_spec(r =>
        ensures
            final(self).work >= old(self).work,
            final(self).s == old(self).s,
            reads_alike(*old(self), *final(self)),
            all_harmless(r@),
    )]
    fn definitions(&mut self, text: &str, before: usize) -> Vec<BoxArgument> {
        if self.is_too_much() {
            return Vec::new();
        }
        let found = self.lets_in(text, before);
        let (boxes, long) = self.parts_of_lets(&found);
        self.takes(boxes);
        self.takes(long);
        use_all(&mut self.used, &found);
        self.boxes_of_lets(found)
    }

    /// Where the `let`s are that a text reads, and those that these read.
    // unproved(no-promise): what a box says of itself is for a person
    #[verus_verify(external_body)]
    fn lets_in(&self, text: &str, before: usize) -> Vec<ByteSpan> {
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
                    parts.push((text_in(self.source, *at), at.start));
                }
            }
        }
        found.sort_by_key(|at| at.start);
        found
    }

    /// How much the boxes of some `let`s are, and how much their texts.
    // unproved(no-promise): a count that a limit reads
    #[verus_verify(external_body)]
    fn parts_of_lets(&self, found: &[ByteSpan]) -> (usize, usize) {
        // Each is a box of nine parts and one of six for each expansion it is in,
        // and all `let`s were looked through for its text.
        let each = 9 + 6 * self.s.expansions() + self.lets.len() / 8;
        let long = found.iter().map(|at| (at.end - at.start) / 64).sum();
        (found.len() * each, long)
    }

    /// A box of each of some `let`s, with its text.
    #[verus_spec(r =>
        ensures
            all_harmless(r@),
    )]
    fn boxes_of_lets(&self, found: Vec<ByteSpan>) -> Vec<BoxArgument> {
        let mut of = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= found@.len(),
                all_harmless(of@),
            decreases found@.len() - i,
        ))]
        while i < found.len() {
            let at = found[i];
            let whole = Term::text(text_in(self.source, at));
            proof! { assert(is_text(whole)); }
            let of_let = Boxed::new("let", Why::Unsupported, vec![BoxArgument::Of(whole)]);
            proof_decl! { let ghost said = of_let; }
            let bare = Term::boxed(of_let);
            proof_decl! { let ghost definition = bare; }
            let placed = bare.at(self.s.place(at), self.s.via());
            proof! { lemma_named_harmless(said, definition, placed); }
            of.push(BoxArgument::Of(placed));
            i += 1;
        }
        of
    }
}

/// The text of a part of a query.
// unproved(no-promise): what a box says of itself is for a person
#[verus_verify(external_body)]
fn text_in(source: &str, at: ByteSpan) -> &str {
    source.get(at.start..at.end).unwrap_or_default()
}

/// Says that some `let`s are used.
// unproved(no-promise): what is left out is said for a person
#[verus_verify(external_body)]
fn use_all(used: &mut BTreeSet<usize>, found: &[ByteSpan]) {
    used.extend(found.iter().map(|at| at.start));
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

/// A value that an answer does not depend on is among those that are not read.
// unproved(no-promise): what is not read is for a person
#[verus_verify(external_body)]
fn leave_unread(ignored: &mut Vec<Ignored>, of: &Expr, value: &Term, because: &'static str) {
    let mut others = Vec::new();
    places_outside(value.draft(), of.outer, &mut others);
    ignored.push(Ignored {
        at: of.at,
        outer: of.outer,
        because,
    });
    ignored.extend(others.into_iter().map(|at| Ignored {
        at,
        outer: at,
        because,
    }));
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
// unproved(no-promise): a limit; the walk is proved for either answer
#[verus_verify(external_body)]
const fn has_room(calls: usize, expansions: usize) -> bool {
    calls < MOST_CALLS && expansions < MOST_EXPANSIONS
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::convert::one_row;
    use super::tree::{Expr, Says};
    use super::{
        ByteSpan, Catalog, DEEPEST, Dialect, Kql, LARGEST, MOST_CALLS, MOST_EXPANSIONS,
        MOST_LEVELS, MOST_WORK, Session, fits, has_room, leave_unread, lower, parts_in, profile,
        read, reads_order,
    };
    use crate::form::{Term, int, list, object, text};

    #[test]
    fn what_is_not_read_is_said_with_what_its_names_stand_for() {
        let (at, outer) = (ByteSpan::new(21, 24), ByteSpan::new(20, 25));
        let says = Says::Star;
        let of = Expr { at, outer, says };
        let mut ignored = Vec::new();
        // Its own place, and that of a `let` its name stands for.
        let part = Term::text("a").at(ByteSpan::new(22, 23), &[]);
        let elsewhere = Term::text("b").at(ByteSpan::new(3, 6), &[]);
        let value = Term::call("concat", vec![part, elsewhere]);
        leave_unread(&mut ignored, &of, &value, "why");
        let places: Vec<_> = ignored.iter().map(|one| (one.at, one.outer)).collect();
        let named = ByteSpan::new(3, 6);
        assert_eq!(places, vec![(at, outer), (named, named)]);
        assert!(ignored.iter().all(|one| one.because == "why"));
    }

    #[test]
    fn an_expansion_has_room_below_both_limits_only() {
        assert!(has_room(MOST_CALLS - 1, MOST_EXPANSIONS - 1));
        assert!(!has_room(MOST_CALLS, MOST_EXPANSIONS - 1));
        assert!(!has_room(MOST_CALLS - 1, MOST_EXPANSIONS));
    }

    #[test]
    fn the_order_is_read_by_the_stages_and_functions_that_go_by_it() {
        let reads = |name: &str| reads_order(&BTreeSet::from(["a".to_owned(), name.to_owned()]));
        for name in [
            "take",
            "limit",
            "scan",
            "prev",
            "next",
            "row_number",
            "make_list",
            "toscalar",
        ] {
            assert!(reads(name), "{name}");
        }
        for name in [
            "where", "count", "distinct", "top", "sort", "previous", "row",
        ] {
            assert!(!reads(name), "{name}");
        }
    }

    #[test]
    fn an_expression_fits_up_to_both_limits_only() {
        let wide = |parts: usize| list((1..parts).map(|_| int(1)).collect());
        assert!(fits(&wide(LARGEST)));
        assert!(!fits(&wide(LARGEST + 1)));
        let deep = |levels: usize| (0..levels).fold(int(1), |of, _| list(vec![of]));
        assert!(fits(&deep(DEEPEST)));
        assert!(!fits(&deep(DEEPEST + 1)));
        let members = |levels: usize| (0..levels).fold(int(1), |of, _| object(vec![("a", of)]));
        assert!(fits(&members(DEEPEST)));
        assert!(!fits(&members(DEEPEST + 1)));
    }

    #[test]
    fn the_parts_of_lists_objects_and_long_texts_are_counted() {
        assert_eq!(parts_in(&int(1)), 1);
        assert_eq!(parts_in(&list(vec![int(1), list(vec![int(2)])])), 4);
        assert_eq!(parts_in(&object(vec![("a", int(1)), ("b", int(2))])), 3);
        assert_eq!(parts_in(&text(&"x".repeat(63))), 1);
        assert_eq!(parts_in(&text(&"x".repeat(640))), 11);
    }

    /// The parts made for the names of a query.
    fn work(query: &str) -> usize {
        let mut session = Session::new(profile().unwrap(), query);
        let catalog = Catalog::for_workspace(Dialect::Sentinel, query);
        let tree = read::query(&mut session, query, Dialect::Sentinel, &catalog).unwrap();
        let mut kql = Kql::new(
            session,
            query,
            catalog,
            tree.names.clone(),
            tree.names.clone(),
        );
        kql.declare(&tree.own, 0);
        kql.tabular(&tree.body);
        kql.work
    }

    /// A plan's name is one that no other plan has: where it is taken it gets a number, and
    /// where that is taken too the query is said to be too large.
    #[test]
    fn a_plan_has_a_name_of_its_own() {
        let query = "T";
        let mut session = Session::new(profile().unwrap(), query);
        let names = ["let::a", "let::b", "let::b::2"];
        for name in names {
            session.plan(name, one_row(), false);
        }
        let catalog = Catalog::for_workspace(Dialect::Sentinel, query);
        let mut kql = Kql::new(session, query, catalog, BTreeSet::new(), BTreeSet::new());
        let at = ByteSpan::new(0, 1);
        let mut free = |name: &str| kql.free_name(name.to_owned(), at);
        assert_eq!(free("let::c"), "let::c");
        assert_eq!(free("let::a"), "let::a::1");
        assert_eq!(kql.s.take_large().len(), 0);
        assert_eq!(kql.free_name("let::b".to_owned(), at), "let::b::2");
        assert_eq!(kql.s.take_large().len(), 1);
        assert_eq!(kql.free_name("main".to_owned(), at), "main::3");
    }

    /// Sixty names that each read the one before twice (#5492).
    #[test]
    fn names_that_double_are_one_box() {
        let chain = |first: &str, next: &dyn Fn(usize) -> String, last: &str| {
            let names: String = (1..60).map(next).collect();
            format!("{first}\n{names}{last}")
        };
        for query in [
            chain(
                "let a0 = 'x';",
                &|n| format!("let a{n} = strcat(a{0}, a{0});\n", n - 1),
                "T | where s == a59",
            ),
            chain(
                "let a0 = (x:long) { x };",
                &|n| format!("let a{n} = (x:long) {{ a{0}(x) + a{0}(x) }};\n", n - 1),
                "T | where n == a59(1)",
            ),
            chain(
                "let a0 = () { T };",
                &|n| format!("let a{n} = () {{ union a{0}(), a{0}() }};\n", n - 1),
                "a59()",
            ),
            chain(
                "let a0 = T;",
                &|n| format!("let a{n} = a{0} | join a{0} on x;\n", n - 1),
                "a59",
            ),
            chain(
                "let a0 = () { toscalar(T | where x == 1 | project z) };",
                &|n| format!("let a{n} = () {{ a{0}() + a{0}() }};\n", n - 1),
                "T | where q == a59()",
            ),
        ] {
            let work = work(&query);
            assert!(
                (MOST_WORK..4 * MOST_WORK).contains(&work),
                "{work}: {query}"
            );
            let lowered = lower(&query, Dialect::Sentinel).unwrap();
            assert_eq!(lowered.gave_up, None, "{query}");
            let module = lowered.module.write();
            let boxes = module.matches("\"why\":\"unsupported\"").count();
            assert_eq!(boxes, 1, "{module}");
            let whole = format!("\"args\":[{{\"const\":{query:?}}}]");
            assert!(module.contains(&whole), "{module}");
        }
    }

    /// Each is counted when it is made, and not only with what it ends in: past the
    /// limit nothing more is made.
    #[test]
    fn what_a_name_stands_for_is_counted_where_it_is_made() {
        let more = |least: usize, query: &dyn Fn(usize) -> String| {
            let (few, many) = (work(&query(1)), work(&query(101)));
            assert!(many >= few + least, "{few}, {many}: {}", query(1));
        };
        // A parameter at each use, and what the function gives.
        let items = vec!["1"; 50].join(", ");
        more(2 * 100 * 50, &|n| {
            let each = vec!["array_length(x)"; n].join(", ");
            format!("let f = (x:dynamic) {{ max_of(0, {each}) }};\nprint f(dynamic([{items}]))")
        });
        // A condition.
        more(100 * 4, &|n| {
            format!("let c = {};\nT | where c", vec!["a == 1"; n].join(" or "))
        });
        // A table.
        more(100 * 4, &|n| {
            let each = vec!["a == 1"; n].join(" or ");
            format!("let f = () {{ T | where {each} }};\nf()")
        });
        // The `let`s of a function, also those that nothing reads.
        more(100 * 10, &|n| {
            format!("let f = () {{ {} T }};\nf()", "let a = 1; ".repeat(n))
        });
        // The `let`s that a box has with its text: 21 parts each when they are
        // made, and the 13 of the plan they are in.
        let boxed = |n: usize| {
            let lets: String =
                (0..n).fold(String::new(), |of, n| of + &format!("let a{n} = {n};\n"));
            let names: Vec<String> = (0..n).map(|n| format!("a{n}")).collect();
            (lets, format!("T | evaluate unknown({})", names.join(", ")))
        };
        more(3_300, &|n| boxed(n).0 + &boxed(n).1);
        // In an expansion each has six more, and what the function gives counts too.
        more(5_500, &|n| {
            let (lets, stage) = boxed(n);
            format!("{lets}let f = () {{ {stage} }};\nf()")
        });
        // And their text.
        more(100, &|n| {
            format!("let a = '{}';\nT | evaluate unknown(a)", "x".repeat(64 * n))
        });
        // A plan that only its name is read of.
        more(100 * 4, &|n| {
            let stages = " | where a == 1".repeat(n);
            format!("let f = () {{ toscalar(T{stages} | count) }};\nprint f()")
        });
        // The columns of a table that is joined with itself.
        more(100 * 100 / 64, &|n| {
            let columns: Vec<String> = (0..n).map(|n| format!("c{n}")).collect();
            format!("T | project x, {} | as X | join X on x", columns.join(", "))
        });
        // The columns of each leg of a union, and of each table of a search.
        let wide = |n: usize| {
            let columns: Vec<String> = (0..n).map(|n| format!("c{n}:string")).collect();
            format!("let X = datatable({})[];\n", columns.join(", "))
        };
        // One table alone: its columns are looked for among its own.
        more(200, &|n| format!("{}search in (X) 'b'", wide(n)));
        let often = ["X"; 40].join(", ");
        more(8_000, &|n| format!("{}union {often}", wide(n)));
        more(8_000, &|n| format!("{}search in ({often}) 'b'", wide(n)));
    }

    /// What a module has no room for is a box, and the lowering says where (#5243).
    #[test]
    fn each_box_for_size_is_said() {
        let said = |query: &str| {
            let lowered = lower(query, Dialect::Sentinel).unwrap();
            assert_eq!(lowered.gave_up, None, "{query}");
            lowered.large
        };
        // Within every limit: none.
        assert_eq!(said("print x = 1 + (1 + 1)"), vec![]);
        // An expression too deep for a module, at the level where it is made.
        let deep = |levels: usize| {
            let (open, close) = ("(1 + ".repeat(levels), ")".repeat(levels));
            format!("print x = {open}1{close}")
        };
        assert_eq!(said(&deep(10)), vec![]);
        assert!(!said(&deep(MOST_LEVELS + 5)).is_empty());
        // An expression with too many parts.
        let wide = |parts: usize| format!("print x = dynamic([{}])", vec!["1"; parts].join(", "));
        assert_eq!(said(&wide(100)), vec![]);
        assert!(!said(&wide(LARGEST + 1)).is_empty());
        // One in each of two stages: both are said, in their order.
        let levels = MOST_LEVELS + 5;
        let sum = format!("{}1{}", "(1 + ".repeat(levels), ")".repeat(levels));
        let query = format!("T | extend y = {sum} | where y > {sum}");
        let second = query.find("where").unwrap();
        let first: Vec<bool> = said(&query).iter().map(|at| at.start < second).collect();
        assert!(first.contains(&true) && first.contains(&false));
        assert!(first.is_sorted_by(|a, b| a >= b));
        // Names that stand in too many expansions.
        let names = |n: usize| {
            let chain = (1..n).fold(String::new(), |text, k| {
                text + &format!(
                    "let a{k} = a{} + 1;
",
                    k - 1
                )
            });
            format!("let a0 = 1;\n{chain}print x = a{}", n - 1)
        };
        assert_eq!(said(&names(10)), vec![]);
        assert!(!said(&names(MOST_EXPANSIONS + 5)).is_empty());
        // More expansions than a query may make: of a value, a function, a table
        // that is a `let` of a value, and one that is of a table; each a place.
        let many = MOST_CALLS + 5;
        let uses = |each: &str| vec![each; many].join(" + ");
        let tables = |each: &str| format!("union {}", vec![each; many].join(", "));
        // Each use past the limit is a box, said at the use: the whole expression
        // is also too large, which says nothing of where the limit was met.
        let at_use = |query: &str, each: &str| {
            let lowered = lower(query, Dialect::Sentinel).unwrap();
            lowered
                .large
                .iter()
                .any(|at| query.get(at.start..at.end) == Some(each))
        };
        assert!(at_use(&format!("let a = 1;\nprint x = {}", uses("a")), "a"));
        assert!(at_use(
            &format!("let f = () {{ 1 }};\nprint x = {}", uses("f()")),
            "f()"
        ));
        let g = format!("let f = () {{ T }};\n{}", tables("f()"));
        assert!(!said(&g).is_empty());
        let lets = (0..many).fold(String::new(), |text, n| {
            text + &format!(
                "let t{n} = T | where a == {n};
"
            )
        });
        let names: Vec<String> = (0..many).map(|n| format!("t{n}")).collect();
        assert!(!said(&format!("{lets}union {}", names.join(", "))).is_empty());
        // Tables inside tables.
        let nested = |levels: usize| format!("{}T{}", "(".repeat(levels), ")".repeat(levels));
        assert_eq!(said(&nested(10)), vec![]);
        assert!(!said(&nested(MOST_LEVELS + 5)).is_empty());
        // The whole query as one box, for what its names stand for.
        let query = (0..60).fold("let a0 = 'x';\n".to_owned(), |text, n| {
            text + &format!("let a{} = strcat(a{n}, a{n});\n", n + 1)
        }) + "T | where s == a60";
        assert_eq!(said(&query).len(), 1);
    }

    /// A plan is counted once, however many come after it.
    #[test]
    fn a_plan_with_a_name_is_counted_once() {
        let lets: Vec<String> = (0..200)
            .map(|n| format!("let t{n} = T | where a == {n};"))
            .collect();
        let names: Vec<String> = (0..200).map(|n| format!("t{n}")).collect();
        let work = work(&format!("{}\nunion {}", lets.join("\n"), names.join(", ")));
        assert!((200 * 10..200 * 500).contains(&work), "{work}");
    }

    /// Long rules that name a thing once and use it often are translated in full.
    #[test]
    fn a_long_rule_has_no_box() {
        let arms: Vec<String> = (0..100)
            .map(|n| format!("s has 'tool{n}', 'tool{n}'"))
            .collect();
        let columns = [
            "FileName",
            "ProcessCommandLine",
            "ProcessVersionInfoOriginalFileName",
            "InitiatingProcessFileName",
            "InitiatingProcessCommandLine",
            "InitiatingProcessParentFileName",
        ];
        let uses: Vec<String> = (0..18)
            .map(|n| format!("in{n} = tool({})", columns[n % columns.len()]))
            .collect();
        let named = format!(
            "let tool = (x:string) {{ let s = tolower(x); case({}, '') }};\nDeviceProcessEvents | extend {}",
            arms.join(", "),
            uses.join(", ")
        );
        let addresses: Vec<String> = (0..1000)
            .map(|n| format!("'10.0.{}.{}'", n / 250, n % 250))
            .collect();
        let tables: Vec<String> = (0..20)
            .map(|n| format!("(T{n} | where ip in (bad))"))
            .collect();
        let listed = format!(
            "let bad = dynamic([{}]);\nunion {}",
            addresses.join(", "),
            tables.join(", ")
        );
        for (query, least) in [(named, 200_000), (listed, 20_000)] {
            let start: String = query.chars().take(60).collect();
            assert!(work(&query) > least, "{start}");
            let lowered = lower(&query, Dialect::Sentinel).unwrap();
            assert_eq!(lowered.gave_up, None, "{start}");
            assert!(!lowered.module.write().contains("\"why\""), "{start}");
        }
    }
}
