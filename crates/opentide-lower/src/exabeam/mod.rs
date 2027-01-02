//! The Exabeam Query Language of New-Scale as a module (#4921): a correlation
//! rule's sequence query, or a search with its pipes.
//!
//! What each construct means is in `data/catalogs/exabeam/mir/profile.toml`,
//! with the page that says it, and where no page does, the value is open.
//!
//! What is proved: the module of a query (`lower`) is what `answers` says of the
//! tree of its text. Of a query that is one filter, it gives an event exactly when
//! the filter finds it, as `meaning` defines that, for every query, event and answer
//! of Exabeam's; a search keeps as many of them as one gives. Of a search with
//! stages, it is what `piped_told` says of them. A rule that is more than a filter
//! is one box. `docs/internal/proofs.md` lists what is trusted.

#[cfg(verus_keep_ghost)]
mod beside_told;
pub mod column;
pub mod compared;
pub mod each;
#[cfg(verus_keep_ghost)]
mod each_first_told;
#[cfg(verus_keep_ghost)]
mod each_run_told;
#[cfg(verus_keep_ghost)]
mod each_told;
#[cfg(verus_keep_ghost)]
mod each_whole_told;
#[cfg(verus_keep_ghost)]
mod excluded;
pub mod extracted;
#[cfg(verus_keep_ghost)]
pub mod extracted_told;
pub mod filter;
#[cfg(verus_keep_ghost)]
mod filtered_told;
pub mod first;
#[cfg(verus_keep_ghost)]
pub mod given;
#[cfg(verus_keep_ghost)]
mod given_told;
pub mod glyphs;
pub mod grouped;
#[cfg(verus_keep_ghost)]
mod grouped_columns;
#[cfg(verus_keep_ghost)]
mod grouped_keys;
#[cfg(verus_keep_ghost)]
mod grouped_made;
mod grouped_own;
#[cfg(verus_keep_ghost)]
mod grouped_rows;
#[cfg(verus_keep_ghost)]
mod grouped_runs;
#[cfg(verus_keep_ghost)]
mod grouped_shown;
#[cfg(verus_keep_ghost)]
mod grouped_sorted;
#[cfg(verus_keep_ghost)]
mod grouped_step;
#[cfg(verus_keep_ghost)]
pub mod grouped_told;
#[cfg(verus_keep_ghost)]
mod grouped_whole;
pub mod later;
#[cfg(verus_keep_ghost)]
mod looked_told;
pub mod lookup;
#[cfg(verus_keep_ghost)]
pub mod meaning;
pub mod names;
#[cfg(verus_keep_ghost)]
mod names_told;
pub mod numbers;
pub mod patterns;
#[cfg(verus_keep_ghost)]
pub mod piped_told;
pub mod place;
#[cfg(verus_keep_ghost)]
pub mod results;
#[cfg(verus_keep_ghost)]
mod search_told;
pub mod select;
#[cfg(verus_keep_ghost)]
pub mod select_asked_told;
#[cfg(verus_keep_ghost)]
mod select_before_told;
#[cfg(verus_keep_ghost)]
pub mod select_each_told;
#[cfg(verus_keep_ghost)]
pub mod select_node_told;
#[cfg(verus_keep_ghost)]
pub mod select_rows_told;
#[cfg(verus_keep_ghost)]
pub mod select_sort_told;
#[cfg(verus_keep_ghost)]
pub mod select_told;
mod stages;
#[cfg(verus_keep_ghost)]
mod stages_told;
mod stated;
pub mod texts;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_exabeam::ast::{self, Part, Query};
use opentide_exabeam::check::check;
use opentide_exabeam::reading::{self, Says, part};
use opentide_exabeam::statements::{Stage, stages};
use opentide_exabeam::{Profile as Runs, SyntaxNode, syntax_tree};
use opentide_parse::ast::AstNode;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table as Rows, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::source_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, reached, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as MeansValue};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, From, Keys, Limit, Order, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads, dressed, each, lemma_absent, lemma_dressed_plan, lemma_filter_from, lemma_keep_first,
    lemma_there, module_says, nodes, says, says_plan,
};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::{
    first_in, kept, lemma_filter_tells, lemma_keep_first_tells, lemma_kept_all, lemma_kept_twice,
    tells, true_when,
};
use crate::words::{BoxRows, Clock, KeepTies, PastKeep};
#[cfg(verus_keep_ghost)]
use crate::words::{Depends, Repeats};

#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, nodes::lemma_placed_box_says};
use column::Shown;
#[cfg(verus_keep_ghost)]
use given::{given, knows, lemma_given_dressed, lemma_given_events};
#[cfg(verus_keep_ghost)]
use lookup::lists;
use lookup::{Table, filled, tables};
#[cfg(verus_keep_ghost)]
use meaning::{Asked, Named, looks_in};
#[cfg(verus_keep_ghost)]
use piped_told::{answers_search, lemma_answers, looked_at};
#[cfg(verus_keep_ghost)]
use place::declared;
use place::{Lower, cuts};
#[cfg(verus_keep_ghost)]
use results::{Row, Setting};
#[cfg(verus_keep_ghost)]
use stages::{first_filter, searching};
#[cfg(verus_keep_ghost)]
use stages_told::apart;

/// The events a query reads.
#[verus_verify]
const SOURCE: &str = "events";
/// The results a search returns through the API where it states no `LIMIT`.
#[verus_verify]
const DEFAULT_ROWS: u32 = 3000;
/// The rows a context table may have.
#[verus_verify]
const TABLE_ROWS: u32 = 100_000;
/// The days a search with a pipe reads.
#[verus_verify]
const PIPE_DAYS: u32 = 7;
/// The days a lookup in a context table reads.
#[verus_verify]
const TABLE_DAYS: u32 = 90;

/// The profile, `data/catalogs/exabeam/mir/profile.toml`.
///
/// # Errors
///
/// What is wrong with its text, which a test keeps from happening.
// unproved(library): std reads a profile when it is first asked for
#[verus_verify(external_body)]
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
        Profile::read(&[opentide_dataset::text!(
            "data/catalogs/exabeam/mir/profile.toml"
        )])
    });
    PROFILE.as_ref()
}

/// A lowering of one query.
#[verus_verify]
struct Lowering<'q> {
    session: Session<'q>,
    query: &'q str,
    /// The field of the `FOREACH` being lowered.
    each: Option<String>,
    /// The columns a stage gave the result at hand.
    shown: Shown,
    /// The context tables read.
    tables: Vec<Table>,
    /// The sort that waits for a `keep`.
    order: Option<first::Sorted>,
    /// The name `AS` gave the result at hand, and where.
    named: Option<(String, ByteSpan)>,
    /// Whether the last statement states a `LIMIT`.
    limited: bool,
}

fn span(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(range.start().into(), range.end().into())
}

/// The source of a query's events, by their time, over the run's window.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> of_events(p),
)]
fn events() -> Plan {
    let names = vec![SOURCE.to_owned()];
    let source = Plan::source(&names);
    proof_decl! { let ghost before = source.formal(); }
    let r = source.clock(Clock::Time);
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies of_events(p) by {
            lemma_events(before, r.formal(), names@[0]@, p);
        }
    }
    r
}

/// Where a query the parser does not read stops.
// unproved(library): it says what the checker of `opentide_exabeam` finds
fn unreadable(query: &str, runs: Runs) -> Refused {
    let findings = check(query, runs).findings;
    match findings
        .iter()
        .find(|f| !opentide_exabeam::is_warning(f.code))
    {
        Some(first) => Refused::Syntax(
            Some(ByteSpan::new(first.start, first.end)),
            first.message.clone(),
        ),
        None => Refused::Syntax(None, "the query does not parse".to_owned()),
    }
}

/// One thing that the session is told of a query, in the order of its tree.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub enum Said {
    /// A filter, for its connectives and the words of this language.
    Filter(reading::Part),
    /// A stage, and where it is.
    Stage(ByteSpan),
}

/// What a query is made of.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub enum Shape {
    /// One filter, or nothing that says one.
    Alone(Option<(reading::Part, ByteSpan)>),
    /// More: the filter that it begins with, where it does, and its stages.
    More(Option<(reading::Part, ByteSpan)>, Vec<Stage>),
}

/// A query's text, read.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub struct Read {
    /// What the session is told of the query.
    pub said: Vec<Said>,
    /// What it is made of.
    pub shape: Shape,
}

/// Lowers a query: a correlation rule's (`Runs::Rule`), which is a filter, or
/// a search (`Runs::Search`).
///
/// # Errors
///
/// [`Refused`] for a text the parser does not read and for a rule with no query,
/// and [`Refused::Long`] for a text of more bytes than a module can say places
/// in, or of which not even a box is a module.
#[verus_spec(r =>
    ensures
        trimmed(query@).len() != 0 && tree_of(query@, runs) is None ==> r is Err,
        // A rule needs a query.
        trimmed(query@).len() == 0 && runs is Rule ==> r is Err,
        // No module can say places in a text of more bytes.
        query.len() > u32::MAX ==> r is Err,
        // A `Syntax` without a place is what a broken profile would be refused with.
        r matches Err(why) ==> {
            ||| why is Long
            ||| why matches Refused::Syntax(None, _)
            ||| trimmed(query@).len() != 0 && tree_of(query@, runs) is None
            ||| why is Empty && runs is Rule && trimmed(query@).len() == 0
        },
        // An empty search returns every event.
        trimmed(query@).len() == 0 ==> (r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0
            ==> {
            &&& runs is Search
            &&& it.module@.plans.dom().contains("main"@)
            &&& keeps(it.module@.plans["main"@], query@, runs, None)
        }),
        trimmed(query@).len() != 0 ==> (tree_of(query@, runs) matches Some(read) ==> (
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> answers(
            it.module@,
            query@,
            runs,
            read,
        ))),
)]
pub fn lower(query: &str, runs: Runs) -> Result<Lowered, Refused> {
    let profile = match profile() {
        Ok(profile) => profile,
        Err(wrong) => return Err(Refused::Syntax(None, wrong.0.clone())),
    };
    if query.len() > u32::MAX as usize {
        return Err(Refused::Long);
    }
    if query.trim().is_empty() {
        // An empty search returns every event; a rule needs a query.
        if matches!(runs, Runs::Rule) {
            return Err(Refused::Empty);
        }
        let session = Session::new(profile, query);
        let none: Vec<Table> = Vec::new();
        return searched(session, query, runs, None, none.as_slice());
    }
    let Read { said, shape } = parsed(query, runs)?;
    let mut session = Session::new(profile, query);
    tell(&mut session, said.as_slice());
    let mut lowering = Lowering {
        session,
        query,
        each: None,
        shown: Shown::of_events(),
        tables: Vec::new(),
        order: None,
        named: None,
        limited: false,
    };
    match shape {
        Shape::Alone(found) => {
            if let Some((of, _)) = &found {
                tables(of, &mut lowering.tables);
            }
            lowering.table_bounds();
            match &found {
                Some((of, at)) => filtering(lowering.session, query, runs, of, *at),
                None => {
                    let none: Vec<Table> = Vec::new();
                    searched(lowering.session, query, runs, None, none.as_slice())
                }
            }
        }
        Shape::More(first, stages) => {
            if matches!(runs, Runs::Rule) {
                let plan = lowering.advanced_rule();
                proof_decl! { let ghost (named, main) = (lowering.session.named(), plan.formal()); }
                let r = lowering.session.finish_boxing(plan);
                proof! {
                    if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
                        let it = r->Ok_0;
                        let plans = named.push(("main"@, main));
                        assert(plans.last() == ("main"@, main));
                        assert(member(plans, "main"@) == Some(main));
                        assert(module_says(it.module@, plans));
                        assert(it.module@.plans.dom().contains("main"@));
                        assert(says_plan(main, it.module@.plans["main"@]));
                    }
                }
                return r;
            }
            proof_decl! { let ghost began = first; }
            let first = match first {
                Some(one) => vec![one],
                None => Vec::new(),
            };
            proof! {
                assert(first@ =~= listed(began));
                assert(knows(lowering.shown, results::as_events()));
            }
            let r = piped(lowering, first.as_slice(), stages.as_slice());
            proof! {
                if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
                    assert(answers_search(r->Ok_0.module@, query@, listed(began), stages@));
                }
            }
            r
        }
    }
}

/// The tree of a text that is not blank, for where it runs.
// unproved(library): `opentide_exabeam` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(read) => tree_of(query@, runs) == Some(read),
            Err(_) => tree_of(query@, runs) is None,
        },
)]
fn parsed(query: &str, runs: Runs) -> Result<Read, Refused> {
    let written = query.trim_start();
    if written.starts_with('/') {
        let at = query.len() - written.len();
        return Err(Refused::Syntax(
            Some(ByteSpan::new(at, at + 1)),
            "a query cannot start with `/`".to_owned(),
        ));
    }
    let tree = syntax_tree(query).ok_or_else(|| unreadable(query, runs))?;
    let file = ast::SourceFile::cast(tree).ok_or_else(|| unreadable(query, runs))?;
    let said = said_of(file.syntax());
    let shape = match alone(&file) {
        Some(filter) => Shape::Alone(
            filter
                .expr()
                .map(|expr| (part(expr), span(filter.syntax()))),
        ),
        None => {
            let (first, stages) = parts(&file);
            Shape::More(first, stages)
        }
    };
    Ok(Read { said, shape })
}

/// Tells the session what the tree says that the query has.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
        final(s).alone() == old(s).alone(),
        old(s).cuts() == Map::<Text, Text>::empty() || declared(old(s).cuts())
            ==> final(s).cuts() == Map::<Text, Text>::empty() || declared(final(s).cuts()),
)]
fn tell(s: &mut Session<'_>, said: &[Said]) {
    proof_decl! {
        let ghost (named, once) = (s.named(), s.alone());
        let ghost well = s.cuts() == Map::<Text, Text>::empty() || declared(s.cuts());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.named() == named,
            s.alone() == once,
            well ==> s.cuts() == Map::<Text, Text>::empty() || declared(s.cuts()),
    ))]
    for one in said {
        match one {
            Said::Filter(of) => {
                cuts(s);
                connectives(s, of);
            }
            Said::Stage(at) => s.stage(*at),
        }
    }
}

/// The module of a search with more than a filter: the events, the filter that it
/// begins with, where it has one, and its stages.
///
/// The tokenizers are those that the session was told of, for the filters of the
/// query. What is proved is said of the runs in which no `FOREACH` meets a list inside a
/// list (`piped_told::looked_at`).
#[verus_spec(r =>
    requires
        lowering.session.cuts() == Map::<Text, Text>::empty() || declared(lowering.session.cuts()),
        lowering.known() == results::as_events(),
        lowering.each is None,
        lowering.order is None,
        !lowering.limited,
        lowering.tables@.len() == 0,
        lowering.session.named().len() == 0,
        lowering.session.alone().len() == 0,
        filter@.len() <= 1,
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.as_drafted && declared(lowering.session.cuts())
            ==> declared(it.module@.tokenizers),
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& answers_search(it.module@, lowering.query@, filter@, stages@)
        },
)]
fn piped(
    lowering: Lowering<'_>,
    filter: &[(reading::Part, ByteSpan)],
    stages: &[Stage],
) -> Result<Lowered, Refused> {
    let mut lowering = lowering;
    let all = ByteSpan {
        start: 0,
        end: lowering.query.len(),
    };
    proof_decl! { let ghost start = lowering; }
    let source = events();
    proof_decl! { let ghost bare = source.formal(); }
    let plan = source.at(lowering.session.place(all), lowering.session.via());
    proof! {
        let how = lowering.how(looked_at(first_filter(filter@), stages@));
        lemma_given_events(bare, how);
        lemma_given_dressed(plan.formal(), bare, how, Seq::empty(), |s: Setting, out: Seq<Row>| out == s.events);
    }
    if stages.len() > 1 {
        lowering.session.bound(
            "exabeam:pipe_days",
            Limit::by(From::Engine, PIPE_DAYS),
            "A search with a pipe reads at most 7 days.",
        );
    }
    let plan = lowering.search(plan, filter, stages, all);
    // `eased` calls a part `part::N`, which it does not promise: a part of the name
    // of the query's own plan would hide it.
    if lowering.session.has_plan("main") {
        return Err(Refused::Long);
    }
    proof_decl! {
        let ghost when = looked_at(first_filter(filter@), stages@);
        let ghost (named, main, how) = (lowering.session.named(), plan.formal(), lowering.how(when));
        let ghost cut = lowering.session.cuts();
        let ghost by = choose|by: Seq<Named>| #[trigger] given(main, how, by, searching(filter@, stages@));
        assert(apart(start.session.named()));
        assert(lowering.session.alone() =~= Seq::<Text>::empty());
    }
    let r = lowering.session.finish_boxing(plan);
    proof! {
        if r is Ok && r->Ok_0.as_drafted {
            let it = r->Ok_0;
            assert(it.module@.tokenizers == cut);
            if it.unread@.len() == 0 {
                assert(it.module@.once =~= Set::<Text>::empty());
                lemma_answers(it.module@, named, main, how, by, filter@, stages@);
            }
        }
    }
    r
}

/// The filter that a search begins with, where it does, and its stages.
// unproved(library): it walks the parser's tree
fn parts(file: &ast::SourceFile) -> (Option<(reading::Part, ByteSpan)>, Vec<Stage>) {
    let first = file.filter().and_then(|filter| {
        let at = span(filter.syntax());
        filter.expr().map(|expr| (part(expr), at))
    });
    (first, stages(&file.queries().collect::<Vec<_>>()))
}

/// The module of a query that is one filter, whose words the session declares here
/// or has declared already.
#[verus_spec(r =>
    requires
        s.cuts() == Map::<Text, Text>::empty() || declared(s.cuts()),
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& declared(it.module@.tokenizers)
            &&& keeps(it.module@.plans["main"@], query@, runs, Some((of, at)))
        },
)]
fn filtering(
    s: Session<'_>,
    query: &str,
    runs: Runs,
    of: &reading::Part,
    at: ByteSpan,
) -> Result<Lowered, Refused> {
    let mut s = s;
    let mut looked: Vec<Table> = Vec::new();
    tables(of, &mut looked);
    cuts(&mut s);
    searched(s, query, runs, Some((of, at)), &looked)
}

/// The module of a query that is one filter, or none: the events that it finds, and
/// of a search as many as one gives.
#[verus_spec(r =>
    requires
        filter is Some ==> declared(s.cuts()),
        filter matches Some((of, _)) ==> forall|name: Text| #[trigger]
            lists(tables@, name) <==> looks_in(*of, name),
        filter is None ==> tables@.len() == 0,
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& filter is Some ==> declared(it.module@.tokenizers)
            &&& keeps(it.module@.plans["main"@], query@, runs, filter)
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
fn searched(
    s: Session<'_>,
    query: &str,
    runs: Runs,
    filter: Option<(&reading::Part, ByteSpan)>,
    tables: &[Table],
) -> Result<Lowered, Refused> {
    let all = ByteSpan {
        start: 0,
        end: query.len(),
    };
    let shown = Shown {
        names: Vec::new(),
        closed: false,
        before: None,
    };
    let source = events();
    proof_decl! {
        let ghost cut = filter is Some;
        let ghost text = query@;
        let ghost mut hold = |w: World, row: Record| true;
        let ghost mut before = source.formal();
    }
    let mut plan = source.at(s.place(all), s.via());
    proof! {
        lemma_reads_events(before, cut, hold);
        lemma_reads_dressed(plan.formal(), before, cut, hold);
    }
    if let Some((of, at)) = filter {
        let lower = Lower {
            s: &s,
            query,
            each: None,
            shown: &shown,
        };
        let meets = lower.part(of, 0, None);
        proof_decl! {
            let ghost input = plan.formal();
            let ghost narrow = |w: World, row: Record| meaning::holds(asked_of(w, text, row), *of, 0);
            let ghost condition = meets;
            assert forall|w: World, here: Scope| admits(w.module, w.env) && (cut ==> declared(w.module.tokenizers))
                implies #[trigger] true_when(w, condition, here, narrow(w, here.row)) by {
                let q = asked_of(w, text, here.row);
                assert(column::names_of(shown.names@) =~= q.shown);
                assert(lower.fits(q, w, here));
            }
        }
        let filtered = plan.filter(meets);
        proof_decl! { let ghost node = filtered.formal(); }
        plan = filtered.at(s.place(at), s.via());
        proof_decl! {
            let ghost earlier = hold;
            hold = |w: World, row: Record| earlier(w, row) && narrow(w, row);
            assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies (p matches means::Plan::Filter { input: q, condition: c }
                && says_plan(input, *q) && says(condition.formal(), c)) by {}
            lemma_reads_filter(input, node, condition, cut, earlier, narrow, hold);
            lemma_reads_dressed(plan.formal(), node, cut, hold);
        }
    }
    let mut i = 0;
    proof! {
        assert(tables@.take(0) =~= Seq::<Table>::empty());
        lemma_reads_same(plan.formal(), cut, hold, |w: World, row: Record| so_far(w, text, filter, tables@.take(0), row));
        hold = |w: World, row: Record| so_far(w, text, filter, tables@.take(0), row);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            cut == (filter is Some),
            text == query@,
            reads_as(plan.formal(), cut, |w: World, row: Record| so_far(w, text, filter, tables@.take(i as int), row)),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        let table = &tables[i];
        let meets = filled(&s, table);
        proof_decl! {
            let ghost input = plan.formal();
            let ghost condition = meets;
            let ghost earlier = |w: World, row: Record| so_far(w, text, filter, tables@.take(i as int), row);
            let ghost name = tables@[i as int].name@;
            let ghost narrow = |w: World, row: Record| (w.env.references)(name).len() > 0;
            let ghost next = |w: World, row: Record| so_far(w, text, filter, tables@.take(i + 1), row);
        }
        let filtered = plan.filter(meets);
        proof_decl! { let ghost plain = filtered.formal(); }
        let filtered = filtered.from(From::Engine);
        proof_decl! { let ghost node = filtered.formal(); }
        plan = filtered.at(s.place(table.at), s.via());
        proof! {
            assert forall|w: World, here: Scope| admits(w.module, w.env) && (cut ==> declared(w.module.tokenizers))
                implies #[trigger] true_when(w, condition, here, narrow(w, here.row)) by {}
            assert(nodes::is_node(node, "filter"@, seq![("input"@, input), ("where"@, condition.formal()), ("from"@, From::Engine.formal())])) by {
                assert(nodes::is_node(plain, "filter"@, seq![("input"@, input), ("where"@, condition.formal())]));
                assert(seq![("input"@, input), ("where"@, condition.formal())] + seq![("from"@, From::Engine.formal())]
                    =~= seq![("input"@, input), ("where"@, condition.formal()), ("from"@, From::Engine.formal())]);
            }
            assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies (p matches means::Plan::Filter { input: q, condition: c }
                && says_plan(input, *q) && says(condition.formal(), c)) by {
                lemma_filter_from(node, input, condition.formal(), From::Engine.formal(), p);
            }
            assert forall|w: World, row: Record| #[trigger] next(w, row) == (earlier(w, row) && narrow(w, row)) by {
                lemma_so_far(w, text, filter, tables@, i as int, row);
            }
            lemma_reads_filter(input, node, condition, cut, earlier, narrow, next);
            lemma_reads_dressed(plan.formal(), node, cut, next);
        }
        i += 1;
    }
    proof_decl! {
        let ghost full = |w: World, row: Record| finds(w, text, filter, row);
        let ghost held = |w: World, row: Record| so_far(w, text, filter, tables@.take(i as int), row);
        assert forall|w: World, row: Record| #[trigger] held(w, row) == full(w, row) by {
            assert(tables@.take(i as int) =~= tables@);
            lemma_finds(w, text, filter, tables@, row);
        }
        lemma_reads_same(plan.formal(), cut, held, full);
    }
    if matches!(runs, Runs::Search) {
        let rows = Limit::by(From::Default, DEFAULT_ROWS);
        let order = Order(Vec::new());
        proof_decl! {
            let ghost input = plan.formal();
            let ghost ordered = order;
        }
        let first = plan.keep(rows, Keys::None, order);
        proof_decl! { let ghost one = first.formal(); }
        let cut_off = first.past(PastKeep::Cut);
        proof_decl! { let ghost two = cut_off.formal(); }
        let tied = cut_off.ties(KeepTies::Pick);
        proof_decl! { let ghost node = tied.formal(); }
        plan = tied.at(s.place(all), s.via());
        proof! {
            assert(Keys::<Term>::None.of() =~= Seq::<Term>::empty());
            assert(each(Keys::<Term>::None.of())->List_0 =~= Seq::<formal::Json>::empty());
            assert(Keys::<Term>::None.options() =~= Seq::<(Text, formal::Json)>::empty());
            let head = seq![("input"@, input), ("n"@, rows.formal()), ("per"@, each(Keys::<Term>::None.of()))];
            assert(head + Keys::<Term>::None.options() + seq![("order"@, ordered.formal())] =~= seq![
                ("input"@, input),
                ("n"@, nodes::by_whom(formal::Json::Int(DEFAULT_ROWS as int), From::Default)),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, ordered.formal()),
            ]);
            lemma_search_node(input, one, two, node, ordered);
            lemma_search_keeps(input, node, plan.formal(), cut, full);
        }
    }
    proof! {
        if runs is Rule {
            lemma_rule_keeps(plan.formal(), cut, full);
        }
    }
    proof_decl! { let ghost (named, main) = (s.named(), plan.formal()); }
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(main, p) implies keeps(p, text, runs, filter) by {
            assert forall|w: World, at: Scope| admits(w.module, w.env) && (cut ==> declared(w.module.tokenizers))
                implies #[trigger] gives_in(w, p, at, text, runs, filter) by {
                assert(gives(w, p, at, runs, kept(events_read(w), |row: Record| full(w, row))));
                assert((|row: Record| full(w, row)) =~= (|row: Record| finds(w, text, filter, row)));
            }
        }
    }
    let r = s.finish_boxing(plan);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 {
            let it = r->Ok_0;
            let plans = named.push(("main"@, main));
            assert(plans.last() == ("main"@, main));
            assert(member(plans, "main"@) == Some(main));
            assert(module_says(it.module@, plans));
            assert(it.module@.plans.dom().contains("main"@));
            assert(says_plan(main, it.module@.plans["main"@]));
        }
    }
    r
}

verus! {

/// The answer of `opentide_exabeam` for where a query runs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExRuns(Runs);

/// What `opentide_exabeam` reads a text as, for where it runs: `None` where it
/// does not read it.
pub uninterp spec fn tree_of(query: Text, runs: Runs) -> Option<Read>;

/// A filter that is read, lent.
pub open spec fn lent(found: Option<(reading::Part, ByteSpan)>) -> Option<
    (&'static reading::Part, ByteSpan),
> {
    match found {
        Some((of, at)) => Some((&of, at)),
        None => None,
    }
}

/// The filter that a search begins with, as the list of it.
pub open spec fn listed(first: Option<(reading::Part, ByteSpan)>) -> Seq<
    (reading::Part, ByteSpan),
> {
    match first {
        Some(one) => seq![one],
        None => Seq::empty(),
    }
}

/// Whether a plan is one box, "advanced search", asked the whole text of a
/// query, over every event.
pub open spec fn boxes_whole(p: means::Plan, query: Text) -> bool {
    p matches means::Plan::Opaque { call, inputs, rows, sets } && call.name == "advanced search"@
        && call.args == seq![
        means::Argument::Term(None, means::Term::Const(MeansValue::Str(query))),
    ] && call.reads == Depends::Outside && call.repeats == Repeats::Never && call.on_failure is None
        && call.holds is None && inputs.len() == 1 && of_events(inputs[0]) && rows == BoxRows::Any
        && sets is None
}

/// What the module of a query that is read has to be.
pub open spec fn answers(m: means::Module, query: Text, runs: Runs, read: Read) -> bool {
    m.plans.dom().contains("main"@) && match read.shape {
        Shape::Alone(found) => (found is Some ==> declared(m.tokenizers)) && keeps(
            m.plans["main"@],
            query,
            runs,
            lent(found),
        ),
        Shape::More(first, stages) => match runs {
            Runs::Rule => boxes_whole(m.plans["main"@], query),
            Runs::Search => answers_search(m, query, listed(first), stages@),
        },
    }
}

/// The contract of a rule's filter has one answer: two plans that both keep it
/// give the same table in every run. A contract that a wrong plan also meets would
/// not show that. A search has no one answer: which events it returns of more than
/// its limit is open.
proof fn lemma_one_answer(
    query: Text,
    filter: Option<(&reading::Part, ByteSpan)>,
    one: means::Plan,
    other: means::Plan,
    w: World,
    at: Scope,
)
    requires
        keeps(one, query, Runs::Rule, filter),
        keeps(other, query, Runs::Rule, filter),
        admits(w.module, w.env),
        filter is Some ==> declared(w.module.tokenizers),
    ensures
        table(w, one, at) == table(w, other, at),
{
    assert(gives_in(w, one, at, query, Runs::Rule, filter));
    assert(gives_in(w, other, at, query, Runs::Rule, filter));
}

/// The same of the box of a rule that is more than a filter: one plan alone keeps
/// it.
proof fn lemma_one_box(query: Text, one: means::Plan, other: means::Plan)
    requires
        boxes_whole(one, query),
        boxes_whole(other, query),
    ensures
        one == other,
{
    assert(one->Opaque_inputs =~= other->Opaque_inputs) by {
        assert(one->Opaque_inputs[0] == other->Opaque_inputs[0]);
    }
}

/// What a filter is asked of where a module reads a row of the events: a filter
/// that is the whole query has no `FOREACH` around it and no statement before it.
pub open spec fn asked_of(w: World, query: Text, row: Record) -> Asked {
    Asked { env: w.env, query, row, each: None, shown: Seq::empty(), closed: false, before: None }
}

/// Whether a query that is this filter finds a row; with none, as an empty
/// search, every event is found.
pub open spec fn finds(
    w: World,
    query: Text,
    filter: Option<(&reading::Part, ByteSpan)>,
    row: Record,
) -> bool {
    match filter {
        Some((of, _)) => meaning::finds(asked_of(w, query, row), *of),
        None => true,
    }
}

/// The events that a run reads: those of its window, by their time. Reading them
/// never stops.
pub open spec fn events_read(w: World) -> Rows {
    opentide_semantics::nodes::source(
        w.run.events,
        seq!["events"@],
        Clock::Time,
        opentide_semantics::meaning::time_or_missing(w.run.start),
        opentide_semantics::meaning::time_or_missing(w.run.end),
        w.run.edges,
    )
}

/// What a plan gives of the events that are found: a rule all of them, in their
/// order; a search the first of them in an order that nothing gives, and no more
/// than the 3000 that one returns.
pub open spec fn gives(w: World, p: means::Plan, at: Scope, runs: Runs, found: Rows) -> bool {
    table(w, p, at) matches Ok(out) && match runs {
        Runs::Rule => out == found,
        Runs::Search => exists|order: Seq<int>| #[trigger]
            is_order(order, found.len()) && out == first_in(found, order, 3000),
    }
}

/// The same of the events that a query finds.
pub open spec fn gives_in(
    w: World,
    p: means::Plan,
    at: Scope,
    query: Text,
    runs: Runs,
    filter: Option<(&reading::Part, ByteSpan)>,
) -> bool {
    gives(w, p, at, runs, kept(events_read(w), |row: Record| finds(w, query, filter, row)))
}

/// Whether a plan gives, in every run, what `runs` gives of the events that a
/// query's filter finds. A filter is lowered with the three tokenizers.
pub open spec fn keeps(
    p: means::Plan,
    query: Text,
    runs: Runs,
    filter: Option<(&reading::Part, ByteSpan)>,
) -> bool {
    forall|w: World, at: Scope|
        admits(w.module, w.env) && (filter is Some ==> declared(w.module.tokenizers))
            ==> #[trigger] gives_in(w, p, at, query, runs, filter)
}

/// A source of the events.
pub open spec fn of_events(p: means::Plan) -> bool {
    p matches means::Plan::Source { names, clock, window } && names == seq!["events"@] && clock
        == means::Choice::Set(Clock::Time) && window is Run
}

/// Whether a written plan gives the events that are so, `cut` saying that it
/// needs the tokenizers.
spec fn reads_as(j: formal::Json, cut: bool, hold: spec_fn(World, Record) -> bool) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(j, p), table(w, p, at)]
        says_plan(j, p) && admits(w.module, w.env) && (cut ==> declared(w.module.tokenizers))
            ==> table(w, p, at) == Ok::<Rows, Stop>(
            kept(events_read(w), |row: Record| hold(w, row)),
        )
}

/// What holds of a row after the filter and these tables.
spec fn so_far(
    w: World,
    query: Text,
    filter: Option<(&reading::Part, ByteSpan)>,
    tables: Seq<Table>,
    row: Record,
) -> bool {
    &&& filter matches Some((of, _)) ==> meaning::holds(asked_of(w, query, row), *of, 0)
    &&& forall|k: int|
        0 <= k < tables.len() ==> (w.env.references)((#[trigger] tables[k]).name@).len() > 0
}

/// One table more asks that it has a row.
proof fn lemma_so_far(
    w: World,
    query: Text,
    filter: Option<(&reading::Part, ByteSpan)>,
    tables: Seq<Table>,
    i: int,
    row: Record,
)
    requires
        0 <= i < tables.len(),
    ensures
        so_far(w, query, filter, tables.take(i + 1), row) == (so_far(
            w,
            query,
            filter,
            tables.take(i),
            row,
        ) && (w.env.references)(tables[i].name@).len() > 0),
{
    let (fewer, more) = (tables.take(i), tables.take(i + 1));
    assert(more[i] == tables[i]);
    assert forall|k: int| 0 <= k < i implies #[trigger] fewer[k] == more[k] by {}
    if so_far(w, query, filter, more, row) {
        assert forall|k: int| 0 <= k < fewer.len() implies (w.env.references)(
            (#[trigger] fewer[k]).name@,
        ).len() > 0 by {
            assert(fewer[k] == more[k]);
        }
    }
    if so_far(w, query, filter, fewer, row) && (w.env.references)(tables[i].name@).len() > 0 {
        assert forall|k: int| 0 <= k < more.len() implies (w.env.references)(
            (#[trigger] more[k]).name@,
        ).len() > 0 by {
            if k < i {
                assert(fewer[k] == more[k]);
            }
        }
    }
}

/// The filter and every table that it looks in are what finding asks.
proof fn lemma_finds(
    w: World,
    query: Text,
    filter: Option<(&reading::Part, ByteSpan)>,
    tables: Seq<Table>,
    row: Record,
)
    requires
        filter matches Some((of, _)) ==> forall|name: Text| #[trigger]
            lists(tables, name) <==> looks_in(*of, name),
        filter is None ==> tables.len() == 0,
    ensures
        so_far(w, query, filter, tables, row) == finds(w, query, filter, row),
{
    if let Some((of, _)) = filter {
        if so_far(w, query, filter, tables, row) {
            assert forall|name: Text| #[trigger] looks_in(*of, name) implies (w.env.references)(
                name,
            ).len() > 0 by {
                assert(lists(tables, name));
                let k = choose|k: int|
                    0 <= k < tables.len() && (#[trigger] tables[k]).name@ == name;
                assert((w.env.references)(tables[k].name@).len() > 0);
            }
        }
        if finds(w, query, filter, row) {
            assert forall|k: int| 0 <= k < tables.len() implies (w.env.references)(
                (#[trigger] tables[k]).name@,
            ).len() > 0 by {
                assert(lists(tables, tables[k].name@));
                assert(looks_in(*of, tables[k].name@));
            }
        }
    }
}

/// The source gives the events that are read.
proof fn lemma_reads_events(j: formal::Json, cut: bool, hold: spec_fn(World, Record) -> bool)
    requires
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> of_events(p),
        forall|w: World, row: Record| #[trigger] hold(w, row),
    ensures
        reads_as(j, cut, hold),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(j, p), table(w, p, at)]
        says_plan(j, p) && admits(w.module, w.env) && (cut ==> declared(
            w.module.tokenizers,
        )) implies table(w, p, at) == Ok::<Rows, Stop>(
        kept(events_read(w), |row: Record| hold(w, row)),
    ) by {
        source_is(w, p, at);
        reveal(reached);
        let all = |row: Record| hold(w, row);
        assert forall|row: Record| #[trigger] all(row) by {
            assert(hold(w, row));
        }
        lemma_kept_all(events_read(w), all);
    }
}

/// Where a plan is says nothing of what it gives.
proof fn lemma_reads_dressed(
    r: formal::Json,
    j: formal::Json,
    cut: bool,
    hold: spec_fn(World, Record) -> bool,
)
    requires
        dressed(r, j),
        reads_as(j, cut, hold),
    ensures
        reads_as(r, cut, hold),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(r, p), table(w, p, at)]
        says_plan(r, p) && admits(w.module, w.env) && (cut ==> declared(
            w.module.tokenizers,
        )) implies table(w, p, at) == Ok::<Rows, Stop>(
        kept(events_read(w), |row: Record| hold(w, row)),
    ) by {
        lemma_dressed_plan(r, j, p);
    }
}

/// What holds the same of every row keeps the same rows.
proof fn lemma_reads_same(
    j: formal::Json,
    cut: bool,
    one: spec_fn(World, Record) -> bool,
    other: spec_fn(World, Record) -> bool,
)
    requires
        reads_as(j, cut, one),
        forall|w: World, row: Record| #[trigger] one(w, row) == other(w, row),
    ensures
        reads_as(j, cut, other),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(j, p), table(w, p, at)]
        says_plan(j, p) && admits(w.module, w.env) && (cut ==> declared(
            w.module.tokenizers,
        )) implies table(w, p, at) == Ok::<Rows, Stop>(
        kept(events_read(w), |row: Record| other(w, row)),
    ) by {
        let (a, b) = (|row: Record| one(w, row), |row: Record| other(w, row));
        assert forall|row: Record| #[trigger] a(row) == b(row) by {
            assert(one(w, row) == other(w, row));
        }
        assert(a =~= b);
    }
}

/// A filter keeps, of what its input does, the rows that its predicate is true
/// of.
proof fn lemma_reads_filter(
    input: formal::Json,
    node: formal::Json,
    meets: Predicate,
    cut: bool,
    earlier: spec_fn(World, Record) -> bool,
    narrow: spec_fn(World, Record) -> bool,
    next: spec_fn(World, Record) -> bool,
)
    requires
        reads_as(input, cut, earlier),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> (p matches means::Plan::Filter { input: q, condition }
                && says_plan(input, *q) && says(meets.formal(), condition)),
        forall|w: World, here: Scope|
            admits(w.module, w.env) && (cut ==> declared(w.module.tokenizers))
                ==> #[trigger] true_when(w, meets, here, narrow(w, here.row)),
        forall|w: World, row: Record| #[trigger]
            next(w, row) == (earlier(w, row) && narrow(w, row)),
    ensures
        reads_as(node, cut, next),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(node, p), table(w, p, at)]
        says_plan(node, p) && admits(w.module, w.env) && (cut ==> declared(
            w.module.tokenizers,
        )) implies table(w, p, at) == Ok::<Rows, Stop>(
        kept(events_read(w), |row: Record| next(w, row)),
    ) by {
        let of_row = |row: Record| narrow(w, row);
        let condition = p->Filter_condition;
        assert forall|here: Scope| #[trigger] tells(w, condition, here, of_row(here.row)) by {
            assert(true_when(w, meets, here, narrow(w, here.row)));
        }
        lemma_filter_tells(w, p, at, of_row);
        let below = *p->Filter_input;
        let before = |row: Record| earlier(w, row);
        assert(table(w, below, at.part(0)) == Ok::<Rows, Stop>(kept(events_read(w), before)));
        lemma_kept_twice(events_read(w), before, of_row);
        let both = |row: Record| before(row) && of_row(row);
        let after = |row: Record| next(w, row);
        assert forall|row: Record| #[trigger] both(row) == after(row) by {
            assert(next(w, row) == (earlier(w, row) && narrow(w, row)));
        }
        assert(both =~= after);
    }
}

/// The limit of a search is a `keep` node with no `per` and no order.
proof fn lemma_search_node(
    input: formal::Json,
    one: formal::Json,
    two: formal::Json,
    node: formal::Json,
    order: Order,
)
    requires
        order.0@.len() == 0,
        nodes::is_node(
            one,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, nodes::by_whom(formal::Json::Int(DEFAULT_ROWS as int), From::Default)),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
        nodes::adds(one, two, seq![("past"@, PastKeep::Cut.formal())]),
        nodes::adds(two, node, seq![("ties"@, KeepTies::Pick.formal())]),
    ensures
        nodes::is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, nodes::by_whom(formal::Json::Int(DEFAULT_ROWS as int), From::Default)),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, formal::Json::List(Seq::empty())),
                ("past"@, PastKeep::Cut.formal()),
                ("ties"@, KeepTies::Pick.formal()),
            ],
        ),
{
    assert(order.formal()->List_0 =~= Seq::<formal::Json>::empty());
    let first = seq![
        ("input"@, input),
        ("n"@, nodes::by_whom(formal::Json::Int(DEFAULT_ROWS as int), From::Default)),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, formal::Json::List(Seq::empty())),
    ];
    let past = seq![("past"@, PastKeep::Cut.formal())];
    let ties = seq![("ties"@, KeepTies::Pick.formal())];
    assert(nodes::is_node(two, "keep"@, first + past));
    assert(nodes::is_node(node, "keep"@, first + past + ties));
    assert(first + past + ties =~= seq![
        ("input"@, input),
        ("n"@, nodes::by_whom(formal::Json::Int(DEFAULT_ROWS as int), From::Default)),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, formal::Json::List(Seq::empty())),
        ("past"@, PastKeep::Cut.formal()),
        ("ties"@, KeepTies::Pick.formal()),
    ]);
}

/// A search gives no more of the events than one returns.
proof fn lemma_search_keeps(
    input: formal::Json,
    node: formal::Json,
    r: formal::Json,
    cut: bool,
    hold: spec_fn(World, Record) -> bool,
)
    requires
        reads_as(input, cut, hold),
        dressed(r, node),
        nodes::is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, nodes::by_whom(formal::Json::Int(DEFAULT_ROWS as int), From::Default)),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, formal::Json::List(Seq::empty())),
                ("past"@, PastKeep::Cut.formal()),
                ("ties"@, KeepTies::Pick.formal()),
            ],
        ),
    ensures
        forall|p: means::Plan, w: World, at: Scope|
            #![trigger says_plan(r, p), table(w, p, at)]
            says_plan(r, p) && admits(w.module, w.env) && (cut ==> declared(w.module.tokenizers))
                ==> gives(w, p, at, Runs::Search, kept(events_read(w), |row: Record| hold(w, row))),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(r, p), table(w, p, at)]
        says_plan(r, p) && admits(w.module, w.env) && (cut ==> declared(
            w.module.tokenizers,
        )) implies gives(
        w,
        p,
        at,
        Runs::Search,
        kept(events_read(w), |row: Record| hold(w, row)),
    ) by {
        lemma_dressed_plan(r, node, p);
        lemma_keep_first(
            node,
            input,
            DEFAULT_ROWS,
            From::Default,
            PastKeep::Cut,
            KeepTies::Pick,
            p,
        );
        lemma_keep_first_tells(w, p, at);
        let below = *p->Keep_input;
        let found = kept(events_read(w), |row: Record| hold(w, row));
        assert(table(w, below, at.part(0)) == Ok::<Rows, Stop>(found));
        let order = choose|order: Seq<int>| #[trigger]
            is_order(order, found.len()) && table(w, p, at)->Ok_0 == first_in(
                found,
                order,
                DEFAULT_ROWS as nat,
            );
        assert(is_order(order, found.len()));
    }
}

/// A rule gives all of them.
proof fn lemma_rule_keeps(j: formal::Json, cut: bool, hold: spec_fn(World, Record) -> bool)
    requires
        reads_as(j, cut, hold),
    ensures
        forall|p: means::Plan, w: World, at: Scope|
            #![trigger says_plan(j, p), table(w, p, at)]
            says_plan(j, p) && admits(w.module, w.env) && (cut ==> declared(w.module.tokenizers))
                ==> gives(w, p, at, Runs::Rule, kept(events_read(w), |row: Record| hold(w, row))),
{
}

/// The source of the events is read as one, with its clock said.
proof fn lemma_events(before: formal::Json, r: formal::Json, name: Text, p: means::Plan)
    requires
        name == "events"@,
        nodes::is_node(before, "source"@, seq![("name"@, formal::Json::Str(name))]),
        nodes::adds(before, r, seq![("clock"@, Clock::Time.formal())]),
        says_plan(r, p),
    ensures
        of_events(p),
{
    reveal_strlit("node");
    reveal_strlit("name");
    reveal_strlit("clock");
    reveal_strlit("window");
    reveal_strlit("events");
    let members = seq![("name"@, formal::Json::Str(name))] + seq![("clock"@, Clock::Time.formal())];
    assert(nodes::is_node(r, "source"@, members));
    let all = seq![("node"@, formal::Json::Str("source"@))] + members;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_absent(all);
    assert(get(r, "node"@) == member(all, "node"@));
    assert(get(r, "name"@) == member(all, "name"@));
    assert(get(r, "clock"@) == member(all, "clock"@));
    assert(get(r, "window"@) == member(all, "window"@));
    nodes::lemma_source_says(r, p);
    nodes::lemma_set::<Clock>(Clock::Time, p->Source_clock);
}

} // verus!
/// The filter of a query that is nothing but one.
// unproved(library): it walks the parser's tree
fn alone(file: &ast::SourceFile) -> Option<ast::Filter> {
    let mut queries = file.queries();
    match (file.filter(), queries.next(), queries.next()) {
        (filter, None, _) => filter,
        (None, Some(Query::Statement(statement)), None) => {
            let mut parts = statement.parts();
            match (parts.next(), parts.next()) {
                (Some(Part::Filter(filter)), None) => Some(filter),
                _ => None,
            }
        }
        _ => None,
    }
}

#[verus_verify]
impl Lowering<'_> {
    #[verus_spec(r =>
        ensures
            dressed(r.formal(), plan.formal()),
    )]
    fn placed_plan(&self, plan: Plan, at: ByteSpan) -> Plan {
        plan.at(self.session.place(at), self.session.via())
    }

    /// A rule's query that is more than a filter, which no rule's is: the advanced
    /// form is search's.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> boxes_whole(p, self.query@),
    )]
    fn advanced_rule(&self) -> Plan {
        let all = ByteSpan {
            start: 0,
            end: self.query.len(),
        };
        let source = events();
        proof_decl! { let ghost plain = source.formal(); }
        let plan = self.placed_plan(source, all);
        let written = Term::text(self.query);
        let of = Boxed::new(
            "advanced search",
            Why::Unsupported,
            vec![Argument::Of(written)],
        );
        let inputs = vec![plan];
        proof_decl! { let ghost (call, below, read) = (of, inputs@, written); }
        let boxed = Plan::boxed(of, inputs, BoxRows::Any);
        proof_decl! { let ghost node = boxed.formal(); }
        let r = self.placed_plan(boxed, all);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies boxes_whole(p, self.query@) by {
                lemma_placed_box_says(call, each(below), BoxRows::Any.formal(), None, node, r.formal(), r.formal(), p);
                BoxRows::Any.lemma_reads();
                let said = p->Opaque_call;
                assert(argument_says(call.args@[0], said.args[0]));
                assert(said.args =~= seq![
                    means::Argument::Term(None, means::Term::Const(MeansValue::Str(self.query@))),
                ]);
                let input = p->Opaque_inputs[0];
                assert(each(below)->List_0[0] == below[0].formal());
                assert(says_plan(below[0].formal(), input));
                lemma_dressed_plan(below[0].formal(), plain, input);
            }
        }
        r
    }

    /// What a query that looks in a context table may read.
    #[verus_spec(
        ensures
            final(self).session.named() == old(self).session.named(),
            final(self).session.alone() == old(self).session.alone(),
            final(self).session.cuts() == old(self).session.cuts(),
            final(self).session.call() == old(self).session.call(),
            final(self).query == old(self).query,
            final(self).each == old(self).each,
            final(self).shown == old(self).shown,
            final(self).tables == old(self).tables,
            final(self).order == old(self).order,
            final(self).named == old(self).named,
            final(self).limited == old(self).limited,
    )]
    fn table_bounds(&mut self) {
        if self.tables.is_empty() {
            return;
        }
        self.session.bound(
            "exabeam:context_rows",
            Limit::by(From::Engine, TABLE_ROWS),
            "A context table of more rows cannot be used.",
        );
        self.session.bound(
            "exabeam:context_days",
            Limit::by(From::Engine, TABLE_DAYS),
            "A context table lookup reads at most 90 days.",
        );
    }
}

/// What the tree says it has of filters and stages, in its order: what the
/// session is told before anything is made of it.
// unproved(library): it walks the parser's tree
fn said_of(root: &SyntaxNode) -> Vec<Said> {
    let mut said = Vec::new();
    for node in root.descendants() {
        let at = span(&node);
        if let Some(expr) = ast::Filter::cast(node.clone()).and_then(|filter| filter.expr()) {
            said.push(Said::Filter(part(expr)));
        }
        let stage = match Part::cast(node.clone()) {
            // A filter inside a clause is the clause's.
            Some(Part::Filter(_)) => node
                .parent()
                .is_some_and(|p| Part::cast(p.clone()).is_none()),
            Some(_) => true,
            None => matches!(Query::cast(node.clone()), Some(Query::ForeachStatement(_))),
        };
        if stage {
            said.push(Said::Stage(at));
        }
    }
    said
}

/// Tells the session of every connective in a filter.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
        final(s).alone() == old(s).alone(),
        final(s).cuts() == old(s).cuts(),
    decreases *of,
)]
fn connectives(s: &mut Session<'_>, of: &reading::Part) {
    match &of.says {
        Says::Or(parts) => {
            proof! {
                assert(is_smaller_than_lexicographic((*parts,), (of.says,)));
                assert(is_smaller_than_lexicographic((of.says,), (*of,)));
            }
            let mut places: Vec<ByteSpan> = Vec::with_capacity(parts.len());
            #[cfg_attr(verus_keep_ghost, verus_spec())]
            for one in parts {
                places.push(s.place(one.at));
            }
            let at = s.place(of.at);
            s.connective(at, Connective::Any, &places);
            proof_decl! { let ghost (named, once, cut) = (s.named(), s.alone(), s.cuts()); }
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    s.named() == named,
                    s.alone() == once,
                    s.cuts() == cut,
                    iter.seq() == parts@.map_values(|below: reading::Part| &below),
                    is_smaller_than_lexicographic((*parts,), (*of,)),
            ))]
            for below in parts {
                proof! {
                    lemma_part(*parts, iter.index() as int);
                    assert(*below == parts@[iter.index() as int]);
                }
                connectives(s, below);
            }
        }
        Says::And(links) => {
            proof! {
                assert(is_smaller_than_lexicographic((*links,), (of.says,)));
                assert(is_smaller_than_lexicographic((of.says,), (*of,)));
            }
            let mut places: Vec<ByteSpan> = Vec::with_capacity(links.len());
            #[cfg_attr(verus_keep_ghost, verus_spec())]
            for one in links {
                places.push(s.place(one.part.at));
            }
            let at = s.place(of.at);
            s.connective(at, Connective::All, &places);
            proof_decl! { let ghost (named, once, cut) = (s.named(), s.alone(), s.cuts()); }
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    s.named() == named,
                    s.alone() == once,
                    s.cuts() == cut,
                    iter.seq() == links@.map_values(|link: reading::Link| &link),
                    is_smaller_than_lexicographic((*links,), (*of,)),
            ))]
            for link in links {
                proof! {
                    lemma_link(*links, iter.index() as int);
                    assert(*link == links@[iter.index() as int]);
                }
                connectives(s, &link.part);
            }
        }
        Says::Not(below) => {
            let places = vec![s.place(below.at)];
            let at = s.place(of.at);
            s.connective(at, Connective::Not, &places);
            connectives(s, below);
        }
        _ => {}
    }
}

verus! {

/// A part of a list is within it.
proof fn lemma_part(of: Vec<reading::Part>, i: int)
    requires
        0 <= i < of@.len(),
    ensures
        is_smaller_than_lexicographic((of@[i],), (of,)),
{
}

/// So is the part of a link.
proof fn lemma_link(of: Vec<reading::Link>, i: int)
    requires
        0 <= i < of@.len(),
    ensures
        is_smaller_than_lexicographic((of@[i].part,), (of,)),
{
    assert(is_smaller_than_lexicographic((of@[i],), (of,)));
    assert(is_smaller_than_lexicographic((of@[i].part,), (of@[i],)));
}

} // verus!
#[cfg(test)]
mod tests {
    use serde_json::Value;

    use super::*;

    /// The module of a search, as it is written.
    pub(super) fn module(query: &str) -> Value {
        let done = lower(query, Runs::Search).unwrap();
        assert!(done.gave_up.is_none(), "{query}");
        serde_json::from_str(&done.module.write()).unwrap()
    }

    /// Every object in a module that has this text under this name.
    pub(super) fn having(of: &Value, name: &str, text: &str) -> Vec<Value> {
        let mut out = match of.get(name) {
            Some(Value::String(found)) if found == text => vec![of.clone()],
            _ => Vec::new(),
        };
        let parts: Vec<&Value> = match of {
            Value::Object(members) => members.values().collect(),
            Value::Array(items) => items.iter().collect(),
            _ => Vec::new(),
        };
        out.extend(parts.into_iter().flat_map(|part| having(part, name, text)));
        out
    }

    /// A person reads which field the rows may not have, each once, and no open value.
    #[test]
    fn the_notes_name_each_field_that_groups_leave_out() {
        let query = "SELECT user, COUNT(*) AS n GROUP-BY user | SELECT Host, dest_host";
        let notes = crate::explain::notes(lower(query, Runs::Search).unwrap().module.json());
        let asked: Vec<_> = notes
            .closed
            .iter()
            .filter(|one| !one.conversion)
            .map(|one| (one.name.as_str(), one.why.as_str()))
            .collect();
        assert_eq!(
            asked,
            [("field host", "closed"), ("field dest_host", "closed")]
        );
        assert!(
            notes
                .open
                .iter()
                .all(|one| !one.id.contains("not_selected"))
        );
    }

    /// No stage that nobody can compute fails the search, nor does a column that
    /// nobody can name.
    #[test]
    fn a_box_of_a_stage_or_of_a_name_does_not_stop_the_search() {
        for (query, name) in [
            ("SELECT user FROM nowhere", "FROM"),
            ("SELECT COUNT(*), MAX(bytes_in)", "column name"),
            (r#"SELECT RGX_EXTRACT(user, "a")"#, "column name"),
            ("SELECT user, COUNT(*) AS user GROUP-BY user", "SELECT"),
            ("SELECT COUNT(*) AS user GROUP-BY user", "GROUP-BY"),
            ("SELECT DISTINCT *", "DISTINCT"),
            ("FOREACH user [ SELECT user ]", "FOREACH"),
            ("SELECT user LIMIT 99999999999", "statement"),
        ] {
            let boxes = having(&module(query), "box", name);
            assert_eq!(boxes.len(), 1, "{query}");
            assert_eq!(boxes[0]["on_failure"], "missing", "{query}");
        }
    }

    /// A box of a form that no page gives a meaning is asked the text of the form:
    /// what Exabeam answers for it is what comes of the rows.
    #[test]
    fn a_box_of_a_form_that_has_no_meaning_is_asked_its_text() {
        for (query, name, form) in [
            ("SELECT user FROM nowhere", "FROM", "FROM nowhere"),
            ("SELECT DISTINCT *", "DISTINCT", "SELECT DISTINCT *"),
            (
                "SELECT COUNT(*) AS user GROUP-BY user",
                "GROUP-BY",
                "SELECT COUNT(*) AS user GROUP-BY user",
            ),
            (
                "FOREACH user [ SELECT user ]",
                "FOREACH",
                "FOREACH user [ SELECT user ]",
            ),
        ] {
            let boxes = having(&module(query), "box", name);
            assert_eq!(boxes[0]["args"][0]["const"], form, "{query}");
        }
    }

    /// How many times a module writes a node of a kind.
    fn nodes_of(query: &str, runs: Runs, kind: &str) -> usize {
        let done = lower(query, runs).unwrap();
        assert!(done.gave_up.is_none(), "{query}");
        done.module
            .write()
            .matches(&format!(r#""node":"{kind}""#))
            .count()
    }

    /// The session is told of every connective, so a plan that has none of a query's
    /// is not taken for it.
    #[test]
    fn a_plan_without_the_connectives_is_no_module_of_the_query() {
        for (query, lost) in [
            (r#"user:"a" OR host:"b""#, true),
            (r#"user:"a" AND host:"b""#, true),
            (r#"NOT user:"a""#, true),
            (r#"user:"a""#, false),
        ] {
            let tree = syntax_tree(query).unwrap();
            let mut told = Lowering {
                session: Session::new(profile().unwrap(), query),
                query,
                each: None,
                shown: Shown::default(),
                tables: Vec::new(),
                order: None,
                named: None,
                limited: false,
            };
            tell(&mut told.session, &said_of(&tree));
            let all = ByteSpan::new(0, query.len());
            let none = crate::form::Predicate::literal(crate::words::Truth::False);
            let plan = told.placed_plan(events().filter(none), all);
            let done = told.session.finish_boxing(plan).unwrap();
            assert_eq!(done.gave_up.is_some(), lost, "{query}");
        }
    }

    /// The events, the filter, and for a search the limit of what it returns.
    #[test]
    fn a_query_of_one_filter_reads_filters_and_limits() {
        for (query, filters) in [("", 0), (r#"user:"admin""#, 1)] {
            assert_eq!(nodes_of(query, Runs::Search, "keep"), 1, "{query}");
            assert_eq!(nodes_of(query, Runs::Search, "filter"), filters, "{query}");
        }
        assert_eq!(nodes_of(r#"user:"admin""#, Runs::Rule, "keep"), 0);
    }
}
