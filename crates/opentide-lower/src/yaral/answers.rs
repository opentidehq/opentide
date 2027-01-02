//! What the module of a whole text says: of one rule, that its `main` is the plan that
//! `query::assemble` makes of the rule, from a lowering that had read nothing.
//!
//! What a text is read as is the reader's ([`file_of`]), and so is the profile's data
//! ([`the_profile`]): both are uninterpreted. That the data is what the meaning names is a premise
//! of the theorem (`fits::rows_hold`), which a test of the profile checks.
//!
//! [`lemma_rule_answers`] goes from the module of a text with one rule to the rows that the meaning
//! allows, where nothing of the text was too large for the module. Of a search it is said that
//! `main` is the plan of its last part, from a lowering that had read nothing of that part and
//! knows the names of the stages before it. What the other plans of the module are, one for each
//! stage, is not said, and no theorem goes on from there: those of the joins and groups are of
//! rules.
//!
//! What the theorem asks of the lowering and its plan ([`rule_is_fed`]) is proved of the rules of one
//! event that `lone_met::lemma_lone_met` speaks of, and of no other yet.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use opentide_yaral::reading::{File, Query, Search, Window as Matched};
use vstd::prelude::*;

use super::allowed::rows_allowed;
use super::fits::rows_hold;
use super::lines::are_lines;
use super::meaning::stages::events::Ctx as Pages;
use super::plans::named_twice;
use super::query::{assembled, says_nothing};
use super::returned::{
    fails_below, is_ordinary_rule, lemma_returned, reads_as, source_feeds, takes_none,
};
use super::shape::is_a_box;
use super::started::{is_new, names_read};
use super::zeroed::{values_typed, zeros_typed};
use super::{Lowering, is_whole_box};
use crate::made::nodes::lemma_box_is;
use crate::made::{dressed, lemma_dressed_plan, module_says, says_plan};
use crate::profile::Profile;

verus! {

/// What the reader reads in a text, and nothing where the text does not parse.
pub uninterp spec fn file_of(query: Text) -> Option<File>;

/// The profile, and nothing where its text does not read.
pub uninterp spec fn the_profile() -> Option<Profile>;

/// Whether a text has nothing to ask: no rule and no search, or an empty one.
pub closed spec fn asks_nothing(file: File) -> bool {
    is_blank(file)
}

/// What [`asks_nothing`] says, for the proofs here.
pub(super) open spec fn is_blank(file: File) -> bool {
    match file.search {
        None => file.rules@.len() == 0 || file.rules@.len() == 1 && says_nothing(file.rules@[0]),
        Some(search) => file.rules@.len() == 0 && !named_twice(names_of(search.stages@))
            && says_nothing(search.query),
    }
}

/// The two are one.
pub(super) proof fn lemma_blank(file: File)
    ensures
        asks_nothing(file) == is_blank(file),
{
}

/// The names of the stages of a search.
pub open spec fn names_of(stages: Seq<(String, Query)>) -> Seq<String> {
    stages.map_values(|stage: (String, Query)| stage.0)
}

/// Whether a lowering has read nothing of its query.
pub(super) open spec fn has_read_nothing(l: Lowering) -> bool {
    &&& l.quantified is None
    &&& l.inputs@.len() == 0
    &&& l.placeholders.entries().len() == 0
    &&& l.defined.entries().len() == 0
    &&& l.matched@.len() == 0
    &&& l.setup@.len() == 0
    &&& l.counts@.len() == 0
    &&& l.aggregating is None
    &&& !l.rows
    &&& !l.staged
    &&& forall|v: Text| !#[trigger] l.outcomes.has(v)
    &&& forall|v: Text| !#[trigger] l.keys.has(v)
}

/// Whether a lowering is the one that a rule is lowered from: of this text and profile, with no
/// stage before it.
pub(super) open spec fn begins_rule(l: Lowering, source: Text) -> bool {
    &&& has_read_nothing(l)
    &&& !l.search
    &&& the_profile() == Some(*l.profile)
    &&& l.session.source() == source
    &&& l.session.large().len() == 0
    &&& forall|name: Text| (#[trigger] l.stages.at(name)) is None
}

/// Whether a name is one of some stages'.
pub(super) open spec fn is_stage_of(stages: Seq<(String, Query)>, name: Text) -> bool {
    exists|k: int| 0 <= k < stages.len() && (#[trigger] stages[k]).0@ == name
}

/// Whether a lowering is the one that the last part of a search is lowered from: it knows each
/// stage before it, and no other.
pub(super) open spec fn begins_search(l: Lowering, stages: Seq<(String, Query)>) -> bool {
    &&& forall|name: Text| (#[trigger] l.stages.at(name) is Some) == is_stage_of(stages, name)
    &&& has_read_nothing(l)
    &&& l.search
    &&& the_profile() == Some(*l.profile)
}

/// Whether a plan is what `assemble` makes of a rule of a text, where it is no box. `large` is
/// where something of the text was too large.
pub(super) open spec fn made_of_rule<'a, 's>(
    j: formal::Json,
    source: Text,
    rule: Query,
    large: Seq<ByteSpan>,
) -> bool {
    exists|before: Lowering<'a, 's>, end: Lowering<'a, 's>|
        begins_rule(before, source) && end.session.large() == large && #[trigger] assembled(
            before,
            end,
            j,
            rule,
        )
}

/// The same of the last part of a search.
pub(super) open spec fn made_of_search<'a, 's>(
    j: formal::Json,
    search: Search,
    large: Seq<ByteSpan>,
) -> bool {
    exists|before: Lowering<'a, 's>, end: Lowering<'a, 's>|
        begins_search(before, search.stages@) && end.session.large() == large
            && #[trigger] assembled(before, end, j, search.query)
}

/// Whether a plan is the one of a text: of its rule, of its search, or the box of the text where
/// the text has more than one of these, or a search has two stages of one name.
pub(super) open spec fn is_main_of(
    j: formal::Json,
    source: Text,
    file: File,
    large: Seq<ByteSpan>,
) -> bool {
    match file.search {
        None if file.rules@.len() == 1 => is_a_box(j) || made_of_rule(
            j,
            source,
            file.rules@[0],
            large,
        ),
        Some(search) if file.rules@.len() == 0 => if named_twice(names_of(search.stages@)) {
            is_whole_box(j, "yaral.stage"@, "two stages of one name"@)
        } else {
            is_a_box(j) || made_of_search(j, search, large)
        },
        _ => is_whole_box(j, "yaral"@, source),
    }
}

/// Whether the plan `main` of a module is the one of a text, of which something was too large
/// at each of `large`.
pub closed spec fn answers_file(
    m: means::Module,
    source: Text,
    file: File,
    large: Seq<ByteSpan>,
) -> bool {
    &&& m.plans.dom().contains("main"@)
    &&& exists|j: formal::Json| #[trigger]
        says_plan(j, m.plans["main"@]) && is_main_of(j, source, file, large)
}

/// The module of a session says its `main`.
pub(super) proof fn lemma_main_says(
    m: means::Module,
    plans: Seq<(Text, formal::Json)>,
    main: formal::Json,
    source: Text,
    file: File,
    large: Seq<ByteSpan>,
)
    requires
        module_says(m, plans.push(("main"@, main))),
        is_main_of(main, source, file, large),
    ensures
        answers_file(m, source, file, large),
{
    let all = plans.push(("main"@, main));
    assert(all.last() == ("main"@, main));
    assert(member(all, "main"@) == Some(main));
}

/// What [`lemma_returned`] asks of the lowerings and the plan, of whatever the module may have been
/// made of, where nothing was too large.
pub(super) open spec fn rule_is_fed<'a, 's>(
    m: means::Module,
    source: Text,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
) -> bool {
    forall|before: Lowering<'a, 's>, end: Lowering<'a, 's>, j: formal::Json|
        begins_rule(before, source) && says_plan(j, m.plans["main"@]) && end.session.large().len()
            == 0 && #[trigger] assembled(before, end, j, ctx.query) ==> {
            &&& are_lines(before, ctx.query.outcome@, true)
            &&& takes_none(j, ctx.query)
            &&& source_feeds(before, end, j, ctx, asked, w, at)
        }
}

/// A lowering that a rule is lowered from is a new one, where the profile's data is what the
/// meaning names.
proof fn lemma_begins(l: Lowering, source: Text)
    requires
        begins_rule(l, source),
        the_profile() matches Some(p) ==> rows_hold(p),
    ensures
        is_new(l),
{
}

/// The module of a text with one ordinary rule gives rows that the meaning allows, where its
/// `main` is no box and has a table.
pub(super) proof fn lemma_rule_answers<'a, 's>(
    m: means::Module,
    source: Text,
    file: File,
    large: Seq<ByteSpan>,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
)
    requires
// What `lower` ensures.

        answers_file(m, source, file, large),
        // Nothing of the text was too large.
        large.len() == 0,
        // The text has one rule, and it is an ordinary one.
        file.search is None,
        file.rules@.len() == 1,
        ctx.query == file.rules@[0],
        is_ordinary_rule(ctx, asked),
        // The profile's data, which a test reads.
        the_profile() matches Some(p) ==> rows_hold(p),
        // The module.
        !(m.plans["main"@] is Opaque),
        rule_is_fed(m, source, ctx, asked, w, at),
        // The world.
        w.env == ctx.base.env,
        zeros_typed(ctx),
        values_typed(ctx),
    ensures
        table(w, m.plans["main"@], at) matches Ok(out) ==> exists|l: Lowering<'a, 's>|
            names_read(l, ctx.query) && #[trigger] rows_allowed(l, ctx, w, at, out),
{
    let p = m.plans["main"@];
    let j = choose|j: formal::Json| #[trigger]
        says_plan(j, p) && is_main_of(j, source, file, large);
    if is_a_box(j) {
        lemma_is_box(j, p);
    }
    let (before, end) = choose|before: Lowering<'a, 's>, end: Lowering<'a, 's>|
        begins_rule(before, source) && end.session.large() == large && #[trigger] assembled(
            before,
            end,
            j,
            ctx.query,
        );
    lemma_begins(before, source);
    lemma_returned(before, end, j, ctx, asked, w, at, p);
    if let Ok(out) = table(w, p, at) {
        let l = choose|l: Lowering<'a, 's>| #[trigger]
            reads_as(l, end) && rows_allowed(l, ctx, w, at, out);
        assert(names_read(l, ctx.query));
        assert(rows_allowed(l, ctx, w, at, out));
    }
}

/// What says a box is one.
proof fn lemma_is_box(j: formal::Json, p: means::Plan)
    requires
        is_a_box(j),
        says_plan(j, p),
    ensures
        p is Opaque,
{
    let m = choose|m: formal::Json| #[trigger]
        dressed(j, m) && get(m, "node"@) == Some(formal::Json::Str("box"@));
    lemma_dressed_plan(j, m, p);
    lemma_box_is(m, p);
}

} // verus!
