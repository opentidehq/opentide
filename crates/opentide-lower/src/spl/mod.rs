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
#[cfg(verus_keep_ghost)]
mod alike;
#[cfg(verus_keep_ghost)]
mod alike_reach;
mod appended;
mod asked;
mod assigned;
mod begun;
mod beside;
#[cfg(verus_keep_ghost)]
mod beside_alike;
#[cfg(verus_keep_ghost)]
mod beside_flow;
#[cfg(verus_keep_ghost)]
mod beside_key;
#[cfg(verus_keep_ghost)]
mod beside_rows;
#[cfg(verus_keep_ghost)]
mod beside_seen;
#[cfg(verus_keep_ghost)]
mod beside_table;
mod binned;
mod boxed;
#[cfg(verus_keep_ghost)]
mod cells;
mod charted;
#[cfg(verus_keep_ghost)]
mod charted_order;
mod columns;
mod compared;
mod converted;
mod counted;
mod counted_amounts;
#[cfg(verus_keep_ghost)]
mod counted_clock;
mod counted_ends;
#[cfg(verus_keep_ghost)]
mod counted_flow;
#[cfg(verus_keep_ghost)]
mod counted_gives;
#[cfg(verus_keep_ghost)]
mod counted_hours;
mod counted_listing;
#[cfg(verus_keep_ghost)]
mod counted_lists;
mod counted_percents;
mod counted_range;
#[cfg(verus_keep_ghost)]
mod counted_ranges;
#[cfg(verus_keep_ghost)]
mod counted_rows;
#[cfg(verus_keep_ghost)]
mod counted_said;
#[cfg(verus_keep_ghost)]
mod counted_shares;
#[cfg(verus_keep_ghost)]
mod counted_spreads;
#[cfg(verus_keep_ghost)]
pub(crate) mod counted_sums;
#[cfg(verus_keep_ghost)]
mod counted_table;
mod counted_tests;
mod counted_turns;
#[cfg(verus_keep_ghost)]
mod covers_box;
#[cfg(verus_keep_ghost)]
mod covers_chain;
#[cfg(verus_keep_ghost)]
mod covers_commands;
#[cfg(verus_keep_ghost)]
mod covers_joins;
#[cfg(verus_keep_ghost)]
mod covers_numbers;
#[cfg(verus_keep_ghost)]
mod covers_order;
#[cfg(verus_keep_ghost)]
mod covers_range;
#[cfg(verus_keep_ghost)]
mod covers_ranked;
#[cfg(verus_keep_ghost)]
mod covers_refused;
#[cfg(verus_keep_ghost)]
mod covers_starts;
#[cfg(verus_keep_ghost)]
mod covers_stats;
#[cfg(verus_keep_ghost)]
mod covers_tallied;
#[cfg(verus_keep_ghost)]
mod covers_tallied_whole;
#[cfg(verus_keep_ghost)]
mod covers_whole;
mod cuts;
mod deduped;
pub(crate) mod expression;
mod extracted;
#[cfg(verus_keep_ghost)]
mod extracted_said;
mod filed;
mod filled;
mod filled_all;
#[cfg(verus_keep_ghost)]
mod firsts;
mod flattened;
#[cfg(verus_keep_ghost)]
mod flows;
mod found;
mod headed;
#[cfg(verus_keep_ghost)]
mod held;
mod joined;
#[cfg(verus_keep_ghost)]
mod joined_said;
mod kept;
#[cfg(verus_keep_ghost)]
mod laid;
mod listed;
mod looked;
#[cfg(verus_keep_ghost)]
mod looked_said;
#[cfg(verus_keep_ghost)]
mod mapped;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod mixed;
#[cfg(verus_keep_ghost)]
mod mixed_flows;
#[cfg(verus_keep_ghost)]
mod mixed_gathered;
#[cfg(verus_keep_ghost)]
mod mixed_hex;
#[cfg(verus_keep_ghost)]
mod mixed_keys;
#[cfg(verus_keep_ghost)]
mod mixed_kinds;
#[cfg(verus_keep_ghost)]
mod mixed_order;
#[cfg(verus_keep_ghost)]
mod mixed_run;
#[cfg(verus_keep_ghost)]
mod mixed_said;
#[cfg(verus_keep_ghost)]
mod mixed_stage;
#[cfg(verus_keep_ghost)]
mod mixed_told;
mod mixed_typed;
mod names;
mod nested;
#[cfg(verus_keep_ghost)]
mod nested_said;
mod opened_by;
mod paired;
#[cfg(verus_keep_ghost)]
mod paired_said;
mod partners;
#[cfg(verus_keep_ghost)]
mod patterned;
#[cfg(verus_keep_ghost)]
mod patterned_finds;
#[cfg(verus_keep_ghost)]
mod patterned_reads;
mod pins;
mod place;
mod plain;
mod ranked;
mod ranked_each;
#[cfg(verus_keep_ghost)]
mod ranked_flow;
#[cfg(verus_keep_ghost)]
mod ranked_said;
mod ranked_share;
#[cfg(verus_keep_ghost)]
mod ranked_share_by;
#[cfg(verus_keep_ghost)]
mod ranked_share_said;
mod read;
#[cfg(verus_keep_ghost)]
mod refusals;
mod refused;
mod regexed;
mod renamed;
mod revalued;
mod search;
mod searched;
#[cfg(verus_keep_ghost)]
mod sets;
#[cfg(verus_keep_ghost)]
mod shuffled;
mod slashed;
mod sorted;
#[cfg(verus_keep_ghost)]
mod spelled;
mod spread;
#[cfg(verus_keep_ghost)]
mod spread_loose;
#[cfg(verus_keep_ghost)]
mod spread_read;
#[cfg(verus_keep_ghost)]
mod spread_said;
#[cfg(verus_keep_ghost)]
mod spread_told;
#[cfg(verus_keep_ghost)]
mod staged;
mod stages;
mod started;
mod statistics;
mod stays;
#[cfg(verus_keep_ghost)]
mod stopped;
mod table;
mod tallied;
#[cfg(verus_keep_ghost)]
mod tallied_fill;
mod tallied_span;
#[cfg(verus_keep_ghost)]
mod text_kinds;
#[cfg(verus_keep_ghost)]
mod text_kinds_pairs;
#[cfg(verus_keep_ghost)]
mod text_kinds_read;
#[cfg(verus_keep_ghost)]
mod text_parts;
#[cfg(verus_keep_ghost)]
mod text_patterns;
#[cfg(verus_keep_ghost)]
mod text_rows;
#[cfg(verus_keep_ghost)]
mod text_shapes;
#[cfg(verus_keep_ghost)]
mod text_walks;
mod time;
#[cfg(verus_keep_ghost)]
mod times;
mod turned;
mod unioned;
#[cfg(verus_keep_ghost)]
mod unioned_many;
#[cfg(test)]
mod untold;
mod whole;
mod window;
#[cfg(verus_keep_ghost)]
mod windowed;
mod words;
mod woven;

use std::sync::LazyLock;

use crate::form::{Argument, Boxed, Choice, Limit, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::form::{Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::made::{box_says, open_json, put_in};
use crate::profile::{Lowers, Profile};
use crate::session::{Lowered, Refused, Session};
use crate::words::{Depends, OnFailure, Repeats};
use opentide_core::splunk_macros::{Catalogue, Expanded, MacroWorkspace, Tenant, expand};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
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
    let Some(pipeline) = read::query(tree, expanded) else {
        return Err(Refused::Empty);
    };
    let mut used: Vec<String> = expanded
        .iter()
        .flat_map(|e| &e.pieces)
        .filter_map(|piece| piece.chain.last())
        .map(|name| format!("macro::{name}"))
        .collect();
    let zone = context.zone.filter(|zone| crate::zone::is_name(zone));
    if let Some(zone) = zone {
        used.push(format!("zone::{zone}"));
    }
    let query = whole::Query {
        source,
        read: expanded.map_or(source, |e| &e.text),
        zone: zone.map(str::to_owned),
        used,
        seen: read::outline(tree, expanded),
    };
    whole::lowered(&PROFILE, query, &pipeline)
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
    /// Where only a row says of which type a value is, and that changes what is asked of it
    /// (`Lowered::guessed`).
    guessed: Vec<opentide_core::ByteSpan>,
    /// Whether a `makemv` before this may have left a field with no value, which is there for
    /// `mvexpand` and is nothing to `coalesce`.
    emptied: bool,
    /// The runs of which the proof says something: what `Whole::runs` is.
    #[cfg(verus_keep_ghost)]
    runs: Ghost<held::Runs>,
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
            runs: self.runs@,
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

    /// The parts that the lowering has cut, because a module is too small for them.
    pub closed spec fn cut_parts(self) -> Seq<opentide_core::ByteSpan> {
        self.session.large()
    }

    /// The parts of which the module says what holds for most rows alone: Splunk goes by the
    /// type a value has in a row.
    pub closed spec fn guesses(self) -> Seq<opentide_core::ByteSpan> {
        self.guessed@
    }

    /// Whether nothing but the tokenizers that the module declares has changed.
    #[verifier::opaque]
    pub closed spec fn same_but_cuts(self, of: Self) -> bool {
        &&& self.whole() == of.whole()
        &&& self.elements() == of.elements()
        &&& self.negated == of.negated
        &&& self.loose == of.loose
        &&& self.timed == of.timed
        &&& self.session.named() == of.session.named()
        &&& self.session.alone() == of.session.alone()
        &&& self.session.set_aside() == of.session.set_aside()
        &&& self.spoken() == of.spoken()
        &&& self.cut_parts() == of.cut_parts()
        &&& self.guesses() == of.guesses()
    }

    /// What is asked of a place is the same after it.
    pub(in crate::spl) proof fn lemma_same_but_cuts(self, of: Self)
        requires
            self.same_but_cuts(of),
        ensures
            self.elements() == of.elements(),
            self.negated == of.negated,
            self.loose == of.loose,
            self.timed == of.timed,
            forall|table: Table, on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(table, on, w, at) == of.fits(table, on, w, at),
    {
        reveal(Lowering::same_but_cuts);
    }

    /// Nothing has changed, so nothing but the tokenizers has.
    pub(in crate::spl) proof fn lemma_same_self(self)
        ensures
            self.same_but_cuts(self),
    {
        reveal(Lowering::same_but_cuts);
    }

    /// The flags of a condition change nothing of what is asked of a place.
    pub(in crate::spl) proof fn lemma_flags(self, of: Self)
        requires
            self == (Self { loose: self.loose, negated: self.negated, ..of }),
        ensures
            forall|table: Table, on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(table, on, w, at) == of.fits(table, on, w, at),
    {
    }

    /// Whether a part of the lowering leaves what a search is read with as it was.
    pub closed spec fn stays(self, of: Self) -> bool {
        &&& self.whole() == of.whole()
        &&& self.negated == of.negated
        &&& self.loose == of.loose
        &&& self.elements() == of.elements()
        &&& self.session.keeps(of.session)
        &&& self.spoken() == of.spoken()
        &&& self.guesses() == of.guesses()
    }

    /// [`Self::stays`], but for what the lowering leaves out of the module: a part of
    /// an expression that its function does not read (`Session::leave_out`).
    pub closed spec fn stays_but_aside(self, of: Self) -> bool {
        &&& self.whole() == of.whole()
        &&& self.negated == of.negated
        &&& self.loose == of.loose
        &&& self.elements() == of.elements()
        &&& self.session.keeps_but_aside(of.session)
        &&& self.spoken() == of.spoken()
        &&& self.guesses().len() >= of.guesses().len()
        &&& forall|i: int|
            0 <= i < of.guesses().len() ==> self.guesses()[i] == #[trigger] of.guesses()[i]
    }

    /// What stays but for what is left out twice stays but for what is left out.
    pub proof fn lemma_aside_trans(self, mid: Self, of: Self)
        requires
            self.stays_but_aside(mid),
            mid.stays_but_aside(of),
        ensures
            self.stays_but_aside(of),
    {
    }

    /// Nothing has changed, so it stays.
    pub proof fn lemma_aside_self(self)
        ensures
            self.stays_but_aside(self),
    {
    }

    /// The flags of a condition change nothing that is asked of a part of an expression, nor
    /// what was cut or guessed.
    pub(in crate::spl) proof fn lemma_flags_kept(self, of: Self)
        requires
            self == (Self { loose: self.loose, negated: self.negated, ..of }),
        ensures
            self.elements() == of.elements(),
            self.cut_parts() == of.cut_parts(),
            self.guesses() == of.guesses(),
            forall|table: Table, on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(table, on, w, at) == of.fits(table, on, w, at),
            forall|on: meaning::On, w: World| #[trigger] self.timely(on, w) == of.timely(on, w),
    {
    }

    /// `NOT a`: a flag that is turned before a part, and turned back after it, is as it was.
    pub(in crate::spl) proof fn lemma_flags_back(self, tested: Self, flipped: Self, start: Self)
        requires
            flipped == (Self { negated: !start.negated, ..start }),
            tested.stays_but_aside(flipped),
            self == (Self { negated: !tested.negated, ..tested }),
        ensures
            self.stays_but_aside(start),
            self.cut_parts() == tested.cut_parts(),
            self.guesses() == tested.guesses(),
    {
    }

    /// A session that keeps what a lowering is read with, and only adds to what it cut,
    /// stays: nothing else of the lowering has changed.
    pub(in crate::spl) proof fn lemma_aside_session(self, of: Self)
        requires
            self == (Self { session: self.session, ..of }),
            self.session.keeps_but_aside(of.session),
            self.session.speaks() == of.session.speaks(),
        ensures
            self.stays_but_aside(of),
    {
    }

    /// What stays but for what is left out only adds to the parts it has cut.
    pub proof fn lemma_aside_cuts(self, of: Self)
        requires
            self.stays_but_aside(of),
        ensures
            self.cut_parts().len() >= of.cut_parts().len(),
            forall|i: int|
                0 <= i < of.cut_parts().len() ==> self.cut_parts()[i]
                    == #[trigger] of.cut_parts()[i],
            self.guesses().len() >= of.guesses().len(),
            forall|i: int|
                0 <= i < of.guesses().len() ==> self.guesses()[i] == #[trigger] of.guesses()[i],
    {
    }

    /// What stays has left out nothing, cut nothing and guessed nothing.
    pub(in crate::spl) proof fn lemma_stays_aside(self, of: Self)
        requires
            self.stays(of),
        ensures
            self.stays_but_aside(of),
            self.cut_parts() == of.cut_parts(),
            self.guesses() == of.guesses(),
    {
    }

    /// A part that is too large for a module is told of, and no more.
    pub(in crate::spl) proof fn lemma_aside_large(self, of: Self)
        requires
            self == (Self { session: self.session, ..of }),
            exists|at: opentide_core::ByteSpan| #[trigger]
                of.session.large().push(at) == self.session.large(),
            self.session.named() == of.session.named(),
            self.session.alone() == of.session.alone(),
            self.session.cuts() == of.session.cuts(),
            self.session.speaks() == of.session.speaks(),
        ensures
            self.stays_but_aside(of),
            self.cut_parts().len() == of.cut_parts().len() + 1,
    {
    }

    /// What stays but for what is left out keeps the elements.
    pub proof fn lemma_aside_elements(self, of: Self)
        requires
            self.stays_but_aside(of),
        ensures
            self.elements() == of.elements(),
    {
    }

    /// What stays but for what is left out keeps who may ask for a time and what
    /// a place is asked of.
    pub proof fn lemma_aside_fits(
        self,
        of: Self,
        table: Table,
        on: meaning::On,
        w: World,
        at: Scope,
    )
        requires
            self.stays_but_aside(of),
        ensures
            self.elements() == of.elements(),
            self.fits(table, on, w, at) == of.fits(table, on, w, at),
            self.timely(on, w) == of.timely(on, w),
    {
    }

    /// What stays asks the same of a place.
    pub proof fn lemma_stays_fits(self, of: Self)
        requires
            self.stays(of),
        ensures
            self.elements() == of.elements(),
            forall|table: Table, on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(table, on, w, at) == of.fits(table, on, w, at),
    {
    }

    /// What differs in what has been noted of the window alone stays.
    pub(in crate::spl) proof fn lemma_stays_noted(self, of: Self)
        requires
            self == (Self { timed: self.timed, ..of }),
        ensures
            self.stays(of),
    {
    }

    /// What stays after what stays stays.
    pub proof fn lemma_stays_after(self, mid: Self, of: Self)
        requires
            self.stays(mid),
            mid.stays(of),
        ensures
            self.stays(of),
    {
    }

    /// What stays keeps who may ask for a time.
    pub proof fn lemma_stays_timely(self, of: Self, on: meaning::On, w: World)
        requires
            self.stays(of),
            of.timely(on, w),
        ensures
            self.timely(on, w),
    {
    }

    /// Whether a JSON is what says the user's zone: the zone where it is known, and else
    /// the open value that the profile names.
    pub closed spec fn writes_zone(self, j: formal::Json) -> bool {
        match self.zone {
            Some(zone) => j == formal::Json::Str(zone@),
            None => exists|why: Unknown|
                why.name() == self.spoken() + seq![':'] + "zone"@ && j == #[trigger] open_json(
                    why,
                    formal::Json::Str("any"@),
                ),
        }
    }

    /// What says the zone, opened up for a proof.
    pub proof fn lemma_writes(self, j: formal::Json)
        requires
            self.writes_zone(j),
        ensures
            self.whole().zone matches Some(zone) ==> j == formal::Json::Str(zone),
            self.whole().zone is None ==> exists|why: Unknown|
                why.name() == self.spoken() + seq![':'] + "zone"@ && j == #[trigger] open_json(
                    why,
                    formal::Json::Str("any"@),
                ),
            self.speaks_spl() ==> self.spoken() == "spl"@,
    {
    }

    /// The language of the profile the lowering reads.
    pub closed spec fn spoken(self) -> Text {
        self.session.speaks()
    }

    /// Whether the lowering reads SPL's profile.
    pub closed spec fn speaks_spl(self) -> bool {
        self.spoken() == "spl"@
    }

    /// Whether the time of a search is asked with what the lowering has at hand: its
    /// answers, run and zone. An unknown zone is opened with a text, as the meaning's
    /// `zone_of` has it.
    pub open spec fn timely(self, on: meaning::On, w: World) -> bool {
        &&& admits(w.module, w.env)
        &&& on.env == w.env
        &&& on.now == w.run.now
        &&& on.zone == self.whole().zone
        &&& on.zone is None ==> self.speaks_spl() && (on.env.opened)(
            meaning::open_name("zone"@),
        ).value is Str
    }
}

} // verus!
impl Lowering<'_> {
    /// The significant digits Splunk keeps, where a number may have some.
    #[verus_spec(
        ensures
            final(self).stays_but_aside(*old(self)),
            final(self).cut_parts() == old(self).cut_parts(),
            final(self).guesses() == old(self).guesses(),
    )]
    fn digits(&mut self) {
        self.note(
            "significant digits",
            17,
            "Splunk rounds what it computes from a number written with a decimal point to that \
             number's significant digits (2.5*1.11 is 2.8), and the module does not. Whole numbers \
             are the same.",
        );
    }

    // unproved(pending #5244)
    fn fresh(&mut self, what: &str) -> String {
        self.plans += 1;
        format!("{what}::{}", self.plans)
    }
}

/// A box of a condition: only its arguments decide it, it says the same every time and a
/// failure leaves no value. So it has one answer for one row, whoever asks.
#[verus_spec(r =>
    ensures
        r == (Boxed {
            reads: Some(Depends::Args),
            same_answer: Some(Repeats::Always),
            on_failure: Some(OnFailure::Missing),
            ..of
        }),
)]
fn settled(mut of: Boxed) -> Boxed {
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    of
}

#[verus_verify]
impl Lowering<'_> {
    /// Notes a term of a condition that says when.
    #[verus_spec(
        ensures
            final(self).session == old(self).session,
            final(self).stays(*old(self)),
            final(self).negated == old(self).negated,
            final(self).loose == old(self).loose,
            final(self).timed@ == old(self).timed@.push((written, surely)),
            forall|table: Table, on: meaning::On, w: World, at: Scope| #[trigger]
                final(self).fits(table, on, w, at) == old(self).fits(table, on, w, at),
    )]
    fn note_time(&mut self, written: String, surely: bool) {
        self.timed.push((written, surely));
    }

    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches
                means::Predicate::Truth(x) && (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            ))),
    )]
    fn unsure(&self, of: Boxed) -> Predicate {
        Predicate::truth(Term::boxed(of))
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// A part of which only a row says what it asks: the module has what holds for most.
    #[verus_spec(
        ensures
            final(self).stays_but_aside(*old(self)),
            final(self).guesses().len() == old(self).guesses().len() + 1,
    )]
    fn guess(&mut self, at: opentide_core::ByteSpan) {
        self.guessed.push(at);
    }

    /// The box a row of the profile asks for, or one that says nothing more.
    #[verus_spec(r =>
        ensures
            r.name@ == name@,
            r.args == args,
    )]
    fn boxed(&self, of: &str, name: &str, args: Vec<Argument>) -> Boxed {
        match self.session.profile().row(of, name) {
            Some(row) => match &row.lowers {
                Lowers::Box(signature) => signature.of(name, args),
                _ => Boxed::new(name, Why::Unsupported, args),
            },
            None => Boxed::new(name, Why::Unsupported, args),
        }
    }

    /// What is told once of a whole module.
    #[verus_spec(
        ensures
            final(self).stays(*old(self)),
    )]
    fn note(&mut self, name: &'static str, max: u32, reason: &str) {
        let mut told = false;
        for one in &self.noted {
            if *one == name {
                told = true;
            }
        }
        if !told {
            self.noted.push(name);
            self.session
                .bound(name, Limit::by(crate::form::From::Engine, max), reason);
        }
    }

    #[verus_spec(r =>
        ensures
            exists|why: Unknown| {
                &&& why.name() == self.spoken() + seq![':'] + "zone"@
                &&& r.formal() == #[trigger] open_json(why, formal::Json::Str("any"@))
            },
    )]
    fn zone(&self) -> Choice<&'static str> {
        let why = self.session.unknown("zone");
        let r = Choice::any(&why);
        proof! { assert(r.formal() == open_json(why, formal::Json::Str("any"@))); }
        r
    }

    /// A call of a format function with the user's zone.
    #[verus_spec(r =>
        ensures
            exists|j: formal::Json|
                #[trigger] self.writes_zone(j) && put_in(term.formal(), "zone"@, j, r.formal()),
    )]
    fn zoned(&self, term: Term) -> Term {
        let r = match &self.zone {
            Some(zone) => term.with("zone", zone.as_str()),
            None => term.with("zone", self.zone()),
        };
        proof! {
            let j = choose|j: formal::Json| {
                &&& #[trigger] put_in(term.formal(), "zone"@, j, r.formal())
                &&& self.writes_zone(j)
            };
            match &self.zone {
                Some(zone) => {
                    assert(put_in(term.formal(), "zone"@, formal::Json::Str(zone@), r.formal()));
                    assert(self.writes_zone(formal::Json::Str(zone@)));
                },
                None => {
                    let why = choose|why: Unknown| {
                        &&& why.name() == self.spoken() + seq![':']
                            + "zone"@
                        &&& put_in(
                            term.formal(),
                            "zone"@,
                            #[trigger] open_json(why, formal::Json::Str("any"@)),
                            r.formal(),
                        )
                    };
                    assert(self.writes_zone(open_json(why, formal::Json::Str("any"@))));
                },
            }
        }
        r
    }
}

/// What a stage makes.
#[verus_verify]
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
