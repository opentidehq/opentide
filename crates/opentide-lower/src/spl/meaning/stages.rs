//! What each command of a search gives, apart from its lowering: Splunk's Search
//! Reference (<https://docs.splunk.com/Documentation/Splunk/latest/SearchReference>),
//! the profile (`data/catalogs/spl/mir/commands.toml`, `options.toml` and
//! `aggregates.toml`), the measured cases of `tests/cases/spl.json`, and what Splunk
//! Enterprise 10.6.1 answers where no page says. What a condition of `search` holds of
//! is [`terms`](super::terms)'s, and what an expression of `eval` and `where` gives is
//! [`values`](super::values)'s.
//!
//! A table is its rows in the order they come and what the stages before have made of
//! its columns: a [`Flow`]. A command is a relation between the table before it and the
//! table after it ([`command`]): where Splunk picks among ties or promises no order, the
//! relation allows each. [`pipeline`] is a whole search, from the events to its
//! results; a subsearch is one too. A command that can fail the search says where in
//! [`stops`].
//!
//! The commands are said in three files, by authors who have not read the lowering:
//! - [`rows`]: `search`, `where`, `eval`, `table`, `fields`, `rename`, `fillnull`,
//!   `head`, `tail`, `reverse`, `sort`, `dedup`, `convert`, `strcat`, `regex`, `rex`,
//!   `erex`, `makemv`, `nomv`, `mvexpand`, `spath`, and the commands that only change
//!   how results are shown ([`shown_only`]);
//! - [`statistics`]: `stats`, `chart`, `eventstats`, `streamstats`, `top`, `rare`,
//!   `tstats`, `bin` (`bucket`, `discretize`), and each aggregate;
//! - [`joined`]: `append`, `join`, `multisearch`, `lookup`, `inputlookup`,
//!   `makeresults`, the commands that write the rows somewhere (`outputlookup`,
//!   `collect` and the others of their profile row), and what a subsearch gives a
//!   condition of `search`.
//!
//! [`checks`] holds the meaning to measured cases, a file for each of the three.
//!
//! # Box stages
//!
//! A stage that the meaning does not say is a box: Splunk's own answer, which nothing
//! here computes. Any table may come after it, and it may fail the search
//! ([`boxed`]). The stages that are boxes whatever they hold ([`is_box`]) are:
//! - a macro that nobody gave;
//! - a command of which nothing but its name is read, but `reverse` and those that
//!   only change how results are shown: every row of the profile with a `box` that
//!   reaches no command of its own here (`timechart`, `transaction`, `appendpipe`, …),
//!   and a name Splunk does not know, of which it says "Unknown search command";
//! - a command whose name is none of those its form is read for, which no search
//!   has.
//!
//! Within a command that is said, its file says which forms of it are boxes: an option
//! the profile does not have or marks `box` ("A stage with one that is a box, or that is
//! not here, is a box", `options.toml`), or a part that the plain tree does not read.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::held::{Whole, asked_of};
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::table::Clock;
#[cfg(verus_keep_ghost)]
use super::{Layout, On};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Event, Run};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::event_row;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

pub mod checks;
pub mod joined;
pub mod rows;
pub mod statistics;

verus! {

// ---- The frame
/// What every stage of one search is asked with: what an [`On`] has but the row, and
/// the events.
pub ghost struct Searched {
    /// What Splunk does where nobody says it.
    pub env: Env,
    /// The tokenizers a module declares by itself.
    pub own: Map<Text, Text>,
    /// "`now()` is the time the search started" (profile, "time").
    pub now: int,
    /// The time zone of the user the search runs as, where it is known.
    pub zone: Option<Text>,
    /// The search with its macros expanded.
    pub read: Text,
    /// The times of the run: the range that the search is run over, from the time range
    /// picker or the schedule, with its edges; no start and no end for "All time". It
    /// holds where the search sets no window of its own ([`terms`](super::terms), "The
    /// window").
    pub run: Run,
    /// The events the search can read, each as its row: `$time` is its `_time` and
    /// `$arrived` its `_indextime` (profile, "fields"). Their order says nothing.
    pub events: Seq<Record>,
}

/// A table: its rows, in the order they come, and what the stages before have made of
/// its columns.
pub ghost struct Flow {
    /// The rows.
    pub rows: Seq<Record>,
    /// What is known of the columns.
    pub cols: Layout,
}

/// What is known of the columns of the events, before any stage: nothing but that
/// `_time` and `_indextime` are the event's own.
pub open spec fn of_events() -> Layout {
    Layout {
        known: Map::empty(),
        closed: false,
        clock: Clock::Own,
        arrival: true,
        elements: Map::empty(),
    }
}

/// The table before the first stage: no rows yet. The first stage reads the events,
/// where it is one that does.
pub open spec fn nothing() -> Flow {
    Flow { rows: Seq::empty(), cols: of_events() }
}

/// What a condition or a value is asked of on a row of a table whose columns are
/// `cols`. No list function looks into it yet.
pub open spec fn on_row(s: Searched, cols: Layout, row: Record) -> On {
    On {
        env: s.env,
        own: s.own,
        now: s.now,
        zone: s.zone,
        read: s.read,
        row,
        cols,
        held: Map::empty(),
    }
}

/// The search a module's run is asked of: its environment, its run, the zone and the
/// text that was read.
pub(in crate::spl) open spec fn searched(w: World, of: Whole) -> Searched {
    Searched {
        env: w.env,
        own: w.module.tokenizers,
        now: w.run.now,
        zone: of.zone,
        read: of.read,
        run: w.run.times(),
        events: w.run.events.map_values(|e: Event| event_row(e)),
    }
}

/// A row is asked what the contract of the proof asks it ([`asked_of`]).
pub(in crate::spl) proof fn lemma_on_row(w: World, of: Whole, cols: Layout, row: Record)
    ensures
        on_row(searched(w, of), cols, row) == asked_of(w, of, cols, row),
{
}

// ---- Boxes
/// A stage that only Splunk can say: any table may come after it.
pub open spec fn boxed(before: Flow, after: Flow) -> bool {
    true
}

/// The commands that change only how results are shown or where the search runs:
/// "it changes how results are shown or where the search runs. `require` fails a search
/// that has no rows" (profile, `commands.toml`).
pub open spec fn shown_only(name: Text) -> bool {
    ||| name == "fieldformat"@
    ||| name == "highlight"@
    ||| name == "hilite"@
    ||| name == "iconify"@
    ||| name == "localop"@
    ||| name == "noop"@
    ||| name == "redistribute"@
    ||| name == "require"@
    ||| name == "rtorder"@
}

/// Whether a stage is a box whatever it holds: a macro that nobody gave, a command that
/// no file here says, or one whose name is none of those its form is read for.
pub(in crate::spl) open spec fn is_box(of: plain::Stage) -> bool {
    let name = of.name@;
    match of.does {
        plain::Does::Macro(_) => true,
        plain::Does::Counts(_) => !(name == "stats"@ || name == "chart"@ || name == "eventstats"@
            || name == "streamstats"@),
        plain::Does::Top(_) => !(name == "top"@ || name == "rare"@),
        plain::Does::Columns(_) => !(name == "table"@ || name == "fields"@),
        plain::Does::Rex(_) => !(name == "rex"@ || name == "erex"@),
        plain::Does::Head(_) => !(name == "head"@ || name == "tail"@),
        plain::Does::Unread => !(name == "reverse"@ || shown_only(name)),
        _ => false,
    }
}

// ---- Subsearches of a stage
// `command`, `ran`, `ran_all`, `step`, `chained`, `run` and `pipeline` call one another, so a
// quantifier in one of them may not be triggered by a call of another (#5237, "Rules
// and traps"): [`a_table`], [`some_tables`] and [`through`] are its triggers.
/// True of every table: what a quantifier over the table a subsearch gives is
/// triggered by.
pub open spec fn a_table(f: Flow) -> bool {
    true
}

/// True of every stage, for the same reason.
pub(in crate::spl) open spec fn a_stage(of: plain::Stage) -> bool {
    true
}

/// The same of the tables of several subsearches.
pub open spec fn some_tables(fs: Seq<Flow>) -> bool {
    true
}

/// The table a stage's subsearch gives, where it has one; any where its pipeline is not
/// read, and the command's file says what then.
pub(in crate::spl) open spec fn ran(s: Searched, of: Option<plain::Pipeline>, sub: Flow) -> bool
    decreases of, 5nat, 0nat,
{
    match of {
        Some(p) => pipeline(s, p, sub),
        None => true,
    }
}

/// The tables the subsearches of `multisearch` give, one for each part.
pub(in crate::spl) open spec fn ran_all(
    s: Searched,
    of: Option<Vec<Option<plain::Pipeline>>>,
    subs: Seq<Flow>,
) -> bool
    decreases of, 6nat, 0nat,
{
    match of {
        Some(parts) => subs.len() == parts@.len() && forall|j: int|
            0 <= j < parts@.len() ==> ran(s, parts@[j], #[trigger] subs[j]),
        None => true,
    }
}

// ---- A command
/// What a stage gives: whether `after` may come after it where the table before it is
/// `before`. `first` says that it begins its pipeline, so a command that reads the
/// events reads them here.
pub(in crate::spl) open spec fn command(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool
    decreases of, 0nat, 0nat,
{
    let name = of.name@;
    if is_box(of) {
        boxed(before, after)
    } else {
        match of.does {
            plain::Does::Search(search) => rows::search_command(
                s,
                of,
                search,
                first,
                before,
                after,
            ),
            plain::Does::Where(condition) => rows::where_command(
                s,
                of,
                condition,
                first,
                before,
                after,
            ),
            plain::Does::Eval(assigned) => rows::eval_command(
                s,
                of,
                assigned,
                first,
                before,
                after,
            ),
            plain::Does::Columns(columns) => if name == "table"@ {
                rows::table_command(s, of, columns, first, before, after)
            } else {
                rows::fields_command(s, of, columns, first, before, after)
            },
            plain::Does::Rename(renames) => rows::rename_command(
                s,
                of,
                renames,
                first,
                before,
                after,
            ),
            plain::Does::Regex(tested) => rows::regex_command(s, of, tested, first, before, after),
            plain::Does::Rex(pattern) => if name == "rex"@ {
                rows::rex_command(s, of, pattern, first, before, after)
            } else {
                rows::erex_command(s, of, pattern, first, before, after)
            },
            plain::Does::Fill(names) => rows::fillnull_command(s, of, names, first, before, after),
            plain::Does::Head(cut) => if name == "head"@ {
                rows::head_command(s, of, cut, first, before, after)
            } else {
                rows::tail_command(s, of, cut, first, before, after)
            },
            plain::Does::Sort(sort) => rows::sort_command(s, of, sort, first, before, after),
            plain::Does::Dedup(dedup) => rows::dedup_command(s, of, dedup, first, before, after),
            plain::Does::Makemv(makemv) => rows::makemv_command(
                s,
                of,
                makemv,
                first,
                before,
                after,
            ),
            plain::Does::Nomv(field) => rows::nomv_command(s, of, field, first, before, after),
            plain::Does::Mvexpand(field) => rows::mvexpand_command(
                s,
                of,
                field,
                first,
                before,
                after,
            ),
            plain::Does::Strcat(words) => rows::strcat_command(s, of, words, first, before, after),
            plain::Does::Convert(words) => rows::convert_command(
                s,
                of,
                words,
                first,
                before,
                after,
            ),
            plain::Does::Spath(path) => rows::spath_command(s, of, path, first, before, after),
            plain::Does::Unread => if name == "reverse"@ {
                rows::reverse_command(s, of, first, before, after)
            } else {
                rows::shown_command(s, of, first, before, after)
            },
            plain::Does::Counts(counts) => if name == "stats"@ {
                statistics::stats_command(s, of, counts, first, before, after)
            } else if name == "chart"@ {
                statistics::chart_command(s, of, counts, first, before, after)
            } else if name == "eventstats"@ {
                statistics::eventstats_command(s, of, counts, first, before, after)
            } else {
                statistics::streamstats_command(s, of, counts, first, before, after)
            },
            plain::Does::Top(words) => if name == "top"@ {
                statistics::top_command(s, of, words, first, before, after)
            } else {
                statistics::rare_command(s, of, words, first, before, after)
            },
            plain::Does::Tstats(tstats) => statistics::tstats_command(
                s,
                of,
                tstats,
                first,
                before,
                after,
            ),
            plain::Does::Bin(words) => statistics::bin_command(s, of, words, first, before, after),
            plain::Does::Append(p) => exists|sub: Flow| #[trigger]
                a_table(sub) && ran(s, p, sub) && joined::append_command(
                    s,
                    of,
                    p,
                    sub,
                    first,
                    before,
                    after,
                ),
            plain::Does::Join(p, fields, _) => exists|sub: Flow| #[trigger]
                a_table(sub) && ran(s, p, sub) && joined::join_command(
                    s,
                    of,
                    p,
                    fields,
                    sub,
                    first,
                    before,
                    after,
                ),
            plain::Does::Multisearch(parts) => exists|subs: Seq<Flow>| #[trigger]
                some_tables(subs) && ran_all(s, parts, subs) && joined::multisearch_command(
                    s,
                    of,
                    parts,
                    subs,
                    first,
                    before,
                    after,
                ),
            plain::Does::Lookup(lookup) => joined::lookup_command(
                s,
                of,
                lookup,
                first,
                before,
                after,
            ),
            plain::Does::Inputlookup(input) => joined::inputlookup_command(
                s,
                of,
                input,
                first,
                before,
                after,
            ),
            plain::Does::Makeresults(more) => joined::makeresults_command(
                s,
                of,
                more,
                first,
                before,
                after,
            ),
            plain::Does::Writes(writes) => joined::writes_command(
                s,
                of,
                writes,
                first,
                before,
                after,
            ),
            // A macro is a box, and `is_box` said so.
            plain::Does::Macro(_) => boxed(before, after),
        }
    }
}

/// Whether Splunk may fail the search at a stage, where the table before it is
/// `before`: a box may, and a command where its file says.
pub(in crate::spl) open spec fn stops(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool
    decreases of, 1nat,
{
    if is_box(of) {
        true
    } else {
        match of.does {
            plain::Does::Counts(_)
            | plain::Does::Top(_)
            | plain::Does::Tstats(_)
            | plain::Does::Bin(_) => statistics::stops(s, of, first, before),
            plain::Does::Append(_)
            | plain::Does::Join(..)
            | plain::Does::Multisearch(_)
            | plain::Does::Lookup(_)
            | plain::Does::Inputlookup(_)
            | plain::Does::Makeresults(_)
            | plain::Does::Writes(_) => joined::stops(s, of, first, before),
            _ => rows::stops(s, of, first, before),
        }
    }
}

// ---- A pipeline
/// Whether a list of tables goes through the first `n` stages: one before each of
/// them, and one after the last.
pub open spec fn through(flows: Seq<Flow>, n: nat) -> bool {
    flows.len() == n + 1
}

/// Whether a stage only streams events: [`streams`](joined::streams), or an `append` of a
/// search that does ([`all_stream`]).
pub(in crate::spl) open spec fn streams_on(of: plain::Stage) -> bool
    decreases of,
{
    joined::streams(of) || match of.does {
        plain::Does::Append(Some(p)) => of.options@.len() == 0 && all_stream(p),
        _ => false,
    }
}

/// Whether a whole pipeline only streams events: it begins with them, and each stage after
/// [`streams_on`].
pub(in crate::spl) open spec fn all_stream(of: plain::Pipeline) -> bool
    decreases of,
{
    &&& of.stages@.len() > 0
    &&& of.stages@[0].does is Search || of.stages@[0].does is Multisearch
    &&& forall|i: int| 0 < i < of.stages@.len() ==> streams_on(#[trigger] of.stages@[i])
}

/// The same of the first `n` stages.
pub(in crate::spl) open spec fn streamed(of: plain::Pipeline, n: int) -> bool {
    &&& 0 < n <= of.stages@.len()
    &&& of.stages@[0].does is Search || of.stages@[0].does is Multisearch
    &&& forall|i: int| 0 < i < n ==> streams_on(#[trigger] of.stages@[i])
}

/// Whether a stage makes Splunk hand it the events newest first. Splunk: `head`, `tail`,
/// `dedup`, `reverse`, `sort`, `eventstats`, `streamstats`, `require` and `collect` read
/// 7, 6, 5, 4, 3, 2, 1 of seven events.
pub(in crate::spl) open spec fn asks_order(of: plain::Stage) -> bool {
    match of.does {
        plain::Does::Head(_) | plain::Does::Dedup(_) | plain::Does::Sort(_) => true,
        plain::Does::Counts(_) => of.name@ == "eventstats"@ || of.name@ == "streamstats"@,
        plain::Does::Unread => of.name@ == "reverse"@ || of.name@ == "require"@,
        plain::Does::Writes(_) => of.name@ == "collect"@,
        _ => false,
    }
}

/// Whether the order of the rows after the first `n` stages is not promised to a stage
/// that does not ask for it: they are the events as they stream, or `eventstats` has put
/// its columns beside those.
pub(in crate::spl) open spec fn loose(of: plain::Pipeline, n: int) -> bool {
    ||| streamed(of, n)
    ||| 1 < n <= of.stages@.len() && streamed(of, n - 1) && of.stages@[n - 1].does is Counts
        && of.stages@[n - 1].name@ == "eventstats"@
}

/// Whether a table is another in some order.
pub open spec fn in_some_order(from: Flow, to: Flow) -> bool {
    to.cols == from.cols && rows::rearranged(from.cols, from.rows, to.rows)
}

/// What the stage at a place of a pipeline gives: its [`command`], of the rows in the
/// order it is given them. "Events run newest first" (profile, "order") is what a stage
/// that asks for an order sees ([`asks_order`]), after stages that only stream; any other
/// sees them as they come. Splunk: over events 1 to 7, `index=main | stats list(id)` gives
/// 6, 5, 4, 3, 2, 1, 7, `… | table id | …` the same, and `… | head 7 | stats list(id)` 7
/// first. An `append` of streamed events to streamed events is one search over both
/// ([`append_streams`](joined::append_streams)).
pub(in crate::spl) open spec fn step(
    s: Searched,
    of: plain::Pipeline,
    i: int,
    before: Flow,
    after: Flow,
) -> bool
    decreases of, 1nat, 0nat,
{
    if !(0 <= i < of.stages@.len()) {
        false
    } else {
        let stage = of.stages@[i];
        if streamed(of, i) && streams_on(stage) {
            match stage.does {
                plain::Does::Append(Some(p)) => exists|sub: Flow| #[trigger]
                    a_table(sub) && pipeline(s, p, sub) && joined::append_streams(
                        joined::whole_times(of.stages@, i) && joined::whole_times(
                            p.stages@,
                            p.stages@.len() as int,
                        ),
                        sub,
                        before,
                        after,
                    ),
                _ => command(s, stage, false, before, after),
            }
        } else if loose(of, i) && !(streamed(of, i) && asks_order(stage)) {
            exists|read: Flow| #[trigger]
                a_table(read) && in_some_order(before, read) && command(
                    s,
                    stage,
                    false,
                    read,
                    after,
                )
        } else {
            command(s, stage, i == 0, before, after)
        }
    }
}

/// Whether tables follow one another through the first stages of a pipeline: the
/// first is [`nothing`], and each next one may come after the stage between them
/// ([`step`]).
pub(in crate::spl) open spec fn chained(s: Searched, of: plain::Pipeline, flows: Seq<Flow>) -> bool
    decreases of, 2nat, 0nat,
{
    &&& 0 < flows.len() <= of.stages@.len() + 1
    &&& flows[0] == nothing()
    &&& forall|i: int|
        0 <= i < flows.len() - 1 && a_stage(#[trigger] of.stages@[i]) ==> step(
            s,
            of,
            i,
            flows[i],
            flows[i + 1],
        )
}

/// Whether the first `n` stages of a pipeline may give `after`.
pub(in crate::spl) open spec fn run(s: Searched, of: plain::Pipeline, n: nat, after: Flow) -> bool
    decreases of, 3nat, 0nat,
{
    exists|flows: Seq<Flow>| #[trigger]
        through(flows, n) && chained(s, of, flows) && flows.last() == after
}

/// Whether a whole pipeline may give `after`: what its stages give, in any order where
/// that is not promised ([`loose`]). Splunk: `index=main | table id` shows 6, 5, 4, 3, 2,
/// 1, 7, and `[search index=main | table h]` gives a condition its rows so.
pub(in crate::spl) open spec fn pipeline(s: Searched, of: plain::Pipeline, after: Flow) -> bool
    decreases of, 4nat, 0nat,
{
    let n = of.stages@.len();
    if loose(of, n as int) {
        exists|given: Flow| #[trigger]
            a_table(given) && in_some_order(given, after) && run(s, of, n, given)
    } else {
        run(s, of, n, after)
    }
}

/// Whether Splunk may fail a pipeline: at a stage that may fail, after tables that the
/// stages before it may give.
pub(in crate::spl) open spec fn pipeline_stops(s: Searched, of: plain::Pipeline) -> bool
    decreases of, 3nat,
{
    exists|flows: Seq<Flow>| #[trigger]
        chained(s, of, flows) && flows.len() <= of.stages@.len() && stops(
            s,
            of.stages@[flows.len() - 1],
            flows.len() == 1,
            flows.last(),
        )
}

/// Whether Splunk fails a whole search for the window it sets, whatever its events are: its
/// first stage reads them in a window that Splunk refuses
/// ([`window_refused`](rows::window_refused)). A `search` further down sets none, and what
/// a subsearch does to the search around it is [`stops`]' to say.
pub(in crate::spl) open spec fn fails(s: Searched, of: plain::Pipeline) -> bool {
    of.stages@.len() > 0 && match of.stages@[0].does {
        plain::Does::Search(Some(search)) => rows::window_refused(s, search, false),
        plain::Does::Tstats(tstats) => tstats.terms matches Some(search) && rows::window_refused(
            s,
            search,
            true,
        ),
        _ => false,
    }
}

/// Whether the search as a whole may give `after`: no row where Splunk fails it for its
/// window, so not the 0 of a `stats count` over nothing either ("When any part fails the
/// run, the run gives no rows"); else what its pipeline may give. Where Splunk only may
/// fail it, [`pipeline_stops`] says so.
pub(in crate::spl) open spec fn whole_search(
    s: Searched,
    of: plain::Pipeline,
    after: Flow,
) -> bool {
    if fails(s, of) {
        after.rows.len() == 0
    } else {
        pipeline(s, of, after)
    }
}

/// A pipeline with no stage gives no rows.
pub(in crate::spl) proof fn lemma_no_stage(s: Searched, of: plain::Pipeline, after: Flow)
    requires
        of.stages@.len() == 0,
    ensures
        pipeline(s, of, after) <==> after == nothing(),
{
    if after == nothing() {
        let flows = seq![nothing()];
        assert(through(flows, 0) && chained(s, of, flows) && flows.last() == after);
    }
}

/// One stage more: the first `n + 1` stages give what the `n + 1`-th gives after what
/// the first `n` gave.
pub(in crate::spl) proof fn lemma_one_more(
    s: Searched,
    of: plain::Pipeline,
    n: nat,
    mid: Flow,
    after: Flow,
)
    requires
        n < of.stages@.len(),
        run(s, of, n, mid),
        step(s, of, n as int, mid, after),
    ensures
        run(s, of, n + 1, after),
{
    let flows = choose|flows: Seq<Flow>| #[trigger]
        through(flows, n) && chained(s, of, flows) && flows.last() == mid;
    let more = flows.push(after);
    assert forall|i: int| 0 <= i < more.len() - 1 && a_stage(#[trigger] of.stages@[i]) implies step(
        s,
        of,
        i,
        more[i],
        more[i + 1],
    ) by {
        if i < n {
            assert(more[i] == flows[i] && more[i + 1] == flows[i + 1]);
        } else {
            assert(more[i] == mid && more[i + 1] == after);
        }
    }
    assert(through(more, n + 1) && chained(s, of, more) && more.last() == after);
}

/// A table is itself in some order.
pub proof fn lemma_as_it_is(f: Flow)
    ensures
        in_some_order(f, f),
{
    let places = Seq::new(f.rows.len(), |i: int| i);
    assert(rows::picks(f.cols, f.rows, f.rows, places));
}

/// The order that is said is always one of those a stage may be given: what a command
/// gives of the table as it is, the stage may give. An `append` of streamed events is
/// apart.
pub(in crate::spl) proof fn lemma_step_as_it_is(
    s: Searched,
    of: plain::Pipeline,
    i: int,
    before: Flow,
    after: Flow,
)
    requires
        0 <= i < of.stages@.len(),
        command(s, of.stages@[i], i == 0, before, after),
        !(of.stages@[i].does is Append && streamed(of, i)),
    ensures
        step(s, of, i, before, after),
{
    lemma_as_it_is(before);
    assert(a_table(before));
}

/// And what the stages give, the pipeline may give.
pub(in crate::spl) proof fn lemma_pipeline_as_it_is(s: Searched, of: plain::Pipeline, after: Flow)
    requires
        run(s, of, of.stages@.len(), after),
    ensures
        pipeline(s, of, after),
{
    lemma_as_it_is(after);
    assert(a_table(after));
}

/// A box allows any table after it, and it may fail the search.
pub(in crate::spl) proof fn lemma_box_allows(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
    after: Flow,
)
    requires
        is_box(of),
    ensures
        command(s, of, first, before, after),
        stops(s, of, first, before),
{
}

} // verus!
