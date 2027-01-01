//! `stats` of `count`, `dc`, `values`, `sum`, `avg`, `min`, `max`, `stdev`, `var`, `earliest`,
//! `latest`, `first`, `last`, `list`, `range`, `percN` and `pN` of the fields that it names, and of
//! `count(eval(…))` of a condition, by the fields that it names.
//!
//! What is proved: the table has a row for each key, once, in the order of the keys' texts, and in
//! it what the meaning's `stats` gives ([`counted`], through
//! [`lemma_groups_flow`](super::counted_flow)). Splunk goes by the text of a value, so a key and
//! what `dc` and `values` read is one: 5 and `"5"` are one key, and 10 comes before 9. A key that is
//! a time, as after `bin _time span=1h`, stays one in the row, and its text is its seconds
//! ([`lemma_hours_flow`](super::counted_hours::lemma_hours_flow)).
//!
//! Left out of what is said, by name ([`told_stats`]):
//! - `exactpercN`, `median`, `sumsq`, `estdc`, `earliest_time` and `latest_time`, a pattern,
//!   and an option;
//! - a percentile of a share that is no whole number from 1 to 99 (`perc99.9`, `p05`), and one
//!   beside rows (`eventstats`), as `range` is there;
//! - `eval(…)` of what is no condition, or with another function than `count`;
//! - a function that is not written in small letters;
//! - one function of one text that is asked for twice;
//! - `sum`, `avg`, `range`, a spread and a percentile of a time, and `min` and `max` of a field that may hold texts;
//! - `earliest` and `latest` of rows whose `_time` is not known to be a time;
//! - `first`, `last` and `list` of a table whose order nobody says
//!   ([`turns_known`](super::counted_turns::turns_known)), and beside rows (`eventstats`);
//! - `list` of a field that may have several values, which a module puts in any order;
//! - neither `count` nor `dc` without `by`: of no value Splunk gives no row, and a module gives
//!   one without a field.
//!
//! Out of reach ([`stats_in_reach`]) is a row that a condition is not proved of, a table
//! whose field has more texts than a list can be counted to, a sum past 64 bits or a double, and a
//! table whose keys are times that do not stand as their texts do
//! ([`times_stand`](super::counted_hours::times_stand)): a time with a fraction, or before September
//! 2001, beside others, and a percentile of more than 100 values
//! ([`few_enough`](super::counted_shares::few_enough)), and a `range` of numbers that are no doubles
//! or whose difference is none ([`range_fits`](super::counted_range::range_fits)). So
//! is a `list` of a table where two rows of different values tie in its order
//! ([`lists_settled`](super::counted_lists::lists_settled)): a module puts them in any order, for
//! each aggregate and group by itself, and Splunk has one order of the rows.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::real_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::Lowering;
use super::assigned::has_char;
#[cfg(verus_keep_ghost)]
use super::beside_seen::is_beside_stage;
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::counted_amounts::{amounts, numbers_of};
#[cfg(verus_keep_ghost)]
use super::counted_ends::{
    as_ended, by_time, first_of, has_time, lemma_first_of, lemma_words_ended,
};
use super::counted_ends::{at_an_end, first_value};
#[cfg(verus_keep_ghost)]
use super::counted_flow::reads_numbered;
#[cfg(verus_keep_ghost)]
use super::counted_flow::{
    all_few, asks_read, core, groups_of, is_ask, is_groups, is_low, is_lowered, lemma_groups_flow,
    reads_doubles, reads_field, reads_first, reads_last, reads_numbers, reads_plain, reads_texts,
    runs_by, texts_read,
};
#[cfg(verus_keep_ghost)]
use super::counted_hours::{all_stand, hours_of, lemma_hours_flow, reads_key, times_stand};
use super::counted_listing::listing;
use super::counted_percents::percents_of;
#[cfg(verus_keep_ghost)]
use super::counted_percents::{lemma_percents, percents};
#[cfg(verus_keep_ghost)]
use super::counted_range::{after_least, lemma_ranges, ranges};
use super::counted_range::{all_doubles, less_the_least, low_column};
#[cfg(verus_keep_ghost)]
use super::counted_said::{
    ask_column, clock_column, clocked_cols, columns_of, grouped_cols, has_clock, keyed_groups,
    told_groups,
};
#[cfg(verus_keep_ghost)]
use super::counted_shares::lemma_share_read;
#[cfg(verus_keep_ghost)]
use super::counted_spreads::{is_spread, lemma_spread_read};
#[cfg(verus_keep_ghost)]
use super::counted_table::{all_ready, few_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::{Source, is_test, is_told_test, lemma_test_kept, rows_reached};
use super::counted_tests::{is_a_test, rows_if};
use super::counted_turns::{at_a_turn, last_value};
#[cfg(verus_keep_ghost)]
use super::counted_turns::{
    by_turn, is_ordered, last_of, lemma_last_of, lemma_words_turned, runs_so, turns_known,
};
use super::expression::Val;
use super::expression::texted::as_texts;
#[cfg(verus_keep_ghost)]
use super::expression::texted::in_order;
#[cfg(verus_keep_ghost)]
use super::expression::{as_tested, cut_free, lemma_cut_free_chain, test_said};
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, lemma_aside_goes_on, lemma_flows_on, lemma_goes_on_same,
    lemma_wider_flow, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{option, options_in, starred};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Function, Of, all_asked, asked, function, items_said, lasting, names_of, said_again,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command};
#[cfg(verus_keep_ghost)]
use super::meaning::values::typing::refused;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Layout, On, column_of, known_of};
#[cfg(verus_keep_ghost)]
use super::pins::is_held;
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{At, Counts, Expr, Item, Reads, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, reached, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, has_no_element};
use super::table::{Clock, Column, Kind, Running, Table, own, read_column};
#[cfg(verus_keep_ghost)]
use super::windowed::fails;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Keys, Order, Predicate, Term, int};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, aggregates_under, is_node, lemma_agg_plain, lemma_aggregate_says,
    lemma_group_says, lemma_order, lemma_order_key, lemma_set, says_aggregate, says_order,
};
#[cfg(verus_keep_ghost)]
use crate::made::{
    each, each_pair, lemma_absent, lemma_dressed_term, lemma_there, put_in, says_plan, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::repeated::by_value;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{Dir, ListKey, Method, MissingKey, OfOne, OnEmpty, Over, Place};

/// The names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// A function that is proved.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) enum Word {
    /// `count`, `c`.
    Count,
    /// `dc`, `distinct_count`.
    Distinct,
    /// `values`.
    Values,
    /// `sum`.
    Sum,
    /// `avg`, `mean`.
    Mean,
    /// `min`.
    Least,
    /// `max`.
    Greatest,
    /// `stdev`.
    Deviation,
    /// `stdevp`.
    DeviationAll,
    /// `var`.
    Variance,
    /// `varp`.
    VarianceAll,
    /// `earliest`.
    Earliest,
    /// `latest`.
    Latest,
    /// `first`.
    First,
    /// `last`.
    Last,
    /// `list`.
    List,
    /// `range`.
    Range,
    /// `perc95`, `p95`, and how many percent.
    Share(u8),
}

#[verus_verify]
impl Word {
    /// Whether it gives several values.
    #[verus_spec(r => ensures r == (self is Values || self is List))]
    const fn lists(self) -> bool {
        matches!(self, Self::Values | Self::List)
    }

    /// Whether it is another word for the same.
    #[verus_spec(r => ensures r == (self == other))]
    const fn is(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Self::Count, Self::Count)
                | (Self::Distinct, Self::Distinct)
                | (Self::Values, Self::Values)
                | (Self::Sum, Self::Sum)
                | (Self::Mean, Self::Mean)
                | (Self::Least, Self::Least)
                | (Self::Greatest, Self::Greatest)
                | (Self::Deviation, Self::Deviation)
                | (Self::DeviationAll, Self::DeviationAll)
                | (Self::Variance, Self::Variance)
                | (Self::VarianceAll, Self::VarianceAll)
                | (Self::Earliest, Self::Earliest)
                | (Self::Latest, Self::Latest)
                | (Self::First, Self::First)
                | (Self::Last, Self::Last)
                | (Self::List, Self::List)
                | (Self::Range, Self::Range)
        ) || matches!((self, other), (Self::Share(a), Self::Share(b)) if a == b)
    }

    /// Whether it goes by the time of the rows.
    #[verus_spec(r => ensures r == by_time(self.function()))]
    pub(super) const fn timed(self) -> bool {
        matches!(self, Self::Earliest | Self::Latest)
    }

    /// Whether it goes by the order of the table.
    #[verus_spec(r => ensures r == by_turn(self.function()))]
    const fn turns(self) -> bool {
        matches!(self, Self::First | Self::Last)
    }

    /// Whether it gives a number of no value too.
    #[verus_spec(r => ensures r == super::counted_said::counts_always(self.function()))]
    pub(super) const fn counts(self) -> bool {
        matches!(self, Self::Count | Self::Distinct)
    }

    /// Whether it is proved of a field of this kind.
    #[verus_spec(r =>
        ensures
            r == {
                &&& self is Sum || self is Mean || self is Share || self is Range || self.spreads() ==> !(kind is Time)
                &&& self is Least || self is Greatest ==> kind is Time || kind is Num
            },
    )]
    const fn reads(self, kind: Kind) -> bool {
        match self {
            Self::Sum
            | Self::Mean
            | Self::Deviation
            | Self::DeviationAll
            | Self::Variance
            | Self::VarianceAll
            | Self::Range
            | Self::Share(_) => !matches!(kind, Kind::Time),
            Self::Least | Self::Greatest => matches!(kind, Kind::Time | Kind::Num),
            Self::Count
            | Self::Distinct
            | Self::Values
            | Self::Earliest
            | Self::Latest
            | Self::First
            | Self::Last
            | Self::List => true,
        }
    }
}

/// What an aggregate that is proved reads.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) enum What<'a> {
    /// The rows.
    Rows,
    /// A field, and where its name is.
    Field(&'a At, &'a str),
    /// The rows that a condition holds of.
    If(&'a Expr),
}

/// An aggregate that is proved.
#[verus_verify]
pub(super) struct Ask<'a> {
    /// The column it makes.
    pub(super) name: String,
    pub(super) word: Word,
    pub(super) of: What<'a>,
    /// What it reads, as it is written.
    pub(super) text: &'a str,
}

verus! {

impl Word {
    /// The meaning's.
    pub(super) open spec fn function(self) -> Function {
        match self {
            Word::Count => Function::Count,
            Word::Distinct => Function::Distinct,
            Word::Values => Function::Values,
            Word::Sum => Function::Sum,
            Word::Mean => Function::Mean,
            Word::Least => Function::Least,
            Word::Greatest => Function::Greatest,
            Word::Deviation => Function::Deviation(Over::Sample),
            Word::DeviationAll => Function::Deviation(Over::Population),
            Word::Variance => Function::Variance(Over::Sample),
            Word::VarianceAll => Function::Variance(Over::Population),
            Word::Earliest => Function::Earliest,
            Word::Latest => Function::Latest,
            Word::First => Function::First,
            Word::Last => Function::Last,
            Word::List => Function::List,
            Word::Range => Function::Range,
            Word::Share(n) => Function::Percentile(real_value(n as int, 1)),
        }
    }

    /// Whether it is a spread.
    pub(super) open spec fn spreads(self) -> bool {
        is_spread(self.function())
    }
}

impl Ask<'_> {
    /// The meaning's.
    pub(super) open spec fn asked(self) -> Asked {
        Asked {
            name: self.name@,
            function: self.word.function(),
            of: match self.of {
                What::Rows => Of::Rows,
                What::Field(_, name) => Of::Field(name@),
                What::If(e) => Of::Says(*e),
            },
            text: self.text@,
        }
    }
}

/// Whether each that reads a condition counts.
pub(in crate::spl) open spec fn are_fit(asks: Seq<Ask>) -> bool {
    forall|k: int| 0 <= k < asks.len() ==> is_fit(#[trigger] asks[k])
}

/// Whether one does.
pub(in crate::spl) open spec fn is_fit(ask: Ask) -> bool {
    &&& ask.of is If ==> ask.word is Count
    &&& ask.word is Range ==> ask.of is Field
    &&& ask.word matches Word::Share(n) ==> 0 < n < 100
}

/// Some of them.
pub(in crate::spl) open spec fn asked_all(asks: Seq<Ask>) -> Seq<Asked> {
    asks.map_values(|a: Ask| a.asked())
}

// ---- What is said
/// Whether a word is a function that is proved.
pub(in crate::spl) open spec fn is_word(w: Text) -> bool {
    ||| w == "count"@ || w == "c"@ || w == "dc"@ || w == "distinct_count"@ || w == "values"@
    ||| w == "sum"@ || w == "avg"@ || w == "mean"@ || w == "min"@ || w == "max"@
    ||| w == "stdev"@ || w == "stdevp"@ || w == "var"@ || w == "varp"@
    ||| w == "earliest"@ || w == "latest"@ || w == "first"@ || w == "last"@
    ||| w == "list"@ || w == "range"@
    ||| percents(w) is Some
}

/// Whether a name is one of a field.
pub open spec fn is_plain_name(name: Text) -> bool {
    name.len() > 0 && !starred(name)
}

/// Whether an item is one that is proved.
pub(in crate::spl) open spec fn is_plain_item(item: Item) -> bool {
    &&& item.same is Some
    &&& item.asks matches Some(a) && {
        &&& is_word(a.function@)
        &&& a.alias matches Some(name) ==> is_plain_name(name@)
        &&& match a.of {
            None => a.function@ == "count"@ || a.function@ == "c"@,
            Some(Reads::Name(_, name)) => is_plain_name(name@),
            Some(Reads::Call { word, inner: Some(e), .. }) => (a.function@ == "count"@
                || a.function@ == "c"@) && word@ == "eval"@ && a.alias is Some && is_test(e),
            _ => false,
        }
    }
}

/// Whether something is said of a `stats`.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_stats(cols: Layout, of: Stage, counts: Counts) -> bool {
    &&& of.name@ == "stats"@ && of.options@.len() == 0
    &&& !counts.has_where && counts.over@.len() == 0
    &&& counts.items@.len() > 0
    &&& forall|i: int| 0 <= i < counts.items@.len() ==> is_plain_item(#[trigger] counts.items@[i])
    &&& forall|i: int|
        0 <= i < counts.items@.len() ==> !#[trigger] said_again(all_asked(counts.items@), i)
    &&& counts.by matches Some(by) && keyed_groups(cols, texts_of(by@), all_asked(counts.items@))
}

/// Whether the rows of a table have no more texts than it can count, and what is summed of them is
/// ready.
pub(in crate::spl) open spec fn stats_in_reach(
    s: Searched,
    cols: Layout,
    counts: Counts,
    rows: Seq<opentide_semantics::value::Record>,
) -> bool {
    &&& few_texts(s, cols, all_asked(counts.items@), rows)
    &&& rows_reached(s, cols, all_asked(counts.items@), rows)
    &&& counts.by matches Some(by) ==> all_ready(
        s,
        cols,
        texts_of(by@),
        all_asked(counts.items@),
        rows,
    ) && times_stand(s, cols, texts_of(by@), rows)
}

/// The words are in small letters.
#[verifier::spinoff_prover]
proof fn lemma_small()
    ensures
        fold(Case::Ascii, "count"@) == "count"@,
        fold(Case::Ascii, "c"@) == "c"@,
        fold(Case::Ascii, "dc"@) == "dc"@,
        fold(Case::Ascii, "distinct_count"@) == "distinct_count"@,
        fold(Case::Ascii, "values"@) == "values"@,
        fold(Case::Ascii, "sum"@) == "sum"@,
        fold(Case::Ascii, "avg"@) == "avg"@,
        fold(Case::Ascii, "mean"@) == "mean"@,
        fold(Case::Ascii, "min"@) == "min"@,
        fold(Case::Ascii, "max"@) == "max"@,
        fold(Case::Ascii, "stdev"@) == "stdev"@,
        fold(Case::Ascii, "stdevp"@) == "stdevp"@,
        fold(Case::Ascii, "var"@) == "var"@,
        fold(Case::Ascii, "varp"@) == "varp"@,
{
    letters!["count" "c" "dc" "distinct_count" "values" "sum" "avg" "mean" "min" "max" "stdev" "stdevp" "var" "varp"];
    assert(fold(Case::Ascii, "stdev"@) =~= "stdev"@);
    assert(fold(Case::Ascii, "stdevp"@) =~= "stdevp"@);
    assert(fold(Case::Ascii, "var"@) =~= "var"@);
    assert(fold(Case::Ascii, "varp"@) =~= "varp"@);
    assert(fold(Case::Ascii, "count"@) =~= "count"@);
    assert(fold(Case::Ascii, "c"@) =~= "c"@);
    assert(fold(Case::Ascii, "dc"@) =~= "dc"@);
    assert(fold(Case::Ascii, "distinct_count"@) =~= "distinct_count"@);
    assert(fold(Case::Ascii, "values"@) =~= "values"@);
    assert(fold(Case::Ascii, "sum"@) =~= "sum"@);
    assert(fold(Case::Ascii, "avg"@) =~= "avg"@);
    assert(fold(Case::Ascii, "mean"@) =~= "mean"@);
    assert(fold(Case::Ascii, "min"@) =~= "min"@);
    assert(fold(Case::Ascii, "max"@) =~= "max"@);
}

/// The words of what counts, and `values`.
#[verifier::spinoff_prover]
proof fn lemma_words_counted()
    ensures
        function("count"@) == Some(Function::Count),
        function("c"@) == Some(Function::Count),
        function("dc"@) == Some(Function::Distinct),
        function("distinct_count"@) == Some(Function::Distinct),
        function("values"@) == Some(Function::Values),
{
    hide(fold);
    lemma_small();
    letters!["count" "c" "dc" "distinct_count" "estdc" "sum" "avg" "mean" "sumsq" "min" "max" "range" "stdev" "stdevp" "var" "varp" "median" "values"];
    assert("values"@[0] == 'v' && "values"@[2] == 'l');
    assert("dc"@[0] == 'd' && "distinct_count"@.len() == 14);
}

/// The words of what adds and compares.
#[verifier::spinoff_prover]
proof fn lemma_words_summed()
    ensures
        function("sum"@) == Some(Function::Sum),
        function("avg"@) == Some(Function::Mean),
        function("mean"@) == Some(Function::Mean),
        function("min"@) == Some(Function::Least),
        function("max"@) == Some(Function::Greatest),
{
    hide(fold);
    lemma_small();
    letters!["count" "c" "dc" "distinct_count" "estdc" "sum" "avg" "mean" "sumsq" "min" "max"];
    assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[1] == 'i' && "max"@[1] == 'a');
    assert("mean"@.len() == 4 && "min"@.len() == 3 && "count"@.len() == 5 && "dc"@.len() == 2);
}

/// The words of a spread.
#[verifier::spinoff_prover]
proof fn lemma_words_spread()
    ensures
        function("stdev"@) == Some(Function::Deviation(Over::Sample)),
        function("stdevp"@) == Some(Function::Deviation(Over::Population)),
        function("var"@) == Some(Function::Variance(Over::Sample)),
        function("varp"@) == Some(Function::Variance(Over::Population)),
{
    hide(fold);
    lemma_small();
    letters!["count" "c" "dc" "distinct_count" "estdc" "sum" "avg" "mean" "sumsq" "min" "max" "range" "stdev" "stdevp" "var" "varp"];
    assert("stdev"@.len() == 5 && "stdev"@[0] == 's' && "stdev"@[1] == 't');
    assert("stdevp"@.len() == 6 && "stdevp"@[0] == 's');
    assert("var"@.len() == 3 && "var"@[0] == 'v');
    assert("varp"@.len() == 4 && "varp"@[0] == 'v');
}

/// The word of what lies between the least and the greatest.
#[verifier::spinoff_prover]
proof fn lemma_words_range()
    ensures
        function("range"@) == Some(Function::Range),
{
    hide(fold);
    letters!["count" "c" "dc" "distinct_count" "estdc" "sum" "avg" "mean" "sumsq" "min" "max" "range"];
    assert(fold(Case::Ascii, "range"@) =~= "range"@) by {
        reveal(fold);
    }
    assert("range"@.len() == 5 && "range"@[0] == 'r');
}

/// The words are the functions.
pub(in crate::spl) proof fn lemma_words()
    ensures
        function("count"@) == Some(Function::Count),
        function("c"@) == Some(Function::Count),
        function("dc"@) == Some(Function::Distinct),
        function("distinct_count"@) == Some(Function::Distinct),
        function("values"@) == Some(Function::Values),
        function("sum"@) == Some(Function::Sum),
        function("avg"@) == Some(Function::Mean),
        function("mean"@) == Some(Function::Mean),
        function("min"@) == Some(Function::Least),
        function("max"@) == Some(Function::Greatest),
        function("stdev"@) == Some(Function::Deviation(Over::Sample)),
        function("stdevp"@) == Some(Function::Deviation(Over::Population)),
        function("var"@) == Some(Function::Variance(Over::Sample)),
        function("varp"@) == Some(Function::Variance(Over::Population)),
        function("earliest"@) == Some(Function::Earliest),
        function("latest"@) == Some(Function::Latest),
        function("first"@) == Some(Function::First),
        function("last"@) == Some(Function::Last),
        function("list"@) == Some(Function::List),
        function("range"@) == Some(Function::Range),
{
    lemma_words_range();
    lemma_words_counted();
    lemma_words_summed();
    lemma_words_spread();
    lemma_words_ended();
    lemma_words_turned();
}

} // verus!

// ---- What is asked
/// The function of a word.
#[verus_spec(r =>
    ensures
        is_word(name@) ==> r is Some,
        r matches Some(w) ==> function(name@) == Some(w.function()),
        r matches Some(w) ==> (w is Count <==> name@ == "count"@ || name@ == "c"@),
        r matches Some(Word::Share(n)) ==> 0 < n < 100,
)]
fn word(name: &str) -> Option<Word> {
    proof! {
        lemma_words();
        letters!["count" "c" "dc" "distinct_count" "values" "sum" "avg" "mean" "min" "max" "stdev" "stdevp" "var" "varp" "earliest" "latest" "first" "last" "list" "range"];
        assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "mean"@[0] == 'm' && "min"@[0] == 'm' && "max"@[0] == 'm');
        assert("dc"@[0] != "c"@[0] && "dc"@.len() != "count"@.len());
    }
    if name == "count" || name == "c" {
        Some(Word::Count)
    } else if name == "dc" || name == "distinct_count" {
        Some(Word::Distinct)
    } else if name == "values" {
        Some(Word::Values)
    } else if name == "sum" {
        Some(Word::Sum)
    } else if name == "avg" || name == "mean" {
        Some(Word::Mean)
    } else if name == "min" {
        Some(Word::Least)
    } else if name == "max" {
        Some(Word::Greatest)
    } else if name == "stdev" {
        Some(Word::Deviation)
    } else if name == "stdevp" {
        Some(Word::DeviationAll)
    } else if name == "var" {
        Some(Word::Variance)
    } else if name == "varp" {
        Some(Word::VarianceAll)
    } else if name == "earliest" {
        Some(Word::Earliest)
    } else if name == "latest" {
        Some(Word::Latest)
    } else if name == "first" {
        Some(Word::First)
    } else if name == "last" {
        Some(Word::Last)
    } else if name == "list" {
        Some(Word::List)
    } else if name == "range" {
        Some(Word::Range)
    } else {
        let n = percents_of(name)?;
        Some(Word::Share(n))
    }
}

/// `count(x)`: the column that an aggregate makes without `as`.
#[verus_spec(r => ensures r@ == word@ + "("@ + of@ + ")"@)]
fn called(word: &str, of: &str) -> String {
    let mut r = word.to_owned();
    r.push('(');
    r.push_str(of);
    r.push(')');
    proof! {
        letters!["(" ")"];
        assert(r@ =~= word@ + "("@ + of@ + ")"@);
    }
    r
}

/// Whether a name is one of a field.
#[verus_spec(r => ensures r == is_plain_name(name@))]
pub(super) fn is_name(name: &str) -> bool {
    !name.is_empty() && !has_char(name, '*')
}

/// An item, where it is proved.
#[verus_spec(r =>
    ensures
        is_plain_item(*item) ==> r is Some,
        r matches Some(a) ==> asked(*item) == Some(a.asked()) && is_fit(a),
)]
fn read(item: &Item) -> Option<Ask<'_>> {
    let (Some((_, text)), Some(asks)) = (&item.same, &item.asks) else {
        return None;
    };
    let word = word(&asks.function)?;
    let of = match &asks.of {
        None => {
            if !word.is(Word::Count) {
                return None;
            }
            What::Rows
        }
        Some(Reads::Name(at, name)) => {
            if !is_name(name) {
                return None;
            }
            What::Field(at, name.as_str())
        }
        Some(Reads::Call {
            word: of,
            inner: Some(inner),
            ..
        }) => {
            if !word.is(Word::Count) || of.as_str() != "eval" || !is_a_test(inner) {
                return None;
            }
            What::If(inner)
        }
        _ => return None,
    };
    let name = match (&asks.alias, of) {
        (Some(alias), _) => {
            if !is_name(alias) {
                return None;
            }
            alias.clone()
        }
        (None, What::Rows) => asks.function.clone(),
        (None, What::Field(_, of)) => called(&asks.function, of),
        (None, What::If(_)) => return None,
    };
    Some(Ask {
        name,
        word,
        of,
        text,
    })
}

/// The items, where each is proved.
#[verus_spec(r =>
    ensures
        (forall|i: int| 0 <= i < items@.len() ==> is_plain_item(#[trigger] items@[i])) ==> r is Some,
        r matches Some(asks) ==> asked_all(asks@) == all_asked(items@) && are_fit(asks@),
)]
pub(super) fn read_all(items: &[Item]) -> Option<Vec<Ask<'_>>> {
    let mut asks: Vec<Ask<'_>> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            asks@.len() == i,
            are_fit(asks@),
            forall|k: int| 0 <= k < i ==> asked(items@[k]) == Some((#[trigger] asks@[k]).asked()),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let ask = read(&items[i])?;
        asks.push(ask);
        i += 1;
    }
    proof! { assert(asked_all(asks@) =~= all_asked(items@)); }
    Some(asks)
}

/// Whether a name is among some.
#[verus_spec(r => ensures r == texts_of(names@).contains(name@))]
pub(super) fn among(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] texts_of(names@)[k] != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! { assert(texts_of(names@)[i as int] == names@[i as int]@); }
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the fields after `by` are proved as keys: a time is one where `clocks` says so.
#[verus_spec(r =>
    ensures
        !r ==> !(meaning::stages::statistics::keys_said(texts_of(names@)) && (!clocks ==> forall|i: int|
            0 <= i < names@.len() ==> !(known_of(cols_of(*table), #[trigger] texts_of(names@)[i]).kind is Time))),
)]
pub(super) fn are_keys(names: &[String], table: &Table, clocks: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! { assert(texts_of(names@)[i as int] == name@); }
        if !is_name(name) || (!clocks && matches!(table.column(name).kind, Kind::Time)) {
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < names@.len(),
                name@ == texts_of(names@)[i as int],
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(texts_of(names@)[j as int] == names@[j as int]@); }
            if names[j].as_str() == name {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Whether the rows have a time that is known to be one.
#[verus_spec(r => ensures r == has_time(cols_of(*table)))]
fn is_timely(table: &Table) -> bool {
    !matches!(table.clock, Clock::Gone) && matches!(table.column("_time").kind, Kind::Time)
}

/// Whether the aggregates are proved beside these keys. Where they stand beside rows, none has to
/// give something of nothing, and none goes by the order of the table.
#[verus_spec(r =>
    ensures
        !r ==> {
            let all = asked_all(asks@);
            ||| all.len() == 0
            ||| !names_of(all).no_duplicates()
            ||| exists|i: int| 0 <= i < all.len() && #[trigger] said_again(all, i)
            ||| exists|i: int| 0 <= i < all.len() && texts_of(names@).contains((#[trigger] all[i]).name)
            ||| !beside && names@.len() == 0 && forall|i: int| 0 <= i < all.len() ==> !super::counted_said::counts_always((#[trigger] all[i]).function)
            ||| beside && exists|i: int| 0 <= i < all.len() && !super::counted_said::is_told(cols_of(*table), #[trigger] all[i])
            ||| exists|i: int| 0 <= i < all.len() && !super::counted_said::is_said(cols_of(*table), #[trigger] all[i])
        },
)]
pub(super) fn are_asks(asks: &[Ask], names: &[String], table: &Table, beside: bool) -> bool {
    proof_decl! { let ghost all = asked_all(asks@); }
    let mut counts = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks@.len(),
            all == asked_all(asks@),
            !counts ==> forall|k: int| 0 <= k < i ==> !super::counted_said::counts_always((#[trigger] all[k]).function),
        decreases asks@.len() - i,
    ))]
    while i < asks.len() {
        let ask = &asks[i];
        proof! { assert(all[i as int] == ask.asked()); }
        if ask.word.counts() {
            counts = true;
        }
        let read = match ask.of {
            What::Field(_, of) => ask.word.reads(table.column(of).kind),
            _ => true,
        };
        let listed = matches!(ask.word, Word::List);
        let several = match ask.of {
            What::Field(_, of) => table.column(of).list,
            _ => true,
        };
        if !read || (ask.word.timed() && !is_timely(table)) {
            return false;
        }
        if (beside
            && (ask.word.turns() || listed || matches!(ask.word, Word::Share(_) | Word::Range)))
            || (listed && several)
        {
            return false;
        }
        if among(names, &ask.name) {
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < asks@.len(),
                all == asked_all(asks@),
                all[i as int] == ask.asked(),
            decreases i - j,
        ))]
        while j < i {
            let other = &asks[j];
            proof! { assert(all[j as int] == other.asked()); }
            if other.name.as_str() == ask.name.as_str() {
                proof! {
                    assert(names_of(all)[i as int] == ask.name@);
                    assert(names_of(all)[j as int] == other.name@);
                }
                return false;
            }
            if other.word.is(ask.word) && other.text == ask.text {
                proof! {
                    assert(all[i as int].function == all[j as int].function);
                    assert(said_again(all, j as int));
                }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    !asks.is_empty() && (counts || beside || !names.is_empty())
}

// ---- What is read
/// A field with its place in the search.
#[verus_spec(r =>
    ensures
        r.kind == of.kind && r.list == of.list,
        forall|w: World, there: Scope, v: Value| #[trigger] worth(w, of.term, there, v) ==> worth(w, r.term, there, v),
)]
fn placed(of: Val, at: &At) -> Val {
    proof_decl! { let ghost was = of.term; }
    let term = of.term.at(at.span, &at.via);
    proof! {
        assert forall|w: World, there: Scope, v: Value| #[trigger] worth(w, was, there, v) implies worth(w, term, there, v) by {
            assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies crate::told::gives(w, x, there, v) by {
                lemma_dressed_term(term.formal(), was.formal(), x);
            }
        }
    }
    Val {
        term,
        kind: of.kind,
        list: of.list,
        types: of.types,
        check: of.check,
        whole: of.whole,
        whole_of: of.whole_of,
    }
}

/// The texts of a field: a time is its seconds.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of.term, at, v) && in_order(as_tested(of.kind, v)) ==> worth(w, r, at, texts_read(of.kind, v)),
)]
pub(super) fn texts(of: &Val) -> Term {
    if matches!(of.kind, Kind::Str) {
        return of.term.again();
    }
    let plain = of.plain();
    proof_decl! { let ghost read = plain; }
    let r = as_texts(plain);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of.term, at, v) && in_order(as_tested(of.kind, v)) implies worth(w, r, at, texts_read(of.kind, v)) by {
            assert(worth(w, read, at, as_tested(of.kind, v)));
        }
    }
    r
}

/// The columns and the terms of the keys, and whether one may have several values.
#[verus_spec(r =>
    ensures
        r.0@.len() == names@.len(),
        forall|k: int| 0 <= k < names@.len() ==> {
            &&& (#[trigger] r.0@[k]).0@ == column_of(names@[k]@)
            &&& reads_key(*me, *table, names@[k]@, r.0@[k].1)
        },
        !r.1 && me.elements() == Map::<Text, Text>::empty() ==> forall|k: int|
            0 <= k < names@.len() ==> !known_of(cols_of(*table), (#[trigger] names@[k])@).list,
)]
fn keys(me: &Lowering, names: &[String], table: &Table) -> (Vec<(String, Term)>, bool) {
    let mut all: Vec<(String, Term)> = Vec::new();
    let mut lists = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> {
                &&& (#[trigger] all@[k]).0@ == column_of(names@[k]@)
                &&& reads_key(*me, *table, names@[k]@, all@[k].1)
            },
            !lists && me.elements() == Map::<Text, Text>::empty() ==> forall|k: int|
                0 <= k < i ==> !known_of(cols_of(*table), (#[trigger] names@[k])@).list,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        let of = me.field(name, table);
        lists = lists || of.list;
        let term = if matches!(of.kind, Kind::Time) {
            of.term.again()
        } else {
            texts(&of)
        };
        proof! { assert(reads_key(*me, *table, name@, term)); }
        all.push((own(name), term));
        i += 1;
    }
    (all, lists)
}

/// The order of the rows after: by the keys, upwards.
#[verus_spec(r => ensures runs_by(r, texts_of(names@)))]
fn sorted(names: &[String]) -> Running {
    let mut all: Vec<(Term, bool)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> {
                &&& !(#[trigger] all@[k]).1
                &&& super::table::reads(all@[k].0, column_of(names@[k]@))
                &&& all@[k].0.formal() == super::pins::field_json(column_of(names@[k]@))
            },
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        all.push((read_column(&own(names[i].as_str())), false));
        i += 1;
    }
    Running::By(all)
}

verus! {

/// What is known of an aggregate's column, as one name.
#[verifier::opaque]
pub(in crate::spl) open spec fn shut_column(cols: Layout, a: Asked) -> Column {
    ask_column(cols, a)
}

/// It is that.
proof fn lemma_shut(cols: Layout, asks: Seq<Asked>)
    ensures
        forall|j: int|
            0 <= j < asks.len() ==> shut_column(cols, #[trigger] asks[j]) == ask_column(
                cols,
                asks[j],
            ),
{
    reveal(shut_column);
}

} // verus!

/// What is known of an aggregate's column.
#[verus_spec(r =>
    requires
        is_fit(*ask),
    ensures
        r == ask_column(cols_of(*table), ask.asked()),
        r == shut_column(cols_of(*table), ask.asked()),
)]
pub(super) fn ask_known(ask: &Ask, table: &Table) -> Column {
    proof! { reveal(shut_column); }
    if ask.word.lists() {
        return Column::TEXT;
    }
    let kind = match ask.of {
        What::Field(_, of) => table.column(of).kind,
        _ => Kind::Num,
    };
    if ask.word.timed() || ask.word.turns() {
        return Column::one(kind);
    }
    if matches!(kind, Kind::Time) && matches!(ask.word, Word::Least | Word::Greatest) {
        return Column::one(Kind::Time);
    }
    Column::one(Kind::Num)
}

/// What is known of the columns after.
#[verus_spec(r =>
    requires
        are_fit(asks@),
    ensures
        ({
            let (by, all) = (texts_of(names@), asked_all(asks@));
            by.no_duplicates() && names_of(all).no_duplicates() && (forall|j: int|
                0 <= j < all.len() ==> !by.contains((#[trigger] all[j]).name)) ==> {
                &&& r.known().dom() == by.to_set().union(names_of(all).to_set())
                &&& forall|i: int| 0 <= i < by.len() ==> r.known()[#[trigger] by[i]] == clock_column(known_of(cols_of(*table), by[i]))
                &&& forall|j: int| 0 <= j < all.len() ==> r.known()[(#[trigger] all[j]).name] == ask_column(cols_of(*table), all[j])
            }
        }),
)]
fn columns(names: &[String], asks: &[Ask], table: &Table) -> Columns {
    proof_decl! {
        let ghost by = texts_of(names@);
        let ghost all = asked_all(asks@);
        let ghost cols = cols_of(*table);
        let ghost so = by.no_duplicates() && names_of(all).no_duplicates() && (forall|j: int|
            0 <= j < all.len() ==> !by.contains((#[trigger] all[j]).name));
    }
    let mut r = Columns::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            by == texts_of(names@),
            cols == cols_of(*table),
            so ==> by.no_duplicates(),
            forall|name: Text| #[trigger] r.known().contains_key(name) <==> exists|k: int| 0 <= k < i && #[trigger] by[k] == name,
            so ==> forall|k: int| 0 <= k < i ==> r.known()[#[trigger] by[k]] == clock_column(known_of(cols, by[k])),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! { assert(by[i as int] == name@); }
        let of = table.column(name);
        let kind = match of.kind {
            Kind::Str => Kind::Str,
            Kind::Time => Kind::Time,
            _ => Kind::Text,
        };
        r.insert(
            name,
            Column {
                kind,
                list: false,
                evaluated: of.evaluated,
            },
        );
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            are_fit(asks@),
            cols == cols_of(*table),
            by.len() == names@.len(),
            all == asked_all(asks@),
            so ==> names_of(all).no_duplicates() && (forall|j: int| 0 <= j < all.len() ==> !by.contains((#[trigger] all[j]).name)),
            forall|name: Text| #[trigger] r.known().contains_key(name) <==> (exists|k: int| 0 <= k < by.len() && #[trigger] by[k] == name)
                || (exists|k: int| 0 <= k < j && (#[trigger] all[k]).name == name),
            so ==> forall|k: int| 0 <= k < by.len() ==> r.known()[#[trigger] by[k]] == clock_column(known_of(cols, by[k])),
            so ==> forall|k: int| 0 <= k < j ==> r.known()[(#[trigger] all[k]).name] == shut_column(cols, all[k]),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        let ask = &asks[j];
        proof! {
            assert(all[j as int] == ask.asked());
            if so {
                assert forall|k: int| 0 <= k < j implies (#[trigger] all[k]).name != ask.name@ by {
                    assert(names_of(all)[k] == all[k].name);
                    assert(names_of(all)[j as int] == ask.name@);
                }
                assert forall|k: int| 0 <= k < by.len() implies #[trigger] by[k] != ask.name@ by {
                    assert(by.contains(by[k]));
                }
            }
        }
        let column = ask_known(ask, table);
        r.insert(&ask.name, column);
        j += 1;
    }
    proof! {
        lemma_shut(cols, all);
        assert(r.known().dom() =~= by.to_set().union(names_of(all).to_set())) by {
            assert forall|name: Text| r.known().contains_key(name) <==> by.contains(name) || names_of(all).contains(name) by {
                if names_of(all).contains(name) {
                    let k = choose|k: int| 0 <= k < names_of(all).len() && names_of(all)[k] == name;
                    assert(all[k].name == name);
                }
                if exists|k: int| 0 <= k < all.len() && (#[trigger] all[k]).name == name {
                    let k = choose|k: int| 0 <= k < all.len() && (#[trigger] all[k]).name == name;
                    assert(names_of(all)[k] == name);
                }
            }
        }
    }
    r
}

verus! {

// ---- The aggregates
/// The columns that some aggregates make.
pub(in crate::spl) open spec fn ask_columns(asks: Seq<Asked>) -> Seq<Text> {
    asks.map_values(|a: Asked| column_of(a.name))
}

/// Whether an aggregate of a draft is the one that is asked.
pub(in crate::spl) open spec fn is_made(
    me: Lowering,
    from: Table,
    ask: Asked,
    name: Text,
    t: Source,
    r: Aggregate,
) -> bool {
    &&& forall|a: means::Aggregate| #[trigger]
        says_aggregate(r.formal(), a) ==> is_ask(cols_of(from), ask, name, t, a) && (is_ordered(ask)
            ==> runs_so(from.order, a))
    &&& ask.of matches Of::Says(e) ==> t matches Source::If(p) && test_said(me, from, e, p)
    &&& ask.of matches Of::Field(name) ==> t matches Source::Of(t)
        && if super::counted_said::is_raw(ask.function) {
        reads_field(me, from, name, t)
    } else if ask.function is Percentile {
        reads_numbered(me, from, name, t)
    } else if super::counted_said::adds(ask.function) {
        reads_numbers(me, from, name, t)
    } else if by_time(ask.function) {
        reads_first(me, from, name, t)
    } else if by_turn(ask.function) {
        reads_last(me, from, name, t)
    } else if ask.function is List {
        reads_plain(me, from, name, t)
    } else if ask.function is Range {
        reads_doubles(me, from, name, t)
    } else {
        reads_texts(me, from, name, t)
    }
}

/// An aggregate of the rows is read as it is.
#[verifier::spinoff_prover]
proof fn lemma_rows_read(cols: Layout, ask: Asked, name: Text, j: formal::Json, a: means::Aggregate)
    requires
        ask.of is Rows,
        j == aggregate_json(name, Agg::Rows),
        says_aggregate(j, a),
    ensures
        is_ask(cols, ask, name, Source::Rows, a),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "count" "empty" "skip_missing"];
    let all = seq![("name"@, formal::Json::Str(name)), ("agg"@, formal::Json::Str("count"@))];
    assert(j->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_aggregate_says(j, a);
    assert(get(j, "agg"@) == Some(formal::Json::Str("count"@)));
    lemma_agg_plain(j, a.agg, "count"@);
    assert(get(j, "of"@) is None);
    assert(get(j, "where"@) is None);
    assert(get(j, "order"@) is None);
    assert(get(j, "estimate"@) is None);
}

/// What an aggregate of a field has under each name.
pub(super) open spec fn field_members(j: formal::Json, name: Text, word: Text, t: Term) -> bool {
    &&& get(j, "name"@) == Some(formal::Json::Str(name))
    &&& get(j, "agg"@) == Some(formal::Json::Str(word))
    &&& get(j, "of"@) == Some(t.formal())
    &&& get(j, "where"@) is None
    &&& get(j, "estimate"@) is None
    &&& get(j, "max"@) is None
}

/// They are those of an aggregate that reads a value as it is.
#[verifier::spinoff_prover]
proof fn lemma_time_members(name: Text, word: Text, agg: Agg, t: Term, r: formal::Json)
    requires
        agg.says() == (word, Seq::<(Seq<char>, formal::Json)>::empty()),
        agg.reads() == Some(t),
        r == aggregate_json(name, agg),
    ensures
        field_members(r, name, word, t),
        get(r, "order"@) is None,
        get(r, "empty"@) is None,
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "empty"];
    let all = seq![
        ("name"@, formal::Json::Str(name)),
        ("agg"@, formal::Json::Str(word)),
        ("of"@, t.formal()),
    ];
    assert(r->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
}

/// They are those of the aggregate, each value of a list being one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_field_members(name: Text, word: Text, agg: Agg, t: Term, r: formal::Json)
    requires
        agg.says() == (word, Seq::<(Seq<char>, formal::Json)>::empty()),
        agg.reads() == Some(t),
        put_in(aggregate_json(name, agg), "elements"@, formal::Json::Str("each"@), r),
    ensures
        r is Object,
        field_members(r, name, word, t),
        has_key(r, "elements"@),
        get(r, "order"@) is None,
        get(r, "empty"@) is None,
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "empty"];
    let j = aggregate_json(name, agg);
    let all = seq![
        ("name"@, formal::Json::Str(name)),
        ("agg"@, formal::Json::Str(word)),
        ("of"@, t.formal()),
    ];
    assert(j->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(j, "where"@) is None);
    assert(get(j, "order"@) is None);
    assert(get(j, "estimate"@) is None);
    assert(get(j, "max"@) is None);
    assert(get(j, "empty"@) is None);
    assert("name"@ != "elements"@ && "agg"@ != "elements"@ && "of"@ != "elements"@);
    assert("where"@ != "elements"@ && "order"@ != "elements"@ && "max"@ != "elements"@);
    assert("estimate"@.len() == 8 && "elements"@.len() == 8);
    assert("estimate"@[1] != "elements"@[1]);
    assert("empty"@ != "elements"@);
    assert(get(r, "name"@) == get(j, "name"@));
    assert(get(r, "agg"@) == get(j, "agg"@));
    assert(get(r, "of"@) == get(j, "of"@));
    assert(get(r, "where"@) == get(j, "where"@));
    assert(get(r, "order"@) == get(j, "order"@));
    assert(get(r, "max"@) == get(j, "max"@));
    assert(get(r, "estimate"@) == get(j, "estimate"@));
    assert(get(r, "empty"@) == get(j, "empty"@));
}

/// The module's word of a function of a field that needs no order.
spec fn is_agg(f: Function, word: Text) -> bool {
    match f {
        Function::Count => word == "count"@,
        Function::Distinct => word == "distinct"@,
        Function::Sum => word == "sum"@,
        Function::Mean => word == "avg"@,
        Function::Least => word == "min"@,
        Function::Greatest | Function::Range => word == "max"@,
        _ => false,
    }
}

/// Such an aggregate of a field is read as it is.
#[verifier::spinoff_prover]
proof fn lemma_field_read(
    cols: Layout,
    ask: Asked,
    name: Text,
    word: Text,
    t: Term,
    j: formal::Json,
    a: means::Aggregate,
)
    requires
        ask.of is Field,
        is_agg(ask.function, word),
        has_key(j, "elements"@) || super::counted_said::is_timed(cols, ask),
        field_members(j, name, word, t),
        get(j, "order"@) is None,
        get(j, "empty"@) is None,
        says_aggregate(j, a),
    ensures
        is_ask(cols, ask, name, Source::Of(t), a),
{
    lemma_aggregate_says(j, a);
    lemma_agg_plain(j, a.agg, word);
}

/// The order of `values`: by the values, upwards.
spec fn is_value_order(order: Order) -> bool {
    order.0@.len() == 1 && {
        let k = order.0@[0];
        &&& k.0.formal() == formal::Json::Object(seq![("element"@, formal::Json::Str("value"@))])
        &&& forall|x: means::Term| #[trigger]
            says_term(k.0.formal(), x) ==> x == means::Term::Element("value"@)
        &&& k.1.formal() == Dir::Asc.formal()
        &&& k.2.formal() == Place::Last.formal()
    }
}

/// It is read so.
#[verifier::spinoff_prover]
proof fn lemma_value_order(order: Order, a: means::Aggregate)
    requires
        is_value_order(order),
        a.order matches Some(o) && says_order(order.formal(), o),
    ensures
        forall|w: World| #[trigger] by_value(w, a),
{
    let o = a.order->0;
    lemma_order(order, o);
    let keys = o->Set_0;
    lemma_order_key(order.0@[0], keys[0]);
    lemma_set::<Dir>(Dir::Asc, keys[0].dir);
    lemma_set::<Place>(Place::Last, keys[0].missing);
    assert(keys[0].by == means::Term::Element("value"@));
    assert forall|w: World| #[trigger] by_value(w, a) by {
        crate::told::repeated::lemma_element_order(w, a, keys);
    }
}

/// `values` is read as it is.
#[verifier::spinoff_prover]
proof fn lemma_values_read(
    cols: Layout,
    ask: Asked,
    name: Text,
    t: Term,
    order: Order,
    one: formal::Json,
    two: formal::Json,
    j: formal::Json,
    a: means::Aggregate,
)
    requires
        ask.of is Field,
        ask.function is Values,
        one is Object,
        field_members(one, name, "set"@, t),
        has_key(one, "elements"@),
        put_in(one, "order"@, order.formal(), two),
        put_in(two, "empty"@, formal::Json::Str("missing"@), j),
        is_value_order(order),
        says_aggregate(j, a),
    ensures
        is_ask(cols, ask, name, Source::Of(t), a),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "estimate" "empty"];
    assert("name"@ != "order"@ && "agg"@ != "order"@ && "of"@ != "order"@);
    assert("where"@.len() == 5 && "order"@.len() == 5 && "empty"@.len() == 5);
    assert("where"@[0] != "order"@[0] && "where"@[0] != "empty"@[0]);
    assert("elements"@ != "order"@ && "max"@ != "order"@ && "estimate"@ != "order"@);
    assert("name"@ != "empty"@ && "agg"@ != "empty"@ && "of"@ != "empty"@);
    assert("order"@[0] != "empty"@[0]);
    assert("elements"@ != "empty"@ && "max"@ != "empty"@ && "estimate"@ != "empty"@);
    lemma_aggregate_says(j, a);
    assert(get(j, "agg"@) == get(two, "agg"@));
    assert(get(two, "agg"@) == get(one, "agg"@));
    lemma_agg_plain(j, a.agg, "set"@);
    assert(get(j, "name"@) == get(two, "name"@));
    assert(get(j, "of"@) == get(two, "of"@));
    assert(get(j, "where"@) == get(two, "where"@));
    assert(get(j, "elements"@) == get(two, "elements"@));
    assert(get(j, "max"@) == get(two, "max"@));
    assert(get(j, "estimate"@) == get(two, "estimate"@));
    assert(get(j, "order"@) == get(two, "order"@));
    assert(get(two, "order"@) == Some(order.formal()));
    lemma_value_order(order, a);
}

} // verus!

/// By the values, upwards.
#[verus_spec(r => ensures is_value_order(r))]
fn by_values() -> Order {
    let keys = vec![(
        Term::element("value"),
        Choice::of(Dir::Asc),
        Choice::of(Place::Last),
    )];
    Order(keys)
}

/// One aggregate of the node.
#[verus_spec(r =>
    requires
        is_fit(*ask),
    ensures
        ask.word is Range ==> final(lows)@.len() == old(lows)@.len() + 1 && final(lows)@.drop_last() == old(lows)@,
        !(ask.word is Range) ==> final(lows)@ == old(lows)@,
        is_tested(*me, *table, ask.asked(), held_test(test)) ==> exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r)
            && (ask.word is Range ==> has_least(ask.asked(), t, final(lows)@.last())),
)]
fn aggregate(
    me: &Lowering,
    ask: &Ask,
    name: &str,
    test: Option<&Predicate>,
    table: &Table,
    lows: &mut Vec<Aggregate>,
) -> Aggregate {
    let (at, of) = match ask.of {
        What::Field(at, of) => (at, of),
        What::If(_) => {
            if let Some(test) = test {
                return rows_that(me, ask, name, test, table);
            }
            return Aggregate::new(name, Agg::Rows);
        }
        What::Rows => return rows(me, ask, name, table),
    };
    let field = placed(me.field(of, table), at);
    match ask.word {
        Word::Count => many(me, ask, name, field.term, table),
        Word::Distinct => {
            let term = texts(&field);
            proof! { assert(reads_texts(*me, *table, of@, term)); }
            different(me, ask, name, term, table)
        }
        Word::Values => {
            let term = texts(&field);
            proof! { assert(reads_texts(*me, *table, of@, term)); }
            all_values(me, ask, name, term, table)
        }
        Word::Least | Word::Greatest => of_numbers(me, ask, name, field.term, table),
        Word::Sum | Word::Mean => {
            let term = amounts(field.term, field.kind);
            proof! { assert(reads_numbers(*me, *table, of@, term)); }
            of_numbers(me, ask, name, term, table)
        }
        Word::Deviation | Word::DeviationAll | Word::Variance | Word::VarianceAll => {
            let term = amounts(field.term, field.kind);
            proof! { assert(reads_numbers(*me, *table, of@, term)); }
            spread(me, ask, name, term, table)
        }
        Word::Share(n) => {
            let term = numbers_of(field.term, field.kind);
            proof! { assert(reads_numbered(*me, *table, of@, term)); }
            share(me, ask, name, term, table, n)
        }
        Word::Earliest | Word::Latest => at_a_time(me, ask, name, field, table),
        Word::First | Word::Last => in_its_turn(me, ask, name, field, table),
        Word::List => in_a_row(me, ask, name, &field, table),
        Word::Range => {
            let term = all_doubles(field.term, field.kind);
            proof! { assert(reads_doubles(*me, *table, of@, term)); }
            proof_decl! { let ghost (t, was) = (term, lows@); }
            lows.push(least(ask, term.again()));
            let r = greatest(me, ask, name, term, table);
            proof! {
                assert(lows@.drop_last() =~= was);
                assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r) && has_least(ask.asked(), Source::Of(t), lows@.last()));
            }
            r
        }
    }
}

/// `count`: the rows.
#[verus_spec(r =>
    requires
        ask.of is Rows,
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn rows(me: &Lowering, ask: &Ask, name: &str, table: &Table) -> Aggregate {
    let r = Aggregate::new(name, Agg::Rows);
    proof! {
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Rows, a) by {
            lemma_rows_read(cols_of(*table), ask.asked(), name@, r.formal(), a);
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Rows, r));
    }
    r
}

/// `count(eval(c))`: the rows that a condition holds of.
#[verus_spec(r =>
    requires
        ask.word is Count,
        ask.of is If,
    ensures
        is_tested(*me, *table, ask.asked(), Some(*test)) ==> is_made(*me, *table, ask.asked(), name@, Source::If(*test), r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn rows_that(me: &Lowering, ask: &Ask, name: &str, test: &Predicate, table: &Table) -> Aggregate {
    rows_if(name, test.again())
}

/// `count(f)`: the values of a field.
#[verus_spec(r =>
    requires
        ask.word is Count,
        ask.of matches What::Field(_, of) && reads_field(*me, *table, of@, term),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn many(me: &Lowering, ask: &Ask, name: &str, term: Term, table: &Table) -> Aggregate {
    proof_decl! { let ghost t = term; let ghost agg = Agg::Count(term); }
    let r = Aggregate::new(name, Agg::Count(term)).with("elements", "each");
    proof! {
        lemma_field_members(name@, "count"@, agg, t, r.formal());
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            lemma_field_read(cols_of(*table), ask.asked(), name@, "count"@, t, r.formal(), a);
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `sum(f)`, `avg(f)`, `min(f)`, `max(f)`: of the values of a field, which are one of a time.
#[verus_spec(r =>
    requires
        is_fit(*ask),
        ask.word is Sum || ask.word is Mean || ask.word is Least || ask.word is Greatest,
        ask.of matches What::Field(_, of) && if super::counted_said::adds(ask.word.function()) {
            reads_numbers(*me, *table, of@, term)
        } else {
            reads_field(*me, *table, of@, term)
        },
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn of_numbers(me: &Lowering, ask: &Ask, name: &str, term: Term, table: &Table) -> Aggregate {
    proof_decl! { let ghost t = term; }
    let agg = match ask.word {
        Word::Sum => Agg::Sum(term),
        Word::Least => Agg::Min(term),
        Word::Greatest => Agg::Max(term),
        _ => Agg::Avg(term),
    };
    proof_decl! { let ghost made = agg; let ghost word = made.says().0; }
    let one = Aggregate::new(name, agg);
    proof_decl! { let ghost first = one; }
    let r = if matches!(ask_known(ask, table).kind, Kind::Time) {
        one
    } else {
        one.with("elements", "each")
    };
    proof! {
        assert(is_agg(ask.asked().function, word));
        if ask_column(cols_of(*table), ask.asked()).kind is Time {
            lemma_time_members(name@, word, made, t, r.formal());
        } else {
            lemma_field_members(name@, word, made, t, r.formal());
        }
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            lemma_field_read(cols_of(*table), ask.asked(), name@, word, t, r.formal(), a);
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `range(f)`: the greatest number of a field as a double, which the `map` after the `group`
/// takes the least from.
#[verus_spec(r =>
    requires
        ask.word is Range,
        ask.of matches What::Field(_, of) && reads_doubles(*me, *table, of@, term),
    ensures
        is_made(*me, *table, ask.asked(), name@, Source::Of(term), r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn greatest(me: &Lowering, ask: &Ask, name: &str, term: Term, table: &Table) -> Aggregate {
    proof_decl! { let ghost t = term; }
    let agg = Agg::Max(term);
    proof_decl! { let ghost made = agg; }
    let r = Aggregate::new(name, agg).with("elements", "each");
    proof! {
        lemma_field_members(name@, "max"@, made, t, r.formal());
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            lemma_field_read(cols_of(*table), ask.asked(), name@, "max"@, t, r.formal(), a);
        }
    }
    r
}

/// The least number beside it, in a column that the `map` takes away.
#[verus_spec(r =>
    ensures
        has_least(ask.asked(), Source::Of(term), r),
)]
fn least(ask: &Ask, term: Term) -> Aggregate {
    proof_decl! { let ghost t = term; }
    let agg = Agg::Min(term);
    proof_decl! { let ghost made = agg; }
    let name = low_column(&ask.name);
    let r = Aggregate::new(&name, agg).with("elements", "each");
    proof! {
        lemma_field_members(name@, "min"@, made, t, r.formal());
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_low(ask.asked(), Source::Of(t), a) by {
            lemma_aggregate_says(r.formal(), a);
            lemma_agg_plain(r.formal(), a.agg, "min"@);
        }
    }
    r
}

/// `stdev(f)`, `var(f)`: the spread of the values of a field, 0 of one value.
#[verus_spec(r =>
    requires
        ask.word.spreads(),
        ask.of matches What::Field(_, of) && reads_numbers(*me, *table, of@, term),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn spread(me: &Lowering, ask: &Ask, name: &str, term: Term, table: &Table) -> Aggregate {
    proof_decl! { let ghost t = term; }
    let agg = match ask.word {
        Word::Deviation => Agg::Stdev(term, Over::Sample, OfOne::Zero),
        Word::DeviationAll => Agg::Stdev(term, Over::Population, OfOne::Zero),
        Word::Variance => Agg::Variance(term, Over::Sample, OfOne::Zero),
        _ => Agg::Variance(term, Over::Population, OfOne::Zero),
    };
    proof_decl! { let ghost made = agg; }
    let r = Aggregate::new(name, agg).with("elements", "each");
    proof! {
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            lemma_spread_read(cols_of(*table), ask.asked(), name@, made, t, r.formal(), a);
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `perc95(f)`: the value below which so many percent of a field's lie, exact of at most 100
/// values.
#[verus_spec(r =>
    requires
        is_fit(*ask),
        ask.word == Word::Share(n),
        ask.of matches What::Field(_, of) && reads_numbered(*me, *table, of@, term),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn share(me: &Lowering, ask: &Ask, name: &str, term: Term, table: &Table, n: u8) -> Aggregate {
    proof_decl! { let ghost t = term; }
    let agg = Agg::Percentile(term, int(i64::from(n)), Choice::of(Method::Linear));
    proof_decl! { let ghost made = agg; }
    let one = Aggregate::new(name, agg).with("elements", "each");
    proof_decl! { let ghost first = one.formal(); }
    let r = one.estimate(Some(("exact_up_to", int(100))));
    proof! {
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            lemma_share_read(cols_of(*table), ask.asked(), name@, made, t, n as int, first, r.formal(), a);
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `earliest(f)`, `latest(f)`: the first value of the row that has the field and stands first, or
/// last, by `_time`.
#[verus_spec(r =>
    requires
        ask.word is Earliest || ask.word is Latest,
        ask.of matches What::Field(_, of) && reads_field(*me, *table, of@, field.term) && (me.elements() == Map::<Text, Text>::empty() ==> field.list == known_of(cols_of(*table), of@).list),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn at_a_time(me: &Lowering, ask: &Ask, name: &str, field: Val, table: &Table) -> Aggregate {
    proof_decl! { let ghost whole = field.term; }
    let first = if field.list {
        first_value(field.term)
    } else {
        field.term
    };
    proof_decl! { let ghost t = first; }
    let r = at_an_end(name, first, table, ask.word.is(Word::Latest));
    proof! {
        let of = match ask.of { What::Field(_, of) => of@, _ => ""@ };
        assert(reads_first(*me, *table, of, t)) by {
            if me.elements() == Map::<Text, Text>::empty() {
                let known = known_of(cols_of(*table), of);
                assert forall|on: meaning::On, w: World, at: Scope| #[trigger] me.fits(*table, on, w, at) && is_held(known, meaning::field(on, of)) implies worth(w, t, at, first_of(meaning::field(on, of))) by {
                    assert(worth(w, whole, at, meaning::field(on, of)));
                    lemma_first_of(known, meaning::field(on, of));
                }
            }
        }
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            assert(as_ended(cols_of(*table), ask.asked().function, a));
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `first` and `last` of a field, in the order of the table.
#[verus_spec(r =>
    requires
        ask.word is First || ask.word is Last,
        ask.of matches What::Field(_, of) && reads_field(*me, *table, of@, field.term) && (me.elements() == Map::<Text, Text>::empty() ==> field.list == known_of(cols_of(*table), of@).list),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
fn in_its_turn(me: &Lowering, ask: &Ask, name: &str, field: Val, table: &Table) -> Aggregate {
    proof_decl! { let ghost whole = field.term; }
    let one = if field.list {
        last_value(field.term)
    } else {
        field.term
    };
    proof_decl! { let ghost t = one; }
    let last = ask.word.is(Word::Last);
    let r = at_a_turn(me.session.profile(), name, one, table, last);
    proof! {
        let of = match ask.of { What::Field(_, of) => of@, _ => ""@ };
        assert(reads_last(*me, *table, of, t)) by {
            if me.elements() == Map::<Text, Text>::empty() {
                let known = known_of(cols_of(*table), of);
                assert forall|on: meaning::On, w: World, at: Scope| #[trigger] me.fits(*table, on, w, at) && is_held(known, meaning::field(on, of)) implies worth(w, t, at, last_of(meaning::field(on, of))) by {
                    assert(worth(w, whole, at, meaning::field(on, of)));
                    lemma_last_of(known, meaning::field(on, of));
                }
            }
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `list` of a field, in the order of the table.
#[verus_spec(r =>
    requires
        ask.word is List,
        ask.of matches What::Field(_, of) && reads_field(*me, *table, of@, field.term) && (me.elements() == Map::<Text, Text>::empty() ==> field.kind == known_of(cols_of(*table), of@).kind),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn in_a_row(me: &Lowering, ask: &Ask, name: &str, field: &Val, table: &Table) -> Aggregate {
    let plain = field.plain();
    proof_decl! { let ghost t = plain; }
    let r = listing(me.session.profile(), name, plain, table);
    proof! {
        let of = match ask.of { What::Field(_, of) => of@, _ => ""@ };
        assert(reads_plain(*me, *table, of, t)) by {
            if me.elements() == Map::<Text, Text>::empty() {
                let known = known_of(cols_of(*table), of);
                assert forall|on: meaning::On, w: World, at: Scope| #[trigger] me.fits(*table, on, w, at) implies worth(w, t, at, super::expression::as_tested(known.kind, meaning::field(on, of))) by {
                    assert(worth(w, field.term, at, meaning::field(on, of)));
                }
            }
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `dc(f)`: how many texts a field has.
#[verus_spec(r =>
    requires
        ask.word is Distinct,
        ask.of matches What::Field(_, of) && reads_texts(*me, *table, of@, term),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn different(me: &Lowering, ask: &Ask, name: &str, term: Term, table: &Table) -> Aggregate {
    proof_decl! { let ghost t = term; let ghost agg = Agg::Distinct(term); }
    let r = Aggregate::new(name, Agg::Distinct(term)).with("elements", "each");
    proof! {
        lemma_field_members(name@, "distinct"@, agg, t, r.formal());
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            lemma_field_read(cols_of(*table), ask.asked(), name@, "distinct"@, t, r.formal(), a);
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

/// `values(f)`: the texts of a field, each once and in their order.
#[verus_spec(r =>
    requires
        ask.word is Values,
        ask.of matches What::Field(_, of) && reads_texts(*me, *table, of@, term),
    ensures
        exists|t: Source| #[trigger] is_made(*me, *table, ask.asked(), name@, t, r),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names them")
)]
fn all_values(me: &Lowering, ask: &Ask, name: &str, term: Term, table: &Table) -> Aggregate {
    proof_decl! { let ghost t = term; let ghost agg = Agg::Set(term); }
    let one = Aggregate::new(name, Agg::Set(term)).with("elements", "each");
    let order = by_values();
    proof_decl! { let ghost (first, by) = (one, order); }
    let two = one.with("order", order);
    proof_decl! { let ghost second = two; }
    let r = two.with("empty", "missing");
    proof! {
        lemma_field_members(name@, "set"@, agg, t, first.formal());
        assert forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) implies is_ask(cols_of(*table), ask.asked(), name@, Source::Of(t), a) by {
            lemma_values_read(cols_of(*table), ask.asked(), name@, t, by, first.formal(), second.formal(), r.formal(), a);
        }
        assert(is_made(*me, *table, ask.asked(), name@, Source::Of(t), r));
    }
    r
}

verus! {

/// Whether a condition was made for an aggregate that has one, and says what it does.
pub(in crate::spl) open spec fn is_tested(
    me: Lowering,
    from: Table,
    ask: Asked,
    test: Option<Predicate>,
) -> bool {
    ask.of matches Of::Says(e) ==> ask.function is Count && (test matches Some(p) && test_said(
        me,
        from,
        e,
        p,
    ))
}

/// A condition that is lent is one.
spec fn held_test(test: Option<&Predicate>) -> Option<Predicate> {
    match test {
        Some(p) => Some(*p),
        None => None,
    }
}

/// Whether an aggregate is the least number beside a `range`.
pub(in crate::spl) open spec fn has_least(ask: Asked, t: Source, r: Aggregate) -> bool {
    forall|a: means::Aggregate| #[trigger] says_aggregate(r.formal(), a) ==> is_low(ask, t, a)
}

/// Whether these are the least numbers beside each `range`.
pub(in crate::spl) open spec fn all_least(
    asks: Seq<Asked>,
    terms: Seq<Source>,
    lows: Seq<Aggregate>,
) -> bool {
    &&& lows.len() == ranges(asks).len()
    &&& forall|m: int|
        0 <= m < lows.len() ==> has_least(
            asks[ranges(asks)[m]],
            terms[ranges(asks)[m]],
            #[trigger] lows[m],
        )
}

/// Whether it is so of each.
pub(in crate::spl) open spec fn all_tested(
    me: Lowering,
    from: Table,
    asks: Seq<Asked>,
    tests: Seq<Option<Predicate>>,
) -> bool {
    &&& tests.len() == asks.len()
    &&& forall|j: int| 0 <= j < asks.len() ==> is_tested(me, from, #[trigger] asks[j], tests[j])
}

/// Whether these are the aggregates of the node, and what they read.
pub(in crate::spl) open spec fn are_made(
    me: Lowering,
    from: Table,
    asks: Seq<Asked>,
    names: Seq<Text>,
    terms: Seq<Source>,
    r: Seq<Aggregate>,
) -> bool {
    &&& terms.len() == asks.len() && r.len() == asks.len() && names.len() == asks.len()
    &&& forall|j: int|
        0 <= j < asks.len() ==> is_made(me, from, asks[j], names[j], terms[j], #[trigger] r[j])
}

} // verus!

/// The conditions of the aggregates.
#[verus_spec(r =>
    requires
        are_fit(asks@),
    ensures
        final(me).stays_but_aside(*old(me)),
        r@.len() == asks@.len(),
        cut_free(*final(me), *old(me)) ==> all_tested(*final(me), *table, asked_all(asks@), r@),
)]
pub(super) fn tests(me: &mut Lowering, asks: &[Ask], table: &Table) -> Vec<Option<Predicate>> {
    let mut r: Vec<Option<Predicate>> = Vec::new();
    proof_decl! { let ghost was = *me; }
    proof! { was.lemma_aside_self(); }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            r@.len() == j,
            me.stays_but_aside(was),
            are_fit(asks@),
            cut_free(*me, was) ==> forall|k: int| 0 <= k < j ==> is_tested(*me, *table, (#[trigger] asks@[k]).asked(), r@[k]),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        proof_decl! { let ghost (mid, before) = (*me, r@); }
        proof! { mid.lemma_aside_self(); }
        let test = if let What::If(of) = asks[j].of {
            Some(me.test(of, table))
        } else {
            None
        };
        proof! {
            me.lemma_aside_trans(mid, was);
            if cut_free(*me, was) {
                lemma_cut_free_chain(was, mid, *me);
                assert forall|k: int| 0 <= k < j implies is_tested(*me, *table, (#[trigger] asks@[k]).asked(), before[k]) by {
                    if let Of::Says(e) = asks@[k].asked().of {
                        lemma_test_kept(*me, mid, *table, e, before[k]->0);
                    }
                }
            }
            if let Of::Says(e) = asks@[j as int].asked().of {
                mid.lemma_aside_self();
                if cut_free(*me, mid) {
                    lemma_test_kept(*me, mid, *table, e, test->0);
                }
            }
        }
        r.push(test);
        j += 1;
    }
    r
}

/// The columns that the aggregates make.
#[verus_spec(r =>
    ensures
        r@.len() == asks@.len(),
        texts_of(r@) == ask_columns(asked_all(asks@)),
)]
pub(super) fn places(asks: &[Ask]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            r@.len() == j,
            forall|k: int| 0 <= k < j ==> (#[trigger] r@[k])@ == column_of(asks@[k].name@),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        r.push(own(&asks[j].name));
        j += 1;
    }
    proof! { assert(texts_of(r@) =~= ask_columns(asked_all(asks@))); }
    r
}

/// The aggregates of the node, under these names, and the least number beside each `range`.
#[verus_spec(r =>
    requires
        tests@.len() == asks@.len(),
        names@.len() == asks@.len(),
        are_fit(asks@),
    ensures
        r.1@.len() == ranges(asked_all(asks@)).len(),
        all_tested(*me, *table, asked_all(asks@), tests@) ==> exists|terms: Seq<Source>| #[trigger] are_made(*me, *table, asked_all(asks@), texts_of(names@), terms, r.0@)
            && all_least(asked_all(asks@), terms, r.1@),
)]
pub(super) fn aggregates(
    me: &Lowering,
    asks: &[Ask],
    names: &[String],
    tests: &[Option<Predicate>],
    table: &Table,
) -> (Vec<Aggregate>, Vec<Aggregate>) {
    let mut r: Vec<Aggregate> = Vec::new();
    let mut lows: Vec<Aggregate> = Vec::new();
    proof_decl! {
        let ghost mut terms = Seq::<Source>::empty();
        let ghost all = asked_all(asks@);
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            r@.len() == j,
            terms.len() == j,
            all == asked_all(asks@),
            tests@.len() == asks@.len(),
            names@.len() == asks@.len(),
            are_fit(asks@),
            lows@.len() == ranges(all.take(j as int)).len(),
            all_tested(*me, *table, all, tests@) ==> forall|k: int| 0 <= k < j ==> is_made(*me, *table, all[k], texts_of(names@)[k], terms[k], #[trigger] r@[k]),
            all_tested(*me, *table, all, tests@) ==> all_least(all.take(j as int), terms, lows@),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        proof_decl! { let ghost (had, before) = (lows@, terms); }
        let one = aggregate(
            me,
            &asks[j],
            names[j].as_str(),
            tests[j].as_ref(),
            table,
            &mut lows,
        );
        proof! {
            assert(all[j as int] == asks@[j as int].asked());
            let t = choose|t: Source| #[trigger] is_made(*me, *table, asks@[j as int].asked(), names@[j as int]@, t, one)
                && (asks@[j as int].word is Range ==> has_least(all[j as int], t, lows@.last()));
            terms = terms.push(t);
            let (now, was) = (all.take(j + 1), all.take(j as int));
            assert(now.drop_last() =~= was);
            assert(now.last() == all[j as int]);
            lemma_ranges(was);
            if all_tested(*me, *table, all, tests@) {
                assert forall|m: int| 0 <= m < lows@.len() implies has_least(now[ranges(now)[m]], terms[ranges(now)[m]], #[trigger] lows@[m]) by {
                    if m < had.len() {
                        if all[j as int].function is Range {
                            assert(lows@.drop_last()[m] == lows@[m]);
                        }
                        assert(had[m] == lows@[m]);
                        assert(ranges(now)[m] == ranges(was)[m]);
                        assert(ranges(was)[m] < was.len());
                        assert(was[ranges(was)[m]] == now[ranges(now)[m]]);
                        assert(before[ranges(was)[m]] == terms[ranges(now)[m]]);
                    }
                }
            }
        }
        r.push(one);
        j += 1;
    }
    proof! {
        assert(all.take(j as int) =~= all);
        if all_tested(*me, *table, asked_all(asks@), tests@) {
            assert(are_made(*me, *table, asked_all(asks@), texts_of(names@), terms, r@));
            assert(all_least(asked_all(asks@), terms, lows@));
            assert((r, lows).0@ == r@ && (r, lows).1@ == lows@);
        }
    }
    (r, lows)
}

verus! {

// ---- The node
/// Whether a value has under a name what a node with these members has there.
spec fn holds(j: formal::Json, name: Text, all: Seq<(Text, formal::Json)>) -> bool {
    get(j, name) == member(all, name)
}

/// The keys of the node.
spec fn key_pairs(names: Seq<Text>, terms: Seq<Term>) -> formal::Json {
    formal::Json::List(
        Seq::new(
            names.len(),
            |k: int| formal::Json::List(seq![formal::Json::Str(names[k]), terms[k].formal()]),
        ),
    )
}

/// What a node with keys has under each name.
#[verifier::spinoff_prover]
proof fn lemma_keyed_members(
    j: formal::Json,
    input: formal::Json,
    keys: formal::Json,
    lists: bool,
    aggs: formal::Json,
)
    requires
        is_node(
            j,
            "group"@,
            seq![("input"@, input), ("keys"@, keys)] + (if lists {
                seq![
                    ("missing_key"@, MissingKey::Drop.formal()),
                    ("list_key"@, ListKey::Every.formal()),
                ]
            } else {
                seq![("missing_key"@, MissingKey::Drop.formal())]
            }) + seq![("aggs"@, aggs)] + Seq::empty(),
        ),
    ensures
        get(j, "node"@) == Some(formal::Json::Str("group"@)),
        get(j, "input"@) == Some(input),
        get(j, "keys"@) == Some(keys),
        get(j, "missing_key"@) == Some(MissingKey::Drop.formal()),
        lists ==> get(j, "list_key"@) == Some(ListKey::Every.formal()),
        get(j, "aggs"@) == Some(aggs),
        get(j, "max_groups"@) is None,
{
    letters!["node" "input" "keys" "missing_key" "list_key" "aggs" "max_groups" "group"];
    let options = if lists {
        seq![("missing_key"@, MissingKey::Drop.formal()), ("list_key"@, ListKey::Every.formal())]
    } else {
        seq![("missing_key"@, MissingKey::Drop.formal())]
    };
    let of = seq![("input"@, input), ("keys"@, keys)] + options + seq![("aggs"@, aggs)]
        + Seq::empty();
    let all = seq![("node"@, formal::Json::Str("group"@))] + of;
    let flat = if lists {
        seq![
            ("node"@, formal::Json::Str("group"@)),
            ("input"@, input),
            ("keys"@, keys),
            ("missing_key"@, MissingKey::Drop.formal()),
            ("list_key"@, ListKey::Every.formal()),
            ("aggs"@, aggs),
        ]
    } else {
        seq![
            ("node"@, formal::Json::Str("group"@)),
            ("input"@, input),
            ("keys"@, keys),
            ("missing_key"@, MissingKey::Drop.formal()),
            ("aggs"@, aggs),
        ]
    };
    assert(all =~= flat);
    assert("keys"@[0] != "node"@[0] && "keys"@[0] != "aggs"@[0] && "node"@[0] != "aggs"@[0]);
    lemma_there(flat, 0);
    lemma_there(flat, 1);
    lemma_there(flat, 2);
    lemma_there(flat, 3);
    lemma_there(flat, 4);
    if lists {
        lemma_there(flat, 5);
    }
    lemma_absent(flat);
    assert(holds(j, "node"@, flat));
    assert(holds(j, "input"@, flat));
    assert(holds(j, "keys"@, flat));
    assert(holds(j, "missing_key"@, flat));
    assert(holds(j, "list_key"@, flat));
    assert(holds(j, "aggs"@, flat));
    assert(holds(j, "max_groups"@, flat));
}

/// What a node without keys has under each name.
#[verifier::spinoff_prover]
proof fn lemma_bare_members(
    j: formal::Json,
    input: formal::Json,
    keys: formal::Json,
    aggs: formal::Json,
)
    requires
        is_node(
            j,
            "group"@,
            seq![("input"@, input), ("keys"@, keys)] + Seq::empty() + seq![("aggs"@, aggs)] + seq![
                ("on_empty"@, OnEmpty::Row.formal()),
            ],
        ),
    ensures
        get(j, "node"@) == Some(formal::Json::Str("group"@)),
        get(j, "input"@) == Some(input),
        get(j, "keys"@) == Some(keys),
        get(j, "aggs"@) == Some(aggs),
        get(j, "on_empty"@) == Some(OnEmpty::Row.formal()),
        get(j, "max_groups"@) is None,
{
    letters!["node" "input" "keys" "on_empty" "aggs" "max_groups" "group"];
    let of = seq![("input"@, input), ("keys"@, keys)] + Seq::empty() + seq![("aggs"@, aggs)] + seq![
        ("on_empty"@, OnEmpty::Row.formal()),
    ];
    let all = seq![("node"@, formal::Json::Str("group"@))] + of;
    let flat = seq![
        ("node"@, formal::Json::Str("group"@)),
        ("input"@, input),
        ("keys"@, keys),
        ("aggs"@, aggs),
        ("on_empty"@, OnEmpty::Row.formal()),
    ];
    assert(all =~= flat);
    assert("keys"@[0] != "node"@[0] && "keys"@[0] != "aggs"@[0] && "node"@[0] != "aggs"@[0]);
    lemma_there(flat, 0);
    lemma_there(flat, 1);
    lemma_there(flat, 2);
    lemma_there(flat, 3);
    lemma_there(flat, 4);
    lemma_absent(flat);
    assert(holds(j, "node"@, flat));
    assert(holds(j, "input"@, flat));
    assert(holds(j, "keys"@, flat));
    assert(holds(j, "aggs"@, flat));
    assert(holds(j, "on_empty"@, flat));
    assert(holds(j, "max_groups"@, flat));
}

/// The node is read as the groups that are asked.
#[verifier::spinoff_prover]
proof fn lemma_node_read(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<(String, Term)>,
    lists: bool,
    terms: Seq<Source>,
    first: Seq<Aggregate>,
    lows: Seq<Aggregate>,
    aggs: Seq<Aggregate>,
    j: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("group"@)),
        get(j, "input"@) == Some(from.plan.formal()),
        get(j, "keys"@) == Some(each_pair(keys)),
        get(j, "aggs"@) == Some(each(aggs)),
        get(j, "max_groups"@) is None,
        by.len() > 0 ==> get(j, "missing_key"@) == Some(MissingKey::Drop.formal()),
        by.len() > 0 && lists ==> get(j, "list_key"@) == Some(ListKey::Every.formal()),
        by.len() == 0 ==> get(j, "on_empty"@) == Some(OnEmpty::Row.formal()),
        keys.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> (#[trigger] keys[k]).0@ == column_of(by[k]),
        !lists ==> forall|k: int|
            0 <= k < by.len() ==> !known_of(cols_of(from), #[trigger] by[k]).list,
        aggs == first + lows,
        are_made(me, from, asks, ask_columns(asks), terms, first),
        all_least(asks, terms, lows),
    ensures
        p is Group,
        forall|whole: means::Plan| #[trigger]
            core(whole) == p && is_lowered(asks, whole) ==> is_groups(
                from,
                by,
                asks,
                Seq::new(keys.len(), |k: int| keys[k].1),
                terms,
                whole,
            ),
{
    hide(is_ask);
    hide(is_low);
    hide(is_lowered);
    lemma_group_says(j, p);
    if let means::Plan::Group { input, names, keys: held, aggs: read, on_empty, .. } = p {
        let pairs = names.zip_with(held.terms);
        let all = each_pair(keys)->List_0;
        assert(all.len() == by.len());
        assert(pairs.len() == by.len());
        assert(names.len() == by.len());
        assert forall|k: int| 0 <= k < by.len() implies names[k] == column_of(by[k]) && says_term(
            keys[k].1.formal(),
            #[trigger] held.terms[k],
        ) by {
            assert(all[k] == crate::made::pair(keys[k]));
            assert(pairs[k] == (names[k], held.terms[k]));
            assert(all[k]->List_0[0] == formal::Json::Str(names[k]));
            assert(all[k]->List_0[1] == keys[k].1.formal());
        }
        assert forall|k: int| 0 <= k < by.len() implies #[trigger] names[k] == column_of(by[k]) by {
            assert(says_term(keys[k].1.formal(), held.terms[k]));
        }
        assert(names =~= columns_of(by));
        if by.len() > 0 {
            lemma_set::<MissingKey>(MissingKey::Drop, held.missing->0);
            if lists {
                lemma_set::<ListKey>(ListKey::Every, held.list);
            }
        } else {
            lemma_set::<OnEmpty>(OnEmpty::Row, on_empty->0);
        }
        assert(aggregates_under(j, read));
        assert forall|k: int| 0 <= k < asks.len() implies is_ask(
            cols_of(from),
            asks[k],
            column_of(asks[k].name),
            terms[k],
            #[trigger] read[k],
        ) by {
            assert(each(aggs)->List_0[k] == aggs[k].formal());
            assert(aggs[k] == first[k]);
            assert(is_made(me, from, asks[k], ask_columns(asks)[k], terms[k], aggs[k]));
            assert(says_aggregate(aggs[k].formal(), read[k]));
        }
        assert forall|k: int| 0 <= k < asks.len() && is_ordered(asks[k]) implies runs_so(
            from.order,
            #[trigger] read[k],
        ) by {
            assert(each(aggs)->List_0[k] == aggs[k].formal());
            assert(aggs[k] == first[k]);
            assert(is_made(me, from, asks[k], ask_columns(asks)[k], terms[k], aggs[k]));
            assert(says_aggregate(aggs[k].formal(), read[k]));
        }
        assert(read.len() == aggs.len());
        assert forall|m: int| 0 <= m < ranges(asks).len() implies is_low(
            asks[#[trigger] ranges(asks)[m]],
            terms[ranges(asks)[m]],
            read[asks.len() + m],
        ) by {
            let k = asks.len() + m;
            assert(each(aggs)->List_0[k] == aggs[k].formal());
            assert(aggs[k] == lows[m]);
            assert(has_least(asks[ranges(asks)[m]], terms[ranges(asks)[m]], lows[m]));
            assert(says_aggregate(aggs[k].formal(), read[k]));
        }
    }
}

// ---- The stage
/// What is asked of an aggregate that is proved beside these keys.
proof fn lemma_not_refused(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, i: int)
    requires
        super::counted_said::said_asks(cols, by, asks),
        0 <= i < asks.len(),
    ensures
        asks[i].of matches Of::Says(e) ==> !refused(cols, e),
        !by.contains(asks[i].name),
        names_of(asks).no_duplicates(),
{
    hide(refused);
    assert(super::counted_said::is_said(cols, asks[i]));
    if let Of::Says(e) = asks[i].of {
        assert(super::expression::told_covered(cols, e)) by {
            reveal(is_told_test);
        }
        reveal(super::expression::told_covered);
    }
}

/// The items of a `stats` that is proved are said.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_items_said(cols: Layout, items: Seq<Item>, by: Seq<Text>)
    requires
        items.len() > 0,
        forall|i: int| 0 <= i < items.len() ==> is_plain_item(#[trigger] items[i]),
        super::counted_said::said_asks(cols, by, all_asked(items)),
    ensures
        items_said(cols, items, by),
{
    hide(super::counted_said::said_asks);
    hide(refused);
    hide(asked);
    hide(is_plain_item);
    hide(super::meaning::stages::rows::starred);
    let asks = all_asked(items);
    assert forall|i: int| 0 <= i < items.len() implies {
        &&& asked(#[trigger] items[i]) is Some
        &&& !super::meaning::stages::rows::starred(asks[i].name) && asks[i].name.len() > 0
        &&& asks[i].of matches Of::Says(e) ==> !refused(cols, e)
        &&& !by.contains(asks[i].name)
    } by {
        assert(is_plain_item(items[i]));
        lemma_plain_item(items[i]);
        assert(asks[i] == asked(items[i])->0);
        lemma_not_refused(cols, by, asks, i);
    }
    lemma_not_refused(cols, by, asks, 0);
    assert forall|i: int| 0 <= i < asks.len() implies {
        let a = #[trigger] asks[i];
        &&& !super::meaning::stages::rows::starred(a.name) && a.name.len() > 0
        &&& !by.contains(a.name)
        &&& a.of matches Of::Says(e) ==> !refused(cols, e)
    } by {
        assert(asked(items[i]) is Some);
    }
}

/// What a `stats` that is proved gives.
#[verifier::spinoff_prover]
proof fn lemma_stats_command(
    s: Searched,
    of: Stage,
    counts: Counts,
    first: bool,
    before: Flow,
    after: Flow,
)
    requires
        of.does == Does::Counts(counts),
        told_stats(before.cols, of, counts),
        super::meaning::stages::statistics::grouped(
            s,
            before.cols,
            before.rows,
            super::meaning::stages::statistics::cells_of(s, before.cols, texts_of(counts.by->0@)),
            texts_of(counts.by->0@),
            all_asked(counts.items@),
            super::meaning::stages::statistics::How { all: false, once: false, chart: false },
            after,
        ),
    ensures
        command(s, of, first, before, after),
{
    hide(super::meaning::stages::statistics::grouped);
    hide(keyed_groups);
    hide(refused);
    hide(asked);
    hide(is_plain_item);
    reveal(told_stats);
    let (items, by) = (counts.items@, texts_of(counts.by->0@));
    let asks = all_asked(items);
    lemma_lasting(asks);
    assert(option(of, "allnum"@) is None);
    assert(option(of, "dedup_splitvals"@) is None);
    assert(super::counted_said::said_asks(before.cols, by, asks)) by {
        reveal(keyed_groups);
    }
    lemma_items_said(before.cols, items, by);
}

/// A word of a function has no star.
#[verifier::spinoff_prover]
proof fn lemma_word_plain(w: Text)
    requires
        is_word(w),
    ensures
        w.len() > 0,
        forall|i: int| 0 <= i < w.len() ==> w[i] != '*',
        function(w) is Some,
        function(w)->0 is Count <==> w == "count"@ || w == "c"@,
{
    hide(function);
    hide(percents);
    if percents(w) is Some {
        lemma_percents(w);
        return;
    }
    lemma_words();
    letters!["count" "c" "dc" "distinct_count" "values" "sum" "avg" "mean" "min" "max" "stdev" "stdevp" "var" "varp" "earliest" "latest" "first" "last" "list" "range"];
}

/// What a plain item asks.
#[verifier::spinoff_prover]
proof fn lemma_plain_item(item: Item)
    requires
        is_plain_item(item),
    ensures
        asked(item) matches Some(a) && !starred(a.name) && a.name.len() > 0 && (a.of is Says
            ==> a.function is Count),
{
    hide(function);
    hide(is_word);
    letters!["(" ")"];
    let a = item.asks->0;
    let w = a.function@;
    lemma_word_plain(w);
    if a.alias is None {
        if let Some(Reads::Name(_, name)) = a.of {
            let made = w + "("@ + name@ + ")"@;
            assert forall|i: int| 0 <= i < made.len() implies made[i] != '*' by {
                if w.len() < i < w.len() + 1 + name@.len() {
                    assert(made[i] == name@[i - w.len() - 1]);
                    assert(name@.contains(name@[i - w.len() - 1]));
                }
            }
            assert(made.len() > 0);
            assert(!starred(made));
        } else {
            assert(!starred(w));
        }
    }
}

/// Where none is said again, all have a column.
pub(in crate::spl) proof fn lemma_lasting(asks: Seq<Asked>)
    requires
        forall|i: int| 0 <= i < asks.len() ==> !#[trigger] said_again(asks, i),
    ensures
        lasting(asks) == asks,
{
    let all = Seq::new(asks.len(), |i: int| (i, asks[i]));
    let keep = |p: (int, Asked)| !said_again(asks, p.0);
    assert forall|i: int| 0 <= i < all.len() implies keep(#[trigger] all[i]) by {
        assert(!said_again(asks, i));
    }
    super::counted_flow::lemma_all_kept(all, keep);
    assert(all.map_values(|p: (int, Asked)| p.1) =~= asks);
}

/// Whether a table is grouped as the stage asks.
#[verifier::opaque]
spec fn is_grouped(
    me: Lowering,
    from: Table,
    to: Table,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
) -> bool {
    clocked_as(me, from, to, texts_of(counts.by->0@), all_asked(counts.items@), keys, terms)
}

/// Such a table stops wherever the one that it is of does.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_groups_rest(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        clocked_as(me, from, to, by, asks, keys, terms),
    ensures
        super::stopped::rests(to.plan.formal(), from.plan.formal()),
{
    hide(clocked_cols);
    hide(asks_read);
    hide(reads_key);
    hide(is_lowered);
    hide(is_low);
    hide(is_ask);
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(to.plan.formal(), p) && (forall|q: means::Plan| #[trigger]
            says_plan(from.plan.formal(), q) ==> fails(w, q)) implies #[trigger] fails(w, p) by {
        assert(is_groups(from, by, asks, keys, terms, p));
        super::stopped::lemma_over_fails(w, core(p));
        if p is Map {
            super::stopped::lemma_over_fails(w, p);
        }
    }
}

/// Whether a table is that of these groups of another.
pub(in crate::spl) open spec fn grouped_as(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
) -> bool {
    let cols = cols_of(from);
    &&& grouped_cols(cols, by, asks, cols_of(to))
    &&& runs_by(to.order, by)
    &&& keys.len() == by.len()
    &&& forall|k: int| 0 <= k < by.len() ==> reads_texts(me, from, #[trigger] by[k], keys[k])
    &&& asks_read(me, from, asks, terms)
    &&& forall|p: means::Plan| #[trigger]
        says_plan(to.plan.formal(), p) ==> is_groups(from, by, asks, keys, terms, p)
}

/// The same where a key that is a time stays one.
pub(in crate::spl) open spec fn clocked_as(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
) -> bool {
    let cols = cols_of(from);
    &&& clocked_cols(cols, by, asks, cols_of(to))
    &&& runs_by(to.order, by)
    &&& keys.len() == by.len()
    &&& forall|k: int| 0 <= k < by.len() ==> reads_key(me, from, #[trigger] by[k], keys[k])
    &&& asks_read(me, from, asks, terms)
    &&& forall|p: means::Plan| #[trigger]
        says_plan(to.plan.formal(), p) ==> is_groups(from, by, asks, keys, terms, p)
}

/// Without a time among the keys what is known of the columns is as of texts.
#[verifier::spinoff_prover]
proof fn lemma_no_clock_cols(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, after: Layout)
    requires
        clocked_cols(cols, by, asks, after),
        !has_clock(cols, by),
    ensures
        grouped_cols(cols, by, asks, after),
{
    hide(known_of);
    hide(ask_column);
    assert forall|i: int| 0 <= i < by.len() implies after.known[#[trigger] by[i]]
        == super::counted_said::key_column(known_of(cols, by[i])) by {
        assert(!(known_of(cols, by[i]).kind is Time));
    }
}

/// Without a time among the keys it is the table of their texts.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_no_clock(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        clocked_as(me, from, to, by, asks, keys, terms),
        !has_clock(cols_of(from), by),
    ensures
        grouped_as(me, from, to, by, asks, keys, terms),
{
    hide(asks_read);
    hide(is_groups);
    hide(reads_texts);
    hide(cols_of);
    hide(known_of);
    hide(clocked_cols);
    hide(grouped_cols);
    hide(runs_by);
    hide(reads_field);
    let cols = cols_of(from);
    lemma_no_clock_cols(cols, by, asks, cols_of(to));
    assert forall|k: int| 0 <= k < by.len() implies reads_texts(
        me,
        from,
        #[trigger] by[k],
        keys[k],
    ) by {
        assert(!(known_of(cols, by[k]).kind is Time));
        assert(reads_key(me, from, by[k], keys[k]));
    }
}

/// What the table after says of each that is allowed before it: its groups, with a time as one
/// where a key is.
pub(in crate::spl) open spec fn tables_of(
    of: super::held::Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        {
            &&& has_clock(cols, by) ==> hours_of(of, cols, by, asks, may)(g, after)
            &&& !has_clock(cols, by) ==> groups_of(of, cols, by, asks, may)(g, after)
        }
}

/// What Splunk's groups of a table are is what the command allows.
#[verifier::spinoff_prover]
proof fn lemma_groups_given(
    whole: super::held::Whole,
    cols: Layout,
    of: Stage,
    first: bool,
    counts: Counts,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        of.does == Does::Counts(counts),
        told_stats(cols, of, counts),
        tables_of(whole, cols, texts_of(counts.by->0@), all_asked(counts.items@), may)(g, f),
    ensures
        given(whole, of, first, may)(g, f),
{
    hide(super::meaning::stages::statistics::grouped);
    hide(command);
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let s = asks_of(g, whole);
    let before = choose|before: Flow| #[trigger]
        may(g, before) && before.cols == cols && super::meaning::stages::statistics::grouped(
            s,
            cols,
            before.rows,
            super::meaning::stages::statistics::cells_of(s, cols, by),
            by,
            asks,
            super::meaning::stages::statistics::How { all: false, once: false, chart: false },
            f,
        );
    lemma_stats_command(s, of, counts, first, before, f);
}

/// Each table that is allowed has few texts enough.
#[verifier::spinoff_prover]
proof fn lemma_all_few(
    whole: super::held::Whole,
    cols: Layout,
    of: Stage,
    counts: Counts,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Counts(counts),
        counts.by is Some,
        !is_beside_stage(of),
        of.name@ != "chart"@,
        reached(whole, cols, of, may),
    ensures
        all_few(whole, cols, texts_of(counts.by->0@), all_asked(counts.items@), may),
        all_stand(whole, cols, texts_of(counts.by->0@), may),
{
    hide(few_texts);
    hide(all_ready);
    hide(rows_reached);
    hide(super::staged::in_reach);
    hide(times_stand);
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies few_texts(
        asks_of(g, whole),
        cols,
        all_asked(counts.items@),
        f.rows,
    ) && all_ready(
        asks_of(g, whole),
        cols,
        texts_of(counts.by->0@),
        all_asked(counts.items@),
        f.rows,
    ) && rows_reached(asks_of(g, whole), cols, all_asked(counts.items@), f.rows) && times_stand(
        asks_of(g, whole),
        cols,
        texts_of(counts.by->0@),
        f.rows,
    ) by {
        assert(super::staged::table_in_reach(asks_of(g, whole), cols, of, f.rows));
    }
}

/// The table after says what Splunk's groups are.
#[verifier::spinoff_prover]
proof fn lemma_grouped_flow(
    me: Lowering,
    from: Table,
    to: Table,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        turns_known(from.order, all_asked(counts.items@)),
        keyed_groups(cols_of(from), texts_of(counts.by->0@), all_asked(counts.items@)),
        is_grouped(me, from, to, counts, keys, terms),
        flows(me, from, may),
        all_few(me.whole(), cols_of(from), texts_of(counts.by->0@), all_asked(counts.items@), may),
        has_clock(cols_of(from), texts_of(counts.by->0@)) ==> all_stand(
            me.whole(),
            cols_of(from),
            texts_of(counts.by->0@),
            may,
        ),
    ensures
        flows(
            me,
            to,
            tables_of(
                me.whole(),
                cols_of(from),
                texts_of(counts.by->0@),
                all_asked(counts.items@),
                may,
            ),
        ),
{
    hide(grouped_cols);
    hide(asks_read);
    hide(is_groups);
    hide(keyed_groups);
    hide(all_stand);
    hide(hours_of);
    hide(reads_key);
    hide(clocked_cols);
    hide(known_of);
    hide(cols_of);
    hide(all_few);
    hide(groups_of);
    hide(runs_by);
    hide(turns_known);
    reveal(is_grouped);
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    let (of, cols) = (me.whole(), cols_of(from));
    let more = tables_of(of, cols, by, asks, may);
    if has_clock(cols, by) {
        lemma_hours_flow(me, from, to, by, asks, keys, terms, may);
        assert(more =~= hours_of(of, cols, by, asks, may));
    } else {
        lemma_no_clock(me, from, to, by, asks, keys, terms);
        lemma_groups_flow(me, from, to, by, asks, keys, terms, may);
        assert(more =~= groups_of(of, cols, by, asks, may));
    }
}

/// What the table after says of one table before.
#[verifier::spinoff_prover]
proof fn lemma_stats_flow(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Counts(counts),
        told_stats(cols_of(from), of, counts),
        turns_known(from.order, all_asked(counts.items@)),
        is_grouped(me, from, to, counts, keys, terms),
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    hide(keyed_groups);
    hide(all_few);
    hide(reached);
    hide(given);
    hide(tables_of);
    hide(all_stand);
    hide(cols_of);
    hide(rows_in);
    hide(turns_known);
    let (whole, cols) = (me.whole(), cols_of(from));
    let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
    assert(keyed_groups(cols, by, asks) && counts.by is Some && !is_beside_stage(of) && of.name@
        != "chart"@) by {
        reveal(told_stats);
        letters!["stats" "eventstats" "streamstats" "chart"];
        assert("stats"@[0] != "chart"@[0]);
    }
    lemma_all_few(whole, cols, of, counts, may);
    let less = tables_of(whole, cols, by, asks, may);
    let more = given(whole, of, first, may);
    lemma_grouped_flow(me, from, to, counts, keys, terms, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        less(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies more(g, f) by {
        lemma_groups_given(whole, cols, of, first, counts, may, g, f);
    }
    lemma_wider_flow(me, to, less, more);
}

/// What is asked of a `stats` of which something is said.
#[verifier::spinoff_prover]
proof fn lemma_stats_told(cols: Layout, order: super::table::Running, of: Stage, counts: Counts)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "stats"@,
        told_stage(cols, of),
        super::staged::runs_for(order, of),
    ensures
        told_stats(cols, of, counts),
        turns_known(order, all_asked(counts.items@)),
{
    hide(turns_known);
    reveal(super::beside_rows::told_besides);
    letters!["stats" "eventstats" "streamstats"];
}

/// The table has the columns that the search says.
#[verifier::spinoff_prover]
proof fn lemma_stats_laid(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "stats"@,
        is_grouped(me, from, to, counts, keys, terms),
    ensures
        super::laid::laid(from, to, of),
{
    reveal(is_grouped);
    super::laid::lemma_stats_layout(
        cols_of(from),
        texts_of(counts.by->0@),
        all_asked(counts.items@),
        cols_of(to),
    );
}

/// A table that is grouped so is what the stage promises.
#[verifier::spinoff_prover]
proof fn lemma_stats(
    was: Lowering,
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        of.does == Does::Counts(counts),
        of.name@ == "stats"@,
        me.stays_but_aside(was),
        told_stats(cols_of(from), of, counts) && me.elements() == Map::<Text, Text>::empty()
            && cut_free(me, was) ==> is_grouped(me, from, to, counts, keys, terms),
    ensures
        stage_said(was, from, me, to, of, first),
{
    hide(reached);
    hide(given);
    hide(told_stage);
    hide(super::staged::runs_for);
    hide(super::laid::laid);
    hide(turns_known);
    lemma_aside_goes_on(me, was);
    lemma_goes_on_same(me, was);
    let (whole, cols) = (me.whole(), cols_of(from));
    if told_stage(cols, of) && super::staged::runs_for(from.order, of) && cut_free(me, was) {
        lemma_stats_told(cols, from.order, of, counts);
        if me.elements() == Map::<Text, Text>::empty() {
            lemma_stats_laid(me, from, to, of, counts, keys, terms);
        }
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(whole, cols, of, may) implies flows(
            me,
            to,
            given(whole, of, first, may),
        ) by {
            lemma_flows_on(me, was, from, may);
            assert(me.elements() == Map::<Text, Text>::empty()) by {
                reveal(flows);
            }
            lemma_stats_flow(me, from, to, of, first, counts, keys, terms, may);
        }
    }
}

/// What a table of groups says, whatever command makes it, where the order of the table before it
/// is known if one of the aggregates goes by it.
pub(in crate::spl) open spec fn groups_said(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    counts: Counts,
) -> bool {
    let (cols, by, asks) = (cols_of(from), texts_of(counts.by->0@), all_asked(counts.items@));
    &&& super::flows::goes_on(me, was)
    &&& cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() && !has_clock(cols, by)
        ==> grouped_cols(cols, by, asks, cols_of(to))
    &&& cut_free(me, was) && turns_known(from.order, asks) && !has_clock(cols, by) ==> forall|
        may: spec_fn(Ground, Flow) -> bool,
    | #[trigger]
        flows(was, from, may) && all_few(was.whole(), cols, by, asks, may) ==> flows(
            me,
            to,
            groups_of(was.whole(), cols, by, asks, may),
        ) && grouped_cols(cols, by, asks, cols_of(to))
}

/// It is said of a table that is grouped so.
#[verifier::spinoff_prover]
proof fn lemma_groups_said(
    was: Lowering,
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    counts: Counts,
    keys: Seq<Term>,
    terms: Seq<Source>,
)
    requires
        me.stays_but_aside(was),
        told_stats(cols_of(from), of, counts),
        me.elements() == Map::<Text, Text>::empty() && cut_free(me, was) ==> is_grouped(
            me,
            from,
            to,
            counts,
            keys,
            terms,
        ),
    ensures
        groups_said(was, from, me, to, counts),
{
    hide(all_few);
    hide(groups_of);
    hide(keyed_groups);
    hide(has_clock);
    hide(cols_of);
    lemma_aside_goes_on(me, was);
    lemma_goes_on_same(me, was);
    let (cols, by, asks) = (cols_of(from), texts_of(counts.by->0@), all_asked(counts.items@));
    assert(keyed_groups(cols, by, asks)) by {
        reveal(told_stats);
    }
    if cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() && !has_clock(cols, by) {
        assert(grouped_cols(cols, by, asks, cols_of(to))) by {
            reveal(is_grouped);
            lemma_no_clock(me, from, to, by, asks, keys, terms);
        }
    }
    if cut_free(me, was) && turns_known(from.order, asks) && !has_clock(cols, by) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) && all_few(was.whole(), cols, by, asks, may) implies flows(
            me,
            to,
            groups_of(was.whole(), cols, by, asks, may),
        ) && grouped_cols(cols, by, asks, cols_of(to)) by {
            lemma_flows_on(me, was, from, may);
            assert(me.elements() == Map::<Text, Text>::empty()) by {
                reveal(flows);
            }
            assert(grouped_cols(cols, by, asks, cols_of(to))) by {
                reveal(is_grouped);
                lemma_no_clock(me, from, to, by, asks, keys, terms);
            }
            lemma_grouped_flow(me, from, to, counts, keys, terms, may);
            assert(tables_of(was.whole(), cols, by, asks, may) =~= groups_of(
                was.whole(),
                cols,
                by,
                asks,
                may,
            ));
        }
    }
}

/// The table that is made of the node is that of the groups.
#[verifier::spinoff_prover]
proof fn lemma_table_read(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<(String, Term)>,
    lists: bool,
    terms: Seq<Source>,
    first: Seq<Aggregate>,
    lows: Seq<Aggregate>,
    aggs: Seq<Aggregate>,
    j: formal::Json,
)
    requires
        get(j, "node"@) == Some(formal::Json::Str("group"@)),
        get(j, "input"@) == Some(from.plan.formal()),
        get(j, "keys"@) == Some(each_pair(keys)),
        get(j, "aggs"@) == Some(each(aggs)),
        get(j, "max_groups"@) is None,
        by.len() > 0 ==> get(j, "missing_key"@) == Some(MissingKey::Drop.formal()),
        by.len() > 0 && lists ==> get(j, "list_key"@) == Some(ListKey::Every.formal()),
        by.len() == 0 ==> get(j, "on_empty"@) == Some(OnEmpty::Row.formal()),
        keys.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> (#[trigger] keys[k]).0@ == column_of(by[k]),
        !lists ==> forall|k: int|
            0 <= k < by.len() ==> !known_of(cols_of(from), #[trigger] by[k]).list,
        forall|k: int| 0 <= k < by.len() ==> reads_key(me, from, #[trigger] by[k], keys[k].1),
        aggs == first + lows,
        are_made(me, from, asks, ask_columns(asks), terms, first),
        all_least(asks, terms, lows),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> after_least(j, asks, p),
        clocked_cols(cols_of(from), by, asks, cols_of(to)),
        runs_by(to.order, by),
    ensures
        clocked_as(me, from, to, by, asks, Seq::new(keys.len(), |k: int| keys[k].1), terms),
{
    hide(is_groups);
    hide(is_lowered);
    hide(clocked_cols);
    hide(reads_key);
    hide(has_least);
    let read = Seq::new(keys.len(), |k: int| keys[k].1);
    assert forall|p: means::Plan| #[trigger] says_plan(to.plan.formal(), p) implies is_groups(
        from,
        by,
        asks,
        read,
        terms,
        p,
    ) by {
        assert(after_least(j, asks, p));
        lemma_node_read(me, from, by, asks, keys, lists, terms, first, lows, aggs, j, core(p));
    }
    lemma_all_made(me, from, asks, terms, first);
    assert forall|k: int| 0 <= k < by.len() implies reads_key(
        me,
        from,
        #[trigger] by[k],
        read[k],
    ) by {
        assert(read[k] == keys[k].1);
    }
}

/// What is made of them reads what they ask.
proof fn lemma_all_made(
    me: Lowering,
    from: Table,
    asks: Seq<Asked>,
    terms: Seq<Source>,
    r: Seq<Aggregate>,
)
    requires
        are_made(me, from, asks, ask_columns(asks), terms, r),
    ensures
        asks_read(me, from, asks, terms),
{
    assert forall|j: int| 0 <= j < asks.len() implies is_made(
        me,
        from,
        #[trigger] asks[j],
        ask_columns(asks)[j],
        terms[j],
        r[j],
    ) by {
        assert(r[j] == r[j]);
    }
}

} // verus!

/// `stats` of what is proved; any other table as it was.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => {
                &&& of.does == Does::Counts(*counts) ==> forall|first: bool| #[trigger] stage_said(*old(me), table, *final(me), to, *of, first)
                &&& of.name@ == "stats"@
                &&& told_stats(cols_of(table), *of, *counts) ==> groups_said(*old(me), table, *final(me), to, *counts)
                &&& told_stats(cols_of(table), *of, *counts) && has_no_element(*old(me)) && cut_free(*final(me), *old(me))
                    ==> carries(*old(me), table, *final(me), to)
            },
            Err(from) => from == table && !told_stats(cols_of(table), *of, *counts) && *final(me) == *old(me),
        },
)]
pub(super) fn counted(
    me: &mut Lowering,
    of: &Stage,
    counts: &Counts,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_stats); }
    let Some(names) = &counts.by else {
        return Err(table);
    };
    if of.name.as_str() != "stats"
        || !of.options.is_empty()
        || counts.has_where
        || !counts.over.is_empty()
    {
        return Err(table);
    }
    let Some(asks) = read_all(&counts.items) else {
        return Err(table);
    };
    if !are_keys(names, &table, true) || !are_asks(&asks, names, &table, false) {
        return Err(table);
    }
    proof_decl! { let ghost (was, from) = (*me, table); }
    let tests = tests(me, &asks, &table);
    let to = grouped(me, names, &asks, &tests, table);
    proof! {
        reveal(is_grouped);
        if told_stats(cols_of(from), *of, *counts) && me.elements() == Map::<Text, Text>::empty() && cut_free(*me, was) {
            let (keys, terms) = choose|keys: Seq<Term>, terms: Seq<Source>| #[trigger] clocked_as(*me, from, to, texts_of(names@), asked_all(asks@), keys, terms);
            assert(is_grouped(*me, from, to, *counts, keys, terms));
        }
        let (keys, terms) = choose|keys: Seq<Term>, terms: Seq<Source>| told_stats(cols_of(from), *of, *counts) && me.elements() == Map::<Text, Text>::empty()
                && cut_free(*me, was) ==> #[trigger] is_grouped(*me, from, to, *counts, keys, terms);
        if of.does == Does::Counts(*counts) {
            assert forall|first: bool| #[trigger] stage_said(was, from, *me, to, *of, first) by {
                lemma_stats(was, *me, from, to, *of, first, *counts, keys, terms);
            }
        }
        if told_stats(cols_of(from), *of, *counts) {
            lemma_groups_said(was, *me, from, to, *of, *counts, keys, terms);
            super::flows::lemma_goes_on_same(*me, was);
            if has_no_element(was) && cut_free(*me, was) {
                reveal(is_grouped);
                lemma_groups_rest(*me, from, to, texts_of(names@), asked_all(asks@), keys, terms);
                super::stopped::lemma_carries_rests(was, from, *me, to);
            }
        }
    }
    Ok(to)
}

/// The table of the groups.
#[verus_spec(r =>
    requires
        tests@.len() == asks@.len(),
        are_fit(asks@),
    ensures
        told_groups(cols_of(table), texts_of(names@), asked_all(asks@)) && me.elements() == Map::<Text, Text>::empty() && all_tested(*me, table, asked_all(asks@), tests@) ==> exists|keys: Seq<Term>, terms: Seq<Source>| #[trigger] grouped_as(*me, table, r, texts_of(names@), asked_all(asks@), keys, terms),
        keyed_groups(cols_of(table), texts_of(names@), asked_all(asks@)) && me.elements() == Map::<Text, Text>::empty() && all_tested(*me, table, asked_all(asks@), tests@) ==> exists|keys: Seq<Term>, terms: Seq<Source>| #[trigger] clocked_as(*me, table, r, texts_of(names@), asked_all(asks@), keys, terms),
)]
pub(super) fn grouped(
    me: &Lowering,
    names: &[String],
    asks: &[Ask],
    tests: &[Option<Predicate>],
    table: Table,
) -> Table {
    proof_decl! {
        let ghost from = table;
        let ghost by = texts_of(names@);
        let ghost all = asked_all(asks@);
    }
    let columns = columns(names, asks, &table);
    let order = sorted(names);
    let (keys, lists) = keys(me, names, &table);
    let places = places(asks);
    let (mut aggs, mut lows) = aggregates(me, asks, &places, tests, &table);
    proof_decl! {
        let ghost held = keys@;
        let ghost (first, least) = (aggs@, lows@);
        let ghost terms = choose|terms: Seq<Source>| #[trigger] are_made(*me, from, all, ask_columns(all), terms, first) && all_least(all, terms, least);
        let ghost read = Seq::new(held.len(), |k: int| held[k].1);
    }
    aggs.append(&mut lows);
    proof_decl! { let ghost made = aggs@; }
    let of_keys = if keys.is_empty() {
        Keys::None
    } else if lists {
        Keys::By(
            keys,
            Choice::of(MissingKey::Drop),
            Some(Choice::of(ListKey::Every)),
        )
    } else {
        Keys::By(keys, Choice::of(MissingKey::Drop), None)
    };
    proof_decl! { let ghost given = of_keys; }
    let plan = table.plan.group(of_keys, aggs, OnEmpty::Row);
    proof_decl! { let ghost node = plan; }
    proof! {
        let j = plan.formal();
        let input = from.plan.formal();
        assert(given.of() =~= held);
        if by.len() == 0 {
            lemma_bare_members(j, input, each_pair(held), each(made));
        } else {
            lemma_keyed_members(j, input, each_pair(held), lists, each(made));
        }
        assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies p is Group by {
            lemma_group_says(j, p);
        }
    }
    let plan = less_the_least(plan, asks);
    let r = Table::of(plan, columns, order);
    proof! {
        if keyed_groups(cols_of(from), by, all) && me.elements() == Map::<Text, Text>::empty() && all_tested(*me, from, all, tests@) {
            assert forall|k: int| 0 <= k < by.len() implies reads_key(*me, from, #[trigger] by[k], read[k])
                && held[k].0@ == column_of(by[k]) && (!lists ==> !known_of(cols_of(from), by[k]).list) by {
                assert(by[k] == names@[k]@);
                assert(held[k] == held[k]);
            }
            lemma_table_read(*me, from, r, by, all, held, lists, terms, first, least, made, node.formal());
            if told_groups(cols_of(from), by, all) {
                lemma_no_clock(*me, from, r, by, all, read, terms);
            }
        }
    }
    r
}
