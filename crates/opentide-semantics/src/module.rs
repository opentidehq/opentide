//! A module: plans, predicates, terms and the alert level (specs/mir.md,
//! "Definition"), without what says nothing of its meaning (`at`, `via`,
//! `written`, `reason`), and with every default filled in ("Defaults &
//! overrides").
//!
//! So a module and its canonical form are one value here, and that the
//! canonical form keeps the meaning is a fact about how a module is read into
//! this type.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
use vstd::prelude::*;

use crate::truth::Truth;
use crate::value::{Text, Value};
use crate::words::*;

verus! {

/// The plan a module runs.
pub open spec fn entry() -> Text {
    "main"@
}

/// "`{\"open\": [a, b], …}` stands for one of its candidates"; `None` for
/// `any`, "every value the key takes is one".
pub ghost struct Open<T> {
    /// "Open values with the same `id` share one answer."
    pub id: Text,
    /// The candidates, two or more.
    pub candidates: Option<Seq<T>>,
}

/// An option, a limit or an order: set, or open. Who set a limit (`from`) is
/// not its meaning.
pub ghost enum Choice<T> {
    /// The value written.
    Set(T),
    /// One of several, and nobody says which.
    Open(Open<T>),
}

/// A module.
pub ghost struct Module {
    /// The query's language.
    pub language: Text,
    /// The profile the lowering used.
    pub profile: Text,
    /// The named plans.
    pub plans: Map<Text, Plan>,
    /// "Names of plans evaluated once."
    pub once: Set<Text>,
    /// "Names to patterns of one word."
    pub tokenizers: Map<Text, Text>,
    /// "What the lowering read besides the query, as names."
    pub context: Seq<Text>,
    /// "The module means what the engine does as long as no bound is passed":
    /// each bound's name and most.
    pub bounds: Seq<(Text, Choice<Value>)>,
    /// When rows become alerts; `None` for a query with no rule around it.
    pub alert: Option<Alert>,
}

/// A key, of a group or a partition, and what it does with no value and with
/// several ("Keys, order and frames").
pub ghost struct Keyed {
    /// The key's terms.
    pub terms: Seq<Term>,
    /// `missing_key`. `None` only without keys.
    pub missing: Option<Choice<MissingKey>>,
    /// `list_key`.
    pub list: Choice<ListKey>,
}

/// "An **order** is a list of `{by, dir, missing}`."
pub ghost struct OrderKey {
    /// The term.
    pub by: Term,
    /// Its direction.
    pub dir: Choice<Dir>,
    /// Where a missing value stands.
    pub missing: Choice<Place>,
}

/// The window a source reads.
pub ghost enum Reach {
    /// The run's.
    Run,
    /// Everything that has arrived.
    All,
    /// From a time, included, to one, excluded.
    Between(Term, Term),
}

/// "Every plan node takes tables and gives a table."
#[allow(inconsistent_fields)]
pub ghost enum Plan {
    /// "One row per event of the named sources whose clock is in the window."
    Source {
        /// The names of its sources.
        names: Seq<Text>,
        /// Which time of an event counts.
        clock: Choice<Clock>,
        /// The window it reads.
        window: Reach,
    },
    /// "The reference table in the environment."
    Reference {
        /// The table's name.
        name: Text,
        /// Its columns.
        columns: Seq<Text>,
    },
    /// "The alerts a named rule raised, as events."
    Alerts {
        /// The rule's name.
        rule: Text,
        /// Which time of an event counts.
        clock: Choice<Clock>,
        /// The window it reads.
        window: Reach,
    },
    /// "The rows written."
    Values {
        /// Its columns.
        columns: Seq<Text>,
        /// Its rows, a term for each column.
        rows: Seq<Seq<Term>>,
    },
    /// "A named plan of the module."
    Ref {
        /// The plan's name.
        plan: Text,
    },
    /// "The rows whose predicate is true."
    Filter {
        /// The rows it reads.
        input: Box<Plan>,
        /// What a row must meet.
        condition: Predicate,
    },
    /// "Each row with the new columns."
    Map {
        /// The rows it reads.
        input: Box<Plan>,
        /// The columns it sets.
        set: Seq<(Text, Term)>,
        /// The only input columns that stay, where it says.
        keep: Option<Naming>,
        /// The input columns that go.
        drop: Naming,
    },
    /// "One row per element of a list column."
    Expand {
        /// The rows it reads.
        input: Box<Plan>,
        /// The list columns, and the names of their elements.
        columns: Seq<(Text, Text)>,
        /// The column of an element's place.
        index: Option<Text>,
        /// What it does when no column gives an element and one is missing.
        missing: Choice<DropKeep>,
        /// What it does when no column gives an element and none is missing.
        empty: Choice<DropKeep>,
        /// What a map gives.
        maps: Choice<Maps>,
    },
    /// "One row per window […] that holds the row's time."
    Hop {
        /// The rows it reads.
        input: Box<Plan>,
        /// The time it goes by.
        time: Term,
        /// How long a window is.
        size: Choice<int>,
        /// How far apart the points are.
        step: Choice<int>,
        /// A point of the grid; the epoch when left out.
        origin: Option<Term>,
        /// Whether a window that reaches past what the run reads stays.
        partial: Choice<DropKeep>,
        /// The name of the column of its start.
        start: Text,
        /// The name of the column of its end.
        end: Text,
    },
    /// "Every row of every input."
    Union {
        /// The tables, one after the other.
        inputs: Seq<Plan>,
        /// The column of an input's number.
        tag: Option<Text>,
    },
    /// "One row per combination of keys."
    Group {
        /// The rows it reads.
        input: Box<Plan>,
        /// The columns of the keys.
        names: Seq<Text>,
        /// What puts rows together.
        keys: Keyed,
        /// The aggregates.
        aggs: Seq<Aggregate>,
        /// The most groups.
        max_groups: Option<Choice<nat>>,
        /// What those past the limit do.
        past: Option<Choice<PastGroups>>,
        /// Whether no input still gives a row.
        on_empty: Option<Choice<OnEmpty>>,
    },
    /// "Every input row, with aggregates over its frame."
    Window {
        /// The rows it reads.
        input: Box<Plan>,
        /// Which rows are read together.
        partition: Keyed,
        /// The order it reads them in.
        order: Choice<Seq<OrderKey>>,
        /// Which rows the aggregates read.
        frame: Frame,
        /// Starts the partition again before a row.
        before: Option<Predicate>,
        /// Starts it again after a row.
        after: Option<Predicate>,
        /// The aggregates.
        aggs: Seq<Aggregate>,
    },
    /// "Every input row with the number of its session."
    Session {
        /// The rows it reads.
        input: Box<Plan>,
        /// Which rows are read together.
        partition: Keyed,
        /// The order it reads them in.
        order: Choice<Seq<OrderKey>>,
        /// The time it goes by.
        time: Term,
        /// The name of the column of the first row's time.
        first: Option<Text>,
        /// A row that opens a session.
        starts: Option<Predicate>,
        /// A row that ends one.
        ends: Option<Predicate>,
        /// The longest from one row to the next.
        max_gap: Option<Choice<Value>>,
        /// The longest from the first row to the last.
        max_span: Option<Choice<Value>>,
        /// The most rows.
        max_rows: Option<Choice<nat>>,
        /// What a distance equal to the limit does.
        edge: Option<Choice<Edge>>,
        /// The column of the session's number.
        name: Text,
    },
    /// "Rows in `order` update a state."
    Scan {
        /// The rows it reads.
        input: Box<Plan>,
        /// Which rows are read together.
        partition: Keyed,
        /// The order it reads them in.
        order: Choice<Seq<OrderKey>>,
        /// What the state starts as.
        state: Seq<(Text, Term)>,
        /// What a row does to the state: the first that applies.
        steps: Seq<(Predicate, Seq<(Text, Term)>)>,
        /// Which rows are output.
        emit: Predicate,
    },
    /// "The input, and one row for every point […] that a combination of
    /// `keys` in the input has no row for."
    Fill {
        /// The rows it reads.
        input: Box<Plan>,
        /// The columns whose combinations are filled.
        keys: Seq<Text>,
        /// The column of the points.
        axis: Text,
        /// The first point.
        from: Term,
        /// The point it ends before.
        to: Term,
        /// How far apart the points are.
        step: Choice<Value>,
        /// The columns it sets.
        set: Seq<(Text, Term)>,
        /// Whether no input still gives a row.
        on_empty: Option<Choice<OnEmpty>>,
    },
    /// "The first n rows of each `per` group in `order`."
    Keep {
        /// The rows it reads.
        input: Box<Plan>,
        /// How many rows stay.
        n: Choice<nat>,
        /// The groups each of which keeps so many.
        per: Keyed,
        /// The order it reads them in.
        order: Choice<Seq<OrderKey>>,
        /// What tied rows do.
        ties: Choice<KeepTies>,
        /// What those past the limit do.
        past: Choice<PastKeep>,
    },
    /// "Pairs of rows equal on every `on` pair for which `where` is true."
    Join {
        /// Which rows it gives.
        kind: JoinKind,
        /// The left side.
        left: Box<Plan>,
        /// The right side.
        right: Box<Plan>,
        /// The pairs of terms that must be equal.
        on: Seq<(Term, Term)>,
        /// What a missing key does.
        missing: Option<Choice<MissingKey>>,
        /// What a key of several values does.
        list: Choice<ListKey>,
        /// What a pair must meet.
        condition: Option<Predicate>,
        /// New names for columns of the right side.
        names: Map<Text, Text>,
        /// Whose value stays when a column is on both sides.
        clash: Choice<Clash>,
    },
    /// "One row per occurrence."
    Sequence {
        /// The steps.
        steps: Seq<Step>,
        /// The order it reads them in.
        order: Choice<Seq<OrderKey>>,
        /// Whether the steps come in their order.
        in_order: Choice<bool>,
        /// Whether one row may fill several steps.
        reuse: Choice<bool>,
        /// What tied rows do.
        ties: Choice<StepTies>,
        /// The longest from the first row to the last.
        within: Option<Choice<int>>,
        /// What a distance equal to the limit does.
        edge: Option<Choice<Edge>>,
        /// What may not come between.
        until: Option<Until>,
        /// Whether a forbidden last step must have had its time.
        settled: Option<Choice<bool>>,
        /// Which occurrences are output.
        pick: Choice<PickKind>,
        /// What a missing key does.
        missing: Option<Choice<MissingKey>>,
        /// What a key of several values does.
        list: Choice<ListKey>,
    },
    /// "One row per chain of min to max link rows."
    Path {
        /// The rows a chain is made of.
        link: Box<Plan>,
        /// Where a link starts.
        from: Term,
        /// Where it ends.
        to: Term,
        /// The fewest rows of a chain.
        min: Choice<nat>,
        /// The most rows; `None` for no limit.
        max: Option<Choice<nat>>,
        /// A time that may not decrease along the chain.
        time: Option<Term>,
        /// What the first row must meet.
        start: Option<Predicate>,
        /// What the last must.
        end: Option<Predicate>,
        /// What the first row's columns start with.
        first: Text,
        /// What the last row's columns start with.
        last: Text,
        /// The column of the chain's length.
        hops: Text,
    },
    /// "For each input row, the inner plan's rows with that row's parameters."
    Apply {
        /// The rows it reads.
        input: Box<Plan>,
        /// What the inner plan reads of a row.
        params: Seq<(Text, Term)>,
        /// The inner plan.
        plan: Box<Plan>,
        /// Whether a row without a match stays.
        left: bool,
        /// The most input rows it runs for.
        max: Option<Choice<nat>>,
        /// What those past the limit do.
        past: Option<Choice<PastApply>>,
    },
    /// "A part whose answer nobody can compute from the query."
    Opaque {
        /// The call.
        call: Opaque,
        /// The tables it is given.
        inputs: Seq<Plan>,
        /// What it does to the rows of its input.
        rows: BoxRows,
        /// The columns it adds or changes; `None` for any.
        sets: Option<Seq<Text>>,
    },
    /// "The input unchanged; the rows are also sent elsewhere."
    Write {
        /// The rows it reads.
        input: Box<Plan>,
        /// Where the rows are sent.
        target: Text,
    },
}

/// A step of a sequence.
pub ghost struct Step {
    /// Its name.
    pub name: Text,
    /// Its rows.
    pub input: Box<Plan>,
    /// Its key.
    pub by: Seq<Term>,
    /// What its row must meet.
    pub condition: Option<Predicate>,
    /// "Stands for that many steps alike."
    pub times: Choice<nat>,
    /// The longest time from the first of them to the last.
    pub within: Option<Choice<int>>,
    /// What a time equal to it does.
    pub edge: Option<Choice<Edge>>,
    /// Whether no such row may be there.
    pub forbid: bool,
    /// A forbidden step's own `ties`.
    pub ties: Option<Choice<StepTies>>,
}

/// "No such row with the same key may fall between the first row and the
/// last."
pub ghost struct Until {
    /// The rows.
    pub input: Box<Plan>,
    /// Their key.
    pub by: Seq<Term>,
    /// Whether the first's own place and the last's count as between.
    pub edges: Choice<Edges>,
}

/// "Which rows of the partition a `window` aggregate reads."
pub ghost enum Frame {
    /// "The whole partition."
    All,
    /// "From the row at distance a to the row at distance b."
    Rows(Option<int>, Option<int>),
    /// "Rows whose term is from a to b away from this row's", and in the
    /// frame of rows as well where there is one.
    Span {
        /// The distance it starts at; `None` for no limit.
        from: Option<Value>,
        /// The distance it ends at; `None` for no limit.
        to: Option<Value>,
        /// The term the distance is in.
        of: Term,
        /// Whether its ends belong to it.
        edges: Choice<Edges>,
        /// A frame of rows a row must be in as well.
        rows: Option<(Option<int>, Option<int>)>,
    },
}

/// An aggregate.
pub ghost struct Aggregate {
    /// The column it gives.
    pub name: Text,
    /// Which it is.
    pub agg: Agg,
    /// What it reads of each row; `None` for the row itself.
    pub of: Option<Term>,
    /// "`where` limiting the rows it reads."
    pub condition: Option<Predicate>,
    /// "A list counts as one value unless `\"elements\": \"each\"`."
    pub each: bool,
    /// Whether rows where `of` is missing are skipped.
    pub skip_missing: Choice<bool>,
    /// The value "with no value to read"; `None` for an empty list.
    pub empty: Option<Value>,
    /// The order it reads rows in.
    pub order: Option<Choice<Seq<OrderKey>>>,
    /// The most values a list or set holds.
    pub max: Option<Choice<nat>>,
    /// What its vendor says of an estimate; `None` when it is exact.
    pub estimate: Option<Estimate>,
}

/// Which aggregate, with the options that are its own.
pub ghost enum Agg {
    /// "How many rows; with `of`, how many values."
    Count,
    /// "How many different values."
    Distinct,
    /// The sum.
    Sum,
    /// The mean.
    Avg,
    /// The least.
    Min,
    /// The greatest.
    Max,
    /// The standard deviation: of what, and what a sample of one gives.
    Stdev(Choice<Over>, Choice<OfOne>),
    /// The variance, likewise.
    Variance(Choice<Over>, Choice<OfOne>),
    /// The percentile p, and how it is read.
    Percentile(Value, Choice<Method>),
    /// "`of` at the first […] row in `order`."
    First,
    /// The last.
    Last,
    /// "A value the engine picks."
    Any,
    /// "The values, all."
    List,
    /// "Without repeats."
    Distincts,
    /// The row's place in its partition.
    RowNumber,
    /// Its rank.
    Rank,
    /// The value so many rows before.
    Lag(nat),
    /// The value so many rows after.
    Lead(nat),
}

/// "A box is the smallest call that cannot be computed", with its signature.
pub ghost struct Opaque {
    /// "The vendor's name for the call."
    pub name: Text,
    /// Its arguments.
    pub args: Seq<Argument>,
    /// "What its answer depends on."
    pub reads: Depends,
    /// "Whether equal inputs give equal answers."
    pub repeats: Repeats,
    /// What it does when it fails; `None` for any of them.
    pub on_failure: Option<OnFailure>,
    /// "A predicate on the answer […] that is always true."
    pub holds: Option<Box<Predicate>>,
}

/// An argument of a box.
pub ghost enum Argument {
    /// "The whole row."
    Row,
    /// A term, and the vendor's name for it where the call names it.
    Term(Option<Text>, Term),
}

/// "A term is an object with exactly one of these keys."
pub ghost enum Term {
    /// "The row's value", of another side where `of` names one.
    Field(Text, Option<Text>),
    /// "The value of the same column as the row has it: a list of one is a
    /// list, and what reads it treats it as a list that a function made."
    Held(Text, Option<Text>),
    /// The constant.
    Const(Value),
    /// A function of its arguments, and whether it takes a list's elements
    /// one by one.
    Call(Function, Seq<Term>, bool),
    /// "The first t whose p is true."
    Choose(Seq<(Predicate, Term)>, Option<Box<Term>>),
    /// "`true`, `false`, or `missing` when p is unknown."
    Bool(Box<Predicate>),
    /// "c of the plan's row."
    Scalar(Box<Plan>, Text, Seq<(Text, Term)>),
    /// "The run's time."
    Now,
    /// The start of the window it reads.
    Start,
    /// The end.
    End,
    /// "A value `apply` or `scalar` passes in."
    Param(Text),
    /// "The element a list function, `some` or `every` is looking at."
    Element(Text),
    /// "A list of every value in the row's columns."
    Row,
    /// "A list with the value of each of the row's columns as the row has it."
    Columns,
    /// A box.
    Opaque(Opaque),
    /// An open value.
    Open(Open<Term>),
}

/// "A predicate is `true`, `false` or `unknown`."
pub ghost enum Predicate {
    /// "False if one is false, else unknown if one is unknown, else true."
    All(Seq<Predicate>),
    /// "The mirror."
    Any(Seq<Predicate>),
    /// "Swaps true and false."
    Not(Box<Predicate>),
    /// "False when p is unknown, else p."
    Settle(Box<Predicate>),
    /// "Itself."
    Lit(Truth),
    /// "False when t is `missing`, else true"; and whether `[]` is present.
    Present(Term, Choice<bool>),
    /// "A boolean term's value."
    Truth(Term),
    /// "Kleene's `any` […] of p over the elements of a list."
    Some(Term, Text, Box<Predicate>),
    /// "Or `all`."
    Every(Term, Text, Box<Predicate>),
    /// A test.
    Test(Test),
    /// An open value.
    Open(Open<Predicate>),
}

/// "One value compared with others."
pub ghost struct Test {
    /// The value tested.
    pub test: Term,
    /// How it is compared.
    pub op: Op,
    /// With what.
    pub values: Seq<Term>,
    /// How many of the values must match.
    pub matches: Choice<Quantor>,
    /// Letter case.
    pub case: Choice<Case>,
    /// What both sides are converted to first.
    pub convert: Option<Choice<As>>,
    /// What a tested list does.
    pub elements: Choice<Elements>,
    /// Whether the operator is written negated.
    pub negated: Choice<bool>,
    /// The test's value when the comparison is undecided.
    pub missing: Choice<Truth>,
    /// The same, when both sides are missing.
    pub both_missing: Choice<Truth>,
}

/// How a test compares, with the options that are its own.
pub ghost enum Op {
    /// Equal.
    Eq,
    /// Less.
    Lt,
    /// Less or equal.
    Le,
    /// Greater.
    Gt,
    /// Greater or equal.
    Ge,
    /// Starts with.
    Prefix,
    /// Ends with.
    Suffix,
    /// Contains.
    Contains,
    /// Matches a pattern with these wildcards.
    Glob(Choice<Wildcards>),
    /// Matches a regular expression: whose it is, its flags, and whether it
    /// must match the whole text.
    Regex(Choice<Dialect>, Text, Choice<Span>),
    /// Has the words, as this tokenizer cuts them.
    Word(Choice<Text>, Choice<WordPart>),
    /// Is in the network.
    Cidr,
}

/// When rows become alerts.
pub ghost struct Alert {
    /// When the plan runs, and on what.
    pub schedule: Schedule,
    /// "The hours outside which no run alerts."
    pub active: Option<Seq<Hours>>,
    /// What is counted.
    pub unit: Unit,
    /// The key of a `group` unit.
    pub group_by: Seq<Term>,
    /// The comparison with, and the number of the run's rows, or the group's.
    pub trigger: (TriggerOp, Choice<nat>),
    /// "At most n alerts per run", or per period.
    pub cap: Option<Cap>,
    /// "Is not raised again."
    pub dedup: Option<Dedup>,
    /// "Once an alert is raised for a key, later runs do not read that key's
    /// rows up to the alert's last event."
    pub consumes: Option<Seq<Term>>,
    /// For how long, by what, and whether only the notification is held back.
    pub suppression: Option<(Choice<int>, Keyed, bool)>,
    /// The most alerts, or rows of a plan, in a period.
    pub guardrails: Seq<(Choice<nat>, Choice<int>, Option<Text>)>,
    /// "Terms over an alert's rows, each giving their different values."
    pub payload: Seq<(Text, Term)>,
}

/// Input columns that a `map` names one by one, and by pattern.
pub ghost struct Naming {
    /// Their names.
    pub names: Seq<Text>,
    /// Patterns, in which "`*` is any run of characters, none included".
    pub like: Seq<Text>,
}

/// A day of a month: "1 to 31 or `\"last\"`, for the last one".
pub ghost enum MonthDay {
    /// The one with this number.
    Nth(nat),
    /// The last.
    Last,
}

/// The days on which hours start.
pub ghost enum Days {
    /// "Days of the week, 1 for Monday to 7 for Sunday."
    OfWeek(Seq<nat>),
    /// "Days of the month."
    OfMonth(Seq<MonthDay>),
}

/// Hours in which runs alert.
pub ghost struct Hours {
    /// The days they start on.
    pub days: Days,
    /// The first minute, `HH:MM`.
    pub from: Text,
    /// The minute they end before.
    pub to: Text,
    /// The time zone.
    pub zone: Text,
}

/// "The calendar a scheduled rule runs by": one of its expressions. Nothing
/// that a module means reads it, since "the run times come from the trace".
pub ghost struct Calendar {
    /// The grammar of the expression.
    pub grammar: Grammar,
    /// "The expression as the platform receives it."
    pub text: Text,
    /// "The time zone its times are in."
    pub zone: Choice<Text>,
    /// "The first time an `rrule` may give", on the clock of its zone.
    pub start: Option<int>,
}

/// What a rule runs at: "exactly one of `every`, `times` and `stream`".
pub ghost enum Timing {
    /// Times that are so far apart.
    Every(Choice<int>),
    /// "Every time that one of the list gives."
    Times(Seq<Calendar>),
    /// "The arrival of each event of its sources."
    Stream,
}

/// When the plan runs.
pub ghost struct Schedule {
    /// At which times.
    pub timing: Timing,
    /// "The time before which the rule has no runs."
    pub begins: Option<int>,
    /// "The time after which the rule has no runs."
    pub ends: Option<int>,
    /// How far back a run reads; `None` for all that came before.
    pub lookback: Option<Choice<int>>,
    /// How long after its window's end it runs.
    pub delay: Choice<int>,
    /// What its ends are cut to a multiple of.
    pub snap: Choice<int>,
    /// Whether the ends belong to it.
    pub edges: Choice<Edges>,
    /// How much later the same window is read again.
    pub reruns: Seq<Choice<int>>,
}

/// A cap on alerts.
pub ghost struct Cap {
    /// How many.
    pub n: Choice<nat>,
    /// In which period; `None` for each run.
    pub per: Option<Choice<int>>,
    /// Which come first; `None` when the engine picks.
    pub order: Option<Choice<Seq<OrderKey>>>,
    /// What the others do.
    pub past: Choice<PastCap>,
}

/// Which alert is not raised again.
pub ghost enum Dedup {
    /// "With the same events […] as an earlier one", for so long.
    SameEvents(Option<Choice<int>>),
    /// With the same values.
    SameValues(Seq<Term>, Option<Choice<int>>),
    /// "Matches join an open alert until `open_for` passes without one, or
    /// `at_most` since it opened."
    Joins(Choice<int>, Option<Choice<int>>, Seq<Term>),
}

/// What a vendor says of an aggregate its engine estimates: "the value is any
/// that a guarantee allows, and any at all without one". `close_up_to` and
/// `typical` guarantee nothing that can be used.
pub ghost struct Estimate {
    /// "`exact_up_to`": up to so many values.
    pub exact_up_to: Option<nat>,
    /// "`rank_within`": so many points of a percentile below and above.
    pub rank_within: Option<Value>,
    /// "When it can only be too low" (`true`), "or too high".
    pub low: Option<bool>,
}

/// Which group of a pattern is captured.
pub ghost enum CaptureGroup {
    /// By its number.
    Number(nat),
    /// By its name.
    Name(Text),
    /// "`\"named\"` for a map of all named groups."
    Named,
}

/// The core functions: "A call names a function of this table and gives its
/// options."
#[allow(inconsistent_fields)]
pub ghost enum Function {
    /// The text in lower case.
    Lower {
        /// Which letters change.
        case: Choice<Case>,
    },
    /// The text in upper case.
    Upper {
        /// Which letters change.
        case: Choice<Case>,
    },
    /// How long a text is.
    Length {
        /// What is counted.
        unit: Choice<TextUnit>,
    },
    /// Part of a text: from a start, from 0, and so many.
    Substring {
        /// What is counted.
        unit: Choice<TextUnit>,
    },
    /// The texts one after the other.
    Concat {
        /// The text a missing argument prints. `spread` makes the result missing.
        missing: Choice<Text>,
    },
    /// The text without some characters at its ends.
    Trim {
        /// Which. White space when left out.
        chars: Option<Text>,
        /// At which end.
        side: Choice<TextSide>,
    },
    /// The text with one text for another.
    Replace {
        /// Whose pattern the second argument is, with its flags, when it is one.
        dialect: Option<(Choice<Dialect>, Text)>,
        /// Letter case.
        case: Choice<Case>,
        /// Whether only the first is replaced.
        first: Choice<bool>,
    },
    /// What a pattern's group matches.
    Capture {
        /// The pattern.
        pattern: Text,
        /// Whose it is.
        dialect: Choice<Dialect>,
        /// Letter case.
        case: Choice<Case>,
        /// The pattern's flags.
        flags: Text,
        /// The group. The whole match when left out.
        group: Option<CaptureGroup>,
        /// What no match gives.
        no_match: Choice<NoMatch>,
        /// Whether every match is given, as a list.
        all: Choice<bool>,
        /// The most matches given.
        max: Option<Choice<nat>>,
    },
    /// The parts of a text between a separator.
    Split,
    /// A list's texts with a separator between them.
    Join,
    /// The text an engine reads when it stops at a length.
    Truncate {
        /// The length.
        max: Choice<nat>,
        /// What is counted.
        unit: Choice<TextUnit>,
        /// What a longer text gives.
        past: Choice<PastLength>,
    },
    /// The value as another type.
    Cast {
        /// The type.
        to: Kind,
        /// What a failure gives.
        on_fail: Choice<OnFail>,
        /// How much one is, between a number and a time or duration.
        unit: Option<int>,
        /// What a whole number does with a fraction.
        fraction: Choice<Fraction>,
    },
    /// The sum of two.
    Add,
    /// The difference of two.
    Subtract,
    /// The product of two.
    Multiply,
    /// One divided by another.
    Divide {
        /// What becomes of a fraction.
        result: Choice<Quotient>,
    },
    /// What a division leaves.
    Modulo {
        /// Which division.
        result: Choice<Whole>,
    },
    /// Without its sign.
    Abs,
    /// The whole number at most it.
    Floor,
    /// The whole number at least it.
    Ceil,
    /// The square root.
    Sqrt,
    /// The logarithm.
    Log {
        /// Its base. e when left out.
        base: Option<Value>,
    },
    /// One to the power of another.
    Pow,
    /// Rounded.
    Round {
        /// Where a half goes.
        half: Choice<Half>,
        /// How many digits stay after the point.
        digits: int,
    },
    /// The least of those that are not missing.
    Least,
    /// The greatest of them.
    Greatest,
    /// The first that is not missing.
    Coalesce {
        /// Whether an empty text is skipped too.
        empty: Choice<bool>,
    },
    /// The greatest point of a grid that is at most the value.
    Bin {
        /// How far apart its points are.
        width: Choice<Value>,
        /// A point of it. 0 or the epoch when left out.
        origin: Option<Box<Term>>,
    },
    /// From one time to another.
    DateDiff {
        /// What is counted.
        unit: DateUnit,
        /// Units passed, or boundaries crossed.
        count: DateCount,
        /// The time zone.
        zone: Choice<Text>,
    },
    /// Part of a date.
    DatePart {
        /// Which.
        part: DatePart,
        /// The time zone.
        zone: Choice<Text>,
    },
    /// A time as text.
    FormatTime {
        /// The format, in strftime's letters.
        format: Text,
        /// The time zone.
        zone: Choice<Text>,
    },
    /// A text as a time.
    ParseTime {
        /// The format, in strftime's letters.
        format: Text,
        /// The time zone of a text that names none.
        zone: Choice<Text>,
        /// What a failure gives.
        on_fail: Choice<OnFail>,
    },
    /// A number as text.
    FormatNumber {
        /// Its base: 2, 8, 10 or 16.
        base: nat,
        /// How wide, padded with zeros.
        width: Option<nat>,
        /// How many digits after the point.
        decimals: Option<nat>,
        /// Whether its letters are upper case.
        case: bool,
        /// What stands between thousands.
        separator: Option<Text>,
        /// How a negative number is written.
        negative: Negative,
    },
    /// A text read as JSON.
    ParseJson {
        /// What a failure gives.
        on_fail: Choice<OnFail>,
    },
    /// A value as JSON text.
    ToJson,
    /// What a map or a list has under a key.
    Get,
    /// A list of the arguments that are not missing.
    List,
    /// How many elements a list has.
    Size,
    /// A list without repeats.
    ListDistinct,
    /// A list in ascending order.
    ListSort,
    /// The sum of a list.
    ListSum,
    /// One list of the elements of all.
    ListConcat,
    /// The list of the first elements, of the second ones, and so on.
    ListZip,
    /// The characters turned round.
    Reverse,
    /// Bits set in both.
    BitAnd,
    /// Bits set in either.
    BitOr,
    /// Bits set in one.
    BitXor,
    /// The sine.
    Sin,
    /// The cosine.
    Cos,
    /// The tangent.
    Tan,
    /// The arcsine.
    Asin,
    /// The arccosine.
    Acos,
    /// The arctangent.
    Atan,
    /// e to its power.
    Exp,
    /// The angle of a point: y, then x.
    Atan2,
    /// The name of the value's type.
    TypeOf,
    /// Where a value stands in a list or a text, from 0.
    IndexOf,
    /// Part of a list: from a start, and so many.
    Slice,
    /// A map's keys, as maps of one key.
    Entries,
    /// A term of each element.
    ListMap {
        /// The name of the element.
        name: Text,
        /// The term.
        make: Box<Term>,
    },
    /// The elements a predicate is true of.
    ListFilter {
        /// The name of the element.
        name: Text,
        /// The predicate.
        condition: Box<Predicate>,
    },
    /// A text with its `%xx` read.
    UrlDecode {
        /// What a `+` becomes.
        plus: Choice<Plus>,
        /// What a failure gives.
        on_fail: Choice<OnUrlFail>,
        /// How the bytes are read.
        charset: Option<Charset>,
    },
    /// A text read as base64.
    Base64Decode {
        /// What a failure gives.
        on_fail: Choice<OnFail>,
        /// How the bytes are read.
        charset: Option<Charset>,
    },
    /// A text read as hexadecimal.
    HexDecode {
        /// What a failure gives.
        on_fail: Choice<OnFail>,
        /// How the bytes are read.
        charset: Option<Charset>,
    },
    /// A digest of the text's UTF-8 bytes.
    Hash {
        /// Which.
        algorithm: Algorithm,
    },
}

} // verus!
