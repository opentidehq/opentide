//! `eventstats` and `streamstats` of what `stats` is proved of, by the fields that they name.
//!
//! What is proved: each row stays where it was, and has in the column of each aggregate what the
//! meaning's `stats` gives for the rows with its key (of `streamstats` those up to the row, or with
//! `current=f` those before it, and of a `window` the last of these), or what was there where that is nothing
//! ([`beside`], through [`lemma_direct`] and [`lemma_hidden`]). A row without a key stays as it
//! was.
//!
//! Left out of what is said, by name ([`told_besides`]), beside what `stats` leaves out:
//! - an option, but of a `streamstats` `current`, `global`, `allnum=f` and a `window` of up to 10000
//!   rows; `where` and `over`;
//! - a `window` other than 0 with a field after `by` where the stage does not say `global=f` (it
//!   is then of the last rows of any key, and the node has one window for each), and such a window
//!   with `earliest` or `latest`;
//! - `current=f` where an aggregate reads a column that one of them writes, or an `eval(…)`;
//! - a `streamstats` of a table whose order is not known;
//! - an aggregate that is written to `_time`, to a column that holds a time, or to one that
//!   begins with no letter of a name that may be written ([`is_filled`](super::filled::is_filled));
//! - `min`, `max`, `earliest` and `latest` that give a time, into a column that may be there.
//!
//! Out of reach ([`beside_in_reach`](super::beside_table::beside_in_reach)) is what `stats` has
//! out of reach, and a column that is written and holds a list of nothing alone. For `streamstats`
//! so is a table in which two rows tie in its order ([`untied`](super::beside_seen::untied)): the
//! node puts them in an order of its own, so that the rows before one need not be the table's.
use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column as column_at, one, own as is_own};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::beside_rows::{
    beside_cols, beside_column, copies_none, either, is_always, is_before, is_written, told_beside,
    told_besides,
};
#[cfg(verus_keep_ghost)]
use super::beside_seen::{Seen, is_beside_stage, is_short, of_each_key, seen_of, stream_options};
#[cfg(verus_keep_ghost)]
use super::beside_table::{
    are_hidden, is_beside_node, is_pin, is_plain_write, lemma_direct, lemma_hidden, window_stands,
    writes_back, written_back,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted::ask_columns;
use super::counted::{
    Ask, What, aggregates, are_asks, are_keys, ask_known, is_name, places, read_all, tests, texts,
};
#[cfg(verus_keep_ghost)]
use super::counted::{all_tested, are_fit, are_made, asked_all, is_fit, told_stats};
#[cfg(verus_keep_ghost)]
use super::counted_ends::by_time;
#[cfg(verus_keep_ghost)]
use super::counted_flow::{asks_read, is_ask, reads_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::Source;
use super::expression::choose::or_else;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{
    cols_of, flows, lemma_aside_goes_on, lemma_flows_on, lemma_goes_on_same, names_field,
};
use super::headed::count_of;
#[cfg(verus_keep_ghost)]
use super::mapped::{lemma_maps_dropping, maps, sets};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{option, options_in};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Asked, all_asked, may_read, names_of, reads_back};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, known_of, may_have};
use super::pins::pinned;
#[cfg(verus_keep_ghost)]
use super::pins::{
    field_json, is_read, lemma_decimal_once, lemma_field_json, lemma_pinned_keys, order_name, pins,
    runs_by_none,
};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Counts, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, reached, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::{Column, Kind, Table, own, read_column};
#[cfg(verus_keep_ghost)]
use super::table::{Running, runs_by};
use super::tallied::flagged;
#[cfg(verus_keep_ghost)]
use crate::form::Aggregate;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Frame, Keys, Order, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregates_under, is_node, lemma_frame, lemma_order, lemma_set, lemma_window_says,
    says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::{each, lemma_absent, lemma_there, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::words::ListKey;
use crate::words::MissingKey;

verus! {

// ---- Names of the module's own
/// The name under which the aggregate at a place stands for a while.
pub open spec fn hidden_name(at: int) -> Text {
    "$a"@ + decimal_text(at as nat)
}

/// Some of them.
pub open spec fn hidden_names(n: nat) -> Seq<Text> {
    Seq::new(n, |j: int| hidden_name(j))
}

/// What such a name is.
proof fn lemma_hidden_name(a: int, b: int)
    requires
        0 <= a,
        0 <= b,
    ensures
        is_own(hidden_name(a)),
        !is_read(hidden_name(a)),
        hidden_name(a) == hidden_name(b) ==> a == b,
        hidden_name(a) != order_name(b),
{
    letters!["$a" "$order" "$time" "$arrived"];
    let (x, y) = (hidden_name(a), hidden_name(b));
    assert(x[0] == '$' && x[1] == 'a');
    assert(order_name(b)[1] == 'o');
    reveal_with_fuel(decimal_text, 2);
    let digits = decimal_text(a as nat);
    lemma_digits(a as nat);
    assert(x[2] == digits[0]);
    assert("$arrived"@[2] == 'r');
    if x == y {
        assert(digits =~= x.skip(2));
        assert(decimal_text(b as nat) =~= y.skip(2));
        lemma_decimal_once(a as nat, b as nat);
    }
}

/// A number is written with a digit first.
proof fn lemma_digits(a: nat)
    ensures
        decimal_text(a).len() > 0,
        decimal_text(a)[0] != 'r',
    decreases a,
{
    reveal_with_fuel(decimal_text, 2);
    if a >= 10 {
        lemma_digits(a / 10);
        assert(decimal_text(a)[0] == decimal_text(a / 10)[0]);
    }
}

/// They are names that no search reads, each once.
proof fn lemma_hidden_names(n: nat)
    ensures
        are_hidden(hidden_names(n)),
{
    let names = hidden_names(n);
    assert forall|i: int, j: int| 0 <= i < n && 0 <= j < n && i != j implies names[i]
        != names[j] by {
        lemma_hidden_name(i, j);
    }
    assert forall|j: int| 0 <= j < n implies !is_read(#[trigger] names[j]) by {
        lemma_hidden_name(j, j);
    }
}

} // verus!

/// The names under which the aggregates stand for a while.
#[verus_spec(r => ensures texts_of(r@) == hidden_names(n as nat))]
fn aside(n: usize) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= n,
            r@.len() == j,
            forall|k: int| 0 <= k < j ==> (#[trigger] r@[k])@ == hidden_name(k),
        decreases n - j,
    ))]
    while j < n {
        let mut name = "$a".to_owned();
        name.push_str(&decimal_of(j as u64));
        r.push(name);
        j += 1;
    }
    proof! { assert(texts_of(r@) =~= hidden_names(n as nat)); }
    r
}

// ---- What is asked
/// Whether each aggregate may be written beside the rows.
#[verus_spec(r =>
    requires
        are_fit(asks@),
    ensures
        !r ==> exists|j: int| 0 <= j < asks@.len() && !is_written(cols_of(*table), texts_of(names@), #[trigger] asked_all(asks@)[j]),
)]
fn are_written(asks: &[Ask], names: &[String], table: &Table) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            are_fit(asks@),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        let ask = &asks[j];
        let name = ask.name.as_str();
        proof! { assert(asked_all(asks@)[j as int] == ask.asked()); }
        let timed = table.may_have(name)
            && !(names.is_empty() && ask.word.counts())
            && matches!(ask_known(ask, table).kind, Kind::Time);
        if !is_name(name)
            || name == "_time"
            || (table.arrival && name == "_indextime")
            || matches!(table.column(name).kind, Kind::Time)
            || timed
        {
            return false;
        }
        j += 1;
    }
    true
}

/// Whether each aggregate may stand under its own name at once.
#[verus_spec(r =>
    ensures
        r == forall|j: int| 0 <= j < asks@.len() ==> is_plain_write(cols_of(*table), texts_of(names@), #[trigger] asked_all(asks@)[j]),
)]
fn are_plain(asks: &[Ask], names: &[String], table: &Table) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            forall|k: int| 0 <= k < j ==> is_plain_write(cols_of(*table), texts_of(names@), #[trigger] asked_all(asks@)[k]),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        let ask = &asks[j];
        proof! { assert(asked_all(asks@)[j as int] == ask.asked()); }
        if table.may_have(&ask.name) && !(names.is_empty() && ask.word.counts()) {
            return false;
        }
        j += 1;
    }
    true
}

/// What is known of the column of an aggregate after.
#[verus_spec(r =>
    requires
        is_fit(*ask),
    ensures
        r == beside_column(cols_of(*table), texts_of(names@), ask.asked()),
)]
fn known(ask: &Ask, names: &[String], table: &Table) -> Column {
    proof! { reveal(beside_column); }
    let new = ask_known(ask, table);
    if !table.may_have(&ask.name) || names.is_empty() && ask.word.counts() {
        return new;
    }
    let was = table.column(&ask.name);
    let same = matches!(
        (was.kind, new.kind),
        (Kind::Text, Kind::Text)
            | (Kind::Num, Kind::Num)
            | (Kind::Time, Kind::Time)
            | (Kind::Str, Kind::Str)
    );
    Column {
        kind: if same { new.kind } else { Kind::Text },
        list: was.list || new.list,
        evaluated: false,
    }
}

/// The table with the columns of the aggregates.
#[verus_spec(r =>
    requires
        are_fit(asks@),
    ensures
        r.plan == table.plan,
        r.order == table.order,
        cols_of(r) == beside_cols(cols_of(table), texts_of(names@), asked_all(asks@), asks@.len()),
)]
pub(super) fn with_columns(table: Table, asks: &[Ask], names: &[String]) -> Table {
    let mut all: Vec<Column> = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            are_fit(asks@),
            all@.len() == j,
            forall|k: int| 0 <= k < j ==> #[trigger] all@[k] == beside_column(cols_of(table), texts_of(names@), asked_all(asks@)[k]),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        proof! { assert(asked_all(asks@)[j as int] == asks@[j as int].asked()); }
        all.push(known(&asks[j], names, &table));
        j += 1;
    }
    proof_decl! { let ghost (from, cols) = (table, cols_of(table)); }
    let mut r = table;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            all@.len() == asks@.len(),
            forall|k: int| 0 <= k < all@.len() ==> #[trigger] all@[k] == beside_column(cols, texts_of(names@), asked_all(asks@)[k]),
            r.plan == from.plan,
            r.order == from.order,
            cols_of(r) == beside_cols(cols, texts_of(names@), asked_all(asks@), j as nat),
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        proof_decl! { let ghost was = r; }
        r.set(&asks[j].name, all[j]);
        proof! {
            assert(asked_all(asks@)[j as int] == asks@[j as int].asked());
            assert(all@[j as int] == all@[j as int]);
            assert(cols_of(r) =~= super::pins::set_layout(cols_of(was), asks@[j as int].name@, all@[j as int]));
        }
        j += 1;
    }
    r
}

// ---- The window
/// The texts of the keys.
#[verus_spec(r =>
    ensures
        r@.len() == names@.len(),
        forall|k: int| 0 <= k < names@.len() ==> reads_texts(*me, *table, texts_of(names@)[k], #[trigger] r@[k]),
)]
fn keys(me: &Lowering, names: &[String], table: &Table) -> Vec<Term> {
    let mut r: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> reads_texts(*me, *table, texts_of(names@)[k], #[trigger] r@[k]),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        let term = texts(&me.field(name, table));
        proof! { assert(reads_texts(*me, *table, name@, term)); }
        r.push(term);
        i += 1;
    }
    r
}

verus! {

/// Whether a value has under a name what a node with these members has there.
spec fn holds(j: formal::Json, name: Text, all: Seq<(Text, formal::Json)>) -> bool {
    get(j, name) == member(all, name)
}

/// What the window has under each name.
#[verifier::spinoff_prover]
proof fn lemma_members(
    j: formal::Json,
    input: formal::Json,
    keys: formal::Json,
    bare: bool,
    order: formal::Json,
    frame: formal::Json,
    aggs: formal::Json,
)
    requires
        is_node(
            j,
            "window"@,
            seq![("input"@, input), ("partition"@, keys)] + (if bare {
                Seq::empty()
            } else {
                seq![("missing_key"@, MissingKey::Alone.formal())]
            }) + seq![("order"@, order)] + seq![("frame"@, frame)] + seq![("aggs"@, aggs)],
        ),
    ensures
        get(j, "node"@) == Some(formal::Json::Str("window"@)),
        get(j, "input"@) == Some(input),
        get(j, "partition"@) == Some(keys),
        !bare ==> get(j, "missing_key"@) == Some(MissingKey::Alone.formal()),
        get(j, "list_key"@) is None,
        get(j, "order"@) == Some(order),
        get(j, "frame"@) == Some(frame),
        get(j, "reset"@) is None,
        get(j, "aggs"@) == Some(aggs),
{
    letters!["node" "input" "partition" "missing_key" "list_key" "order" "frame" "reset" "aggs" "window"];
    let node = ("node"@, formal::Json::Str("window"@));
    let options = if bare {
        Seq::empty()
    } else {
        seq![("missing_key"@, MissingKey::Alone.formal())]
    };
    let all = seq![node] + (seq![("input"@, input), ("partition"@, keys)] + options + seq![
        ("order"@, order),
    ] + seq![("frame"@, frame)] + seq![("aggs"@, aggs)]);
    let flat = if bare {
        seq![
            node,
            ("input"@, input),
            ("partition"@, keys),
            ("order"@, order),
            ("frame"@, frame),
            ("aggs"@, aggs),
        ]
    } else {
        seq![
            node,
            ("input"@, input),
            ("partition"@, keys),
            ("missing_key"@, MissingKey::Alone.formal()),
            ("order"@, order),
            ("frame"@, frame),
            ("aggs"@, aggs),
        ]
    };
    assert(all =~= flat);
    assert("order"@[0] != "input"@[0] && "order"@[0] != "frame"@[0] && "order"@[0] != "reset"@[0]);
    assert("frame"@[0] != "input"@[0] && "frame"@[0] != "reset"@[0]);
    assert("input"@[0] != "reset"@[0] && "node"@[0] != "aggs"@[0]);
    lemma_there(flat, 0);
    lemma_there(flat, 1);
    lemma_there(flat, 2);
    lemma_there(flat, 3);
    lemma_there(flat, 4);
    lemma_there(flat, 5);
    if !bare {
        lemma_there(flat, 6);
    }
    lemma_absent(flat);
    assert(holds(j, "node"@, flat));
    assert(holds(j, "input"@, flat));
    assert(holds(j, "partition"@, flat));
    assert(holds(j, "missing_key"@, flat));
    assert(holds(j, "list_key"@, flat));
    assert(holds(j, "order"@, flat));
    assert(holds(j, "frame"@, flat));
    assert(holds(j, "reset"@, flat));
    assert(holds(j, "aggs"@, flat));
}

/// Whether a frame is that of the rows that are read.
spec fn is_framed(frame: Frame, seen: Seen) -> bool {
    match seen {
        Seen::All => frame == Frame::All,
        Seen::UpTo(current, n) => frame matches Frame::Rows(from, Some(last)) && last == (
        if current {
            0int
        } else {
            -1
        }) && (if n == 0 {
            from is None
        } else {
            from matches Some(first) && first == last - n + 1
        }),
    }
}

/// The node is read as the window that is asked.
#[verifier::spinoff_prover]
proof fn lemma_node_read(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    seen: Seen,
    none: Order,
    order: formal::Json,
    frame: Frame,
    aggs: Seq<Aggregate>,
    j: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("window"@)),
        get(j, "input"@) == Some(from.plan.formal()),
        get(j, "partition"@) == Some(each(keys)),
        by.len() > 0 ==> get(j, "missing_key"@) == Some(MissingKey::Alone.formal()),
        get(j, "list_key"@) is None,
        get(j, "order"@) == Some(order),
        none.0@.len() == 0,
        match seen {
            Seen::All => order == none.formal(),
            Seen::UpTo(..) => from.order matches Running::By(held) ==> runs_by(order, held@),
        },
        is_framed(frame, seen),
        get(j, "frame"@) == Some(frame.formal()),
        get(j, "reset"@) is None,
        get(j, "aggs"@) == Some(each(aggs)),
        keys.len() == by.len(),
        are_made(me, from, asks, names, terms, aggs),
    ensures
        super::beside_flow::is_window(from, by, asks, names, keys, terms, seen, p),
{
    hide(is_ask);
    lemma_window_says(j, p);
    if let means::Plan::Window { input, partition, order: o, frame: f, aggs: read, .. } = p {
        let all = each(keys)->List_0;
        assert(partition.terms.len() == by.len());
        assert forall|k: int| 0 <= k < by.len() implies says_term(
            keys[k].formal(),
            #[trigger] partition.terms[k],
        ) by {
            assert(all[k] == keys[k].formal());
        }
        if by.len() > 0 {
            lemma_set::<MissingKey>(MissingKey::Alone, partition.missing->0);
        }
        if seen is All {
            lemma_order(none, o);
        }
        lemma_frame(frame, f);
        assert(aggregates_under(j, read));
        assert forall|k: int| 0 <= k < asks.len() implies is_ask(
            cols_of(from),
            asks[k],
            names[k],
            terms[k],
            #[trigger] read[k],
        ) by {
            assert(each(aggs)->List_0[k] == aggs[k].formal());
            assert(super::counted::is_made(me, from, asks[k], names[k], terms[k], aggs[k]));
            assert(says_aggregate(aggs[k].formal(), read[k]));
        }
    }
}

} // verus!

/// Which rows the aggregates read.
#[derive(Clone, Copy)]
#[verus_verify]
pub(super) enum Rows {
    /// Every one.
    All,
    /// Those before the row and, where it says so, the row; the last so many of them, or with 0
    /// all.
    UpTo(bool, u32),
}

#[cfg(verus_keep_ghost)]
verus! {

pub(in crate::spl) open spec fn seen_by(rows: Rows) -> Seen {
    match rows {
        Rows::All => Seen::All,
        Rows::UpTo(current, n) => Seen::UpTo(current, n as nat),
    }
}

} // verus!

/// The aggregates beside the rows, under these names. Those up to a row are so in the order of
/// the table.
#[verus_spec(r =>
    requires
        tests@.len() == asks@.len(),
        places@.len() == asks@.len(),
        are_fit(asks@),
    ensures
        r.order == table.order,
        cols_of(r) == cols_of(table),
        all_tested(*me, table, asked_all(asks@), tests@) ==> exists|keys: Seq<Term>, terms: Seq<Source>|
            #[trigger] is_beside_node(*me, table, r, texts_of(names@), asked_all(asks@), texts_of(places@), keys, terms, seen_by(seen)),
)]
pub(super) fn window(
    me: &Lowering,
    names: &[String],
    asks: &[Ask],
    places: &[String],
    tests: &[Option<Predicate>],
    seen: Rows,
    table: Table,
) -> Table {
    let keys = keys(me, names, &table);
    let (aggs, _) = aggregates(me, asks, places, tests, &table);
    let none = Order(Vec::new());
    proof_decl! { let ghost empty = none; }
    let (order, frame) = match seen {
        Rows::All => (Choice::of(none), Frame::All),
        Rows::UpTo(current, n) => {
            let last: i64 = if current { 0 } else { -1 };
            let first = if n == 0 {
                None
            } else {
                Some(last - i64::from(n) + 1)
            };
            (
                table.running(me.session.profile()),
                Frame::Rows(first, Some(last)),
            )
        }
    };
    proof_decl! {
        let ghost from = table;
        let ghost (by, all, at) = (texts_of(names@), asked_all(asks@), texts_of(places@));
        let ghost (held, made, sorts, part) = (keys@, aggs@, order.formal(), frame);
        let ghost read = seen_by(seen);
    }
    let plan = table
        .plan
        .window(Keys::by(keys, MissingKey::Alone), order, frame, aggs);
    proof! {
        lemma_members(plan.formal(), from.plan.formal(), each(held), held.len() == 0, sorts, part.formal(), each(made));
    }
    let r = Table { plan, ..table };
    proof! {
        if all_tested(*me, from, all, tests@) {
            let terms = choose|terms: Seq<Source>| #[trigger] are_made(*me, from, all, at, terms, made);
            assert forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) implies super::beside_flow::is_window(from, by, all, at, held, terms, read, p) by {
                lemma_node_read(*me, from, by, all, at, held, terms, read, empty, sorts, part, made, r.plan.formal(), p);
            }
            assert forall|k: int| 0 <= k < by.len() implies reads_texts(*me, from, #[trigger] by[k], held[k]) by {
                assert(held[k] == held[k]);
            }
            assert(asks_read(*me, from, all, terms)) by {
                assert forall|j: int| 0 <= j < all.len() implies super::counted::is_made(*me, from, #[trigger] all[j], at[j], terms[j], made[j]) by {
                    assert(made[j] == made[j]);
                }
            }
            assert(is_beside_node(*me, from, r, by, all, at, held, terms, read));
        }
    }
    r
}

/// Each aggregate that is there, and else what was.
#[verus_spec(r =>
    requires
        hidden@.len() == asks@.len(),
    ensures
        writes_back(texts_of(hidden@), asked_all(asks@), r@.map_values(|one: (String, Term)| one.1), sets(r@)),
)]
fn back(asks: &[Ask], hidden: &[String]) -> Vec<(String, Term)> {
    let mut r: Vec<(String, Term)> = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= asks@.len(),
            hidden@.len() == asks@.len(),
            r@.len() == j,
            forall|k: int| 0 <= k < j ==> {
                &&& (#[trigger] r@[k]).0@ == column_of(asked_all(asks@)[k].name)
                &&& forall|w: World, at: Scope| #[trigger] worth(w, r@[k].1, at, written_back(texts_of(hidden@), asked_all(asks@), at.row, k))
            },
        decreases asks@.len() - j,
    ))]
    while j < asks.len() {
        let name = own(&asks[j].name);
        let (new, was) = (read_column(&hidden[j]), read_column(&name));
        proof_decl! { let ghost (a, b) = (new, was); }
        let both = or_else(new, was);
        proof! {
            assert(asked_all(asks@)[j as int] == asks@[j as int].asked());
            assert(texts_of(hidden@)[j as int] == hidden@[j as int]@);
            assert forall|w: World, at: Scope| #[trigger] worth(w, both, at, written_back(texts_of(hidden@), asked_all(asks@), at.row, j as int)) by {
                let x = one(column_at(Value::Map(at.row), hidden@[j as int]@));
                let y = one(column_at(Value::Map(at.row), name@));
                assert(worth(w, a, at, x));
                assert(worth(w, b, at, y));
            }
        }
        r.push((name, both));
        j += 1;
    }
    proof! {
        let (names, all) = (texts_of(hidden@), asked_all(asks@));
        let terms = r@.map_values(|one: (String, Term)| one.1);
        assert forall|k: int, w: World, at: Scope| 0 <= k < all.len() implies #[trigger] worth(w, terms[k], at, written_back(names, all, at.row, k)) by {
            assert(terms[k] == r@[k].1);
        }
    }
    r
}

// ---- The stage
verus! {

/// What was made for a stage: the table with its keys kept, the window over it, and the `map`
/// after it, where there is one.
#[cfg(verus_keep_ghost)]
pub(in crate::spl) ghost struct Steps {
    pin: Table,
    mid: Table,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    seen: Seen,
    /// What the `map` writes. Nothing where the aggregates stand under their own names.
    back: Option<(Seq<Term>, Seq<(Text, formal::Json)>)>,
}

/// Whether a table is made of another by these steps.
#[verifier::opaque]
spec fn is_stepped(me: Lowering, from: Table, to: Table, counts: Counts, by: Steps) -> bool {
    let (cols, keys) = (cols_of(from), texts_of(counts.by->0@));
    let asks = all_asked(counts.items@);
    &&& is_pin(from, by.pin, by.names)
    &&& runs_by_none(by.pin.order, ask_columns(asks))
    &&& is_beside_node(me, by.pin, by.mid, keys, asks, by.names, by.keys, by.terms, by.seen)
    &&& cols_of(by.mid) == cols
    &&& cols_of(to) == beside_cols(cols, keys, asks, asks.len())
    &&& to.order == by.mid.order
    &&& match by.back {
        None => {
            &&& to.plan == by.mid.plan
            &&& by.names == ask_columns(asks)
            &&& forall|j: int|
                0 <= j < asks.len() ==> is_plain_write(cols, keys, #[trigger] asks[j])
        },
        Some((back, set)) => {
            &&& are_hidden(by.names)
            &&& by.names.len() == asks.len()
            &&& writes_back(by.names, asks, back, set)
            &&& maps(
                to.plan.formal(),
                by.mid.plan.formal(),
                set,
                None,
                means::Naming { names: by.names, like: Seq::empty() },
            )
        },
    }
}

/// The steps stop where the table that they begin with does.
proof fn lemma_steps_stop(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    counts: Counts,
    by: Steps,
)
    requires
        super::flows::goes_on(me, was),
        is_stepped(me, from, to, counts, by),
    ensures
        carries(was, from, me, to),
{
    reveal(is_stepped);
    super::flows::lemma_goes_on_itself(me);
    super::stopped::lemma_carries_through(was, from, by.pin, me, by.mid);
    if by.back is None {
        super::stopped::lemma_carries_placed(me, by.mid, to);
    } else {
        super::stopped::lemma_carries_over(me, by.mid, me, to);
    }
}

/// What the table after says of one table before.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_stepped(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    counts: Counts,
    by: Steps,
    may: spec_fn(Ground, super::meaning::stages::Flow) -> bool,
)
    requires
        of.does == Does::Counts(counts),
        told_besides(cols_of(from), of, counts),
        is_stepped(me, from, to, counts, by),
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
        by.seen == seen_of(of),
        by.seen is UpTo ==> from.order is By,
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    hide(reached);
    hide(given);
    hide(cols_of);
    hide(runs_by_none);
    hide(maps);
    hide(writes_back);
    hide(beside_cols);
    hide(asks_read);
    hide(super::beside_flow::is_window);
    hide(is_pin);
    hide(are_hidden);
    reveal(is_stepped);
    match by.back {
        None => {
            lemma_direct(me, from, by.pin, to, of, counts, first, by.keys, by.terms, may);
        },
        Some((back, set)) => {
            assert(window_stands(
                me,
                from,
                by.pin,
                by.mid,
                of,
                counts,
                by.names,
                by.keys,
                by.terms,
                may,
            )) by {
                reveal(window_stands);
                reveal(are_hidden);
            }
            lemma_hidden(
                me,
                from,
                by.pin,
                by.mid,
                to,
                of,
                counts,
                first,
                by.names,
                by.keys,
                by.terms,
                back,
                set,
                may,
            );
        },
    }
}

/// A table that is made so is what the stage promises.
#[verifier::spinoff_prover]
proof fn lemma_beside(
    was: Lowering,
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    counts: Counts,
    by: Steps,
)
    requires
        of.does == Does::Counts(counts),
        is_beside_stage(of),
        by.seen == seen_of(of),
        me.stays_but_aside(was),
        told_besides(cols_of(from), of, counts) && cut_free(me, was) ==> is_stepped(
            me,
            from,
            to,
            counts,
            by,
        ),
    ensures
        stage_said(was, from, me, to, of, first),
{
    hide(reached);
    hide(given);
    lemma_aside_goes_on(me, was);
    lemma_goes_on_same(me, was);
    let (whole, cols) = (me.whole(), cols_of(from));
    assert("stats"@ != "eventstats"@ && "stats"@ != "streamstats"@ && "eventstats"@
        != "streamstats"@) by {
        letters!["stats" "eventstats" "streamstats"];
    }
    if told_besides(cols, of, counts) && cut_free(me, was) {
        reveal(is_stepped);
        assert(super::laid::laid(from, to, of));
    }
    if told_stage(cols, of) && super::staged::runs_for(from.order, of) && cut_free(me, was) {
        assert(told_besides(cols, of, counts)) by {
            reveal(told_stats);
            letters!["stats" "eventstats" "streamstats"];
        }
        assert(super::laid::laid(from, to, of)) by {
            reveal(is_stepped);
        }
        assert forall|may: spec_fn(Ground, super::meaning::stages::Flow) -> bool| #[trigger]
            flows(was, from, may) && reached(whole, cols, of, may) implies flows(
            me,
            to,
            given(whole, of, first, may),
        ) by {
            lemma_flows_on(me, was, from, may);
            lemma_stepped(me, from, to, of, first, counts, by, may);
        }
    }
}

/// The table that `pinned` gives is one whose order goes by none of these columns.
#[verifier::spinoff_prover]
proof fn lemma_pinned_so(
    from: Table,
    pin: Table,
    lost: Seq<Text>,
    some: Seq<Text>,
    asks: Seq<Asked>,
)
    requires
        pins(from, pin) || pin == from && runs_by_none(from.order, lost),
        forall|i: int| 0 <= i < some.len() ==> lost.contains(#[trigger] some[i]),
        some == hidden_names(some.len()) || some == ask_columns(asks),
    ensures
        cols_of(pin) == cols_of(from),
        runs_by_none(pin.order, some),
{
    if pins(from, pin) {
        lemma_pinned_keys(from, pin);
        if let Running::By(held) = pin.order {
            assert forall|k: int, i: int|
                0 <= k < held@.len() && 0 <= i < some.len() implies !names_field(
                (#[trigger] held@[k]).0.formal(),
                #[trigger] some[i],
            ) by {
                assert(held@[k].0.formal() == field_json(order_name(k)));
                lemma_field_json(order_name(k));
                if some == hidden_names(some.len()) {
                    lemma_hidden_name(i, k);
                } else {
                    super::pins::lemma_places_read(cols_of(from));
                    assert(is_read(column_of(asks[i].name)));
                }
            }
        }
    } else if let Running::By(keys) = pin.order {
        assert forall|k: int, i: int|
            0 <= k < keys@.len() && 0 <= i < some.len() implies !names_field(
            (#[trigger] keys@[k]).0.formal(),
            #[trigger] some[i],
        ) by {
            assert(lost.contains(some[i]));
            let n = choose|n: int| 0 <= n < lost.len() && lost[n] == some[i];
            assert(!names_field(keys@[k].0.formal(), lost[n]));
        }
    }
}

} // verus!

/// Whether the options of a stage are those of a `streamstats`, each once.
#[verus_spec(r => ensures r == options_in(*of, stream_options()))]
fn are_known(of: &Stage) -> bool {
    let all = of.options.as_slice();
    proof! {
        let names = stream_options();
        assert(names[0] == "allnum"@ && names[1] == "current"@ && names[2] == "global"@ && names[3] == "window"@);
        assert forall|t: Text| #[trigger] names.contains(t) <==> t == "allnum"@ || t == "current"@ || t == "global"@ || t == "window"@ by {}
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of.options@,
            i <= all@.len(),
            forall|t: Text| #[trigger] stream_options().contains(t) <==> t == "allnum"@ || t == "current"@ || t == "global"@ || t == "window"@,
            forall|k: int| 0 <= k < i ==> {
                &&& !(#[trigger] of.options@[k]).joins
                &&& stream_options().contains(of.options@[k].name@)
            },
            forall|k: int, m: int| 0 <= k < m < i ==> (#[trigger] of.options@[k]).name@ != (#[trigger] of.options@[m]).name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let one = &all[i];
        proof! { assert(of.options@[i as int] == *one); }
        let name = one.name.as_str();
        if one.joins
            || name != "allnum" && name != "current" && name != "global" && name != "window"
        {
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all@ == of.options@,
                j <= i < all@.len(),
                name@ == of.options@[i as int].name@,
                forall|k: int| 0 <= k < j ==> (#[trigger] of.options@[k]).name@ != name@,
            decreases i - j,
        ))]
        while j < i {
            if all[j].name.as_str() == name {
                proof! {
                    assert(of.options@[j as int].name@ == of.options@[i as int].name@);
                }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// What a stage's option says, where it has it: of several, the first.
#[verus_spec(r =>
    requires
        options_in(*of, stream_options()),
    ensures
        option(*of, name@) == match r { Some(t) => Some(t@), None => None },
)]
fn valued<'a>(of: &'a Stage, name: &str) -> Option<&'a str> {
    let all = of.options.as_slice();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of.options@,
            i <= all@.len(),
            options_in(*of, stream_options()),
            forall|k: int| 0 <= k < i ==> (#[trigger] of.options@[k]).name@ != name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let one = &all[i];
        proof! { assert(of.options@[i as int] == *one); }
        if one.name.as_str() == name {
            proof! {
                let k = choose|k: int| 0 <= k < of.options@.len() && (#[trigger] of.options@[k]).name@ == name@;
                assert(k == i) by {
                    if k != i {
                        assert(of.options@[k].name@ != of.options@[i as int].name@);
                    }
                }
            }
            return Some(one.value.as_str());
        }
        i += 1;
    }
    None
}

/// Whether the stage says `global=f`.
#[verus_spec(r =>
    requires
        is_beside_stage(*of),
    ensures
        r == of_each_key(*of),
)]
fn is_of_each_key(of: &Stage) -> bool {
    proof! {
        assert(options_in(*of, stream_options())) by {
            assert(of.options@.len() == 0 ==> options_in(*of, stream_options()));
        }
    }
    match valued(of, "global") {
        Some(text) => !matches!(flagged(text), Some(true)),
        None => false,
    }
}

/// Whether the aggregates are proved of these rows: of the last ones without a key alone, and none
/// that goes by the time.
#[verus_spec(r =>
    ensures
        r <==> (is_short(seen_by(seen)) ==> (texts_of(names@).len() == 0 || each) && copies_none(
            asked_all(asks@),
        )),
)]
fn may_slide(seen: Rows, each: bool, names: &[String], asks: &[Ask]) -> bool {
    let short = match seen {
        Rows::UpTo(_, n) => n > 0,
        Rows::All => false,
    };
    if !short {
        return true;
    }
    proof! { assert(texts_of(names@).len() == names@.len()); }
    if !names.is_empty() && !each {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks@.len(),
            is_short(seen_by(seen)),
            forall|j: int| 0 <= j < i ==> !by_time((#[trigger] asked_all(asks@)[j]).function),
        decreases asks@.len() - i,
    ))]
    while i < asks.len() {
        proof! { assert(asked_all(asks@)[i as int] == asks@[i as int].asked()); }
        if asks[i].word.timed() {
            proof! {
                let all = asked_all(asks@);
                assert(0 <= i < all.len() && by_time(all[i as int].function));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether no aggregate reads a column that one of them writes, where the rows before one are read
/// without it: Splunk reads what it has just written there.
#[verus_spec(r =>
    ensures
        r <==> (is_before(seen_by(seen)) ==> !reads_back(asked_all(asks@))),
)]
fn reads_as_came(seen: Rows, asks: &[Ask]) -> bool {
    if !matches!(seen, Rows::UpTo(false, _)) {
        return true;
    }
    proof_decl! { let ghost all = asked_all(asks@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= asks@.len(),
            all == asked_all(asks@),
            is_before(seen_by(seen)),
            forall|j: int, k: int| 0 <= j < i && 0 <= k < asks@.len() ==> !may_read(#[trigger] all[j], (#[trigger] all[k]).name),
        decreases asks@.len() - i,
    ))]
    while i < asks.len() {
        proof! { assert(all[i as int] == asks@[i as int].asked()); }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < asks@.len(),
                k <= asks@.len(),
                all == asked_all(asks@),
                is_before(seen_by(seen)),
                all[i as int] == asks@[i as int].asked(),
                forall|n: int| 0 <= n < k ==> !may_read(all[i as int], (#[trigger] all[n]).name),
            decreases asks@.len() - k,
        ))]
        while k < asks.len() {
            proof! { assert(all[k as int] == asks@[k as int].asked()); }
            let name = asks[k].name.as_str();
            let may = match asks[i].of {
                What::Rows => false,
                What::Field(_, read) => read == name,
                What::If(_) => true,
            };
            if may || asks[i].word.timed() && name == "_time" {
                proof! { assert(may_read(all[i as int], all[k as int].name)); }
                return false;
            }
            k += 1;
        }
        i += 1;
    }
    true
}

/// What the aggregates of a stage read, where it has no option that is not said.
#[verus_spec(r =>
    ensures
        r matches Some(seen) ==> is_beside_stage(*of) && seen_of(*of) == seen_by(seen),
        r is None ==> !is_beside_stage(*of),
)]
fn reads(of: &Stage) -> Option<Rows> {
    proof! { letters!["eventstats" "streamstats"]; }
    if of.name.as_str() == "eventstats" {
        return if of.options.is_empty() {
            Some(Rows::All)
        } else {
            None
        };
    }
    if of.name.as_str() != "streamstats" || !are_known(of) {
        return None;
    }
    let current = match valued(of, "current") {
        Some(text) => flagged(text),
        None => Some(true),
    };
    let global = match valued(of, "global") {
        Some(text) => flagged(text),
        None => Some(true),
    };
    let more = match valued(of, "allnum") {
        Some(text) => flagged(text),
        None => Some(false),
    };
    let most = match valued(of, "window") {
        Some(text) => count_of(text),
        None => Some(0),
    };
    if let (Some(current), Some(_), Some(false), Some(n)) = (current, global, more, most) {
        // Splunk: "maximum size = 10000".
        if n <= 10_000 {
            return Some(Rows::UpTo(current, n));
        }
    }
    None
}

/// `eventstats` or `streamstats` of what is proved; any other table as it was.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => {
                &&& of.does == Does::Counts(*counts) ==> forall|first: bool| #[trigger] stage_said(*old(me), table, *final(me), to, *of, first)
                &&& of.does == Does::Counts(*counts) && told_besides(cols_of(table), *of, *counts) && cut_free(*final(me), *old(me))
                    ==> carries(*old(me), table, *final(me), to)
            },
            Err(from) => from == table && !told_besides(cols_of(table), *of, *counts) && *final(me) == *old(me),
        },
)]
pub(super) fn beside(
    me: &mut Lowering,
    of: &Stage,
    counts: &Counts,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_besides); }
    let Some(names) = &counts.by else {
        return Err(table);
    };
    let Some(seen) = reads(of) else {
        return Err(table);
    };
    if counts.has_where || !counts.over.is_empty() {
        return Err(table);
    }
    let Some(asks) = read_all(&counts.items) else {
        return Err(table);
    };
    if !are_keys(names, &table, false)
        || !are_asks(&asks, names, &table, true)
        || !are_written(&asks, names, &table)
        || !may_slide(seen, is_of_each_key(of), names, &asks)
        || !reads_as_came(seen, &asks)
    {
        return Err(table);
    }
    proof_decl! { let ghost (was, from) = (*me, table); }
    let at_once = are_plain(&asks, names, &table);
    let columns = places(&asks);
    let at = if at_once {
        places(&asks)
    } else {
        aside(asks.len())
    };
    let lost = both(&columns, &at);
    let pin = pinned(table, &lost);
    proof_decl! {
        let ghost all = all_asked(counts.items@);
        let ghost by = texts_of(names@);
        let ghost kept = pin;
        let ghost stands = texts_of(at@);
    }
    proof! {
        lemma_pinned_so(from, pin, texts_of(lost@), ask_columns(all), all);
        lemma_pinned_so(from, pin, texts_of(lost@), stands, all);
    }
    let tests = tests(me, &asks, &pin);
    let mid = window(me, names, &asks, &at, &tests, seen, pin);
    proof_decl! {
        let ghost under = mid;
        let ghost (keys, terms) = choose|keys: Seq<Term>, terms: Seq<Source>| #[trigger] is_beside_node(*me, kept, mid, by, all, stands, keys, terms, seen_by(seen));
        let ghost mut back_of: Option<(Seq<Term>, Seq<(Text, formal::Json)>)> = None;
    }
    let to = with_columns(mid, &asks, names);
    let to = if at_once {
        to
    } else {
        let set = back(&asks, &at);
        proof_decl! { let ghost (made, drop, input) = (set@, at@, to.plan.formal()); }
        let plan = to.plan.replace(set, at);
        proof! {
            lemma_maps_dropping(plan.formal(), input, made, drop, Seq::empty());
            assert(texts_of(Seq::<String>::empty()) =~= Seq::<Text>::empty());
            lemma_hidden_names(all.len());
            back_of = Some((made.map_values(|one: (String, Term)| one.1), sets(made)));
        }
        Table { plan, ..to }
    };
    proof! {
        if of.does == Does::Counts(*counts) {
            let steps = Steps { pin: kept, mid: under, names: stands, keys, terms, seen: seen_by(seen), back: back_of };
            if told_besides(cols_of(from), *of, *counts) && cut_free(*me, was) {
                reveal(is_stepped);
                assert(is_stepped(*me, from, to, *counts, steps));
            }
            assert forall|first: bool| #[trigger] stage_said(was, from, *me, to, *of, first) by {
                lemma_beside(was, *me, from, to, *of, first, *counts, steps);
            }
            if told_besides(cols_of(from), *of, *counts) && cut_free(*me, was) {
                lemma_aside_goes_on(*me, was);
                lemma_steps_stop(was, from, *me, to, *counts, steps);
            }
        }
    }
    Ok(to)
}

/// The names of both.
#[verus_spec(r =>
    ensures
        forall|i: int| 0 <= i < a@.len() ==> texts_of(r@).contains(#[trigger] texts_of(a@)[i]),
        forall|i: int| 0 <= i < b@.len() ==> texts_of(r@).contains(#[trigger] texts_of(b@)[i]),
)]
fn both(a: &[String], b: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k])@ == a@[k]@,
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        r.push(a[i].clone());
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= b@.len(),
            r@.len() == a@.len() + i,
            forall|k: int| 0 <= k < a@.len() ==> (#[trigger] r@[k])@ == a@[k]@,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[a@.len() + k])@ == b@[k]@,
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        r.push(b[i].clone());
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < a@.len() implies texts_of(r@).contains(#[trigger] texts_of(a@)[k]) by {
            assert(texts_of(r@)[k] == r@[k]@);
        }
        assert forall|k: int| 0 <= k < b@.len() implies texts_of(r@).contains(#[trigger] texts_of(b@)[k]) by {
            assert(texts_of(r@)[a@.len() + k] == r@[a@.len() + k]@);
        }
    }
    r
}
