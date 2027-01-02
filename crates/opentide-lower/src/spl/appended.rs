//! The rows of two tables, one behind the other: what `append` gives of its subsearch, and
//! `multisearch` of two searches.
//!
//! What is proved ([`appended`]): where the plan of each of two tables gives rows that are
//! allowed, the plan of both gives the rows of the first and behind them those of the second,
//! each with the fields it had, and what is said of the columns holds of all of them, as the
//! meaning's `append_command` asks for ([`lemma_append`]).
//!
//! That the plan of the subsearch gives rows of the subsearch is a premise here, for the theorem
//! of a whole search to supply, and so is that `append` keeps 50,000 rows of them.
//!
//! Left out by name ([`can_mix`]): tables that do not have `_time` and `_indextime` in one way,
//! and a column of times in one that is not one in the other. The lowering first says their
//! times one way (`unioned`), which is proved of the rows where no time is made seconds.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::lemma_reads_itself;
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, may_run, names,
    order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, laid_out};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{
    append_command, made_in_some, mixed_cols, same_field, same_fields, some_knows, streaming,
    streams, taken_rows, text_in_all,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, option, starred};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{honest, keys_said};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, can_hold, column_of, is_arrival, known_of, may_have, place_of, read};
use super::plain::{Does, Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::table::any_text;
use super::table::{Clock, Column, Kind, Running, Table};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_union_says};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::arranged::arranged;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_node, lemma_table_of, table_of};

verus! {

// ---- The columns
/// What is known of a column in the rows of both; none where one has times there and the other
/// not.
pub(in crate::spl) open spec fn mix_of(a: Layout, b: Layout, name: Text) -> Option<Column> {
    let (x, y) = (known_of(a, name), known_of(b, name));
    if name == "_time"@ && a.clock is Own {
        None
    } else if !may_have(b, name) {
        Some(x)
    } else if !may_have(a, name) {
        Some(y)
    } else if x.kind == y.kind {
        Some(Column { kind: x.kind, list: x.list || y.list, evaluated: x.evaluated && y.evaluated })
    } else if x.kind is Time || y.kind is Time {
        None
    } else {
        Some(any_text())
    }
}

/// Whether the rows of two tables stand in one as they are.
pub(in crate::spl) open spec fn can_mix(a: Layout, b: Layout) -> bool {
    &&& a.clock == b.clock
    &&& is_arrival(a, "_indextime"@) == is_arrival(b, "_indextime"@)
    &&& forall|name: Text| #[trigger] a.known.contains_key(name) ==> mix_of(a, b, name) is Some
    &&& forall|name: Text| #[trigger] b.known.contains_key(name) ==> mix_of(a, b, name) is Some
}

/// Whether this is what is known of both.
pub(in crate::spl) open spec fn is_mix(a: Layout, b: Layout, to: Layout) -> bool {
    &&& can_mix(a, b)
    &&& to.closed == (a.closed && b.closed)
    &&& to.clock == a.clock
    &&& to.arrival == is_arrival(a, "_indextime"@)
    &&& forall|name: Text| #[trigger]
        to.known.contains_key(name) <==> a.known.contains_key(name) || b.known.contains_key(name)
    &&& forall|name: Text| #[trigger]
        to.known.contains_key(name) ==> to.known[name] == mix_of(a, b, name)->0
}

} // verus!

/// What is known of a column in the rows of both.
#[verus_spec(r => ensures r == mix_of(cols_of(*a), cols_of(*b), name@))]
fn mix(a: &Table, b: &Table, name: &str) -> Option<Column> {
    if name == "_time" && matches!(a.clock, Clock::Own) {
        return None;
    }
    let (x, y) = (a.column(name), b.column(name));
    if !b.may_have(name) {
        return Some(x);
    }
    if !a.may_have(name) {
        return Some(y);
    }
    match (x.kind, y.kind) {
        (Kind::Time, Kind::Time)
        | (Kind::Text, Kind::Text)
        | (Kind::Num, Kind::Num)
        | (Kind::Str, Kind::Str) => Some(Column {
            kind: x.kind,
            list: x.list || y.list,
            evaluated: x.evaluated && y.evaluated,
        }),
        (Kind::Time, _) | (_, Kind::Time) => None,
        _ => Some(Column::TEXT),
    }
}

/// With the columns that one of two tables knows.
#[verus_spec(r =>
    requires
        *of == *a || *of == *b,
    ensures
        r matches Some(all) ==> {
            &&& forall|name: Text| #[trigger] all.known().contains_key(name) <==> columns.known().contains_key(name) || of.columns.known().contains_key(name)
            &&& forall|name: Text| #[trigger] of.columns.known().contains_key(name) ==> mix_of(cols_of(*a), cols_of(*b), name) == Some(all.known()[name])
            &&& forall|name: Text| #[trigger] all.known().contains_key(name) && !of.columns.known().contains_key(name) ==> all.known()[name] == columns.known()[name]
        },
        r is None ==> exists|name: Text| #[trigger] of.columns.known().contains_key(name) && mix_of(cols_of(*a), cols_of(*b), name) is None,
)]
fn with_known(columns: Columns, of: &Table, a: &Table, b: &Table) -> Option<Columns> {
    let mut columns = columns;
    let all = of.columns.names();
    let mut i = 0;
    proof_decl! { let ghost (was, known) = (columns.known(), of.columns.known()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            known == of.columns.known(),
            forall|name: Text| #[trigger] texts_of(all@).contains(name) <==> known.contains_key(name),
            forall|name: Text| #[trigger] columns.known().contains_key(name) <==> was.contains_key(name) || texts_of(all@.take(i as int)).contains(name),
            forall|name: Text| #[trigger] texts_of(all@.take(i as int)).contains(name) ==> mix_of(cols_of(*a), cols_of(*b), name) == Some(columns.known()[name]),
            forall|name: Text| #[trigger] columns.known().contains_key(name) && !texts_of(all@.take(i as int)).contains(name) ==> columns.known()[name] == was[name],
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let name = all[i].as_str();
        proof! {
            assert(texts_of(all@)[i as int] == name@);
            assert(texts_of(all@).contains(name@));
            assert(texts_of(all@.take(i + 1)) =~= texts_of(all@.take(i as int)).push(name@));
            lemma_pushed(texts_of(all@.take(i as int)), name@);
        }
        let made = mix(a, b, name)?;
        columns.insert(name, made);
        i += 1;
    }
    proof! {
        assert(all@.take(all@.len() as int) =~= all@);
        assert forall|name: Text| #[trigger] known.contains_key(name) implies mix_of(cols_of(*a), cols_of(*b), name) == Some(columns.known()[name]) by {
            assert(texts_of(all@).contains(name));
        }
        assert forall|name: Text| #[trigger] columns.known().contains_key(name) <==> was.contains_key(name) || known.contains_key(name) by {
            assert(texts_of(all@).contains(name) <==> known.contains_key(name));
        }
        assert forall|name: Text| #[trigger] columns.known().contains_key(name) && !known.contains_key(name) implies columns.known()[name] == was[name] by {
            assert(!texts_of(all@).contains(name));
        }
    }
    Some(columns)
}

/// Whether a stage has an option of this name.
#[verus_spec(r => ensures r == (option(*of, name@) is Some))]
fn has_option(of: &Stage, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.options@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of.options@[k]).name@ != name@,
        decreases of.options@.len() - i,
    ))]
    while i < of.options.len() {
        proof! { assert(of.options@[i as int].name@ == of.options@[i as int].name@); }
        if of.options[i].name.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a stage may stand in a search of `multisearch`.
#[verus_spec(r => ensures r == streams(*of))]
pub(super) fn may_stream(of: &Stage) -> bool {
    match &of.does {
        Does::Search(_)
        | Does::Where(_)
        | Does::Eval(_)
        | Does::Rename(_)
        | Does::Regex(_)
        | Does::Rex(_)
        | Does::Makemv(_)
        | Does::Nomv(_)
        | Does::Mvexpand(_)
        | Does::Strcat(_)
        | Does::Convert(_)
        | Does::Spath(_)
        | Does::Lookup(_) => true,
        Does::Columns(_) => of.name.as_str() == "fields",
        Does::Fill(Some(names)) => !names.is_empty(),
        Does::Bin(_) => has_option(of, "span"),
        Does::Unread => of.name.as_str() == "fieldformat" || of.name.as_str() == "highlight",
        _ => false,
    }
}

/// Whether a search may stand in `multisearch`, which refuses every other.
#[verus_spec(r => ensures r == streaming(Some(*of)))]
pub(super) fn may_weave(of: &Pipeline) -> bool {
    if of.stages.is_empty() || !matches!(of.stages[0].does, Does::Search(_)) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.stages@.len(),
            forall|k: int| 0 <= k < i ==> streams(#[trigger] of.stages@[k]),
        decreases of.stages@.len() - i,
    ))]
    while i < of.stages.len() {
        if !may_stream(&of.stages[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `join` may take these names as its keys: each is one field's, and named once.
#[verus_spec(r => ensures r == (names@.len() > 0 && keys_said(texts_of(names@))))]
pub(super) fn are_keys(names: &[String]) -> bool {
    let mut i = 0;
    proof_decl! { let ghost all = texts_of(names@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == texts_of(names@),
            forall|k: int| 0 <= k < i ==> !starred(#[trigger] all[k]) && all[k].len() > 0,
            forall|k: int, j: int| 0 <= k < j < i ==> #[trigger] all[k] != #[trigger] all[j],
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! { assert(all[i as int] == name@); }
        if !super::looked::is_one(name) {
            return false;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= i < names@.len(),
                all == texts_of(names@),
                name@ == all[i as int],
                forall|j: int| 0 <= j < k ==> #[trigger] all[j] != name@,
            decreases i - k,
        ))]
        while k < i {
            proof! { assert(all[k as int] == names@[k as int]@); }
            if names[k].as_str() == name {
                return false;
            }
            k += 1;
        }
        i += 1;
    }
    !names.is_empty()
}

/// The rows of two tables, those of the second behind those of the first, where they can stand in
/// one table as they are.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => is_mix(cols_of(a), cols_of(b), cols_of(to)) && to.order is Unknown
                && is_node(to.plan.formal(), "union"@, seq![("inputs"@, each(seq![a.plan, b.plan]))])
                && forall|me: Lowering, x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
                    #![trigger flows(me, a, x), flows(me, b, y)]
                    flows(me, a, x) && flows(me, b, y) ==> flows(me, to, one_behind(x, y)),
            Err(of) => *of == (a, b) && !can_mix(cols_of(a), cols_of(b)),
        },
)]
pub(super) fn appended(a: Table, b: Table) -> Result<Table, Box<(Table, Table)>> {
    let one_clock = matches!(
        (a.clock, b.clock),
        (Clock::Own, Clock::Own) | (Clock::Column, Clock::Column) | (Clock::Gone, Clock::Gone)
    );
    let arrival = a.is_arrival("_indextime");
    if !one_clock || arrival != b.is_arrival("_indextime") {
        return Err(Box::new((a, b)));
    }
    let Some(columns) = with_known(Columns::new(), &a, &a, &b) else {
        return Err(Box::new((a, b)));
    };
    let Some(columns) = with_known(columns, &b, &a, &b) else {
        return Err(Box::new((a, b)));
    };
    proof_decl! { let ghost (first, second) = (a, b); }
    let clock = a.clock;
    let closed = a.closed && b.closed;
    let plans = vec![a.plan, b.plan];
    proof_decl! { let ghost made = plans@; }
    let r = Table {
        plan: Plan::union(plans),
        columns,
        closed,
        clock,
        arrival,
        order: Running::Unknown,
        listed: None,
    };
    proof! {
        assert(is_mix(cols_of(first), cols_of(second), cols_of(r)));
        assert(made =~= seq![first.plan, second.plan]);
        assert forall|me: Lowering, x: spec_fn(Ground, Flow) -> bool, y: spec_fn(Ground, Flow) -> bool|
            #![trigger flows(me, first, x), flows(me, second, y)]
            flows(me, first, x) && flows(me, second, y) implies flows(me, r, one_behind(x, y)) by {
            lemma_appended(me, first, second, r, x, y);
        }
    }
    Ok(r)
}

verus! {

/// What a sequence has with one more.
proof fn lemma_pushed(of: Seq<Text>, more: Text)
    ensures
        forall|x: Text| #[trigger] of.push(more).contains(x) <==> of.contains(x) || x == more,
{
    let all = of.push(more);
    assert(all[of.len() as int] == more);
    assert forall|x: Text| #[trigger] of.contains(x) implies all.contains(x) by {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
        assert(all[i] == x);
    }
}

// ---- What is said of the tables
/// Whether a table is the rows of one and behind them those of another.
pub(in crate::spl) open spec fn is_behind(before: Flow, sub: Flow, after: Flow) -> bool {
    let n = before.rows.len();
    &&& mixed_cols(seq![before.cols, sub.cols], after)
    &&& after.rows.len() == n + sub.rows.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> if i < n {
            same_fields(before.cols, before.rows[i], after.cols, #[trigger] after.rows[i])
        } else {
            same_fields(sub.cols, sub.rows[i - n], after.cols, after.rows[i])
        }
}

/// The tables that are one that is allowed first, and behind it one that is allowed then.
pub(in crate::spl) open spec fn one_behind(
    first: spec_fn(Ground, Flow) -> bool,
    then: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|before: Flow, sub: Flow| #[trigger]
            first(g, before) && #[trigger] then(g, sub) && is_behind(before, sub, after)
}

/// That is what `append` gives of a subsearch of 50,000 rows at most.
pub(in crate::spl) proof fn lemma_append(
    s: Searched,
    of: Stage,
    pipeline: Pipeline,
    before: Flow,
    sub: Flow,
    after: Flow,
)
    requires
        of.options@.len() == 0,
        sub.rows.len() <= super::meaning::stages::joined::most_rows(),
        is_behind(before, sub, after),
    ensures
        append_command(s, of, Some(pipeline), sub, false, before, after),
{
    assert(taken_rows(sub) == sub.rows);
}

// ---- One row
/// A row of one of the two tables is a row of both, with the same fields.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_in_both(
    g: Ground,
    of: Whole,
    a: Layout,
    b: Layout,
    to: Layout,
    left: bool,
    row: Record,
)
    requires
        is_mix(a, b, to),
        a.elements == Map::<Text, Text>::empty(),
        b.elements == Map::<Text, Text>::empty(),
        to.elements == Map::<Text, Text>::empty(),
        is_row(
            g,
            of,
            if left {
                a
            } else {
                b
            },
            row,
        ),
    ensures
        is_row(g, of, to, row),
        same_fields(
            if left {
                a
            } else {
                b
            },
            row,
            to,
            row,
        ),
{
    let from = if left {
        a
    } else {
        b
    };
    let s = asks_of(g, of);
    let (was, on) = (on_row(s, from, row), on_row(s, to, row));
    assert(forall|at: Text| read(on, at) == read(was, at));
    assert(is_arrival(to, "_indextime"@) == is_arrival(from, "_indextime"@)) by {
        if a.closed && b.closed {
        }
    }
    assert forall|name: Text| #[trigger] place_of(to, name) == place_of(from, name) by {}
    assert forall|name: Text| #[trigger] to.known.contains_key(name) implies can_hold(
        to.known[name],
        read(on, column_of(name)),
    ) by {
        let v = read(was, column_of(name));
        assert(may_have(from, name) || v is Missing);
        assert(mix_of(a, b, name) is Some);
        if from.known.contains_key(name) {
            assert(can_hold(from.known[name], v));
        } else {
            assert(can_hold(any_text(), v));
        }
        if may_have(from, name) {
            assert(known_of(from, name) == if from.known.contains_key(name) {
                from.known[name]
            } else {
                any_text()
            });
        }
    }
    assert forall|name: Text| !#[trigger] may_have(to, name) implies read(
        on,
        column_of(name),
    ) is Missing by {
        assert(!may_have(from, name));
    }
    assert forall|name: Text| !to.known.contains_key(name) implies can_hold(
        any_text(),
        #[trigger] read(on, column_of(name)),
    ) by {
        assert(!from.known.contains_key(name));
        assert(can_hold(any_text(), read(was, column_of(name))));
    }
    assert(laid_out(on));
    assert forall|name: Text|
        super::expression::as_splunk_holds(#[trigger] super::meaning::field(on, name)) by {
        assert(super::meaning::field(on, name) == super::meaning::field(was, name));
    }
    assert(same_field(from, row, to, row, "_time"@));
    assert(same_field(from, row, to, row, "_indextime"@));
}

/// What is said of the columns holds of all rows.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_mixed(g: Ground, of: Whole, a: Layout, b: Layout, after: Flow)
    requires
        is_mix(a, b, after.cols),
        a.elements == Map::<Text, Text>::empty(),
        after.cols.elements == Map::<Text, Text>::empty(),
        b.elements == Map::<Text, Text>::empty(),
        rows_in(g, of, after),
    ensures
        mixed_cols(seq![a, b], after),
{
    let (cols, parts) = (after.cols, seq![a, b]);
    assert(parts[0] == a && parts[1] == b);
    assert forall|name: Text| #[trigger]
        some_knows(parts, name) == (a.known.contains_key(name) || b.known.contains_key(name)) by {
        if a.known.contains_key(name) {
            assert(parts[0].known.contains_key(name));
        }
        if b.known.contains_key(name) {
            assert(parts[1].known.contains_key(name));
        }
    }
    assert forall|name: Text| #[trigger] cols.known.contains_key(name) implies honest(
        cols.known[name],
        text_in_all(parts, name),
        made_in_some(parts, name),
        after.rows,
        column_of(name),
    ) by {
        let c = cols.known[name];
        assert(mix_of(a, b, name) == Some(c));
        assert forall|i: int| 0 <= i < after.rows.len() implies can_hold(
            c,
            at(#[trigger] after.rows[i], column_of(name)),
        ) by {
            let row = after.rows[i];
            assert(is_row(g, of, cols, row));
            let on = on_row(asks_of(g, of), cols, row);
            assert(can_hold(on.cols.known[name], read(on, column_of(name))));
        }
        if c.evaluated {
            assert(known_of(parts[0], name).evaluated || known_of(parts[1], name).evaluated);
        }
        assert(may_have(a, name) || may_have(b, name));
    }
    assert(cols.arrival <==> forall|i: int|
        0 <= i < parts.len() ==> is_arrival(#[trigger] parts[i], "_indextime"@));
}

// ---- The tables
/// The order that is the first's, and behind it the second's.
pub(in crate::spl) open spec fn order_behind(n: int, first: Seq<int>, then: Seq<int>) -> Seq<int> {
    first + then.map_values(|i: int| i + n)
}

/// It is an order, and gives the rows of the first and behind them those of the second.
pub(in crate::spl) proof fn lemma_order_behind(
    a: Tuples,
    b: Tuples,
    first: Seq<int>,
    then: Seq<int>,
)
    requires
        is_order(first, a.len()),
        is_order(then, b.len()),
    ensures
        is_order(order_behind(a.len() as int, first, then), (a + b).len()),
        arranged(a + b, order_behind(a.len() as int, first, then)) == arranged(a, first) + arranged(
            b,
            then,
        ),
{
    let all = order_behind(a.len() as int, first, then);
    assert forall|i: int| 0 <= i < all.len() implies 0 <= #[trigger] all[i] < (a + b).len() by {
        if i < a.len() {
            assert(all[i] == first[i]);
        } else {
            assert(all[i] == then[i - a.len()] + a.len());
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i]
        != #[trigger] all[j] by {
        if j < a.len() {
            assert(first[i] != first[j]);
        } else if i < a.len() {
            assert(all[i] == first[i] && all[j] == then[j - a.len()] + a.len());
        } else {
            assert(then[i - a.len()] != then[j - a.len()]);
        }
    }
    assert(arranged(a + b, all) =~= arranged(a, first) + arranged(b, then));
}

/// The plan of both gives the rows of the first and those of the second.
pub(in crate::spl) proof fn lemma_union_node(
    j: formal::Json,
    a: formal::Json,
    b: formal::Json,
    p: means::Plan,
)
    requires
        is_node(j, "union"@, seq![("inputs"@, formal::Json::List(seq![a, b]))]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2
            && says_plan(a, inputs[0]) && says_plan(b, inputs[1]),
{
    reveal_strlit("inputs");
    reveal_strlit("node");
    reveal_strlit("tag");
    let of = seq![("inputs"@, formal::Json::List(seq![a, b]))];
    assert("inputs"@.len() == 6 && "node"@.len() == 4 && "tag"@.len() == 3);
    lemma_node(j, "union"@, of);
    assert(of[0].0 == "inputs"@);
    assert(opentide_semantics::canonical::get(j, "tag"@) is None);
    lemma_union_says(j, p);
    if let means::Plan::Union { inputs, .. } = p {
        assert(seq![a, b][0] == a && seq![a, b][1] == b);
        assert(says_plan(seq![a, b][0], inputs[0]) && says_plan(seq![a, b][1], inputs[1]));
    }
}

/// The rows of both in one run.
#[verifier::spinoff_prover]
proof fn lemma_both_flowing(
    me: Lowering,
    g: Ground,
    a: Table,
    b: Table,
    to: Table,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
    u: spec_fn(Ground, Record) -> Seq<Value>,
    v: spec_fn(Ground, Record) -> Seq<Value>,
    first: Tuples,
    then: Tuples,
)
    requires
        is_mix(cols_of(a), cols_of(b), cols_of(to)),
        to.order is Unknown,
        flowing(g, me.whole(), cols_of(a), a.order, u, x, first),
        flowing(g, me.whole(), cols_of(b), b.order, v, y, then),
    ensures
        flowing(g, me.whole(), cols_of(to), to.order, u, one_behind(x, y), first + then),
{
    hide(is_mix);
    hide(is_row);
    hide(same_fields);
    hide(mixed_cols);
    let of = me.whole();
    let (ca, cb, cols, all) = (cols_of(a), cols_of(b), cols_of(to), first + then);
    let i = lemma_a_flow(g, of, ca, a.order, u, x, first);
    let j = lemma_a_flow(g, of, cb, b.order, v, y, then);
    lemma_order_behind(first, then, i, j);
    let found = order_behind(first.len() as int, i, j);
    let (before, sub, after) = (
        flow_in(ca, first, i),
        flow_in(cb, then, j),
        flow_in(cols, all, found),
    );
    assert forall|k: int| 0 <= k < all.len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] all[k]).row,
    ) by {
        if k < first.len() {
            assert(is_row(g, of, ca, first[k].row));
            lemma_in_both(g, of, ca, cb, cols, true, first[k].row);
        } else {
            assert(is_row(g, of, cb, then[k - first.len()].row));
            lemma_in_both(g, of, ca, cb, cols, false, then[k - first.len()].row);
        }
    }
    assert forall|k: int| 0 <= k < after.rows.len() implies is_row(
        g,
        of,
        cols,
        #[trigger] after.rows[k],
    ) by {
        assert(after.rows[k] == all[found[k]].row);
    }
    lemma_mixed(g, of, ca, cb, after);
    let n = before.rows.len();
    assert forall|k: int| 0 <= k < after.rows.len() implies if k < n {
        same_fields(before.cols, before.rows[k], after.cols, #[trigger] after.rows[k])
    } else {
        same_fields(sub.cols, sub.rows[k - n], after.cols, after.rows[k])
    } by {
        if k < n {
            assert(after.rows[k] == before.rows[k] && before.rows[k] == first[i[k]].row);
            assert(is_row(g, of, ca, first[i[k]].row));
            lemma_in_both(g, of, ca, cb, cols, true, first[i[k]].row);
        } else {
            assert(after.rows[k] == sub.rows[k - n] && sub.rows[k - n] == then[j[k - n]].row);
            assert(is_row(g, of, cb, then[j[k - n]].row));
            lemma_in_both(g, of, ca, cb, cols, false, then[j[k - n]].row);
        }
    }
    assert(x(g, before) && y(g, sub) && is_behind(before, sub, after));
    assert(may_run(g, to.order, u, all, found));
}

/// The table of both.
#[verifier::spinoff_prover]
proof fn lemma_appended(
    me: Lowering,
    a: Table,
    b: Table,
    to: Table,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, a, x),
        flows(me, b, y),
        is_mix(cols_of(a), cols_of(b), cols_of(to)),
        to.order is Unknown,
        is_node(to.plan.formal(), "union"@, seq![("inputs"@, each(seq![a.plan, b.plan]))]),
    ensures
        flows(me, to, one_behind(x, y)),
{
    hide(is_mix);
    hide(flowing);
    reveal(flows);
    let (all, of) = (names(me), me.whole());
    let u = choose|u: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, a.order, u) && table_of(
            a.plan.formal(),
            all,
            as_told(of, cols_of(a), a.order, u, x),
        );
    let v = choose|v: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, b.order, v) && table_of(
            b.plan.formal(),
            all,
            as_told(of, cols_of(b), b.order, v, y),
        );
    let more = as_told(of, cols_of(to), to.order, u, one_behind(x, y));
    assert(table_of(to.plan.formal(), all, more)) by {
        reveal(table_of);
        assert(each(seq![a.plan, b.plan]) == formal::Json::List(
            seq![a.plan.formal(), b.plan.formal()],
        )) by {
            assert(each(seq![a.plan, b.plan])->List_0 =~= seq![a.plan.formal(), b.plan.formal()]);
        }
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && more(ground(w), rows)) by {
            lemma_union_node(to.plan.formal(), a.plan.formal(), b.plan.formal(), p);
            crate::told::windows::lemma_union_two(w, p, at);
            if let means::Plan::Union { inputs, .. } = p {
                lemma_table_of(
                    w,
                    a.plan.formal(),
                    inputs[0],
                    at.part(0),
                    all,
                    as_told(of, cols_of(a), a.order, u, x),
                );
                lemma_table_of(
                    w,
                    b.plan.formal(),
                    inputs[1],
                    at.part(1),
                    all,
                    as_told(of, cols_of(b), b.order, v, y),
                );
                let first = gives_table(w, inputs[0], at.part(0))->Ok_0;
                let then = gives_table(w, inputs[1], at.part(1))->Ok_0;
                lemma_both_flowing(me, ground(w), a, b, to, x, y, u, v, first, then);
            }
        }
    }
    assert(order_known(all, to.order, u));
}

} // verus!
