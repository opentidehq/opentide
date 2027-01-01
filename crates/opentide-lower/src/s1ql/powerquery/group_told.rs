//! What `group` and `top` rest on: what the aggregates of a `group` node give ([`node_gave`]), and
//! what the drafts of one aggregate of the query come to ([`drafted`]).
//!
//! The rows that the node reads are `mid`: those of the table before, with what the command's
//! expressions read of the whole table and the `$value` columns beside. The meaning's table is that
//! of `mid`, as nothing that a query says reads a `$value`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Gives, Group, Set, Top, Window};
use opentide_s1ql::reading::Part;
use opentide_semantics::aggregate::aggregate;
use opentide_semantics::env::{Scope, Site, Table as Tuples, taken, taken_if};
use opentide_semantics::json as formal;
use opentide_semantics::keys::with_ints;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, key, one, value_at};
use vstd::prelude::*;

use super::flows::{
    Hunting, Knows, carries, each_reads_written, flow_of, found_at, hunted, hunting, names_of, nth_name, plain,
    reads_written, starts,
};
use super::meaning::groups::{allowed, gives, is_column, is_key, is_set_after, meets, nan};
use super::meaning::rows::{set_names, widened};
use super::meaning::{Flow, Hunted, on};
use super::Making;
use crate::form::{Aggregate, Predicate, Term, Value as _};
use crate::made::nodes::says_aggregate;
use crate::made::says_term;
use crate::told::groups::{are_rows, rises};
use crate::told::plans::{Names, ground};
use crate::told::{gives as term_gives, worth};

verus! {

// ---- What the reader of a hunt sees to
/// Whether the names of a `group` are those of its parts, each once: a field of `by`, a column of an
/// aggregate or an assignment that reads them. An aggregate inside an assignment has a column
/// of the hunt's own, `$agg0` and so on, which is no name of the command. No part reads a column of
/// the lowering's own.
pub open spec fn group_read(of: Group) -> bool {
    &&& forall|i: int|
        0 <= i < of.names@.len() ==> {
            let name = (#[trigger] of.names@[i])@;
            is_key(of.by@, name) || is_column(of.aggs@, name) || is_set_after(of.after@, name)
        }
    &&& forall|b: int| 0 <= b < of.by@.len() ==> has_named(of.names@, (#[trigger] of.by@[b]).name@)
    &&& forall|k: int|
        0 <= k < of.after@.len() ==> has_named(of.names@, (#[trigger] of.after@[k]).name@)
    &&& forall|a: int|
        0 <= a < of.aggs@.len() ==> has_named(of.names@, (#[trigger] of.aggs@[a]).column@)
            || starts(of.aggs@[a].column@, "$agg"@)
    &&& parts_of(of).no_duplicates()
    &&& forall|b: int| 0 <= b < of.by@.len() ==> reads_written((#[trigger] of.by@[b]).value)
    &&& forall|k: int| 0 <= k < of.after@.len() ==> reads_written((#[trigger] of.after@[k]).value)
    &&& forall|a: int| 0 <= a < of.aggs@.len() ==> agg_read(#[trigger] of.aggs@[a])
}

/// Whether one of the names is this one.
pub open spec fn has_named(names: Seq<String>, name: Text) -> bool {
    super::meaning::groups::is_named(names, name)
}

/// The names of the parts of a `group`: its fields, its aggregates and its assignments.
pub open spec fn parts_of(of: Group) -> Seq<Text> {
    of.by@.map_values(|x: Set| x.name@) + of.aggs@.map_values(|a: hunt::Agg| a.column@)
        + of.after@.map_values(|x: Set| x.name@)
}

/// Whether no part of an aggregate reads a column of the lowering's own.
pub open spec fn agg_read(of: hunt::Agg) -> bool {
    &&& each_reads_written(of.when@)
    &&& match of.gives {
        Gives::Count | Gives::Unread(_) => true,
        Gives::Sum(x)
        | Gives::Mean(x)
        | Gives::Min(x)
        | Gives::Max(x)
        | Gives::Percentile(x, _)
        | Gives::Deviation(x)
        | Gives::Distinct(x)
        | Gives::List(x, _)
        | Gives::Set(x, _)
        | Gives::Any(x)
        | Gives::AnyTrue(x)
        | Gives::AllTrue(x)
        | Gives::First(x)
        | Gives::Last(x)
        | Gives::Oldest(x)
        | Gives::Newest(x) => reads_written(x),
        Gives::MinBy(x, y) | Gives::MaxBy(x, y) => reads_written(x) && reads_written(y),
    }
}

/// What the reader sees to of a `top`: its names, which scores are estimates, and that no part
/// reads a column of the lowering's own.
pub open spec fn top_read(of: Top) -> bool {
    &&& of.score.gives is Count || of.score.gives is Sum || of.score.gives is Min
        || of.score.gives is Max
    &&& of.estimated <==> (of.score.gives is Count || of.score.gives is Sum)
    &&& forall|b: int| 0 <= b < of.by@.len() ==> reads_written((#[trigger] of.by@[b]).value)
    &&& agg_read(of.score)
}

// ---- What a node gives
/// The values of the keys of a row.
pub open spec fn keys_read(s: Hunted, by: Seq<Set>, found: Seq<Value>) -> spec_fn(Record) -> Seq<
    Value,
> {
    |row: Record|
        Seq::new(by.len(), |b: int| super::super::meaning::kept(on(s, row, found), by[b].value))
}

/// Whether two rows have the same keys.
pub open spec fn same_keys(a: Seq<Value>, b: Seq<Value>) -> bool {
    a.len() == b.len() && forall|c: int|
        0 <= c < a.len() ==> key(one(#[trigger] a[c])) == key(one(b[c]))
}

/// What an aggregate of the module gives of some rows of a table, at one place.
pub open spec fn gave_at(
    w: World,
    m: means::Aggregate,
    rows: Tuples,
    members: Seq<int>,
    turn: Site,
    at: Scope,
    v: Value,
) -> bool {
    plain(at) && aggregate(w.env, opentide_semantics::meaning::agg(w, m), rows, members, turn, at)
        == Ok::<Value, opentide_semantics::env::Stop>(v)
}

/// The same at some place.
pub open spec fn gave(
    w: World,
    m: means::Aggregate,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
) -> bool {
    exists|turn: Site, at: Scope| #[trigger] gave_at(w, m, rows, members, turn, at, v)
}

/// Whether an aggregate gives a value of any rows of a table: none stops the run.
pub open spec fn always_gives(w: World, m: means::Aggregate, rows: Tuples) -> bool {
    forall|members: Seq<int>, turn: Site, at: Scope|
        are_rows(members, rows.len()) && plain(at) ==> #[trigger] aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, m),
            rows,
            members,
            turn,
            at,
        ) is Ok
}

/// Whether the group of a row has one among these.
pub open spec fn has_group(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    reps: Seq<int>,
    i: int,
) -> bool {
    exists|j: int|
        0 <= j < reps.len() && same_keys(values(rows[i].row), values(rows[#[trigger] reps[j]].row))
}

/// Whether every row has its group among these.
pub open spec fn all_groups(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    reps: Seq<int>,
) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> #[trigger] has_group(values, rows, reps, i)
}

/// Whether the node had more groups than it keeps.
pub open spec fn past_most(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    reps: Seq<int>,
    most: Option<nat>,
) -> bool {
    most matches Some(most) && reps.len() == most && !all_groups(values, rows, reps)
}

/// Whether these are rows of the group of `rep`, ascending: all of them, unless it may lack some.
pub open spec fn rows_of(
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    lacks: bool,
    rep: int,
    members: Seq<int>,
) -> bool {
    &&& are_rows(members, rows.len())
    &&& rises(members)
    &&& forall|k: int|
        0 <= k < members.len() ==> same_keys(
            values(rows[#[trigger] members[k]].row),
            values(rows[rep].row),
        )
    &&& forall|i: int|
        !lacks && 0 <= i < rows.len() && #[trigger] same_keys(
            values(rows[i].row),
            values(rows[rep].row),
        ) ==> members.contains(i)
}

/// Whether the row of a group holds its keys, as a group shows them, what each aggregate gives of
/// its rows, and nothing else.
pub open spec fn group_holds(
    w: World,
    names: Seq<Text>,
    values: Seq<Value>,
    ms: Seq<means::Aggregate>,
    rows: Tuples,
    members: Seq<int>,
    row: Record,
) -> bool {
    &&& forall|c: int|
        0 <= c < names.len() ==> value_at(row, #[trigger] names[c]) == with_ints(one(values[c]))
    &&& forall|k: int|
        0 <= k < ms.len() ==> gave(w, #[trigger] ms[k], rows, members, value_at(row, ms[k].name))
    &&& forall|name: Text|
        !names.contains(name) && !aggs_named(ms).contains(name) ==> #[trigger] value_at(row, name)
            == Value::Missing
}

/// The names of the aggregates of a node.
pub open spec fn aggs_named(ms: Seq<means::Aggregate>) -> Seq<Text> {
    ms.map_values(|m: means::Aggregate| m.name)
}

/// What a `group` node gives of the rows of a table: a row for each of the groups of `reps`, a row
/// of each, and of no rows none. The `k`th reads the rows `subs[k]`.
pub open spec fn node_gave(
    w: World,
    names: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
    ms: Seq<means::Aggregate>,
    most: Option<nat>,
    rows: Tuples,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
    out: Tuples,
) -> bool {
    &&& out.len() == reps.len()
    &&& subs.len() == reps.len()
    &&& most matches Some(most) ==> reps.len() <= most
    &&& most is None || reps.len() < most->Some_0 ==> all_groups(values, rows, reps)
    &&& forall|j: int| 0 <= j < reps.len() ==> 0 <= #[trigger] reps[j] < rows.len()
    &&& forall|j: int, k: int|
        0 <= j < k < reps.len() ==> !same_keys(
            values(rows[#[trigger] reps[j]].row),
            values(rows[#[trigger] reps[k]].row),
        )
    &&& forall|j: int|
        0 <= j < reps.len() ==> rows_of(
            values,
            rows,
            past_most(values, rows, reps, most),
            reps[j],
            #[trigger] subs[j],
        )
    &&& forall|j: int|
        0 <= j < out.len() ==> group_holds(
            w,
            names,
            values(rows[reps[j]].row),
            ms,
            rows,
            subs[j],
            (#[trigger] out[j]).row,
        )
}

/// A `group` node by these keys, each under its name, gives what [`node_gave`] says.
// TEMP: not so past `max_groups`, where `some_of` gives the rows that stay in the engine's order,
// which need not go up as `rows_of` asks. `node_told::lemma_group_took` proves the rest.
#[verifier::external_body]  // TEMP
pub proof fn lemma_group_node(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    most: Option<nat>,
)
    requires
        plain(at),
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } && {
            &&& gives_table(w, *input, at.part(0)) is Ok
            &&& names.len() == keys.terms.len()
            &&& (names + aggs_named(aggs)).no_duplicates()
            &&& names.len() > 0 ==> taken(w.env, keys.list) is Whole && (keys.missing matches Some(
                missing,
            ) && taken(w.env, missing) is Same)
            &&& forall|here: Scope, c: int|
                plain(here) && 0 <= c < names.len() ==> #[trigger] term_gives(
                    w,
                    keys.terms[c],
                    here,
                    values(here.row)[c],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == names.len()
            &&& forall|k: int|
                0 <= k < aggs.len() ==> always_gives(
                    w,
                    #[trigger] aggs[k],
                    gives_table(w, *input, at.part(0))->Ok_0,
                )
            &&& taken_if(w.env, max_groups) == most
            &&& most is Some ==> most->Some_0 > 1 && taken_if(w.env, past) == Some(
                opentide_semantics::words::PastGroups::Partial,
            )
            &&& !(taken_if(w.env, on_empty) == Some(opentide_semantics::words::OnEmpty::Row))
        },
    ensures
        p matches means::Plan::Group { input, names, aggs, .. } && gives_table(w, p, at) matches Ok(
            out,
        ) && exists|reps: Seq<int>, subs: Seq<Seq<int>>| #[trigger]
            node_gave(
                w,
                names,
                values,
                aggs,
                most,
                gives_table(w, *input, at.part(0))->Ok_0,
                reps,
                subs,
                out,
            ),
{
}

// ---- The columns set before the node
/// Whether the definition reads a term. Of one that it does not read, every `worth` holds.
pub open spec fn is_read(term: Term) -> bool {
    exists|x: means::Term| #[trigger] says_term(term.formal(), x)
}

/// Whether a row has the columns that a command sets before the node: what their terms, which are
/// read, are worth on that row itself.
pub open spec fn has_set(w: World, set: Seq<(String, Term)>, row: Record) -> bool {
    &&& forall|i: int| 0 <= i < set.len() ==> is_read(#[trigger] set[i].1)
    &&& forall|i: int, here: Scope|
        #![trigger worth(w, set[i].1, here, value_at(row, set[i].0@))]
        0 <= i < set.len() && plain(here) && here.row == row ==> worth(
            w,
            set[i].1,
            here,
            value_at(row, set[i].0@),
        )
}

/// Whether each row of a table has.
pub open spec fn all_set(w: World, set: Seq<(String, Term)>, rows: Tuples) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> has_set(w, set, (#[trigger] rows[i]).row)
}

/// Whether a term is the value of a part of the query that reads no column of the lowering's own,
/// so that columns beside do not change it.
pub open spec fn says_written(names: Names, of: Hunting, terms: Seq<Term>, term: Term) -> bool {
    exists|x: Part| #[trigger]
        reads_written(x) && (is_kept(names, of, terms, term, x) || is_computed(
            names,
            of,
            terms,
            term,
            x,
        ))
}

/// Whether a term is a part that is only copied.
pub open spec fn is_kept(names: Names, of: Hunting, terms: Seq<Term>, term: Term, x: Part) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            term,
            here,
            super::super::meaning::kept(on(hunted(ground(w), of), here.row, found), x),
        )
}

/// Whether a term is a part that is computed with.
pub open spec fn is_computed(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    term: Term,
    x: Part,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            term,
            here,
            super::super::meaning::value(on(hunted(ground(w), of), here.row, found), x),
        )
}

// ---- One aggregate of the query
/// The names that the module's columns of the aggregate at `n` may have.
pub open spec fn own_column(n: nat, column: Text, name: Text) -> bool {
    ||| name == column
    ||| name == nth_name("$given"@, n)
    ||| name == nth_name("$text"@, n)
    ||| name == nth_name("$met"@, n)
    ||| name == nth_name("$distinct"@, n)
    ||| name == nth_name("$null"@, n)
}

/// What the column of an aggregate is once the map after the node is made: what its term is worth on
/// the row of the group, or what the node gave under its name.
pub open spec fn becomes(
    w: World,
    term: Option<Term>,
    column: Text,
    row: Record,
    v: Value,
) -> bool {
    match term {
        Some(term) => forall|here: Scope|
            plain(here) && here.row == row ==> #[trigger] worth(w, term, here, v),
        None => v == value_at(row, column),
    }
}

/// Whether the module's aggregates give these of some rows of a table that has the columns set for
/// them, ascending.
pub open spec fn read_off(
    w: World,
    set: Seq<(String, Term)>,
    ms: Seq<means::Aggregate>,
    rows: Tuples,
    members: Seq<int>,
    row: Record,
) -> bool {
    &&& all_set(w, set, rows)
    &&& are_rows(members, rows.len())
    &&& rises(members)
    &&& forall|k: int|
        0 <= k < ms.len() ==> gave(w, #[trigger] ms[k], rows, members, value_at(row, ms[k].name))
}

/// The rows that an aggregate of the query reads: those of its group that meet its conditions.
pub open spec fn read_rows(
    s: Hunted,
    when: Seq<Part>,
    found: Seq<Value>,
    f: Flow,
    members: Seq<int>,
) -> Seq<int> {
    members.filter(|i: int| meets(s, when, found, f.rows[i].cols))
}

/// Whether the module's aggregates and the term after them are an aggregate of the query, in one
/// run: each gives a value, and what the column becomes is what the meaning allows of the rows.
pub open spec fn says_agg(
    w: World,
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    set: Seq<(String, Term)>,
    ms: Seq<means::Aggregate>,
    term: Option<Term>,
) -> bool {
    &&& forall|rows: Tuples, i: int|
        0 <= i < ms.len() && all_set(w, set, rows) ==> #[trigger] always_gives(w, ms[i], rows)
    &&& forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
        read_off(w, set, ms, rows, members, row) ==> exists|v: Value| #[trigger]
            becomes(w, term, of.column@, row, v) && (allowed(flow_of(s, k, rows), of) ==> gives(
                s,
                of.gives,
                found,
                flow_of(s, k, rows),
                read_rows(s, of.when@, found, flow_of(s, k, rows), members),
                v,
            ))
}

/// Whether two rows differ in one column alone, which has a value in both.
pub open spec fn but_for(a: Record, b: Record, name: Text) -> bool {
    &&& !(value_at(a, name) is Missing) && !(value_at(b, name) is Missing)
    &&& forall|other: Text| other != name ==> #[trigger] value_at(a, other) == value_at(b, other)
}

/// Whether the term after a count or a sum passes its column on, or is `NaN`, which the column itself
/// does not decide: an estimate goes the same way.
pub open spec fn passes_on(w: World, term: Option<Term>, column: Text) -> bool {
    forall|a: Record, b: Record| #[trigger]
        but_for(a, b, column) ==> exists|none: bool| #[trigger]
            passed(w, term, column, a, none) && passed(w, term, column, b, none)
}

/// One of the two.
pub open spec fn passed(
    w: World,
    term: Option<Term>,
    column: Text,
    row: Record,
    none: bool,
) -> bool {
    becomes(
        w,
        term,
        column,
        row,
        if none {
            nan()
        } else if term is Some {
            // A term reads the column, and a list of one is that value to a read.
            one(value_at(row, column))
        } else {
            value_at(row, column)
        },
    )
}

/// What the drafts of the aggregate at `n` come to: [`says_agg`] in every run, each under a name of
/// its own.
pub open spec fn drafted(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    term: Option<Term>,
) -> bool {
    &&& set.len() <= 1
    &&& set.len() == 1 ==> set[0].0@ == nth_name("$value"@, n) && says_written(
        names,
        of,
        terms,
        set[0].1,
    )
    &&& agg.gives is Count || agg.gives is Sum ==> aggs.len() > 0
    &&& forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(aggs, ms)]
        carries(w, names) && found_at(w, terms, found) && aggs_say(aggs, ms) ==> {
            &&& forall|i: int|
                0 <= i < ms.len() ==> own_column(n, agg.column@, #[trigger] ms[i].name)
            &&& aggs_named(ms).no_duplicates()
            &&& term is None ==> aggs_named(ms).contains(agg.column@)
            &&& says_agg(w, hunted(ground(w), of), k, agg, found, set, ms, term)
            &&& agg.gives is Count || agg.gives is Sum ==> {
                &&& ms[0].name == agg.column@
                &&& ms[0].estimate is None
                &&& passes_on(w, term, agg.column@)
                &&& forall|rows: Tuples, members: Seq<int>, v: Value|
                    all_set(w, set, rows) && #[trigger] gave(w, ms[0], rows, members, v) ==> !(
                    v is Str) && (agg.gives is Count ==> !(v is Missing))
            }
        }
}

/// Whether a function that lowers an aggregate has put [`drafted`] aggregates after those there were.
pub(in crate::s1ql) open spec fn pushes(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    set: Seq<(String, Term)>,
    before: Seq<Aggregate>,
    after: Seq<Aggregate>,
    term: Option<Term>,
) -> bool {
    &&& after.len() >= before.len()
    &&& after.take(before.len() as int) == before
    &&& drafted(
        names_of(me),
        hunting(me),
        terms,
        k,
        agg,
        n,
        set,
        after.skip(before.len() as int),
        term,
    )
}

/// Whether these are the conditions of an aggregate, each as it is.
pub(in crate::s1ql) open spec fn conditions_are(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    conditions: Seq<Predicate>,
    when: Seq<Part>,
) -> bool {
    &&& conditions.len() == when.len()
    &&& forall|c: int|
        0 <= c < when.len() ==> super::flows::meets(
            me,
            terms,
            #[trigger] conditions[c],
            when[c],
            false,
        )
}

/// Whether these are what the drafts are read as.
pub open spec fn aggs_say(aggs: Seq<Aggregate>, ms: Seq<means::Aggregate>) -> bool {
    &&& ms.len() == aggs.len()
    &&& forall|i: int| 0 <= i < ms.len() ==> says_aggregate((#[trigger] aggs[i]).formal(), ms[i])
}

// ---- The plan up to the node
/// What the aggregates of a node need of each other and of the columns set before: each is under a
/// name of its own, no key's, and gives a value of any rows that have those columns.
pub open spec fn fit_together(
    names: Names,
    terms: Seq<Term>,
    by: Seq<Set>,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
) -> bool {
    forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(aggs, ms)]
        carries(w, names) && found_at(w, terms, found) && aggs_say(aggs, ms) ==> {
            &&& (set_names(by) + aggs_named(ms)).no_duplicates()
            &&& forall|rows: Tuples, i: int|
                0 <= i < ms.len() && all_set(w, set, rows) ==> #[trigger] always_gives(
                    w,
                    ms[i],
                    rows,
                )
        }
}

/// Whether these are columns that a command may set before the node: `$value` with a number after
/// it, each once, and what a part of the query is.
pub open spec fn sets_values(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
) -> bool {
    &&& forall|i: int|
        0 <= i < set.len() ==> starts((#[trigger] set[i]).0@, "$value"@) && !set[i].0@.contains('.')
            && says_written(names, of, terms, set[i].1)
    &&& forall|i: int, j: int|
        0 <= i < j < set.len() ==> (#[trigger] set[i]).0@ != (#[trigger] set[j]).0@
}

/// What the plan gives up to the node: a table `mid` that has what the command's expressions read of
/// the whole table and the columns `set`, and of it what the node gives.
pub open spec fn grouped_at(
    w: World,
    of: Hunting,
    windows: Seq<Window>,
    by: Seq<Set>,
    k0: Knows,
    k: Knows,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<nat>,
    found: Seq<Value>,
    rows: Tuples,
    out: Tuples,
    mid: Tuples,
    ms: Seq<means::Aggregate>,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
) -> bool {
    let s = hunted(ground(w), of);
    &&& widened(s, windows, found, flow_of(s, k0, rows), flow_of(s, k, mid))
    &&& all_set(w, set, mid)
    &&& aggs_say(aggs, ms)
    &&& node_gave(w, set_names(by), keys_read(s, by, found), ms, most, mid, reps, subs, out)
}

/// The same for some such table.
pub open spec fn grouped_so(
    of: Hunting,
    windows: Seq<Window>,
    by: Seq<Set>,
    k0: Knows,
    k: Knows,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    most: Option<nat>,
) -> spec_fn(World, Seq<Value>, Tuples, Tuples) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        exists|mid: Tuples, ms: Seq<means::Aggregate>, reps: Seq<int>, subs: Seq<Seq<int>>|
         #[trigger]
            grouped_at(
                w,
                of,
                windows,
                by,
                k0,
                k,
                set,
                aggs,
                most,
                found,
                rows,
                out,
                mid,
                ms,
                reps,
                subs,
            )
}

} // verus!
