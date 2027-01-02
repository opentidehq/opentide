//! A search that begins with `makeresults`: one row that holds the time of the run.
//!
//! [`told_made`] names the stages of which this is said: a `makeresults` with nothing after its
//! name but a `count=` of at most 1000. The lowering writes the row as it is, with the run's own time, which Splunk has at a whole
//! second: the proof asks that of the run ([`whole_seconds`]), as a `search` does.
//!
//! Only ghost code but [`made_rows`].
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples, Tuple};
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
use super::cells::{cell, is_plain_row, lemma_column_of, lemma_reads_itself, lemma_written};
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::expression::{as_splunk_holds, fields_as_splunk};
#[cfg(verus_keep_ghost)]
use super::flows::has_one_time;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, goes_on, is_row, names, order_known,
};
use super::headed::count_of;
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::held::{is_flat, laid_out};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{made_count, makeresults_command};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::on_row;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, options_in, shown};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{honest, like};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command, nothing};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::to_second;
#[cfg(verus_keep_ghost)]
use super::meaning::{can_hold, column_of, field, is_time, may_have, place_of, read};
use super::plain::{Does, Stage};
#[cfg(verus_keep_ghost)]
use super::table::Column;
use super::table::{Kind, Running, Table};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::lemma_values_says;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_row, is_node};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_there, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_each_one;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Stop;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{table, term, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::unbacked;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{column, listed, one, over, with};

verus! {

// ---- What is said
/// Whether something is said of a first stage that is a `makeresults`: nothing stands after its
/// name but a `count=` of at most 1000.
pub(in crate::spl) open spec fn told_made(of: Stage) -> bool {
    &&& of.does == Does::Makeresults(false)
    &&& of.name@ == "makeresults"@
    &&& of.options@.len() == 0 || {
        &&& of.options@.len() == 1
        &&& of.options@[0].name@ == "count"@
        &&& !of.options@[0].joins
        &&& whole(of.options@[0].value@) matches Some(n) && n <= 1000
    }
}

/// How many rows it asks for.
pub(in crate::spl) open spec fn made_n(of: Stage) -> nat {
    if of.options@.len() == 0 {
        1
    } else {
        whole(of.options@[0].value@)->0
    }
}

/// So many rows of the run's time.
pub(in crate::spl) open spec fn made_rows_of(now: int, n: nat) -> Seq<Record> {
    Seq::new(n, |i: int| made_row(now))
}

/// Whether the run starts at a whole second, which is a time that a module holds.
pub(in crate::spl) open spec fn whole_second(g: Ground) -> bool {
    g.run.now % 1_000_000_000 == 0 && is_time(Value::Time(g.run.now))
}

/// Whether each run that the proof is of does.
pub(in crate::spl) open spec fn whole_seconds(whole: Whole) -> bool {
    forall|g: Ground| #[trigger] (whole.runs)(g) ==> whole_second(g)
}

/// The columns of the row: the time alone.
pub(in crate::spl) open spec fn made_cols() -> Layout {
    Layout {
        known: map!["_time"@ => super::table::one_of(Kind::Time)],
        closed: true,
        clock: super::table::Clock::Column,
        arrival: false,
        elements: Map::empty(),
    }
}

/// What the meaning allows of it as the first stage.
pub(in crate::spl) open spec fn made_may(whole: Whole, of: Stage) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow| command(asks_of(g, whole), of, true, nothing(), f)
}

/// What the first stage promises where it is one.
pub(in crate::spl) open spec fn made_so(was: Lowering, me: Lowering, to: Table, of: Stage) -> bool {
    told_made(of) ==> {
        &&& goes_on(me, was)
        &&& cols_of(to) == made_cols() && made_order(to.order, made_n(of))
        &&& was.elements() == Map::<Text, Text>::empty() && whole_seconds(was.whole()) ==> flows(
            me,
            to,
            made_may(was.whole(), of),
        )
    }
}

/// What is said of the order of the rows: one row or none has one, by no key.
pub(in crate::spl) open spec fn made_order(order: Running, n: nat) -> bool {
    if n <= 1 {
        order matches Running::By(keys) && keys@.len() == 0
    } else {
        order is Unknown
    }
}

// ---- The row
/// The row of the run's time.
pub(in crate::spl) open spec fn made_row(now: int) -> Record {
    seq![("_time"@, Value::Time(now))]
}

/// It is a row of those columns, and so many of it are what `makeresults` gives.
#[verifier::spinoff_prover]
proof fn lemma_the_row(g: Ground, whole: Whole, of: Stage, f: Flow)
    requires
        told_made(of),
        whole_second(g),
        f == (Flow { rows: made_rows_of(g.run.now, made_n(of)), cols: made_cols() }),
    ensures
        is_row(g, whole, made_cols(), made_row(g.run.now)),
        made_may(whole, of)(g, f),
{
    letters!["_time" "$time"];
    let (row, cols, time) = (made_row(g.run.now), made_cols(), "_time"@);
    assert(row == with(Seq::<(Text, Value)>::empty(), time, Value::Time(g.run.now)));
    assert(is_flat(one(Value::Time(g.run.now))));
    lemma_written(Seq::empty(), time, Value::Time(g.run.now));
    assert(is_plain_row(row));
    assert(cell(row, time) == Value::Time(g.run.now));
    assert forall|n: Text| #![trigger column(Value::Map(row), n)] n != time implies column(
        Value::Map(row),
        n,
    ) is Missing by {
        lemma_reads_itself(row, n);
        assert(cell(row, n) == cell(Seq::<(Text, Value)>::empty(), n));
    }
    lemma_reads_itself(row, time);
    let on = on_row(asks_of(g, whole), cols, row);
    assert forall|n: Text| #[trigger] column_of(n) == time implies n == time by {
        assert(column_of(time) == time);
        lemma_column_of(n, time);
    }
    assert(column_of(time) == time);
    assert forall|at: Text| #[trigger]
        read(on, at) == one(cell(row, at)) && is_flat(read(on, at)) by {
        lemma_reads_itself(row, at);
    }
    assert forall|at: Text| at != time implies #[trigger] cell(row, at) is Missing by {
        assert(cell(row, at) == cell(Seq::<(Text, Value)>::empty(), at));
    }
    assert(laid_out(on)) by {
        assert forall|n: Text| #[trigger] cols.known.contains_key(n) implies can_hold(
            cols.known[n],
            read(on, column_of(n)),
        ) by {
            assert(n == time);
            assert(column_of(n) == time);
            assert(read(on, time) == Value::Time(g.run.now));
            assert(listed(Value::Time(g.run.now)) =~= seq![Value::Time(g.run.now)]);
        }
        assert forall|n: Text| !#[trigger] may_have(cols, n) implies read(
            on,
            column_of(n),
        ) is Missing by {
            assert(column_of(n) != time);
        }
        assert forall|n: Text| !cols.known.contains_key(n) implies can_hold(
            Column { kind: Kind::Text, list: true, evaluated: false },
            #[trigger] read(on, column_of(n)),
        ) by {
            assert(column_of(n) != time);
        }
    }
    assert(fields_as_splunk(on)) by {
        assert forall|n: Text| as_splunk_holds(#[trigger] field(on, n)) by {
            lemma_reads_itself(row, column_of(n));
            assert(cell(row, column_of(n)) == if column_of(n) == time {
                Value::Time(g.run.now)
            } else {
                Value::Missing
            });
        }
    }
    assert(has_one_time(cols, row));
    // What the meaning asks of the row.
    assert(shown(row) =~= row) by {
        reveal(visible);
        lemma_column_of(time, time);
        reveal_with_fuel(Seq::filter, 2);
        assert(visible(row) =~= row);
    }
    assert(seq!["count"@].contains("count"@)) by {
        assert(seq!["count"@][0] == "count"@);
    }
    assert(options_in(of, seq!["count"@]));
    assert(made_count(of) == Some(made_n(of))) by {
        if of.options@.len() == 0 {
        } else {
            assert(of.options@[0].name@ == "count"@);
        }
    }
    assert forall|i: int| 0 <= i < f.rows.len() implies #[trigger] f.rows[i] == row by {}
    assert(cols.known.dom() =~= set![time]);
    assert(to_second(g.run.now) == g.run.now);
    assert(honest(cols.known[time], false, false, f.rows, column_of(time)));
    assert(like(at(row, place_of(cols, time)), Value::Time(g.run.now)));
    assert(makeresults_command(asks_of(g, whole), of, false, true, nothing(), f));
    reveal(command);
}

/// What the code writes of the run's time is read as it.
pub(in crate::spl) open spec fn is_now(x: Term) -> bool {
    forall|t: means::Term| #[trigger] says_term(x.formal(), t) ==> t == means::Term::Now
}

/// The plan of the rows gives them.
#[verifier::spinoff_prover]
proof fn lemma_row_read(
    w: World,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    columns: Seq<String>,
    rows: Seq<Vec<Term>>,
)
    requires
        says_plan(j, p),
        is_node(j, "values"@, seq![("columns"@, each(columns)), ("rows"@, each_row(rows))]),
        columns.len() == 1,
        columns[0]@ == "_time"@,
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] rows[i])@.len() == 1 && is_now(rows[i]@[0]),
    ensures
        gives_table(w, p, at) matches Ok(of) && of.len() == rows.len() && forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i]).row == made_row(w.run.now),
{
    letters!["node" "columns" "rows" "values"];
    let of = seq![("columns"@, each(columns)), ("rows"@, each_row(rows))];
    let all = seq![("node"@, formal::Json::Str("values"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "columns"@) == member(all, "columns"@));
    assert(get(j, "rows"@) == member(all, "rows"@));
    lemma_values_says(j, p);
    if let means::Plan::Values { columns: names, rows: read } = p {
        let written = each_row(rows)->List_0;
        assert(form::names(each(columns)) == Some(names));
        assert(each(columns)->List_0[0] == formal::Json::Str(columns[0]@));
        assert(names =~= seq!["_time"@]);
        reveal(table);
        reveal(opentide_semantics::meaning::written);
        let own = at.part(9);
        let tuple = Tuple { row: made_row(w.run.now), behind: Set::empty() };
        let want = Seq::new(read.len(), |i: int| tuple);
        let f = |i: int|
            if 0 <= i < read.len() {
                match opentide_semantics::meaning::terms(w, read[i], own.part(i as nat)) {
                    Err(stop) => Err(stop),
                    Ok(values) => Ok(
                        unbacked(
                            seq![
                                over(
                                    Seq::empty(),
                                    Seq::new(names.len(), |c: int| (names[c], values[c])),
                                ),
                            ],
                        ),
                    ),
                }
            } else {
                Ok(Seq::empty())
            };
        assert(read.len() == rows.len());
        assert forall|k: int| 0 <= k < read.len() implies #[trigger] f(k) == Ok::<Tuples, Stop>(
            seq![want[k]],
        ) by {
            assert(written[k] == each(rows[k]@));
            assert(terms_say(written[k], read[k]));
            assert(each(rows[k]@)->List_0[0] == rows[k]@[0].formal());
            assert(says_term(rows[k]@[0].formal(), read[k][0]));
            lemma_one_now(w, read[k], own.part(k as nat), names);
            let values = opentide_semantics::meaning::terms(w, read[k], own.part(k as nat))->Ok_0;
            let cells = Seq::new(names.len(), |c: int| (names[c], values[c]));
            assert(f(k)->Ok_0 =~= seq![want[k]]);
        }
        lemma_each_one(read.len(), f, want);
        assert(want.take(read.len() as int) =~= want);
        assert(gives_table(w, p, at) == opentide_semantics::meaning::written(w, names, read, own));
        assert(opentide_semantics::meaning::written(w, names, read, own)
            =~= opentide_semantics::env::each_row(read.len(), f));
    }
}

/// A row of the run's time alone is written as one.
proof fn lemma_one_now(w: World, xs: Seq<means::Term>, at: Scope, names: Seq<Text>)
    requires
        xs.len() == 1,
        xs[0] == means::Term::Now,
        names == seq!["_time"@],
    ensures
        opentide_semantics::meaning::terms(w, xs, at) matches Ok(values) && over(
            Seq::empty(),
            Seq::new(names.len(), |c: int| (names[c], values[c])),
        ) == made_row(w.run.now),
{
    reveal(opentide_semantics::meaning::terms);
    reveal(term);
    reveal_with_fuel(opentide_semantics::env::each, 2);
    let first = opentide_semantics::meaning::terms(w, xs, at);
    assert(term(w, xs[0], at.part(0)) == Ok::<Value, Stop>(Value::Time(w.run.now)));
    assert(first matches Ok(values) && values =~= seq![Value::Time(w.run.now)]);
    let cells = Seq::new(names.len(), |c: int| (names[c], first->Ok_0[c]));
    assert(cells =~= made_row(w.run.now));
    reveal_with_fuel(over, 2);
    reveal_with_fuel(with, 2);
    assert(over(Seq::<(Text, Value)>::empty(), cells) =~= made_row(w.run.now)) by {
        assert(cells.drop_last() =~= Seq::<(Text, Value)>::empty());
    }
}

/// The table of the row is one of which the meaning's `makeresults` holds.
proof fn lemma_made_flows(me: Lowering, table: Table, of: Stage)
    requires
        told_made(of),
        me.elements() == Map::<Text, Text>::empty(),
        whole_seconds(me.whole()),
        cols_of(table) == made_cols(),
        made_order(table.order, made_n(of)),
        forall|w: World, p: means::Plan, at: Scope| #[trigger]
            says_plan(table.plan.formal(), p) ==> (#[trigger] gives_table(w, p, at) matches Ok(rows)
                && rows.len() == made_n(of) && forall|i: int|
                0 <= i < rows.len() ==> (#[trigger] rows[i]).row == made_row(w.run.now)),
    ensures
        flows(me, table, made_may(me.whole(), of)),
{
    reveal(flows);
    let (whole, cols, may) = (me.whole(), made_cols(), made_may(me.whole(), of));
    let values = |g: Ground, r: Record| Seq::<Value>::empty();
    assert(order_known(names(me), table.order, values));
    let told = as_told(whole, cols, table.order, values, may);
    assert(table_of(table.plan.formal(), names(me), told)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(table.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && told(ground(w), rows)) by {
            let g = ground(w);
            super::flows::lemma_given_runs(me, w);
            assert(whole_second(g));
            let rows = gives_table(w, p, at)->Ok_0;
            let f = Flow { rows: made_rows_of(g.run.now, made_n(of)), cols };
            lemma_the_row(g, whole, of, f);
            assert(flowing(g, whole, cols, table.order, values, may, rows)) by {
                if table.order is By {
                    assert forall|found: Seq<int>| #[trigger]
                        super::flows::may_run(g, table.order, values, rows, found) implies may(
                        g,
                        flow_in(cols, rows, found),
                    ) by {
                        assert(flow_in(cols, rows, found).rows =~= f.rows);
                    }
                } else {
                    let found = Seq::new(rows.len(), |i: int| i);
                    assert(super::flows::may_run(g, table.order, values, rows, found));
                    assert(flow_in(cols, rows, found).rows =~= f.rows);
                }
            }
        }
    }
}

} // verus!

/// The rows that `makeresults` gives, where something is said of it.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r is None ==> !told_made(*of),
        r matches Some(to) ==> told_made(*of) && cols_of(to) == made_cols() && made_order(to.order, made_n(*of))
            && forall|me: Lowering|
            me.elements() == Map::<Text, Text>::empty() && whole_seconds(me.whole())
                ==> #[trigger] flows(me, to, made_may(me.whole(), *of)),
)]
pub(super) fn made_rows(of: &Stage) -> Option<Table> {
    proof! { reveal_strlit("count"); }
    if of.name.as_str() != "makeresults" || !matches!(of.does, Does::Makeresults(false)) {
        return None;
    }
    let n = if of.options.is_empty() {
        1
    } else {
        if of.options.len() != 1 || of.options[0].joins || of.options[0].name.as_str() != "count" {
            return None;
        }
        match count_of(of.options[0].value.as_str()) {
            Some(n) if n <= 1000 => n,
            _ => return None,
        }
    };
    let mut rows: Vec<Vec<Term>> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            rows@.len() == i,
            forall|k: int|
                0 <= k < rows@.len() ==> (#[trigger] rows@[k])@.len() == 1 && is_now(rows@[k]@[0]),
        decreases n - i,
    ))]
    while i < n {
        let now = Term::now();
        proof_decl! { let ghost now_is = now; }
        let cells = vec![now];
        proof! { assert(cells@ =~= seq![now_is]); }
        rows.push(cells);
        i += 1;
    }
    proof_decl! { let ghost rows_are = rows@; }
    let name = "_time".to_owned();
    let columns = vec![name];
    proof_decl! { let ghost columns_are = columns@; }
    let plan = Plan::values(columns, rows);
    let columns = Columns::one("_time", super::table::Column::one(Kind::Time));
    // One row has one order, which no key has to say.
    let order = if n <= 1 {
        Running::By(Vec::new())
    } else {
        Running::Unknown
    };
    let r = Table::of(plan, columns, order);
    proof! {
        assert(cols_of(r).known =~= made_cols().known);
        assert forall|w: World, p: means::Plan, at: Scope| #[trigger]
            says_plan(r.plan.formal(), p) implies (#[trigger] gives_table(w, p, at) matches Ok(
            rows,
        ) && rows.len() == made_n(*of) && forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] rows[i]).row == made_row(w.run.now)) by {
            lemma_row_read(w, r.plan.formal(), p, at, columns_are, rows_are);
        }
        assert forall|me: Lowering|
            me.elements() == Map::<Text, Text>::empty() && whole_seconds(
                me.whole(),
            ) implies #[trigger] flows(me, r, made_may(me.whole(), *of)) by {
            lemma_made_flows(me, r, *of);
        }
    }
    Some(r)
}
