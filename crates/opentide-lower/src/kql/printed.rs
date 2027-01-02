//! What `print` gives (#5243): one row, of its items, as [`printed`] says.
//!
//! What is covered ([`covers_print`]): each item names its value or has no name, no two have one
//! name, and each value means the same whatever row is at hand, never stops and is not a null in
//! a `string` column.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Tuple, as_map};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::staying;
use opentide_semantics::value::{Record, Text, Value, over, with};
use vstd::prelude::*;

use super::Kql;
use super::datatable::{
    beside, cell_fits, cell_gives, covers_anywhere, lemma_comes_here, lemma_found_among,
    lemma_reads_rows, lemma_under_its_name, lemma_written_rows,
};
use super::frame::{
    asked, covered, goes_on, had_room, is_nothing, known, lemma_given_here, walks_terms,
};
use super::meaning::tables::rows::{has_column, number_text, picks, set_column};
use super::meaning::tables::shapes::{shape_prints, shape_source};
use super::meaning::tables::{print_item, print_name, printed, prints, source, stands_twice};
use super::meaning::{Asked, Tabled, found, outside, type_of, value};
use super::scalar::Row;
use super::sourced::{covers_source, knows, makes, same_columns, walks_source};
use super::staged::{
    all_apart, all_fit, at_work, bare, bare_rows, fits_row, gives, gives_so, sees, stood,
};
use super::tree::{Expr, Gives, Item, Primary, Says, Source, Stands};
use super::types::{Table, Type};
use crate::cql::flow::maps::{lemma_projects, says_map};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::{each_row, is_node};
use crate::made::{each, each_pair, says_plan, says_term};
use crate::told::applied::{
    lemma_over_in_order, lemma_over_map, lemma_staying_less, less, not_listed,
};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};
use crate::told::{lemma_each, lemma_each_one};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ what is covered
/// Whether an item has a value that is printed here: not a bare name, which could be a column's.
pub(in crate::kql) open spec fn is_item_printed(of: Item) -> bool {
    match of.gives {
        Gives::Named(_, Some(v)) => !(v.says matches Says::Name(one) && one.stands is Nothing),
        Gives::Unnamed(v) => !(v.says matches Says::Name(one) && one.stands is Nothing),
        _ => false,
    }
}

/// The value of such an item.
pub(in crate::kql) open spec fn printed_value(of: Item) -> Expr {
    match of.gives {
        Gives::Named(_, Some(v)) => v,
        Gives::Unnamed(v) => v,
        _ => arbitrary(),
    }
}

/// The values of the items.
pub(in crate::kql) open spec fn values_printed(of: Seq<Item>) -> Seq<Expr> {
    Seq::new(of.len(), |i: int| printed_value(of[i]))
}

/// Whether each item is such a one and no two have one name.
pub(in crate::kql) open spec fn printable(of: Seq<Item>) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> is_item_printed(#[trigger] of[i])
    &&& !stands_twice(of)
}

/// Whether these are the names of the items.
pub(in crate::kql) open spec fn named_so(names: Seq<String>, of: Seq<Item>) -> bool {
    &&& names.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> (#[trigger] names[i])@ == print_name(of, i)
}

/// Whether the proof covers a `print` of these items.
pub(in crate::kql) open spec fn covers_print(q: Asked, of: Seq<Item>) -> bool {
    &&& printable(of)
    &&& forall|i: int|
        0 <= i < of.len() ==> {
            let e = printed_value(#[trigger] of[i]);
            &&& print_name(of, i).len() > 0
            &&& doubled(print_name(of, i)) == print_name(of, i)
            &&& covers_anywhere(q, e)
            &&& cell_fits(type_of(outside(q), e), value(outside(q), e))
        }
}

/// Whether a pipeline begins with a `print` of these items.
pub(in crate::kql) open spec fn is_printed(s: Source, of: Seq<Item>) -> bool {
    s.is matches Primary::Print(v) && v@ == of
}

// ------------------------------------------------------------------ the row below
/// One row of one constant.
pub(in crate::kql) open spec fn is_one(names: Seq<String>, rows: Seq<Vec<Term>>, t: Term) -> bool {
    &&& names.len() == 1
    &&& rows.len() == 1
    &&& rows[0]@ == seq![t]
    &&& forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) ==> x is Const
}

/// What [`super::convert::one_row`] writes.
pub(in crate::kql) open spec fn is_one_row(p: crate::form::Plan) -> bool {
    exists|names: Seq<String>, rows: Seq<Vec<Term>>, t: Term|
        #![trigger is_one(names, rows, t)]
        is_one(names, rows, t) && is_node(
            p.formal(),
            "values"@,
            seq![("columns"@, each(names)), ("rows"@, each_row(rows))],
        )
}

/// What the lowering writes below gives one row: it is read as a `datatable` of one constant is.
proof fn lemma_one_below(w: World, below: crate::form::Plan, p: means_as::Plan, at: Scope)
    requires
        is_one_row(below),
        says_plan(below.formal(), p),
    ensures
        table(w, p, at) matches Ok(rows) && rows.len() == 1,
{
    let (names, rows, t) = choose|names: Seq<String>, rows: Seq<Vec<Term>>, t: Term|
        #![trigger is_one(names, rows, t)]
        is_one(names, rows, t) && is_node(
            below.formal(),
            "values"@,
            seq![("columns"@, each(names)), ("rows"@, each_row(rows))],
        );
    let columns = seq![(names[0], Type::Long)];
    lemma_reads_rows(below.formal(), p, names, columns, rows);
    if let means_as::Plan::Values { rows: read, .. } = p {
        assert(read[0].len() == 1);
        assert(rows[0]@[0] == t);
        assert(says_term(t.formal(), read[0][0]));
        let v = read[0][0]->Const_0;
        let values = seq![seq![v]];
        assert forall|r: int, c: int|
            0 <= r < rows.len() && 0 <= c < columns.len() implies #[trigger] cell_gives(
            w,
            read,
            at,
            r,
            c,
        ) == Ok::<Value, Stop>(values[r][c]) by {
            reveal(term);
        }
        lemma_written_rows(w, p, at, columns, rows, values);
        let of = table(w, p, at)->Ok_0;
        assert(bare_rows(of).len() == rows.len());
    }
}

// ------------------------------------------------------------------ the row of the meaning
/// The columns of the first `n` items.
spec fn columns_printed(q: Asked, of: Seq<Item>, n: nat) -> Seq<(Text, Type)> {
    Seq::new(n, |i: int| (print_name(of, i), type_of(outside(q), printed_value(of[i]))))
}

spec fn start(q: Asked) -> Tabled {
    Tabled {
        columns: Seq::empty(),
        open: false,
        stored: Map::empty(),
        may: super::meaning::tables::rows::exactly(Ok(seq![Seq::empty()])),
        given: q.given,
        untold: false,
        sorted: false,
        beside: None,
    }
}

spec fn record(of: Seq<Item>, values: Seq<Value>) -> Record {
    Seq::new(of.len(), |i: int| (print_name(of, i), values[i]))
}

proof fn lemma_prints(q: Asked, s: Source, of: Seq<Item>, values: Seq<Value>, n: nat)
    requires
        is_printed(s, of),
        covers_print(q, of),
        n <= of.len(),
        values.len() == of.len(),
    ensures
        ({
            let t = prints(q, s, start(q), n);
            &&& t.columns =~= columns_printed(q, of, n)
            &&& !t.open
            &&& t.stored == Map::<Text, Text>::empty()
            &&& t.given == q.given
            &&& (forall|i: int|
                0 <= i < of.len() ==> value(outside(q), #[trigger] printed_value(of[i]))(
                    Ok(values[i]),
                )) ==> (t.may)(Ok(seq![over(Seq::empty(), record(of, values).take(n as int))]))
        }),
    decreases n,
{
    let all = record(of, values);
    if n == 0 {
        assert(all.take(0) =~= Seq::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_prints(q, s, of, values, k);
        let before = prints(q, s, start(q), k);
        let e = printed_value(of[k as int]);
        let name = print_name(of, k as int);
        assert(is_item_printed(of[k as int]));
        let t = prints(q, s, start(q), n);
        assert(t == print_item(q, before, e, name));
        assert(!has_column(before.columns, name)) by {
            if has_column(before.columns, name) {
                let j = choose|j: int|
                    0 <= j < before.columns.len() && (#[trigger] before.columns[j]).0 == name;
                assert(print_name(of, j) == print_name(of, k as int));
            }
        }
        assert(t.columns =~= columns_printed(q, of, n));
        let r = over(Seq::empty(), all.take(k as int));
        let more = over(Seq::empty(), all.take(n as int));
        assert(all.take(n as int).drop_last() =~= all.take(k as int));
        assert(doubled(name) == name);
        assert(more == with(r, name, values[k as int]));
        let rows = seq![r];
        let f = Ok::<Seq<Record>, Stop>(seq![more]);
        let v = Ok::<Value, Stop>(values[k as int]);
        let pick = |i: int| super::meaning::tables::set_row(before.stored, rows[i], name, v);
        let one = super::meaning::tables::print_at(q, before.stored, e, name, rows);
        if forall|i: int|
            0 <= i < of.len() ==> value(outside(q), #[trigger] printed_value(of[i]))(
                Ok(values[i]),
            ) {
            assert(value(outside(q), e)(v));
            assert(one(0, pick(0)));
            assert(opentide_semantics::env::each_row(1, pick) == f) by {
                lemma_each_one(1, pick, seq![more]);
                assert(seq![more].take(1) =~= seq![more]);
            }
            assert(picks(1, one, pick, f));
            assert(super::meaning::tables::print_rows(q, before.stored, e, name)(rows)(f));
            assert((before.may)(Ok(rows)));
        }
    }
}

/// A row of such values has the texts that its `string` columns say.
proof fn lemma_print_fits(q: Asked, t: Tabled, of: Seq<Item>, values: Seq<Value>)
    requires
        covers_print(q, of),
        t.columns == columns_printed(q, of, of.len()),
        t.stored == Map::<Text, Text>::empty(),
        values.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> value(outside(q), #[trigger] printed_value(of[i]))(Ok(values[i])),
    ensures
        fits_row(q, t, over(Seq::empty(), record(of, values))),
{
    let set = record(of, values);
    let none: Record = Seq::empty();
    let row = over(none, set);
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    assert forall|name: Text| #[trigger]
        found(t.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        row,
    ).contains_key(super::meaning::kept_as(t.stored, name)) && !(opentide_semantics::value::one(
        as_map(row)[super::meaning::kept_as(t.stored, name)],
    ) is Missing) by {
        let i = lemma_found_among(t.columns, name);
        assert(t.columns[i] == columns_printed(q, of, of.len())[i]);
        assert(doubled(name) == name) by {
            let e = printed_value(of[i]);
        }
        assert(set[i] == (name, values[i]));
        assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
        #[trigger] set[b]).0 by {
            assert(print_name(of, a) != print_name(of, b));
        }
        lemma_under_its_name(set, i);
        let e = printed_value(of[i]);
        assert(value(outside(q), e)(Ok(values[i])));
        assert(cell_fits(type_of(outside(q), e), value(outside(q), e)));
    }
}

// ------------------------------------------------------------------ the plan
/// The row that the module makes is one that the meaning allows.
proof fn lemma_printed_gives(
    k: Kql,
    after: Kql,
    none: Row,
    row1: Row,
    q: Asked,
    w: World,
    p: means_as::Plan,
    at: Scope,
    s: Source,
    below: crate::form::Plan,
    keep: Seq<String>,
    of: Seq<Item>,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    j: formal::Json,
    t: Tabled,
)
    requires
        is_printed(s, of),
        covers_print(q, of),
        knows(k, q),
        is_nothing(none),
        walks_terms(k, none, after, row1, values_printed(of), made),
        had_room(k, after),
        is_one_row(below),
        keep.len() == 0,
        set.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] set[i]).0@ == print_name(of, i) && set[i].1
                == made[i].0,
        is_node(
            j,
            "map"@,
            seq![("input"@, below.formal()), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        ),
        says_plan(j, p),
        super::frame::plans_said(after.s.named(), w),
        sees(q, w),
        stood(t, at),
        t == printed(q, s),
    ensures
        gives_so(q, t, w, p, at),
{
    super::sourced::lemma_at_hand(k, q);
    lemma_projects(j, below.formal(), set, keep, p);
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set: says, keep: stay, drop } = p {
        lemma_one_below(w, below, *input, at.part(0));
        let rows = table(w, *input, at.part(0))->Ok_0;
        let tuple = rows[0];
        let here = at.part(9).on(0, tuple.row);
        let fates = set_fates(w, says, here);
        let e = |i: int| printed_value(of[i]);
        assert forall|i: int| 0 <= i < of.len() implies (#[trigger] fates[i]) is Ok && value(
            outside(q),
            printed_value(of[i]),
        )(fates[i]) by {
            let there = here.part(i as nat);
            let from = beside(q, there.row);
            lemma_given_here(k.given@, q.given, q, there.row, k.s.named());
            assert(known(none.columns@) =~= from.columns);
            assert(asked(k, none, from));
            assert(super::meaning::values::asks(from, w, there));
            assert forall|n: int| 0 <= n < values_printed(of).len() implies covered(
                from,
                #[trigger] values_printed(of)[n],
            ) by {
                assert(covers_anywhere(q, printed_value(of[n])));
            }
            assert(covers_anywhere(q, printed_value(of[i])));
            assert(values_printed(of)[i] == printed_value(of[i]));
            assert(super::frame::ready(from, w, k, after));
            assert(super::frame::means_term(made[i], from, w, there, printed_value(of[i])));
            assert(says[i].0 == set[i].0@);
            assert(says_term(set[i].1.formal(), says[i].1));
            lemma_comes_here(w, made[i].0, says[i].1, there, value(from, printed_value(of[i])));
            assert(cell_fits(
                type_of(outside(q), printed_value(of[i])),
                value(outside(q), printed_value(of[i])),
            ));
        }
        let values = Seq::new(of.len(), |i: int| fates[i]->Ok_0);
        let g = |i: int| fates[i];
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] g(i) == Ok::<Value, Stop>(
            values[i],
        ) by {
            assert(fates[i] is Ok);
        }
        lemma_each(of.len(), g);
        assert(crate::told::outcomes::in_order(fates) matches Ok(all) && all =~= values) by {
            assert(crate::told::outcomes::in_order(fates) == opentide_semantics::env::each(
                of.len(),
                g,
            )) by {
                assert(g =~= (|i: int| fates[i]));
            }
        }
        let names = stay->0;
        assert(names.names.len() == 0 && names.like.len() == 0);
        lemma_staying_less(tuple.row, names, drop);
        let left = staying(tuple.row, stay, drop);
        assert(left =~= Seq::empty()) by {
            let gone = not_listed(names);
            let pred = |c: (Text, Value)| !gone(c.0);
            assert(left == tuple.row.filter(pred));
            if left.len() > 0 {
                tuple.row.lemma_filter_pred(pred, 0);
            }
        }
        let row = over(Seq::empty(), record(of, values));
        assert(Seq::new(says.len(), |n: int| (says[n].0, values[n])) =~= record(of, values)) by {
            assert forall|n: int| 0 <= n < of.len() implies #[trigger] says[n].0 == print_name(
                of,
                n,
            ) by {
                assert(says[n].0 == set[n].0@);
            }
        }
        assert(set_on(tuple.row, says, stay, drop, values) == row);
        let out = Tuple { row, ..tuple };
        let step = |i: int|
            mapped(w, says, stay, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
        assert(step(0) =~= Ok::<Seq<Tuple>, Stop>(seq![out]));
        lemma_each_one(1, step, seq![out]);
        assert(seq![out].take(1) =~= seq![out]);
        assert(table(w, p, at) == Ok::<Seq<Tuple>, Stop>(seq![out]));
        lemma_prints(q, s, of, values, of.len());
        assert(record(of, values).take(of.len() as int) =~= record(of, values));
        assert(t == prints(q, s, start(q), of.len()));
        assert(bare_rows(seq![out]) =~= seq![row]);
        lemma_print_fits(q, t, of, values);
    }
}

/// A pipeline that begins with such a `print`.
proof fn lemma_printed(
    k: Kql,
    after: Kql,
    none: Row,
    row1: Row,
    r: Table,
    s: Source,
    below: crate::form::Plan,
    keep: Seq<String>,
    of: Seq<Item>,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
)
    requires
        is_printed(s, of),
        is_nothing(none),
        walks_terms(k, none, after, row1, values_printed(of), made),
        is_one_row(below),
        keep.len() == 0,
        set.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] set[i]).0@ == print_name(of, i) && set[i].1
                == made[i].0,
        r.columns@.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] r.columns@[i]).0@ == print_name(of, i)
                && r.columns@[i].1 == made[i].1,
        is_node(
            r.plan.formal(),
            "map"@,
            seq![("input"@, below.formal()), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        ),
        !r.open,
        r.order@.len() == 0,
        r.split@.len() == 0,
        r.copies.keeps_none(),
    ensures
        walks_source(k, after, r, s),
{
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_source(q, s) implies makes(
        k,
        after,
        r,
        q,
        source(q, s),
    ) by {
        let t = printed(q, s);
        assert(source(q, s) == t);
        assert(covers_print(q, of));
        let here = Scope {
            row: Seq::empty(),
            of: Map::empty(),
            params: Map::empty(),
            elements: Map::empty(),
            site: arbitrary(),
        };
        let from = beside(q, here.row);
        assert(known(none.columns@) =~= from.columns);
        lemma_given_here(k.given@, q.given, q, here.row, k.s.named());
        super::sourced::lemma_at_hand(k, q);
        assert(asked(k, none, from));
        assert(super::meaning::values::asks(from, w, here));
        assert forall|n: int| 0 <= n < values_printed(of).len() implies covered(
            from,
            #[trigger] values_printed(of)[n],
        ) by {
            assert(covers_anywhere(q, printed_value(of[n])));
        }
        assert(goes_with(unbound(q), k, after));
        super::sourced::lemma_knows_on(k, after, q);
        let u = super::frame::lemma_run_with(q, w, after.s.named());
        assert(super::meaning::values::asks(from, u, here));
        if after.work < super::MOST_WORK && after.s.large().len() == k.s.large().len() {
            assert(super::frame::ready(from, u, k, after));
            let values = Seq::new(of.len(), |i: int| arbitrary());
            assert forall|i: int| 0 <= i < of.len() implies made[i].1 == type_of(
                outside(q),
                #[trigger] printed_value(of[i]),
            ) by {
                assert(values_printed(of)[i] == printed_value(of[i]));
                assert(super::frame::means_term(made[i], from, u, here, printed_value(of[i])));
                assert(covers_anywhere(q, printed_value(of[i])));
            }
            lemma_prints(q, s, of, values, of.len());
            assert(t == prints(q, s, start(q), of.len()));
            assert(t.columns =~= known(r.columns@));
            assert(at_work(after, r, q, t));
            reveal(gives);
            assert forall|v: World, p: means_as::Plan, at: Scope|
                says_plan(r.plan.formal(), p) && super::staged::runs(q, v, after.s.named())
                    && stood(t, at) implies #[trigger] gives_so(q, t, v, p, at) by {
                lemma_printed_gives(
                    k,
                    after,
                    none,
                    row1,
                    q,
                    v,
                    p,
                    at,
                    s,
                    below,
                    keep,
                    of,
                    set,
                    made,
                    r.plan.formal(),
                    t,
                );
            }
        }
    }
}

/// The same of every beginning that is this `print`.
pub(in crate::kql) proof fn lemma_printed_any(
    k: Kql,
    after: Kql,
    none: Row,
    row1: Row,
    r: Table,
    below: crate::form::Plan,
    keep: Seq<String>,
    of: Seq<Item>,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
)
    requires
        is_nothing(none),
        walks_terms(k, none, after, row1, values_printed(of), made),
        is_one_row(below),
        keep.len() == 0,
        set.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] set[i]).0@ == print_name(of, i) && set[i].1
                == made[i].0,
        r.columns@.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] r.columns@[i]).0@ == print_name(of, i)
                && r.columns@[i].1 == made[i].1,
        is_node(
            r.plan.formal(),
            "map"@,
            seq![("input"@, below.formal()), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        ),
        !r.open,
        r.order@.len() == 0,
        r.split@.len() == 0,
        r.copies.keeps_none(),
    ensures
        forall|s: Source| is_printed(s, of) ==> #[trigger] walks_source(k, after, r, s),
{
    assert forall|s: Source| is_printed(s, of) implies #[trigger] walks_source(k, after, r, s) by {
        lemma_printed(k, after, none, row1, r, s, below, keep, of, set, made);
    }
}

// ------------------------------------------------------------------ the columns alone
/// The shape of a `print` and what it stands for have the same columns.
pub(in crate::kql) proof fn lemma_print_shape(q: Asked, s: Source, of: Seq<Item>)
    requires
        is_printed(s, of),
        printable(of),
    ensures
        same_columns(shape_source(q, s), source(q, s)),
{
    assert(shape_source(q, s) == shape_prints(q, s, of.len()));
    assert(source(q, s) == printed(q, s));
    lemma_print_shapes(q, s, of, of.len());
}

proof fn lemma_print_shapes(q: Asked, s: Source, of: Seq<Item>, n: nat)
    requires
        is_printed(s, of),
        printable(of),
        n <= of.len(),
    ensures
        same_columns(shape_prints(q, s, n), prints(q, s, start(q), n)),
    decreases n,
{
    if n > 0 {
        lemma_print_shapes(q, s, of, (n - 1) as nat);
        assert(is_item_printed(of[n - 1]));
        let (a, b) = (shape_prints(q, s, (n - 1) as nat), prints(q, s, start(q), (n - 1) as nat));
        let name = print_name(of, n - 1);
        let e = printed_value(of[n - 1]);
        assert(prints(q, s, start(q), n) == print_item(q, b, e, name));
        let ty = type_of(outside(q), e);
        assert(shape_prints(q, s, n) == (Tabled { columns: set_column(a.columns, name, ty), ..a }));
    }
}

// ------------------------------------------------------------------ checks
/// `print x = 1, 2` is covered.
proof fn check_print_is_covered(q: Asked, s: Source, of: Vec<Item>)
    requires
        is_printed(s, of@),
        of@.len() == 2,
        of@[0].gives matches Gives::Named(n, Some(v)) && n@ == "x"@ && (
        v.says matches Says::Literal(a) && a.value == Some(
            (crate::form::Constant::Int(1), Type::Long),
        )),
        of@[1].gives matches Gives::Unnamed(v) && (v.says matches Says::Literal(a) && a.value
            == Some((crate::form::Constant::Int(2), Type::Long))),
    ensures
        covers_source(q, s),
{
    reveal_strlit("x");
    reveal_strlit("print_");
    let one = print_name(of@, 1);
    assert("x"@.len() == 1 && "print_"@.len() == 6);
    assert(one == "print_"@ + number_text(1));
    assert(one.len() >= 6 && one[0] == 'p');
    assert(!stands_twice(of@)) by {
        assert(print_name(of@, 0) == "x"@);
    }
}

} // verus!
