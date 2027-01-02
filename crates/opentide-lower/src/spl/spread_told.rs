//! What is said of an `mvexpand`: the rows of [`mvexpand_command`], in the order of the table. Of
//! a table in no known order, [`spread_loose`](super::spread_loose) says it.
//!
//! Left out, by name ([`told_spread`], [`spread_in_reach`]):
//! - a `limit=` that is no whole number of 32 bits;
//! - `_time` where it is no column, and `_indextime`;
//! - a column of times but `_time`, whose values the lowering makes texts before it;
//! - a field that the table cannot have, as it lists its columns and this is none of them;
//! - a row whose field holds a list within a list.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Table as Tuples;
use opentide_semantics::env::Tuple;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, listed, one, with};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::Lowering;
use super::cells::{cell, lemma_one_twice, lemma_reads_itself, lemma_same_row};
use super::compared::{lemma_asked, lemma_one_test};
use super::expression::{as_splunk_holds, asks};
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_goes_on_itself, may_run,
    names, order_known, rows_in, ways,
};
use super::held::{Whole, is_flat};
use super::mapped::{maps, no_names};
use super::meaning::stages::rows::{
    at, expanded, expanded_column, expanded_missing, has_column, mvexpand_command, option,
    options_in, put, same_row, same_rows, some_has, stays_name, whole,
};
use super::meaning::stages::{Flow, Searched, command, on_row};
use super::meaning::{self, Layout, can_hold, column_of, is_of, known_of, may_have, place_of};
use super::pins::{
    field_json, is_held, is_read, lemma_alike_row, lemma_held_keys, lemma_places_read,
    lemma_set_row, row_alike, set_layout,
};
use super::plain::{Does, Stage};
use super::renamed::lemma_known_held;
use super::spread_read::{
    is_counted_row, left_of, lemma_nodes_give, numbers, opener, spread_from, spread_said_of,
};
use super::spread_said::{
    are_alike, given_by, has_place, in_line, is_early, lemma_one_way, opens, or_else, place_name,
    places, row_name, up,
};
use super::staged::{given, in_reach, reached, stage_said};
use super::table::{Column, Running, Table, keys_of, reads};
use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{says, says_plan};
use crate::tested::asking;
use crate::told::plans::{Ground, ground, has_plans, lemma_table_less, table_of};
use crate::told::{second, true_when, worth};
use opentide_semantics::algebra::values::lemma_two_to;
use opentide_semantics::test::compare;

verus! {

// ---- Which
/// How many values `limit=` lets a row have: 0 is every one.
pub(in crate::spl) open spec fn most_of(of: Stage) -> Option<nat> {
    match option(of, "limit"@) {
        Some(t) => whole(t),
        None => Some(0),
    }
}

/// Whether something is said of an `mvexpand` of a field.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_spread(cols: Layout, of: Stage, name: Text) -> bool {
    &&& options_in(of, seq!["limit"@])
    &&& most_of(of) matches Some(most) && most <= u32::MAX
    &&& (name == "_time"@ ==> cols.clock is Column)
    &&& (name != "_time"@ ==> !(known_of(cols, name).kind is Time))
    &&& name != "_indextime"@
    &&& may_have(cols, name)
}

/// Whether the rows that a row gives are told of.
#[verifier::opaque]
pub(in crate::spl) open spec fn spread_in_reach(name: Text, row: Record) -> bool {
    opens(row, column_of(name))
}

/// Whether the run says that the field stays a column with no value in it.
pub(in crate::spl) open spec fn stays_open(starts: u64, name: Text) -> spec_fn(Ground) -> bool {
    |g: Ground| second(g.env, stays_name("mvexpand"@, starts, name))
}

// ---- The test of the limit
/// The test that the lowering writes holds of the first places.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_early(
    w: World,
    here: opentide_semantics::env::Scope,
    test: Predicate,
    of: Term,
    given: Term,
    most: nat,
)
    requires
        asks(test.formal(), of.formal(), Op::Lt, given.formal()),
        reads(of, place_name()),
        worth(w, given, here, Value::Int(most as int)),
        most > 0,
        has_place(here.row),
    ensures
        true_when(w, test, here, is_early(most)(here.row)),
{
    let u = at(here.row, place_name());
    let b = Value::Int(most as int);
    lemma_reads_itself(here.row, place_name());
    lemma_one_twice(cell(here.row, place_name()));
    assert(worth(w, of, here, u));
    lemma_asked(test.formal(), of.formal(), Op::Lt, given.formal());
    lemma_one_test(
        w,
        here,
        test.formal(),
        of,
        given,
        Op::Lt,
        means::Op::Lt,
        Case::Exact,
        None,
        false,
        u,
        b,
    );
    let i = u->Int_0;
    lemma_two_to(1074, 0);
    let unit = opentide_semantics::value::two_to(1074);
    assert(i * unit < most * unit <==> i < most) by (nonlinear_arith)
        requires
            unit >= 1,
    ;
    assert(listed(one(u)) =~= seq![u]);
    let said = compare(w.env, w.module.tokenizers, asking(means::Op::Lt, Case::Exact, None), u, b);
    assert(said is True == (i < most));
    if i < most {
        assert(compare(
            w.env,
            w.module.tokenizers,
            asking(means::Op::Lt, Case::Exact, None),
            listed(one(u))[0],
            b,
        ) is True);
    }
}

/// The test of the count is so where it is more than none.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_counted_test(
    w: World,
    here: opentide_semantics::env::Scope,
    test: Predicate,
    of: Term,
    given: Term,
    k: int,
    name: Text,
)
    requires
        asks(test.formal(), of.formal(), Op::Gt, given.formal()),
        reads(of, name),
        worth(w, given, here, Value::Int(0)),
        super::cells::is_plain_row(here.row),
        at(here.row, name) == Value::Int(k),
    ensures
        true_when(w, test, here, k > 0),
{
    let u = at(here.row, name);
    let b = Value::Int(0);
    lemma_reads_itself(here.row, name);
    lemma_one_twice(cell(here.row, name));
    assert(worth(w, of, here, u));
    lemma_asked(test.formal(), of.formal(), Op::Gt, given.formal());
    lemma_one_test(
        w,
        here,
        test.formal(),
        of,
        given,
        Op::Gt,
        means::Op::Gt,
        Case::Exact,
        None,
        false,
        u,
        b,
    );
    lemma_two_to(1074, 0);
    let unit = opentide_semantics::value::two_to(1074);
    assert(k * unit > 0 * unit <==> k > 0) by (nonlinear_arith)
        requires
            unit >= 1,
    ;
    assert(listed(one(u)) =~= seq![u]);
    let said = compare(w.env, w.module.tokenizers, asking(means::Op::Gt, Case::Exact, None), u, b);
    assert(said is True == (k > 0));
    if k > 0 {
        assert(compare(
            w.env,
            w.module.tokenizers,
            asking(means::Op::Gt, Case::Exact, None),
            listed(one(u))[0],
            b,
        ) is True);
    }
}

// ---- Each row
/// The columns after an `mvexpand`.
pub(in crate::spl) open spec fn spread_cols(cols: Layout, name: Text) -> Layout {
    if cols.known.contains_key(name) {
        Layout { known: cols.known.insert(name, expanded_column(known_of(cols, name))), ..cols }
    } else {
        cols
    }
}

/// A row of a table that knows a column as any field is a row of one that does not know it.
#[verifier::spinoff_prover]
proof fn lemma_forgets(g: Ground, of: Whole, cols: Layout, name: Text, row: Record)
    requires
        is_row(g, of, set_layout(cols, name, super::table::any_text()), row),
        !cols.known.contains_key(name),
        (name == "_time"@ ==> cols.clock is Column),
        name != "_indextime"@,
        may_have(cols, name),
    ensures
        is_row(g, of, cols, row),
{
    let new = set_layout(cols, name, super::table::any_text());
    let (x, y) = (on_row(asks_of(g, of), new, row), on_row(asks_of(g, of), cols, row));
    assert forall|n: Text| #[trigger] meaning::read(y, n) == meaning::read(x, n) by {}
    assert forall|n: Text| #[trigger] place_of(cols, n) == place_of(new, n) by {}
    assert forall|n: Text| as_splunk_holds(#[trigger] meaning::field(y, n)) by {
        assert(as_splunk_holds(meaning::field(x, n)));
        assert(place_of(cols, n) == place_of(new, n));
    }
    assert(super::held::laid_out(y)) by {
        assert forall|n: Text| #[trigger] cols.known.contains_key(n) implies can_hold(
            cols.known[n],
            meaning::read(y, column_of(n)),
        ) by {
            assert(new.known.contains_key(n) && new.known[n] == cols.known[n]);
        }
        assert forall|n: Text| !#[trigger] may_have(cols, n) implies meaning::read(
            y,
            column_of(n),
        ) is Missing by {
            assert(!may_have(new, n));
        }
        assert forall|n: Text| !cols.known.contains_key(n) implies can_hold(
            super::table::any_text(),
            #[trigger] meaning::read(y, column_of(n)),
        ) by {
            assert(meaning::read(x, column_of(n)) == meaning::read(y, column_of(n)));
            if n == name {
                assert(new.known.contains_key(n));
            } else {
                assert(!new.known.contains_key(n));
            }
        }
    }
}

/// A row with one of the field's values in its place is one that an expression may be asked of.
#[verifier::spinoff_prover]
proof fn lemma_given_row(g: Ground, of: Whole, cols: Layout, name: Text, row: Record, x: Value)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        (name == "_time"@ ==> cols.clock is Column),
        name != "_indextime"@,
        may_have(cols, name),
        is_held(expanded_column(known_of(cols, name)), x),
    ensures
        is_row(g, of, spread_cols(cols, name), with(row, column_of(name), x)),
        row_alike(with(row, column_of(name), x), put(row, column_of(name), x)),
{
    let c = column_of(name);
    if cols.known.contains_key(name) {
        let column = expanded_column(known_of(cols, name));
        lemma_set_row(g, of, cols, row, name, column, x);
        assert(set_layout(cols, name, column) =~= spread_cols(cols, name));
    } else {
        let any = super::table::any_text();
        assert(is_held(any, one(x)));
        lemma_set_row(g, of, cols, row, name, any, x);
        lemma_forgets(g, of, cols, name, with(row, c, x));
    }
}

/// Each of the values that the field holds is one that the column may hold alone.
#[verifier::spinoff_prover]
proof fn lemma_each_held(g: Ground, of: Whole, cols: Layout, name: Text, row: Record, i: int)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        (name == "_time"@ ==> cols.clock is Column),
        name != "_indextime"@,
        0 <= i < listed(at(row, column_of(name))).len(),
        !(at(row, column_of(name)) is Missing),
    ensures
        is_held(expanded_column(known_of(cols, name)), listed(at(row, column_of(name)))[i]),
{
    let v = at(row, column_of(name));
    lemma_known_held(g, of, cols, row, name);
    lemma_reads_itself(row, column_of(name));
    assert(place_of(cols, name) == column_of(name));
    let x = listed(v)[i];
    assert(!(x is List) && !(x is Map) && !(x is Missing));
    assert(listed(x) =~= seq![x]);
    assert(is_of(known_of(cols, name).kind, listed(v)[i]));
    if let Value::List(items) = v {
        assert(items[i] == x);
    } else {
        assert(x == v);
    }
}

/// Every row that one row gives is one that an expression may be asked of, and is the meaning's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_gives(
    g: Ground,
    of: Whole,
    cols: Layout,
    name: Text,
    row: Record,
    most: nat,
    some: bool,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        (name == "_time"@ ==> cols.clock is Column),
        name != "_time"@ ==> !(known_of(cols, name).kind is Time),
        name != "_indextime"@,
        may_have(cols, name),
        spread_in_reach(name, row),
    ensures
        given_by(row, column_of(name), most, expanded_missing(some, column_of(name))) == expanded(
            some,
            column_of(name),
            most,
            row,
        ),
        forall|i: int|
            0 <= i < expanded(some, column_of(name), most, row).len() ==> is_like(
                g,
                of,
                spread_cols(cols, name),
                #[trigger] expanded(some, column_of(name), most, row)[i],
            ),
{
    reveal(spread_in_reach);
    let (c, other) = (column_of(name), expanded_missing(some, column_of(name)));
    let said = given_by(row, c, most, other);
    assert(said =~= expanded(some, c, most, row));
    if at(row, c) is Missing {
        assert(is_held(expanded_column(known_of(cols, name)), other)) by {
            reveal_strlit("_time");
            reveal_strlit("");

            assert(listed(other) =~= seq![other]);
            assert(one(other) == other);
        }
        lemma_given_row(g, of, cols, name, row, other);
        assert(said[0] == put(row, c, other));
    } else {
        let items = listed(at(row, c));
        assert forall|i: int| 0 <= i < said.len() implies is_like(
            g,
            of,
            spread_cols(cols, name),
            #[trigger] said[i],
        ) by {
            lemma_each_held(g, of, cols, name, row, i);
            lemma_given_row(g, of, cols, name, row, items[i]);
            assert(said[i] == put(row, c, items[i]));
        }
    }
}

/// Whether a row is like one that an expression may be asked of.
pub(in crate::spl) open spec fn is_like(g: Ground, of: Whole, cols: Layout, row: Record) -> bool {
    exists|like: Record| #[trigger] is_row(g, of, cols, like) && row_alike(like, row)
}

/// What holds of each row of some tables holds of them one after the other.
pub(in crate::spl) proof fn lemma_all_flat(all: Seq<Seq<Record>>, good: spec_fn(Record) -> bool)
    requires
        forall|j: int, i: int|
            0 <= j < all.len() && 0 <= i < all[j].len() ==> good(#[trigger] all[j][i]),
    ensures
        forall|i: int| 0 <= i < all.flatten().len() ==> good(#[trigger] all.flatten()[i]),
    decreases all.len(),
{
    if all.len() > 0 {
        let (first, rest) = (all.first(), all.drop_first());
        assert forall|j: int, i: int| 0 <= j < rest.len() && 0 <= i < rest[j].len() implies good(
            #[trigger] rest[j][i],
        ) by {
            assert(rest[j] == all[j + 1]);
            assert(good(all[j + 1][i]));
        }
        lemma_all_flat(rest, good);
        assert(all.flatten() == first + rest.flatten());
        assert forall|i: int| 0 <= i < all.flatten().len() implies good(
            #[trigger] all.flatten()[i],
        ) by {
            if i < first.len() {
                assert(good(all[0][i]));
            } else {
                assert(good(rest.flatten()[i - first.len()]));
            }
        }
    } else {
        assert(all.flatten() =~= Seq::<Record>::empty());
    }
}

// ---- The table
/// The values that the rows run by, under the names of their number and place.
spec fn by_place() -> spec_fn(Ground, Record) -> Seq<Value> {
    |g: Ground, row: Record| Seq::new(2, |k: int| one(cell(row, seq![row_name(), place_name()][k])))
}

/// The order after an `mvexpand`.
pub(in crate::spl) open spec fn by_its_place(order: Running) -> bool {
    order matches Running::By(keys) && {
        &&& keys@.len() == 2
        &&& !keys@[0].1 && !keys@[1].1
        &&& reads(keys@[0].0, row_name()) && keys@[0].0.formal() == field_json(row_name())
        &&& reads(keys@[1].0, place_name()) && keys@[1].0.formal() == field_json(place_name())
    }
}

proof fn lemma_place_known(me: Lowering, order: Running)
    requires
        by_its_place(order),
    ensures
        order_known(names(me), order, by_place()),
        ways(keys_of(order)) =~= up(),
{
    let keys = keys_of(order);
    let held = seq![row_name(), place_name()];
    assert forall|k: int| 0 <= k < keys.len() implies reads((#[trigger] keys[k]).0, held[k])
        && keys[k].0.formal() == field_json(held[k]) by {}
    let values = by_place();
    assert forall|g: Ground, row: Record| #[trigger]
        values(g, row) == Seq::new(keys.len(), |k: int| one(cell(row, held[k]))) by {
        assert(values(g, row) =~= Seq::new(keys.len(), |k: int| one(cell(row, held[k]))));
    }
    lemma_held_keys(names(me), keys, held, values);
}

/// The rows of the nodes are a table that the meaning allows.
#[verifier::spinoff_prover]
proof fn lemma_allowed(
    me: Lowering,
    cols: Layout,
    of: Stage,
    first: bool,
    name: Text,
    most: nat,
    order: Running,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    rows: Tuples,
)
    requires
        of.does matches Does::Mvexpand(Some(n)) && n@ == name,
        told_spread(cols, of, name),
        most_of(of) == Some(most),
        cols.elements == Map::<Text, Text>::empty(),
        reached(me.whole(), cols, of, may),
        by_its_place(order),
        spread_from(me.whole(), cols, column_of(name), most, may, stays_open(of.starts, name))(
            g,
            rows,
        ),
    ensures
        flowing(
            g,
            me.whole(),
            spread_cols(cols, name),
            order,
            by_place(),
            given(me.whole(), of, first, may),
            rows,
        ),
{
    hide(given_by);
    hide(is_row);
    hide(row_alike);
    hide(in_line);
    reveal(told_spread);
    let (whole, c, to) = (me.whole(), column_of(name), spread_cols(cols, name));
    let s = asks_of(g, whole);
    let stay = stays_open(of.starts, name)(g);
    let out = rows.map_values(|t: Tuple| t.row);
    let was = choose|was: Flow| #[trigger]
        may(g, was) && was.cols == cols && rows_in(g, whole, was) && in_line(out, 1) && are_alike(
            out,
            spread_said_of(was.rows, c, most, stay),
        );
    let some = some_has(was.rows, c) || stay;
    assert(some == has_column(s, of, "mvexpand"@, was.rows, c, name));
    let f = |row: Record| given_by(row, c, most, expanded_missing(some, c));
    let pieces = was.rows.map_values(f);
    assert(spread_said_of(was.rows, c, most, stay) == pieces.flatten());
    let like = |row: Record| is_like(g, whole, to, row);
    assert forall|j: int| 0 <= j < was.rows.len() implies #[trigger] pieces[j] == expanded(
        some,
        c,
        most,
        was.rows[j],
    ) && forall|i: int| 0 <= i < pieces[j].len() ==> like(#[trigger] pieces[j][i]) by {
        assert(is_row(g, whole, cols, was.rows[j]));
        assert(in_reach(s, cols, of, was.rows[j]));
        lemma_gives(g, whole, cols, name, was.rows[j], most, some);
    }
    lemma_all_flat(pieces, like);
    let said = pieces.flatten();
    assert forall|i: int| 0 <= i < rows.len() implies is_row(g, whole, to, (#[trigger] rows[i]).row)
        && super::cells::is_plain_row(rows[i].row) && same_row(to, out[i], said[i]) by {
        assert(out[i] == rows[i].row);
        assert(row_alike(out[i], said[i]));
        assert(like(said[i]));
        let a = choose|like: Record| #[trigger]
            is_row(g, whole, to, like) && row_alike(like, said[i]);
        assert(row_alike(out[i], a) && super::cells::is_plain_row(out[i])) by {
            reveal(row_alike);
        }
        lemma_alike_row(g, whole, to, a, out[i]);
        lemma_alike_same(to, out[i], said[i]);
    }
    lemma_place_known(me, order);
    let more = given(whole, of, first, may);
    let values = |row: Record| by_place()(g, row);
    assert forall|found: Seq<int>| #[trigger]
        may_run(g, order, by_place(), rows, found) implies more(g, flow_in(to, rows, found)) by {
        assert forall|i: int| 0 <= i < rows.len() implies values((#[trigger] rows[i]).row)
            == places(rows[i].row) by {
            lemma_reads_itself(rows[i].row, row_name());
            lemma_reads_itself(rows[i].row, place_name());
            assert(values(rows[i].row) =~= places(rows[i].row));
        }
        lemma_one_way(rows, found, values, 1);
        let after = flow_in(to, rows, found);
        assert(after.rows == out);
        assert(place_of(cols, name) == c);
        assert(was.rows.map_values(|row: Record| expanded(some, c, most, row)) =~= pieces);
        assert(same_rows(to, after.rows, said));
        if let Does::Mvexpand(field) = of.does {
            assert(mvexpand_command(s, of, field, first, was, after));
        }
        assert(command(s, of, first, was, after));
    }
}

/// Rows that are alike are the same to a search.
pub(in crate::spl) proof fn lemma_alike_same(cols: Layout, a: Record, b: Record)
    requires
        row_alike(a, b),
    ensures
        same_row(cols, a, b),
{
    lemma_places_read(cols);
    assert forall|n: Text| !opentide_semantics::value::own(n) implies #[trigger] cell(a, n) == cell(
        b,
        n,
    ) by {
        assert(is_read(n));
    }
    lemma_same_row(cols, a, b);
}

/// The table after an `mvexpand`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_spread(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    name: Text,
    most: nat,
    a: opentide_semantics::json::Json,
    b: opentide_semantics::json::Json,
    d: opentide_semantics::json::Json,
    test: Predicate,
    value: Term,
)
    requires
        of.does matches Does::Mvexpand(Some(n)) && n@ == name,
        told_spread(cols_of(from), of, name),
        most_of(of) == Some(most),
        from.order is By,
        numbers(a, from.plan.formal(), keys_of(from.order), column_of(name)),
        is_node(b, "expand"@, opener(a, column_of(name))),
        most == 0 ==> d == b,
        most > 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(d, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
                b,
                *q,
            ) && says(test.formal(), condition)),
        most > 0 ==> forall|w: World, here: opentide_semantics::env::Scope|
            has_plans(w, names(me)) && has_place(here.row) ==> #[trigger] true_when(
                w,
                test,
                here,
                is_early(most)(here.row),
            ),
        maps(to.plan.formal(), d, seq![(column_of(name), value.formal())], None, no_names()),
        forall|w: World, here: opentide_semantics::env::Scope|
            has_plans(w, names(me)) && is_counted_row(here.row) ==> #[trigger] worth(
                w,
                value,
                here,
                or_else(
                    at(here.row, column_of(name)),
                    left_of(here.row, column_of(name), stays_open(of.starts, name)(ground(w))),
                ),
            ),
        cols_of(to) == spread_cols(cols_of(from), name),
        by_its_place(to.order),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    let (whole, cols, all, c) = (me.whole(), cols_of(from), names(me), column_of(name));
    lemma_places_read(cols);
    assert(is_read(c));
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(whole, cols, of, may) implies flows(
        me,
        to,
        given(whole, of, first, may),
    ) by {
        reveal(flows);
        let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
            order_known(all, from.order, values) && table_of(
                from.plan.formal(),
                all,
                as_told(whole, cols, from.order, values, may),
            );
        assert forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() implies opens(f.rows[i], c) by {
            assert(in_reach(asks_of(g, whole), cols, of, f.rows[i]));
            reveal(spread_in_reach);
            assert(spread_in_reach(name, f.rows[i]));
        }
        lemma_nodes_give(
            all,
            whole,
            cols,
            from.plan.formal(),
            to.plan.formal(),
            a,
            b,
            d,
            from.order,
            values,
            may,
            c,
            most,
            test,
            value,
            stays_open(of.starts, name),
        );
        let more = given(whole, of, first, may);
        let (one_way, next) = (
            spread_from(whole, cols, c, most, may, stays_open(of.starts, name)),
            as_told(whole, cols_of(to), to.order, by_place(), more),
        );
        assert forall|g: Ground, rows: Tuples| #[trigger] one_way(g, rows) implies next(
            g,
            rows,
        ) by {
            lemma_allowed(me, cols, of, first, name, most, to.order, may, g, rows);
        }
        lemma_table_less(to.plan.formal(), all, one_way, next);
        lemma_place_known(me, to.order);
    }
}

} // verus!
