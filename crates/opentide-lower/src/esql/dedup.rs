//! `DEDUP`: the first row of each that the query shows alike, in the order of the last `SORT`.
//!
//! Verus: proved in #5242
//!
//! It is the `LIMIT 1 BY` of every column (`Dedup.java` writes it so), and the lowering makes
//! that of it where the query knows its columns.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::among_proof::agrees_among;
#[cfg(verus_keep_ghost)]
use super::columns_proof::{
    apart, flat, flat_row, lemma_flat_reads, lemma_one_one, lemma_stored_kinds, lemma_unsorted_at,
    tidy, tidy_row,
};
#[cfg(verus_keep_ghost)]
use super::compared_said::agrees_compared;
#[cfg(verus_keep_ghost)]
use super::evaluated_proof::plain;
use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_before_rows, agrees_listed, agrees_period, all_proved, cols_of, covered, keeps, proved,
    steady, typed, whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::fits_call::{
    agrees_call_types, agrees_calls, agrees_coded, agrees_rounding, agrees_rows,
};
#[cfg(verus_keep_ghost)]
use super::limited_proof::{covers_limit, limit_by_step, limit_row_ok};
#[cfg(verus_keep_ghost)]
use super::meaning::{Columns, stored, value};
#[cfg(verus_keep_ghost)]
use super::networks::{agrees_network_types, agrees_networks};
use super::sorted::Pipe;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{
    Turns, allowed, in_turn, lemma_gives_weaker, lemma_limit_number, limit_step, sort_column,
    turned, unsorted,
};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, is_read, then};
#[cfg(verus_keep_ghost)]
use super::stages::{
    Flow, Told, alike, asked, dedup_command, limit_command, limited_by, lists_all, on, row_key,
    taken_first,
};
use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;

verus! {

/// `DEDUP`, as [`dedup_command`] says it.
pub(super) open spec fn dedup_step() -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| dedup_command(before, after)
}

/// Whether these name the columns of a query, each once or more.
spec fn names_all(keys: Seq<Expr>, names: Seq<Text>) -> bool {
    &&& keys.len() == names.len()
    &&& forall|i: int| 0 <= i < keys.len() ==> is_name(#[trigger] keys[i], names[i])
}

/// Whether an expression is the name of a column.
spec fn is_name(of: Expr, name: Text) -> bool {
    of.says matches Says::Name(Some(own)) && own@ == name
}

/// The number 1 as the query would write it.
proof fn lemma_one(cols: Columns, of: Expr)
    requires
        of.says matches Says::Number(s) && s@ == "1"@,
    ensures
        whole_literal(of) == Some(1int),
        typed(cols, of),
{
    reveal_strlit("1");
    reveal(agrees_period);
    reveal(agrees_call_types);
    reveal(agrees_network_types);
    reveal_with_fuel(opentide_semantics::text::leading, 3);
    reveal_with_fuel(opentide_semantics::text::digits_value, 3);
}

/// What a `LIMIT 1 BY` of these tells rows apart by.
proof fn lemma_same_key(t: Told, cols: Columns, keys: Seq<Expr>, names: Seq<Text>, r: Record)
    requires
        names_all(keys, names),
    ensures
        keys.map_values(|e: Expr| one(on(t, cols, r, e))) == row_key(cols, names)(r),
{
    let (a, b) = (keys.map_values(|e: Expr| one(on(t, cols, r, e))), row_key(cols, names)(r));
    assert(a.len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        let e = keys[i];
        assert(is_name(e, names[i]));
        let v = column(Value::Map(r), stored(cols, names[i]));
        assert(on(t, cols, r, e) == one(v));
        lemma_one_one(v);
    }
    assert(a =~= b);
}

/// What a column of a row may hold, each of a row without the columns of a `SORT` does.
pub(super) proof fn lemma_flat_left(row: Record)
    requires
        flat_row(row),
    ensures
        flat_row(unsorted(row)),
    decreases row.len(),
{
    let keeps = |c: (Text, Value)| !sort_column(c.0);
    reveal(Seq::filter);
    if row.len() > 0 {
        let (rest, last) = (row.drop_last(), row.last());
        assert(row[row.len() - 1] == last);
        assert(flat_row(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies flat((#[trigger] rest[i]).1) by {
                assert(rest[i] == row[i]);
            }
        }
        lemma_flat_left(rest);
    }
}

/// The names of columns are proved, and are the same on a row without the columns of a `SORT`.
proof fn lemma_names_ok(t: Told, cols: Columns, keys: Seq<Expr>, names: Seq<Text>, row: Record)
    requires
        names_all(keys, names),
        apart(cols),
        flat_row(row),
    ensures
        all_proved(keys),
        forall|i: int| 0 <= i < keys.len() ==> !written_only(#[trigger] keys[i]),
        limit_row_ok(t, cols, keys, row),
{
    let q = asked(t, cols, row);
    lemma_flat_left(row);
    assert forall|i: int| 0 <= i < keys.len() implies proved(#[trigger] keys[i]) && !written_only(
        keys[i],
    ) && covered(q, false, keys[i]) && steady(q, plain(), keys[i]) && value(
        asked(t, cols, unsorted(row)),
        keys[i],
    ) == value(q, keys[i]) by {
        let e = keys[i];
        assert(is_name(e, names[i]));
        lemma_stored_kinds(cols, names[i]);
        super::columns_proof::lemma_sort_own(stored(cols, names[i]));
        lemma_unsorted_at(row, stored(cols, names[i]));
        lemma_flat_reads(row, stored(cols, names[i]));
        lemma_flat_reads(unsorted(row), stored(cols, names[i]));
        reveal(agrees_period);
        reveal(agrees_call_types);
        reveal(agrees_network_types);
        reveal(agrees_listed);
        reveal(agrees_before_rows);
        reveal(agrees_rows);
        reveal(agrees_rounding);
        reveal(agrees_coded);
        reveal(agrees_calls);
        reveal(agrees_networks);
        reveal(agrees_among);
        reveal(agrees_compared);
    }
}

/// So they agree on the rows that a plan gives.
proof fn lemma_covers_names(j: Json, h: How, cols: Columns, keys: Seq<Expr>, names: Seq<Text>)
    requires
        names_all(keys, names),
        tidy(j, h, cols),
    ensures
        all_proved(keys),
        forall|i: int| 0 <= i < keys.len() ==> !written_only(#[trigger] keys[i]),
        covers_limit(j, h, cols, keys),
{
    reveal(tidy);
    reveal(covers_limit);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows) ==> forall|
        i: int,
    |
        0 <= i < rows.len() ==> limit_row_ok(h.t, cols, keys, (#[trigger] rows[i]).row)) by {
        if let Ok(rows) = table(w, p, at) {
            assert forall|i: int| 0 <= i < rows.len() implies limit_row_ok(
                h.t,
                cols,
                keys,
                (#[trigger] rows[i]).row,
            ) by {
                assert(tidy_row(cols, rows[i].row));
                lemma_names_ok(h.t, cols, keys, names, rows[i].row);
            }
        }
    }
    lemma_names_ok(h.t, cols, keys, names, Seq::empty());
}

/// Whether a name is one of these, each behind where its column is.
spec fn has_name(of: Seq<(String, String)>, name: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).1@ == name
}

/// Where rows are all alike, the first `n` of them are what a cut by key leaves.
proof fn lemma_no_key(rows: Table, of: spec_fn(Record) -> Seq<Value>, n: int)
    requires
        forall|r: Record| (#[trigger] of(r)).len() == 0,
        n >= 0,
    ensures
        limited_by(rows, of, n) == taken_first(rows, n),
        alike(rows, of, Seq::empty()) == rows.len(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let rest = rows.drop_last();
        lemma_no_key(rest, of, n);
        let k = of(rows.last().row);
        assert(k =~= Seq::empty());
        assert(rest.push(rows.last()) =~= rows);
        assert(opentide_semantics::keys::as_keys(k) =~= opentide_semantics::keys::as_keys(
            Seq::empty(),
        ));
        if n == rest.len() {
            assert(rows.take(n) =~= rest);
        } else if n < rest.len() {
            assert(rows.take(n) =~= rest.take(n));
        }
    }
}

/// A `LIMIT 1 BY` of every column is a `DEDUP`, and so is a `LIMIT 1` where there is none.
proof fn lemma_limit_dedups(
    t: Told,
    count: Expr,
    keys: Seq<Expr>,
    names: Seq<Text>,
    before: Flow,
    after: Flow,
)
    requires
        limit_command(t, count, keys, before, after),
        count.says is Number,
        whole_literal(count) == Some(1int),
        !before.cols.open,
        names_all(keys, names),
        lists_all(names, before.cols),
    ensures
        dedup_command(before, after),
{
    lemma_limit_number(t, before.cols, count, 1);
    let mine = row_key(before.cols, names);
    if keys.len() == 0 {
        lemma_no_key(before.rows, mine, 1);
    } else {
        let theirs = |r: Record| keys.map_values(|e: Expr| one(on(t, before.cols, r, e)));
        assert(theirs =~= mine) by {
            assert forall|r: Record| #[trigger] theirs(r) == mine(r) by {
                lemma_same_key(t, before.cols, keys, names, r);
            }
        }
    }
}

/// A `DEDUP` gives no row more.
pub(super) proof fn lemma_dedup_most(before: Flow, after: Flow)
    requires
        dedup_command(before, after),
    ensures
        after.rows.len() <= before.rows.len(),
{
    if before.cols.open {
        super::whole::lemma_limited_by(
            before.rows,
            |r: Record| seq![Value::Map(super::stages::shown(before.cols, r))],
            1,
        );
    } else {
        let names = choose|names: Seq<Text>| #[trigger]
            lists_all(names, before.cols) && after.rows == limited_by(
                before.rows,
                row_key(before.cols, names),
                1,
            );
        super::whole::lemma_limited_by(before.rows, row_key(before.cols, names), 1);
    }
}

/// What a plan gives of such a `LIMIT` it gives of the `DEDUP`.
proof fn lemma_gives_dedup(
    node: Json,
    h: How,
    cols: Columns,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
    count: Expr,
    keys: Seq<Expr>,
    names: Seq<Text>,
)
    requires
        gives(node, h, cols, series, turned(by, then(may, limit_by_step(h.t, count, keys)))),
        count.says is Number,
        whole_literal(count) == Some(1int),
        !cols.open,
        names_all(keys, names),
        lists_all(names, cols),
    ensures
        gives(node, h, cols, series, turned(by, then(may, dedup_step()))),
{
    let (had, now) = (then(may, limit_by_step(h.t, count, keys)), then(may, dedup_step()));
    assert forall|f: Flow|
        f.cols == cols && f.series == series && turned(by, had)(f) implies #[trigger] turned(
        by,
        now,
    )(f) by {
        assert forall|found: Seq<int>| #[trigger] allowed(by, f.rows, found) implies now(
            Flow { rows: in_turn(f.rows, found), ..f },
        ) by {
            let got = Flow { rows: in_turn(f.rows, found), ..f };
            assert(had(got));
            let before = choose|before: Flow| #[trigger]
                may(before) && limit_by_step(h.t, count, keys)(before, got);
            lemma_limit_dedups(h.t, count, keys, names, before, got);
            assert(dedup_step()(before, got));
        }
    }
    lemma_gives_weaker(node, h, cols, series, turned(by, had), turned(by, now));
}

} // verus!

/// Some names in an order of their own: in which a module lists them says nothing.
// unproved(library): vstd has no specification of `sort_unstable_by`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|name: Text| #[trigger] has_name(r@, name) <==> has_name(of@, name),
)]
fn in_order(mut of: Vec<(String, String)>) -> Vec<(String, String)> {
    of.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    of
}

#[verus_verify]
impl Lower<'_> {
    /// `DEDUP` where the query knows its columns: the first row of each that has the same
    /// values under all of them.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            !old(self).env.open,
        ensures
            keeps(*old(self), *final(self)),
            *final(pipe) == *old(pipe),
            forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))]
                old(self).aggs is None && h.t.text == old(self).text@ && h.named == old(self).s.named()
                    && gives(plan.formal(), h, cols_of(old(self).env), series, turned(old(pipe).turns(), may))
                    && tidy(plan.formal(), h, cols_of(old(self).env)) ==> {
                    let more = How { t: h.t, named: final(self).s.named() };
                    &&& gives(
                        r.formal(), more, cols_of(old(self).env), series,
                        turned(old(pipe).turns(), then(may, dedup_step())),
                    )
                    &&& tidy(r.formal(), more, cols_of(old(self).env))
                },
    )]
    pub(super) fn dedup(&mut self, plan: Plan, at: ByteSpan, pipe: &mut Pipe) -> Plan {
        proof_decl! {
            let ghost start = *self;
            let ghost had = *pipe;
            let ghost input = plan.formal();
            let ghost cols = cols_of(self.env);
            let ghost by = pipe.turns();
        }
        let mut named: Vec<(String, String)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.env.columns.0@.len(),
                named@.len() == i,
                forall|j: int| #![trigger named@[j]] 0 <= j < i ==> named@[j].1@ == self.env.columns.0@[j].0@,
            decreases self.env.columns.0@.len() - i,
        ))]
        while i < self.env.columns.0.len() {
            let (name, column) = &self.env.columns.0[i];
            named.push((column.stored.clone(), name.clone()));
            i += 1;
        }
        proof_decl! { let ghost listed = named@; }
        let named = in_order(named);
        let mut keys: Vec<Expr> = Vec::new();
        proof_decl! { let ghost names = named@.map_values(|one: (String, String)| one.1@); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= named@.len(),
                keys@.len() == i,
                names == named@.map_values(|one: (String, String)| one.1@),
                forall|j: int| 0 <= j < i ==> is_name(#[trigger] keys@[j], names[j]),
            decreases named@.len() - i,
        ))]
        while i < named.len() {
            keys.push(Expr {
                at,
                outer: at,
                has_parameter: false,
                has_name: true,
                says: Says::Name(Some(named[i].1.clone())),
            });
            i += 1;
        }
        let count = Expr {
            at,
            outer: at,
            has_parameter: false,
            has_name: false,
            says: Says::Number("1".to_owned()),
        };
        proof! {
            lemma_one(cols, count);
            assert(names_all(keys@, names));
            assert forall|k: int| 0 <= k < names.len() implies cols.known.contains_key(#[trigger] names[k]) by {
                assert(has_name(named@, names[k]));
                let j = choose|j: int| 0 <= j < listed.len() && (#[trigger] listed[j]).1@ == names[k];
                super::columns::lemma_listed_known(start.env.columns.0@, j);
            }
            assert forall|name: Text| #[trigger] cols.known.contains_key(name) implies names.contains(name) by {
                super::columns::lemma_has_place(start.env.columns.0@, name);
                let j = choose|j: int| 0 <= j < start.env.columns.0@.len() && (#[trigger] start.env.columns.0@[j]).0@ == name;
                assert(listed[j].1@ == name);
                assert(has_name(listed, name));
                assert(has_name(named@, name));
                let k = choose|k: int| 0 <= k < named@.len() && (#[trigger] named@[k]).1@ == name;
                assert(names[k] == name);
            }
            assert(lists_all(names, cols));
        }
        // No row more comes of it, and fewer where no other command needs to know.
        let most = pipe.most;
        let made = self.limit(plan, &count, keys.as_slice(), pipe);
        pipe.most = most;
        proof! {
            assert(pipe.order == had.order);
            assert forall|h: How, series: bool, may: spec_fn(Flow) -> bool|
                #![trigger gives(input, h, cols, series, turned(by, may))]
                start.aggs is None && h.t.text == start.text@ && h.named == start.s.named()
                    && gives(input, h, cols, series, turned(by, may)) && tidy(input, h, cols) implies {
                    let more = How { t: h.t, named: self.s.named() };
                    &&& gives(made.formal(), more, cols, series, turned(by, then(may, dedup_step())))
                    &&& tidy(made.formal(), more, cols)
                } by {
                let more = How { t: h.t, named: self.s.named() };
                let next = then(may, limit_by_step(h.t, count, keys@));
                if keys@.len() == 0 {
                    assert(keys@ =~= Seq::empty());
                    assert(limit_step(h.t, count) =~= limit_by_step(h.t, count, keys@));
                    super::steps::lemma_more(made.formal(), h, more, cols, series, turned(by, next));
                } else {
                    lemma_covers_names(input, h, cols, keys@, names);
                }
                lemma_gives_dedup(made.formal(), more, cols, series, by, may, count, keys@, names);
            }
        }
        made
    }
}
