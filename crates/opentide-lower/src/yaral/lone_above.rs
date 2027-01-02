//! The rows of a query with one event variable, above its window: each fits what the pages ask of
//! its event, as the row below the window does (`laid_fits::lemma_rows_fit`).
//!
//! The rows of several inputs are `yaral::aboved`'s.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, over, value_at, with};
use vstd::prelude::*;

use super::above::{
    asks_own, carries_inputs, input_fits, inputs_fit, lemma_above_fits, lemma_under_window,
    own_columns, placeholders_there,
};
use super::aboved::{lemma_placeholder_held, lemma_row_given, lemma_row_picks};
use super::carried::is_carried;
use super::chosen::all_picks;
use super::fed::Fed;
use super::fits::{carried_name, fits, placeholder_column, result_column};
use super::handing::{lemma_all_assigned, lemma_same_end, own_value};
use super::joins::kept_well;
use super::joint::of_placeholder;
use super::laid_fits::{events_plain, lemma_bound_set};
use super::linked::{Chained, given_to, mark, placed};
use super::marked::had_by;
use super::match_held::is_valued;
use super::meaning::asked::Asked;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{
    Bound, Ctx as Pages, Member, Picks, asked_of, joined, lines_hold,
};
use super::meaning::stages::groups::{Span, keeps, spans, spans_of, window_of};
use super::meaning::stages::reads::variables;
use super::members::{member_of, options_of};
use super::named::lemma_at_there;
use super::ordinary::{
    Made, cols_of, is_choice, joins_all, lemma_col_named, made_right, only, own_ask, row_at,
    rows_fit, var_of,
};
use super::read_rows::{bare_row, row_is};
use super::row_keys::is_of;
use super::sifted::pairs_with;
use super::single::{lone_in, lone_own, lone_row};
use super::spans::{Lie, own_starts, stamped};
use super::stood::{
    all_given, assigns, defined, defines, given_by, is_line, keeps_case, line_at, plain_lines,
    plain_query,
};
use super::windowed::{time_of, under_window};
use super::zeroed::{values_plain, values_typed};
use super::{Ctx, Lowering};
use opentide_yaral::reading::Window as Matched;

verus! {

/// What some columns set over a row have under the name of one of them is what the last of that
/// name has.
proof fn lemma_last_set(row: Record, set: Record, name: Text, k: int) -> (j: int)
    requires
        0 <= k < set.len(),
        set[k].0 == name,
    ensures
        0 <= j < set.len(),
        set[j].0 == name,
        holds(over(row, set), name),
        value_at(over(row, set), name) == set[j].1,
    decreases set.len(),
{
    let (rest, last) = (set.drop_last(), set.last());
    lemma_with(over(row, rest), last.0, last.1, name);
    if last.0 == name {
        set.len() - 1
    } else {
        assert(rest[k] == set[k]);
        let j = lemma_last_set(row, rest, name, k);
        assert(rest[j] == set[j]);
        j
    }
}

/// The one input has a column of each placeholder.
#[verifier::spinoff_prover]
proof fn lemma_has_column(
    m: Made,
    ctx: Pages,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    name: Text,
) -> (k: int)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        chain.len() == 1,
        m.was.inputs@.len() == 1,
        l.placeholders.at(name) is Some,
    ensures
        assigns(ctx.query, name),
        0 <= k < feds[0].reads.bound.len(),
        feds[0].reads.bound[k].0@ == "$ph."@ + name,
{
    lemma_all_assigned(
        m.was,
        m.mid,
        m.is,
        ctx.query,
        m.lines,
        m.at,
        m.used,
        m.none,
        m.had,
        m.sides,
        m.steps,
        m.by,
        name,
    );
    let names = l.placeholders.entries();
    lemma_at_there(l.placeholders, name);
    let n = choose|n: int| 0 <= n < names.len() && (#[trigger] names[n]).0@ == name;
    assert(had_by(names[n].1, 1));
    assert(kept_well(names[n].1));
    let input = choose|i: usize| #[trigger] names[n].1.inputs@.contains(i);
    assert(names[n].1.by@.contains_key(input));
    assert(chain[0].0 == 0 && input == 0);
    assert(given_to(l, chain, n, 0));
    assert(placed(l, chain, 0, feds[0]));
    assert(mark(l, n) == "$ph."@ + name);
    let k = choose|k: int|
        0 <= k < feds[0].names.len() && (#[trigger] feds[0].names[k])@ == mark(l, n);
    assert(feds[0].names[k]@ == feds[0].reads.bound[k].0@);
    k
}

/// What is asked of an event alone, with all its placeholders, and of the joined events of a query
/// that has no other, is the same but for the placeholders.
proof fn lemma_asks_own(ctx: Pages, v: Text, b: Bound, cols: Seq<int>, n: int)
    ensures
        asks_own(own_ask(ctx, v, b, cols, n), asked_of(ctx, member_of(ctx, only(v, b))), v),
{
}

/// A row above the window of the one input has in the column of each placeholder what the event
/// holds.
#[verifier::spinoff_prover]
proof fn lemma_lone_placeholders(
    m: Made,
    ctx: Pages,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    wide: Lowering,
    here: Scope,
    bare: Tuple,
    b: Bound,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        chain.len() == 1,
        m.was.inputs@.len() == 1,
        wide.placeholders == l.placeholders,
        !wide.rows,
        events_plain(m, ctx, 0, feds[0].reads),
        bare_row(feds[0].reads, bare, b),
        forall|name: Text| #[trigger]
            of_placeholder(name) ==> value_at(here.row, name) == value_at(
                over(bare.row, pairs_with(feds[0].reads.bound, (feds[0].reads.values)(b))),
                name,
            ),
        ({
            let p = only(vars[0], b);
            &&& keeps_case(ctx)
            &&& all_given(ctx, p)
            &&& is_choice(ctx, p)
            &&& lines_hold(ctx, member_of(ctx, p))
        }),
        values_plain(ctx),
        values_typed(ctx),
    ensures
        placeholders_there(wide, asked_of(ctx, member_of(ctx, only(vars[0], b))), w, here),
{
    hide(made_right);
    hide(joins_all);
    hide(bare_row);
    hide(values_plain);
    hide(values_typed);
    hide(all_given);
    hide(is_choice);
    hide(lines_hold);
    hide(keeps_case);
    hide(defined);
    let (f, v, p) = (feds[0], vars[0], only(vars[0], b));
    let (r, cols) = (f.reads, cols_of(m, 0));
    let set = pairs_with(r.bound, (r.values)(b));
    let q = asked_of(ctx, member_of(ctx, p));
    assert(chain[0].0 == 0 && super::ordinary::fed_of(m, ctx, 0, f) && v == var_of(m, 0)) by {
        reveal(joins_all);
    }
    lemma_bound_set(m, ctx, 0, f, b);
    assert forall|name: Text| !#[trigger] result_column(wide, name, Ctx::Above) by {}
    assert forall|name: Text| #[trigger]
        placeholder_column(wide, name, Ctx::Above) implies crate::told::gives(
        w,
        super::fits::read_term(
            wide,
            super::fits::placeholder_input(wide.placeholders.at(name)->0, Ctx::Above),
            "$ph."@ + name,
            Ctx::Above,
        ),
        here,
        super::meaning::held(q, name),
    ) by {
        let full = "$ph."@ + name;
        let k = lemma_has_column(m, ctx, l, chain, vars, feds, name);
        assert(set[k].0 == full);
        let j = lemma_last_set(bare.row, set, full, k);
        let x = defined(line_at(ctx.query, cols[j]))->Some_0.0;
        assert(set[j] == ("$ph."@ + x, own_value(ctx, v, b, cols[j])));
        lemma_same_end("$ph."@, x, name);
        lemma_col_named(m, ctx, 0, f, j);
        lemma_col_line(m, ctx, 0, j);
        assert(defines(ctx.query, cols[j], name));
        assert(given_by(ctx, p, cols[j]) == own_value(ctx, v, b, cols[j]));
        assert("$ph."@.is_prefix_of(full)) by {
            assert(full.subrange(0, "$ph."@.len() as int) =~= "$ph."@);
        }
        assert(of_placeholder(full));
        lemma_placeholder_held(ctx, w, p, wide, here, name, cols[j]);
    }
}

/// The line of a column is a line of the query.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_col_line(m: Made, ctx: Pages, i: int, k: int)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        0 <= k < cols_of(m, i).len(),
    ensures
        is_line(ctx.query, cols_of(m, i)[k]),
{
    let wrote = m.by.bound[i];
    assert(super::sorting::just_those(
        wrote,
        m.steps.len() as int,
        super::marked::column_on(m.steps, i),
    ));
    assert(super::marked::column_on(m.steps, i)(wrote[k]));
}

/// A row above the window of the one input fits what is asked of its event.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_above(
    m: Made,
    ctx: Pages,
    asked: Matched,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    lie: Lie,
    w: World,
    wide: Lowering,
    here: Scope,
    span: Option<Span>,
    mem: Member,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        joins_all(m, ctx, l, chain, vars, feds),
        chain.len() == 1,
        m.was.inputs@.len() == 1,
        wide.inputs@.len() == 1,
        wide.placeholders == l.placeholders,
        !wide.rows,
        !(wide.inputs@[0].source is Stage),
        wide.inputs@[0].var@ == vars[0],
        own_columns(wide, 0),
        rows_fit(Made { l: wide, ..m }, ctx, 0, feds[0].reads),
        events_plain(m, ctx, 0, feds[0].reads),
        feds[0].reads.world == w,
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        window_of(ctx.query) == Some(asked),
        vars.to_set() == variables(ctx.query).to_set(),
        forall|sp: Span, q: Picks|
            #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
            spans_of(ctx, asked).contains(sp) && all_picks(
                vars,
                options_of(ctx, keeps(ctx, Some(sp))),
            ).contains(q) ==> all_given(ctx, q),
        values_plain(ctx),
        values_typed(ctx),
        is_of(ctx, lone_in(ctx, vars, feds[0], lie), here.row, span, mem),
    ensures
        fits(wide, Ctx::Above, asked_of(ctx, mem), w, here),
        span is Some,
        all_given(ctx, mem.picks),
        mem == member_of(ctx, mem.picks),
{
    hide(made_right);
    hide(joins_all);
    hide(plain_query);
    hide(rows_fit);
    hide(bare_row);
    hide(values_plain);
    hide(values_typed);
    hide(all_given);
    hide(spans_of);
    hide(fits);
    hide(own_columns);
    hide(placeholders_there);
    hide(own_ask);
    hide(is_choice);
    hide(lines_hold);
    hide(events_plain);
    let (f, v) = (feds[0], vars[0]);
    let r = f.reads;
    assert(vars.len() == 1 && v == var_of(m, 0) && chain[0].0 == 0) by {
        reveal(joins_all);
    }
    assert(vars.no_duplicates());
    lemma_row_picks(ctx, vars, span, mem);
    lemma_row_given(ctx, asked, vars, span, mem.picks);
    let start = match span {
        Some(sp) => sp.start,
        None => 0,
    };
    let t = choose|t: Tuple|
        t.row == here.row && #[trigger] lone_in(ctx, vars, f, lie)(span)(t, mem);
    let b = choose|b: Bound| #[trigger]
        lone_own(f, lie, start)(0, t, b) && mem.picks == Map::<Text, Bound>::empty().insert(v, b);
    assert(mem.picks == only(v, b));
    assert(lone_row(f, lie, start, t, b));
    let low = choose|low: Tuple| #[trigger]
        row_is(r, low, b) && own_starts(lie, time_of()(low.row)).contains(start) && t == stamped(
            lie,
            low,
            start,
        );
    let bare = choose|bare: Tuple| #[trigger]
        bare_row(r, bare, b) && low == (Tuple {
            row: over(bare.row, pairs_with(r.bound, (r.values)(b))),
            ..bare
        });
    let n = r.bound.len() as int;
    let set = pairs_with(r.bound, (r.values)(b));
    let at = row_at(r, bare, b, n);
    assert(set.take(n) =~= set);
    assert(at.row == low.row);
    let (q, own) = (asked_of(ctx, mem), own_ask(ctx, v, b, cols_of(m, 0), n));
    assert(fits(wide, Ctx::Below(0), own, w, at)) by {
        reveal(rows_fit);
    }
    assert(t == under_window(Some(lie), start, low));
    assert forall|name: Text| !super::above::of_window(name) implies #[trigger] column(
        Value::Map(here.row),
        name,
    ) == column(Value::Map(low.row), name) by {
        lemma_under_window(Some(lie), start, low, name);
    }
    lemma_asks_own(ctx, v, b, cols_of(m, 0), n);
    let (owns, rows) = (|i: int| own, |i: int| at);
    assert(input_fits(wide, q, owns(0), w, here, rows(0), 0));
    assert(inputs_fit(wide, q, owns, w, here, rows));
    assert(carries_inputs(wide, here, rows)) by {
        assert forall|i: int, name: Text|
            #![trigger carried_name(wide, i, name), is_carried(wide.inputs@[i], name)]
            0 <= i < wide.inputs@.len() && is_carried(wide.inputs@[i], name) && !of_placeholder(
                name,
            ) && !super::above::of_window(name) implies one(
            column(Value::Map(here.row), carried_name(wide, i, name)),
        ) == one(column(Value::Map(rows(i).row), name)) by {
            assert(carried_name(wide, i, name) == name);
        }
    }
    assert forall|name: Text| #[trigger] of_placeholder(name) implies value_at(here.row, name)
        == value_at(over(bare.row, set), name) by {
        reveal_strlit("$ph.");
        reveal_strlit("$ws");
        reveal_strlit("$we");
        assert(name.subrange(0, "$ph."@.len() as int) =~= "$ph."@);
        assert(name.subrange(0, "$ph."@.len() as int)[1] == name[1]);
        let first = with(low.row, "$ws"@, Value::Time(start));
        lemma_with(low.row, "$ws"@, Value::Time(start), name);
        lemma_with(first, "$we"@, Value::Time(start + lie.size), name);
    }
    lemma_lone_placeholders(m, ctx, l, chain, vars, feds, w, wide, here, bare, b);
    lemma_above_fits(wide, q, owns, w, here, rows);
}

} // verus!
