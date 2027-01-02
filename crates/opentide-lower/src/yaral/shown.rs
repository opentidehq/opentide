//! The row that shows a group of the pages has what is asked of the group before the first
//! expression of `outcome`: its `match` variables, its counts, and the values of the aggregates
//! that stand alone on the first lines of `outcome`.
//!
//! What is proved ([`lemma_shown_asked`]): the row is one of the group with some values for its
//! aggregates that the pages allow, and has them, the values of `match` and the counts under
//! their names. It is said of a query that [`is_named`] and of a group that [`is_steady`].
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::Tuple;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::keys::{as_keys, with_ints};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, holds, key, one, over, place, value_at};
use opentide_yaral::reading::{Kind, Line, Part};
use vstd::prelude::*;

use super::fits::{count_column, has_counted, result_column};
use super::group_row::{has_asked, in_turn, is_flat};
use super::grouped::{
    Aim, bounds, is_by_events, is_told, keys_shown, shows_group, shows_key, values_fit,
};
use super::lines::{asked_at, assigned};
use super::meaning::asked::Asked;
use super::meaning::stages::after::{first_of, group_asked, match_held};
use super::meaning::stages::conditions::{count_of, countable, counts_of};
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::Group;
use super::meaning::stages::outcomes::{assign_all, is_total};
use super::meaning::stages::reads::match_by;
use super::meaning::{counted, held, value};
use super::{Ctx, Lowering};

verus! {

// ---- Records of different names
/// Whether no name stands twice in a list of columns.
pub(super) open spec fn once_each(row: Record) -> bool {
    forall|i: int, j: int| 0 <= i < j < row.len() ==> (#[trigger] row[i]).0 != (#[trigger] row[j]).0
}

/// Each column of a list that names none twice is found.
pub(super) proof fn lemma_at(row: Record, i: int)
    requires
        once_each(row),
        0 <= i < row.len(),
    ensures
        holds(row, row[i].0),
        value_at(row, row[i].0) == row[i].1,
        place(row, row[i].0) == i,
    decreases row.len(),
{
    if i < row.len() - 1 {
        let rest = row.drop_last();
        assert(rest[i] == row[i]);
        assert(row.last() == row[row.len() - 1]);
        lemma_at(rest, i);
    }
}

// ---- What the pages ask
/// The variable of a line that assigns one.
pub(super) open spec fn name_in(line: Line) -> Text {
    let (name, _) = assigned(line)->0;
    name
}

/// The expression of a line that assigns one.
pub(super) open spec fn part_in(line: Line) -> Part {
    let (_, of) = assigned(line)->0;
    of
}

/// The value of each aggregate that stands alone, under where it is written.
pub(super) open spec fn totals_of(lines: Seq<Line>, said: Seq<Value>, m: int) -> Map<
    ByteSpan,
    Value,
>
    decreases m,
{
    if m <= 0 {
        Map::empty()
    } else {
        totals_of(lines, said, m - 1).insert(part_in(lines[m - 1]).at, said[m - 1])
    }
}

/// Whether the first `m` lines assign different variables, of aggregates at different places.
pub(super) open spec fn are_apart(lines: Seq<Line>, m: int) -> bool {
    forall|i: int, j: int|
        0 <= i < j < m ==> {
            let (a, b) = (assigned(#[trigger] lines[i])->0, assigned(#[trigger] lines[j])->0);
            a.0 != b.0 && a.1.at != b.1.at
        }
}

proof fn lemma_totals(lines: Seq<Line>, said: Seq<Value>, m: int, k: int)
    requires
        are_apart(lines, m),
        0 <= k < m <= lines.len(),
    ensures
        totals_of(lines, said, m).contains_pair(part_in(lines[k]).at, said[k]),
    decreases m,
{
    if k < m - 1 {
        lemma_totals(lines, said, m - 1, k);
        assert(part_in(lines[k]).at != part_in(lines[m - 1]).at);
    }
}

proof fn lemma_totals_only(lines: Seq<Line>, said: Seq<Value>, m: int, at: ByteSpan)
    requires
        0 <= m <= lines.len(),
        totals_of(lines, said, m).contains_key(at),
    ensures
        exists|k: int| 0 <= k < m && part_in(#[trigger] lines[k]).at == at,
    decreases m,
{
    if m > 0 {
        if part_in(lines[m - 1]).at != at {
            lemma_totals_only(lines, said, m - 1, at);
        }
    }
}

/// After the first `n` lines, each an aggregate alone, the variables of those have the values
/// of the aggregates, and every other what it had.
proof fn lemma_bare_held(q: Asked, lines: Seq<Line>, m: int, n: int, said: Seq<Value>, name: Text)
    requires
        in_turn(lines, m),
        are_apart(lines, m),
        0 <= n <= m,
        q.totals == totals_of(lines, said, m),
    ensures
        forall|k: int|
            0 <= k < n && name_in(#[trigger] lines[k]) == name ==> held(asked_at(q, lines, n), name)
                == said[k],
        (forall|k: int| 0 <= k < n ==> name_in(#[trigger] lines[k]) != name) ==> held(
            asked_at(q, lines, n),
            name,
        ) == held(q, name),
    decreases n,
{
    if n > 0 {
        lemma_bare_held(q, lines, m, n - 1, said, name);
        let now = lines.take(n);
        assert(now.drop_last() =~= lines.take(n - 1));
        assert(now.last() == lines[n - 1]);
        let (x, of) = assigned(lines[n - 1])->0;
        lemma_totals(lines, said, m, n - 1);
        assert(value(asked_at(q, lines, n - 1), of, 0) == said[n - 1]);
    } else {
        assert(lines.take(0) =~= Seq::empty());
    }
}

/// The count of each name that is counted.
pub(super) proof fn lemma_counts(ctx: Pages, g: Group, names: Seq<Text>, name: Text)
    ensures
        counts_of(ctx, g.members, names).dom().contains(name) == names.contains(name),
        names.contains(name) ==> counts_of(ctx, g.members, names)[name] == Value::Int(
            count_of(ctx, g.members, name) as int,
        ),
    decreases names.len(),
{
    if names.len() > 0 {
        let rest = names.drop_last();
        lemma_counts(ctx, g, rest, name);
        assert(names =~= rest.push(names.last()));
        if names.contains(name) && name != names.last() {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
            assert(rest[i] == name);
        }
        if rest.contains(name) {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == name;
            assert(names[i] == name);
        }
        if name == names.last() {
            assert(names[names.len() - 1] == name);
        }
    }
}

/// What `match` holds of its variables.
proof fn lemma_match_held(by: Seq<Part>, values: Seq<Value>, name: Text)
    requires
        by.len() <= values.len(),
    ensures
        match_held(by, values).dom().contains(name) ==> exists|c: int|
            0 <= c < by.len() && #[trigger] is_variable(by[c], name) && match_held(by, values)[name]
                == values[c],
        (exists|c: int| 0 <= c < by.len() && #[trigger] is_variable(by[c], name)) ==> match_held(
            by,
            values,
        ).dom().contains(name),
    decreases by.len(),
{
    if by.len() > 0 {
        let rest = by.drop_last();
        lemma_match_held(rest, values, name);
        assert(by.last() == by[by.len() - 1]);
        if match_held(rest, values).dom().contains(name) {
            let c = choose|c: int|
                0 <= c < rest.len() && #[trigger] is_variable(rest[c], name) && match_held(
                    rest,
                    values,
                )[name] == values[c];
            assert(is_variable(by[c], name));
        }
        if exists|c: int| 0 <= c < by.len() && #[trigger] is_variable(by[c], name) {
            let c = choose|c: int| 0 <= c < by.len() && #[trigger] is_variable(by[c], name);
            if c < rest.len() {
                assert(is_variable(rest[c], name));
            }
        }
        if is_variable(by.last(), name) {
            assert(is_variable(by[by.len() - 1], name));
        }
    }
}

/// Whether a part is a variable of this name.
pub(super) open spec fn is_variable(part: Part, name: Text) -> bool {
    part.is matches Kind::Variable(x) && x@ == name
}

// ---- The query
/// The columns of a `group`: its keys and then its aggregates.
pub(super) open spec fn columns_named(names: Seq<Text>, aggs: Seq<means::Aggregate>) -> Seq<Text> {
    names + aggs.map_values(|a: means::Aggregate| a.name)
}

/// Whether the columns of a `group` are named as the query names what they are, each once:
/// first the things that `match` groups by, a variable under its own name; the aggregates of
/// the first `m` lines under the variables of the lines; the counts of `condition` behind them.
/// Each variable that is read as a column of the groups is one of `match` or of these lines, or
/// has no column yet.
pub(super) open spec fn is_named(
    l: Lowering,
    ctx: Pages,
    lines: Seq<Line>,
    m: int,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
) -> bool {
    let by = match_by(ctx.query);
    let all = columns_named(names, aggs);
    &&& !is_by_events(ctx)
    &&& in_turn(lines, m)
    &&& are_apart(lines, m)
    &&& m <= aggs.len() == aims.len()
    &&& by.len() <= names.len()
    &&& all.no_duplicates()
    // `match`
    &&& forall|c: int, name: Text|
        0 <= c < by.len() && #[trigger] is_variable(by[c], name) ==> names[c]
            == name
        // The lines
    &&& forall|k: int|
        0 <= k < m ==> {
            let (x, of) = assigned(#[trigger] lines[k])->0;
            aggs[k].name == x && (of.is matches Kind::Call(call) && aims[k] == Aim::Total(call))
        }
        // The counts
    &&& forall|name: Text| #[trigger]
        has_counted(l, name) ==> countable(ctx.query).contains(name) && exists|k: int|
            m <= k < aggs.len() && #[trigger] aims[k] == Aim::Count(name) && aggs[k].name
                == count_column(name)
        // What is read
    &&& forall|name: Text| #[trigger]
        result_column(l, name, Ctx::Grouped) ==> is_flat(name) && ((exists|c: int|
            0 <= c < by.len() && #[trigger] is_variable(by[c], name)) || (exists|k: int|
            0 <= k < m && name_in(#[trigger] lines[k]) == name) || !all.contains(name))
}

/// Whether a value is the one that a group shows of any with its key: as every text, number
/// that is whole, truth value, time and address is, and as a text is not of a list of two.
pub(super) open spec fn is_shown_as(v: Value) -> bool {
    forall|u: Value| #[trigger] key(u) == key(v) ==> one(with_ints(u)) == v
}

/// Whether a group has the values of `match` that its key is made of, as each that the pages make
/// has.
pub(super) open spec fn is_of_match(ctx: Pages, g: Group) -> bool {
    g.values.len() == match_by(ctx.query).len() && g.key.values == as_keys(g.values)
}

/// Whether the group is one whose row shows what is asked of it: the values of the `match`
/// variables are shown as they are, the aggregates have values for which the lowering gives
/// what the pages say, and none gives a list of one element, which a column is not read as.
pub(super) open spec fn is_steady(
    l: Lowering,
    ctx: Pages,
    lines: Seq<Line>,
    m: int,
    g: Group,
    row: Record,
) -> bool {
    let by = match_by(ctx.query);
    // Without `match` the first row's variables are what the group is asked of too.
    &&& by.len() == 0 ==> forall|name: Text| #[trigger]
        result_column(l, name, Ctx::Grouped) ==> !first_of(g).held.values.dom().contains(name)
    &&& forall|c: int|
        0 <= c < by.len() && by[c].is is Variable ==> is_shown_as(#[trigger] g.values[c])
    &&& forall|k: int|
        0 <= k < m ==> {
            let (x, of) = assigned(#[trigger] lines[k])->0;
            &&& of.is matches Kind::Call(call) && values_fit(ctx, g.members, call)
            &&& one(value_at(row, x)) == value_at(row, x)
        }
}

/// Whether each aggregate that stands alone has a value that the pages allow over a group, and
/// nothing else has one.
pub(super) open spec fn totals_allowed(
    ctx: Pages,
    lines: Seq<Line>,
    m: int,
    g: Group,
    totals: Map<ByteSpan, Value>,
) -> bool {
    &&& forall|at: ByteSpan| #[trigger]
        totals.contains_key(at) ==> exists|k: int|
            0 <= k < m && part_in(#[trigger] lines[k]).at == at
    &&& forall|k: int|
        0 <= k < m ==> {
            let (x, of) = assigned(#[trigger] lines[k])->0;
            of.is matches Kind::Call(call) && totals.contains_key(of.at) && is_total(
                ctx,
                g.members,
                call,
                totals[of.at],
            )
        }
}

/// The columns of the keys and of the aggregates, by their places.
pub(super) proof fn lemma_row_columns(
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    shown: Seq<Value>,
    said: Seq<Value>,
    row: Record,
)
    requires
        columns_named(names, aggs).no_duplicates(),
        row == over(
            keys_shown(names, shown),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        ),
    ensures
        forall|c: int|
            0 <= c < names.len() ==> value_at(row, #[trigger] names[c]) == with_ints(shown[c]),
        forall|k: int|
            0 <= k < aggs.len() ==> holds(row, (#[trigger] aggs[k]).name) && value_at(
                row,
                aggs[k].name,
            ) == said[k],
        forall|name: Text| #[trigger]
            value_at(row, name) != Value::Missing ==> columns_named(names, aggs).contains(name),
{
    let all = columns_named(names, aggs);
    let first = Seq::new(names.len(), |c: int| (names[c], with_ints(shown[c])));
    let then = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    assert(once_each(first)) by {
        assert forall|i: int, j: int| 0 <= i < j < first.len() implies (#[trigger] first[i]).0 != (
        #[trigger] first[j]).0 by {
            assert(all[i] == names[i] && all[j] == names[j]);
        }
    }
    assert(once_each(then)) by {
        assert forall|i: int, j: int| 0 <= i < j < then.len() implies (#[trigger] then[i]).0 != (
        #[trigger] then[j]).0 by {
            assert(all[names.len() + i] == aggs[i].name && all[names.len() + j] == aggs[j].name);
        }
    }
    let empty: Record = Seq::empty();
    assert forall|c: int| 0 <= c < names.len() implies value_at(row, #[trigger] names[c])
        == with_ints(shown[c]) by {
        let name = names[c];
        lemma_at(first, c);
        assert(first[c].0 == name);
        lemma_over(empty, first, name);
        lemma_over(keys_shown(names, shown), then, name);
        lemma_listed(then, name);
        if holds(then, name) {
            let k = choose|k: int| 0 <= k < then.len() && (#[trigger] then[k]).0 == name;
            assert(all[names.len() + k] == aggs[k].name && all[c] == name);
        }
    }
    assert forall|k: int| 0 <= k < aggs.len() implies holds(row, (#[trigger] aggs[k]).name)
        && value_at(row, aggs[k].name) == said[k] by {
        lemma_at(then, k);
        assert(then[k].0 == aggs[k].name);
        lemma_over(keys_shown(names, shown), then, aggs[k].name);
    }
    assert forall|name: Text| #[trigger] value_at(row, name) != Value::Missing implies all.contains(
        name,
    ) by {
        lemma_over(empty, first, name);
        lemma_over(keys_shown(names, shown), then, name);
        lemma_listed(then, name);
        lemma_listed(first, name);
        if holds(then, name) {
            let k = choose|k: int| 0 <= k < then.len() && (#[trigger] then[k]).0 == name;
            assert(all[names.len() + k] == name);
        } else {
            let c = choose|c: int| 0 <= c < first.len() && (#[trigger] first[c]).0 == name;
            assert(all[c] == name);
        }
    }
}

/// Two lists of values have one key at a place where the keys of the lists are one there.
proof fn lemma_key_at(values: Seq<Value>, others: Seq<Value>, c: int)
    requires
        0 <= c < values.len(),
        0 <= c < others.len(),
        as_keys(values)[c] == as_keys(others)[c],
    ensures
        key(values[c]) == key(others[c]),
{
}

/// The row that shows a group has what is asked of the group after the aggregates of `outcome`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_shown_asked(
    l: Lowering,
    ctx: Pages,
    lines: Seq<Line>,
    m: int,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    g: Group,
    t: Tuple,
) -> (totals: Map<ByteSpan, Value>)
    requires
        is_named(l, ctx, lines, m, names, aggs, aims),
        shows_group(ctx, names, aggs, aims, g, t),
        is_of_match(ctx, g),
        is_steady(l, ctx, lines, m, g, t.row),
    ensures
        totals_allowed(ctx, lines, m, g, totals),
        has_asked(l, asked_at(group_asked(ctx, g, totals), lines, m), t.row),
{
    hide(is_told);
    hide(is_total);
    hide(values_fit);
    hide(countable);
    hide(count_of);
    let by = match_by(ctx.query);
    let row = t.row;
    let (shown, said) = choose|shown: Seq<Value>, said: Seq<Value>|
        #![trigger shown.len(), said.len()]
        shows_key(ctx, shown, g) && said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(ctx, g.members, aims[k], #[trigger] said[k])) && row
            == over(
            keys_shown(names, shown),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    let totals = totals_of(lines, said, m);
    let q = group_asked(ctx, g, totals);
    let now = asked_at(q, lines, m);
    let all = columns_named(names, aggs);
    lemma_row_columns(names, aggs, shown, said, row);
    assert(totals_allowed(ctx, lines, m, g, totals)) by {
        assert forall|at: ByteSpan| #[trigger] totals.contains_key(at) implies exists|k: int|
            0 <= k < m && part_in(#[trigger] lines[k]).at == at by {
            lemma_totals_only(lines, said, m, at);
        }
        assert forall|k: int| 0 <= k < m implies {
            let (x, of) = assigned(#[trigger] lines[k])->0;
            of.is matches Kind::Call(call) && totals.contains_key(of.at) && is_total(
                ctx,
                g.members,
                call,
                totals[of.at],
            )
        } by {
            lemma_totals(lines, said, m, k);
            assert(is_told(ctx, g.members, aims[k], said[k]));
            reveal(is_told);
        }
    }
    assert forall|name: Text| #[trigger] result_column(l, name, Ctx::Grouped) implies is_flat(name)
        && one(value_at(row, name)) == held(now, name) by {
        lemma_bare_held(q, lines, m, m, said, name);
        lemma_match_held(by, g.values, name);
        if exists|k: int| 0 <= k < m && name_in(#[trigger] lines[k]) == name {
            let k = choose|k: int| 0 <= k < m && name_in(#[trigger] lines[k]) == name;
            assert(aggs[k].name == name);
            assert(value_at(row, aggs[k].name) == said[k]);
            assert(one(value_at(row, name)) == value_at(row, name));
        } else if exists|c: int| 0 <= c < by.len() && #[trigger] is_variable(by[c], name) {
            let c = choose|c: int|
                0 <= c < by.len() && #[trigger] is_variable(by[c], name) && match_held(
                    by,
                    g.values,
                )[name] == g.values[c];
            assert(names[c] == name);
            assert(as_keys(shown)[c] == as_keys(g.values)[c]) by {
                assert(as_keys(shown) == g.key.values + as_keys(bounds(g.key.span)));
            }
            assert(c < as_keys(g.values).len() <= as_keys(shown).len() == shown.len());
            lemma_key_at(shown, g.values, c);
            assert(key(shown[c]) == key(g.values[c]));
            assert(is_shown_as(g.values[c]));
            assert(held(q, name) == g.values[c]);
        } else {
            assert(!all.contains(name));
            assert(value_at(row, name) is Missing);
            assert(held(q, name) is Missing);
        }
    }
    assert forall|name: Text| #[trigger] has_counted(l, name) implies holds(row, count_column(name))
        && one(value_at(row, count_column(name))) == counted(now, name) by {
        let k = choose|k: int|
            m <= k < aggs.len() && #[trigger] aims[k] == Aim::Count(name) && aggs[k].name
                == count_column(name);
        lemma_counts(ctx, g, countable(ctx.query), name);
        assert(is_told(ctx, g.members, aims[k], said[k]));
        reveal(is_told);
        assert(value_at(row, aggs[k].name) == said[k]);
    }
    totals
}

/// A text is shown as it is, and so are a truth value, a time and an address.
pub(super) proof fn lemma_shown_as(v: Value)
    requires
        v is Str || v is Bool || v is Time || v is Ip || v is Duration,
    ensures
        is_shown_as(v),
{
    assert forall|u: Value| #[trigger] key(u) == key(v) implies one(with_ints(u)) == v by {
        lemma_one_key(u, v);
    }
}

proof fn lemma_one_key(u: Value, v: Value)
    requires
        v is Str || v is Bool || v is Time || v is Ip || v is Duration,
        key(u) == key(v),
    ensures
        one(with_ints(u)) == v,
    decreases u,
{
    if let Value::List(items) = u {
        if items.len() == 1 {
            lemma_one_key(items[0], v);
        }
    }
}

} // verus!
