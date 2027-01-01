//! The keys of `match`: the lowering reads each as the pages group by it
//! (`meaning::stages::groups::key_of`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, key, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::counts::{are_named, id_of, lemma_ids_read, picks_one};
#[cfg(verus_keep_ghost)]
use super::expr::{covered, gives_value, lemma_still, ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, has_own, placeholder_input, read_term, stands_here};
#[cfg(verus_keep_ghost)]
use super::grouped::{are_keyed, bounds, key_at, keyed_as, keyed_in, match_key, rows_fit};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{looked, record, seen};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::search_ignores;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Ctx, Member, asked_of, rows_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{Span, events_picked, key_of, match_value, match_values};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::is_aggregated;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::{is_table, match_by, variables};
#[cfg(verus_keep_ghost)]
use super::meaning::{held, value, value_in};
#[cfg(verus_keep_ghost)]
use super::page::keeps_case;
#[cfg(verus_keep_ghost)]
use super::{Ctx as Level, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::told::windowed::lemma_key_one;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, second, worth};

verus! {

/// Whether a name and what reads it are those of a thing that `match` groups by: a field is
/// read itself, a variable by its name.
pub(super) open spec fn names_part(one: (String, Option<&Part>), by: Part) -> bool {
    match one.1 {
        Some(expr) => *expr == by && by.is is Field,
        None => by.is matches Kind::Variable(x) && x@ == one.0@,
    }
}

/// The same of each.
pub(super) open spec fn names_parts(names: Seq<(String, Option<&Part>)>, by: Seq<Part>) -> bool {
    names.len() == by.len() && forall|i: int|
        0 <= i < names.len() ==> names_part(#[trigger] names[i], by[i])
}

/// Whether the value of each of these is proved: each that is a field, and each variable that
/// is a placeholder.
pub(super) open spec fn keys_covered(l: Lowering, names: Seq<(String, Option<&Part>)>) -> bool {
    forall|i: int|
        0 <= i < names.len() ==> match (#[trigger] names[i]).1 {
            Some(expr) => covered(*expr, 0),
            None => l.placeholders.at(names[i].0@) is Some,
        }
}

/// The column of a placeholder has the value of the variable in a row below the groups.
pub(super) proof fn lemma_placeholder_worth(l: Lowering, name: Text, t: Term, part: Part)
    requires
        plainly(t.formal()),
        l.placeholders.at(name) matches Some(found) && reads(
            t,
            read_term(l, placeholder_input(found, Level::Above), "$ph."@ + name, Level::Above),
        ),
        !l.rows,
        part.is matches Kind::Variable(x) && x@ == name,
    ensures
        gives_value(l, l, t, part, Level::Above, 0),
{
    lemma_still(l);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(l, Level::Above, q, w, s), value_in(q, part, 0, None)]
        fits(l, Level::Above, q, w, s) && ready(l, Level::Above, q, part, 0) implies worth(
        w,
        t,
        s,
        value_in(q, part, 0, None),
    ) by {
        assert(value_in(q, part, 0, None) == held(q, name));
        assert(super::fits::placeholder_column(l, name, Level::Above));
        let found = l.placeholders.at(name)->0;
        assert(gives(
            w,
            read_term(l, placeholder_input(found, Level::Above), "$ph."@ + name, Level::Above),
            s,
            held(q, name),
        ));
    }
}

/// The value of a thing that `match` groups by, as the pages read it on a row that has one:
/// the part's, where a search keeps the letters of its keys.
pub(super) proof fn lemma_match_value(l: Lowering, w: World, ctx: Ctx, m: Member, by: Part)
    requires
        by.is is Field || by.is is Variable,
        keeps_case(l, w),
        ctx.base.search == l.search && ctx.base.env == w.env,
        match_value(ctx, m, by) is Some,
    ensures
        match_value(ctx, m, by) == Some(value(asked_of(ctx, m), by, 0)),
{
    assert(!search_ignores(ctx.base));
    let q = asked_of(ctx, m);
    assert(!q.totals.dom().contains(by.at));
    if let Kind::Variable(x) = by.is {
        assert(q.held == m.held.values);
        assert(value_in(q, by, 0, None) == held(q, x@));
    }
}

/// Rows whose keys are the values of what `match` groups by, and the bounds of their window,
/// are keyed as the pages key them, where each has a value of every one.
pub(super) proof fn lemma_keyed(
    l: Lowering,
    w: World,
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        members.len() == rows.len() && windows.len() == rows.len(),
        match_by(ctx.query).len() > 0,
        forall|k: int|
            0 <= k < match_by(ctx.query).len() ==> (#[trigger] match_by(ctx.query)[k]).is is Field
                || match_by(ctx.query)[k].is is Variable,
        keeps_case(l, w),
        ctx.base.search == l.search && ctx.base.env == w.env,
        // Each row has a value of every thing that `match` groups by.
        forall|i: int| 0 <= i < rows.len() ==> match_values(ctx, #[trigger] members[i]) is Some,
        // What the keys are read as.
        forall|i: int|
            0 <= i < rows.len() ==> {
                let by = match_by(ctx.query);
                let of = values((#[trigger] rows[i]).row);
                &&& of.len() == by.len() + bounds(windows[i]).len()
                &&& of.skip(by.len() as int) == bounds(windows[i])
                &&& forall|k: int|
                    0 <= k < by.len() ==> key(#[trigger] of[k]) == key(
                        value(asked_of(ctx, members[i]), by[k], 0),
                    )
            },
    ensures
        are_keyed(ctx, windows, members, match_by(ctx.query).len(), rows, values),
{
    let by = match_by(ctx.query);
    assert forall|i: int| 0 <= i < rows.len() implies keyed_in(ctx, windows, members, i)
        && keyed_as(ctx, windows[i], members[i], #[trigger] values(rows[i].row), by.len()) by {
        let m = members[i];
        let of = values(rows[i].row);
        let mine = of.take(by.len() as int);
        let found = match_values(ctx, m)->Some_0;
        assert(of =~= mine + bounds(windows[i]));
        assert forall|k: int| 0 <= k < by.len() implies as_keys(mine)[k] == as_keys(found)[k] by {
            let each = Seq::new(by.len(), |i: int| match_value(ctx, m, by[i]));
            assert(each[k] is Some);
            lemma_match_value(l, w, ctx, m, by[k]);
            assert(key(of[k]) == key(value(asked_of(ctx, m), by[k], 0)));
        }
        assert(as_keys(mine) =~= as_keys(found));
        assert(key_of(ctx, windows[i], m) is Some);
        assert(key_of(ctx, windows[i], m)->Some_0.0 == match_key(windows[i], mine));
    }
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] keyed_in(
        ctx,
        windows,
        members,
        i,
    ) by {
        let of = values(rows[i].row);
    }
}

/// A search that aggregates without `match` has no key: all its rows are one group.
pub(super) proof fn lemma_keyed_as_one(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        members.len() == rows.len() && windows.len() == rows.len(),
        match_by(ctx.query).len() == 0 && ctx.base.search && is_aggregated(ctx.query),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] windows[i] is None,
        forall|row: Record| (#[trigger] values(row)).len() == 0,
    ensures
        rows_fit(ctx, windows, members, 0, rows, values),
{
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] keyed_in(ctx, windows, members, i)
        && keyed_as(ctx, windows[i], members[i], values(rows[i].row), 0) by {
        let of = values(rows[i].row);
        assert(windows[i] is None);
        assert(of =~= of.take(0) + bounds(windows[i]));
        assert(as_keys(of.take(0)) =~= Seq::empty());
    }
}

/// The events that a row has, by variable.
proof fn lemma_picked(env: Env, vars: Seq<Text>, m: Member, v: Text)
    ensures
        events_picked(env, vars, m).contains_key(v) == (vars.contains(v) && m.picks.contains_key(v)
            && (!is_table(v) || second(env, "yaral:table_rows"@))),
        events_picked(env, vars, m).contains_key(v) ==> events_picked(env, vars, m)[v]
            == m.picks[v].row,
    decreases vars.len(),
{
    if vars.len() > 0 {
        let less = vars.drop_last();
        lemma_picked(env, less, m, v);
        assert(vars =~= less.push(vars.last()));
        if vars.last() != v && vars.contains(v) {
            let i = choose|i: int| 0 <= i < vars.len() && vars[i] == v;
            assert(less[i] == v);
        }
        if less.contains(v) {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == v;
            assert(vars[i] == v);
        }
        assert(vars[vars.len() - 1] == vars.last());
    }
}

/// Whether some keys read the ids of these inputs, which are those of the first `n` whose rows
/// have one, in their order.
pub(super) open spec fn are_ids(
    l: Lowering,
    keys: Seq<(String, Term)>,
    of: Seq<int>,
    n: nat,
) -> bool {
    &&& keys.len() == of.len()
    &&& forall|c: int|
        0 <= c < of.len() ==> 0 <= #[trigger] of[c] < n && has_own(l.inputs@[of[c]].source)
            && reads(keys[c].1, read_term(l, of[c], "$id"@, Level::Above))
    &&& forall|i: int| 0 <= i < n && has_own((#[trigger] l.inputs@[i]).source) ==> of.contains(i)
}

/// On a row that fits what the pages ask of it, such a key is worth the id of the event that
/// the row has of its variable, or of one that may be absent (`stands_here`).
pub(super) proof fn lemma_id_worth(
    l: Lowering,
    keys: Seq<(String, Term)>,
    of: Seq<int>,
    c: int,
    q: Asked,
    w: World,
    s: Scope,
)
    requires
        are_ids(l, keys, of, l.inputs@.len()),
        0 <= c < of.len(),
        fits(l, Level::Above, q, w, s),
        stands_here(l, Level::Above, q, of[c]),
    ensures
        worth(w, keys[c].1, s, looked(record(seen(q, l.inputs@[of[c]].var@)), "$id"@)),
{
    let i = of[c];
    let t = read_term(l, i, "$id"@, Level::Above);
    assert(gives(w, t, s, looked(record(seen(q, l.inputs@[i].var@)), "$id"@)));
}

/// A rule without `match` has a group for each choice of events: rows whose keys are the ids of
/// their events are keyed as the pages key them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keyed_by_ids(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    vars: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        members.len() == rows.len() && windows.len() == rows.len(),
        match_by(ctx.query).len() == 0 && !ctx.base.search,
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] windows[i] is None,
        // The keys are the ids of the variables that are no data table's rows, which are events.
        forall|v: Text| #[trigger]
            vars.contains(v) <==> variables(ctx.query).contains(v) && !is_table(v),
        !second(ctx.base.env, "yaral:table_rows"@),
        forall|c: int| 0 <= c < vars.len() ==> are_named(ctx, #[trigger] vars[c]),
        forall|c: int, r: int|
            0 <= c < vars.len() && 0 <= r < rows_of(ctx, vars[c]).len() ==> key(
                #[trigger] id_of(ctx, vars[c], r),
            ) != Key::Missing,
        forall|i: int, c: int|
            0 <= i < rows.len() && 0 <= c < vars.len() ==> picks_one(
                ctx,
                #[trigger] members[i],
                #[trigger] vars[c],
            ),
        forall|row: Record| (#[trigger] values(row)).len() == vars.len(),
        forall|i: int, c: int|
            0 <= i < rows.len() && 0 <= c < vars.len() ==> one(#[trigger] values(rows[i].row)[c])
                == one(looked(record(seen(asked_of(ctx, members[i]), vars[c])), "$id"@)),
    ensures
        rows_fit(ctx, windows, members, vars.len(), rows, values),
{
    let has = |i: int, c: int|
        if members[i].picks.contains_key(vars[c]) {
            id_of(ctx, vars[c], members[i].picks[vars[c]].row as int)
        } else {
            Value::Missing
        };
    assert forall|i: int, c: int| 0 <= i < rows.len() && 0 <= c < vars.len() implies one(
        #[trigger] values(rows[i].row)[c],
    ) == has(i, c) by {
        let read = |row: Record| values(row)[c];
        assert(vars.contains(vars[c]));
        assert forall|i: int| 0 <= i < rows.len() implies one(read((#[trigger] rows[i]).row))
            == one(looked(record(seen(asked_of(ctx, members[i]), vars[c])), "$id"@)) by {
            assert(one(values(rows[i].row)[c]) == one(
                looked(record(seen(asked_of(ctx, members[i]), vars[c])), "$id"@),
            ));
        }
        lemma_ids_read(ctx, members, rows, vars[c], read);
        assert(one(read(rows[i].row)) == has(i, c));
    }
    let all = variables(ctx.query);
    let env = ctx.base.env;
    assert forall|i: int, j: int| 0 <= i < rows.len() && 0 <= j < rows.len() implies (as_keys(
        #[trigger] values(rows[i].row),
    ) == as_keys(#[trigger] values(rows[j].row)) <==> key_at(ctx, windows, members, i) == key_at(
        ctx,
        windows,
        members,
        j,
    )) by {
        let (a, b) = (values(rows[i].row), values(rows[j].row));
        let (m, n) = (members[i], members[j]);
        let (x, y) = (events_picked(env, all, m), events_picked(env, all, n));
        assert(windows[i] is None && windows[j] is None);
        assert(key_at(ctx, windows, members, i) == key_at(ctx, windows, members, j) <==> x == y);
        if as_keys(a) == as_keys(b) {
            assert forall|v: Text|
                #![trigger x.dom().contains(v)]
                #![trigger y.dom().contains(v)]
                x.dom().contains(v) == y.dom().contains(v) && (x.dom().contains(v) ==> x[v]
                    == y[v]) by {
                lemma_picked(env, all, m, v);
                lemma_picked(env, all, n, v);
                if all.contains(v) && !is_table(v) {
                    assert(vars.contains(v));
                    let c = choose|c: int| 0 <= c < vars.len() && vars[c] == v;
                    lemma_key_one(a[c]);
                    lemma_key_one(b[c]);
                    assert(as_keys(a)[c] == as_keys(b)[c]);
                    assert(key(has(i, c)) == key(has(j, c)));
                    assert(picks_one(ctx, m, vars[c]) && picks_one(ctx, n, vars[c]));
                    assert(are_named(ctx, vars[c]));
                }
            }
            assert(x.dom() =~= y.dom());
            assert(x =~= y);
        }
        if x == y {
            assert forall|c: int| 0 <= c < vars.len() implies as_keys(a)[c] == as_keys(b)[c] by {
                let v = vars[c];
                assert(vars.contains(v));
                lemma_picked(env, all, m, v);
                lemma_picked(env, all, n, v);
                lemma_key_one(a[c]);
                lemma_key_one(b[c]);
                assert(has(i, c) == has(j, c));
            }
            assert(as_keys(a) =~= as_keys(b));
        }
    }
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] keyed_in(
        ctx,
        windows,
        members,
        i,
    ) by {}
}

} // verus!
