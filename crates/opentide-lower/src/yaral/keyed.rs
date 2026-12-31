//! The keys of `match`: the lowering reads each as the pages group by it
//! (`meaning::stages::groups::key_of`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns::reads;
#[cfg(verus_keep_ghost)]
use super::expr::{covered, gives_value, lemma_still, ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, placeholder_input, read_term};
#[cfg(verus_keep_ghost)]
use super::grouped::{are_keyed, bounds, keyed_as, keyed_in, match_key};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::functions::search_ignores;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Ctx, Member, asked_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{Span, key_of, match_value, match_values};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::match_by;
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
use crate::told::{gives, worth};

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

} // verus!
