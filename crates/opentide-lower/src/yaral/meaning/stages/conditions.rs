//! `condition`: which event variables may have no event, what `#` counts, and which groups are
//! kept.
//!
//! - "Bounded conditions force the associated event variable to exist": `$var`, `#var > n` where
//!   n >= 0, `#var >= m` where m > 0. "Unbounded conditions … `!$var`, `#var >= 0`, `#var < n`,
//!   `#var <= m`" (condition syntax).
//! - "`$e1 or $e2` requires at least one instance of `$e1` or one instance of `$e2`" (`or` in the
//!   condition section), and "N OF" asks as many of its expressions (N of syntax).
//! - "Every UDM event and entity appearing in the events section must appear in the condition
//!   section (or have a placeholder assigned to it that appears in the condition section)", and a
//!   bounded placeholder bounds the event it is assigned to (condition syntax).
//! - "`#` … the number of distinct events or values that satisfy all of the conditions in the
//!   events section" (condition syntax). Whether it counts a value that only some of the events
//!   that share a placeholder have is open (`absent_shared`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Least, Line, Part, Query, Says, Sign};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::events::{Ctx, Member};
#[cfg(verus_keep_ghost)]
use super::given::holds;
#[cfg(verus_keep_ghost)]
use super::reads::{assigned_from, is_table, named, once, parts_of, table_var, variables};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::Asked;

verus! {

/// Whether `#x <sign> k` is bounded: it cannot hold where `#x` is 0.
pub open spec fn bounds_count(sign: Sign, k: int) -> bool {
    match sign {
        Sign::Gt => k >= 0,
        Sign::Ge => k > 0,
        Sign::Eq => k > 0,
        Sign::Ne => k == 0,
        _ => false,
    }
}

/// The sign with its sides exchanged.
pub open spec fn turned(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        _ => sign,
    }
}

/// Whether a name in the condition speaks of a variable: its own, a data table's, or that of a
/// placeholder assigned from it.
pub open spec fn stands_for(query: Query, name: Text, var: Text) -> bool {
    name == var || table_var(name) == var || assigned_from(query, name).contains(var)
}

/// Whether a comparison of a count bounds a variable: the count on either side, a number on the
/// other.
pub open spec fn count_forces(query: Query, a: Part, sign: Sign, b: Part, var: Text) -> bool {
    match (a.is, b.is) {
        (Kind::Count(x), Kind::Int(k)) => bounds_count(sign, k as int) && stands_for(
            query,
            x@,
            var,
        ),
        (Kind::Int(k), Kind::Count(x)) => bounds_count(turned(sign), k as int) && stands_for(
            query,
            x@,
            var,
        ),
        _ => false,
    }
}

/// How many of `len` expressions `N of` asks.
pub open spec fn asked_of_many(least: Least, len: nat) -> nat {
    match least {
        Least::Any => 1,
        Least::All => len,
        Least::Number(n) => n as nat,
        Least::Past => len + 1,
    }
}

/// Whether a part can hold only where a variable has an event.
pub open spec fn forces(query: Query, part: Part, var: Text) -> bool
    decreases part,
{
    match part.is {
        Kind::And(of) => exists|i: int| 0 <= i < of@.len() && forces(query, #[trigger] of@[i], var),
        Kind::Or(of) => of@.len() > 0 && forall|i: int|
            0 <= i < of@.len() ==> forces(query, #[trigger] of@[i], var),
        Kind::Of(least, of) => {
            // Those that hold without the variable are fewer than are asked.
            let free = Seq::new(
                of@.len(),
                |i: int|
                    if 0 <= i < of@.len() {
                        !forces(query, of@[i], var)
                    } else {
                        false
                    },
            ).filter(|free: bool| free);
            free.len() < asked_of_many(least, of@.len())
        },
        Kind::Variable(x) => stands_for(query, x@, var),
        Kind::Compare(a, sign, b, _) => count_forces(query, *a, sign, *b, var),
        _ => false,
    }
}

/// The names that a part counts or asks to be there.
pub open spec fn counted_in(part: Part) -> Seq<Text>
    decreases part,
{
    match part.is {
        Kind::Variable(x) => seq![x@],
        Kind::Count(x) => seq![x@],
        Kind::And(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    counted_in(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Or(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    counted_in(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Of(_, of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    counted_in(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Not(of) => counted_in(*of),
        Kind::Compare(a, _, b, _) => counted_in(*a) + counted_in(*b),
        _ => Seq::empty(),
    }
}

/// Whether the condition speaks of a variable.
pub open spec fn mentions(query: Query, var: Text) -> bool {
    let parts = parts_of(query.condition@);
    exists|i: int, j: int|
        0 <= i < parts.len() && 0 <= j < counted_in(parts[i]).len() && stands_for(
            query,
            #[trigger] counted_in(parts[i])[j],
            var,
        )
}

/// Whether a variable must have an event: a line of the condition forces it, or the condition
/// does not speak of it, as a search without one.
pub open spec fn required(query: Query, var: Text) -> bool {
    let parts = parts_of(query.condition@);
    (exists|i: int| 0 <= i < parts.len() && forces(query, #[trigger] parts[i], var)) || !mentions(
        query,
        var,
    )
}

/// The variables that may have no event.
pub open spec fn may_lack(query: Query) -> Set<Text> {
    variables(query).filter(|v: Text| !required(query, v)).to_set()
}

/// The different rows that a variable has among some.
pub open spec fn rows_met(members: Seq<Member>, var: Text) -> Set<nat>
    decreases members.len(),
{
    if members.len() == 0 {
        Set::empty()
    } else {
        let before = rows_met(members.drop_last(), var);
        let m = members.last();
        if m.picks.contains_key(var) {
            before.insert(m.picks[var].row)
        } else {
            before
        }
    }
}

/// The different values that a placeholder has among some rows. Where `any_has` does not say
/// that any event's value counts, only a row with every event that shares it does.
pub open spec fn values_met(
    members: Seq<Member>,
    x: Text,
    sharing: Set<Text>,
    any_has: bool,
) -> Set<Key>
    decreases members.len(),
{
    if members.len() == 0 {
        Set::empty()
    } else {
        let before = values_met(members.drop_last(), x, sharing, any_has);
        let m = members.last();
        if m.held.values.contains_key(x) && (any_has || sharing.subset_of(m.picks.dom())) {
            before.insert(key(m.held.values[x]))
        } else {
            before
        }
    }
}

/// The number that `#name` is in a group.
pub open spec fn count_of(ctx: Ctx, members: Seq<Member>, name: Text) -> nat {
    let vars = variables(ctx.query);
    if vars.contains(table_var(name)) {
        rows_met(members, table_var(name)).len()
    } else if vars.contains(name) {
        rows_met(members, name).len()
    } else {
        values_met(
            members,
            name,
            assigned_from(ctx.query, name),
            second(ctx.base.env, "yaral:absent_shared"@),
        ).len()
    }
}

/// The names that `#` may be written with: the event variables, the data tables and the
/// placeholders.
pub open spec fn countable(query: Query) -> Seq<Text> {
    let vars = variables(query).map_values(
        |v: Text|
            if is_table(v) {
                v.skip(1)
            } else {
                v
            },
    );
    let placeholders = parts_of(query.events@).map_values(|p: Part| named(p)).flatten();
    once(vars + placeholders)
}

/// The count of each of some names.
pub open spec fn counts_of(ctx: Ctx, members: Seq<Member>, names: Seq<Text>) -> Map<Text, Value>
    decreases names.len(),
{
    if names.len() == 0 {
        Map::empty()
    } else {
        counts_of(ctx, members, names.drop_last()).insert(
            names.last(),
            Value::Int(count_of(ctx, members, names.last()) as int),
        )
    }
}

/// Whether a part of the condition holds of a group. `$x` of a thing that is counted is
/// "`#x` > 0" (condition syntax); `and`, `or`, `not` and `N of` are of their parts, and every
/// other test is asked where it stands.
pub open spec fn met(q: Asked, part: Part, depth: nat) -> bool
    decreases part,
{
    match part.is {
        Kind::And(of) => forall|i: int| 0 <= i < of@.len() ==> met(q, #[trigger] of@[i], depth + 1),
        Kind::Or(of) => exists|i: int| 0 <= i < of@.len() && met(q, #[trigger] of@[i], depth + 1),
        Kind::Not(of) => !met(q, *of, depth + 1),
        // "`0 of` is always true, and more than there are parts never" (profile).
        Kind::Of(least, of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    met(q, of@[i], depth + 1)
                } else {
                    false
                },
        ).filter(|held: bool| held).len() >= asked_of_many(least, of@.len()),
        Kind::Variable(x) => if q.counts.contains_key(x@) {
            q.counts[x@] matches Value::Int(n) && n > 0
        } else {
            holds(q, part, depth)
        },
        _ => holds(q, part, depth),
    }
}

/// Whether every line of the condition holds.
pub open spec fn condition_met(q: Asked, lines: Seq<Line>) -> bool {
    forall|i: int|
        0 <= i < lines.len() ==> match (#[trigger] lines[i]).says {
            Says::Part(part) => met(q, part, 0),
            _ => true,
        }
}

} // verus!
