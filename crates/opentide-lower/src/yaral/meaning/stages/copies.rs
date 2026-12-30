//! Which copies an event has.
//!
//! - "With unmodified expressions, each element in the repeated field is treated individually.
//!   If an event's repeated field contains n elements, then the query is applied on n copies of
//!   the event, where each copy has one of the elements of the repeated field" (repeated fields).
//! - "If you have multiple conditions on a repeated field, then a single event copy must satisfy
//!   all of them" (the same): two reads of one repeated field are of one element.
//! - "When a rule references a repeated field nested within another ... the unnesting occurs at
//!   both levels (parent and child) simultaneously" (known issues), and the copies of
//!   `event_repeated_message` (repeated fields) give an `about` without `ip` one copy, where
//!   `about.ip` is `""`. Two repeated fields apart give every pair.
//! - "`$e.about[1].hostname`": a place, or a key, takes the list as it is and copies nothing at
//!   that field.
//! - "Expressions on repeated fields which use `any` or `all` operate on the list in
//!   `event_original`" (the same): they copy nothing ([`super::reads::Use::listed`]).
//!
//! A copy says of each repeated field that is read, by the names down to it, which element it
//! has, as the meaning of a field reads it (`fields::in_copy`): the walk here is that one, step
//! by step, and branches where `in_copy` asks the copy. A field whose list has no element has
//! no element in the copy, and reads as its zero value: "An event with no element keeps one
//! copy, in which the field has its zero value" (profile, "lists").
//!
//! `group(...)` gives each of its values to a copy of its own: "Group fields of a similar type
//! into a placeholder variable" (functions, group); a copy has one of them by the name
//! `functions::group_key` gives the call, under the variable `""`, where the meaning of a call
//! reads it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind, Part, Path, Query};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::reads::{Use, all_uses, reading_parts};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, From, Step, Typing};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::{
    dotted, elements, has_key, item, keyed, looked, own_column, root_of, rootless, start, stepped,
    steps_of, takes_list,
};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::functions::{group_key, group_values};

verus! {

/// The element that a copy has of each repeated field, by the names down to it.
pub type Copy = Map<Seq<Text>, nat>;

/// The copies that reading the steps from a value make of one copy: the walk of
/// `fields::in_copy`, which branches over the elements of a repeated field where the copy has
/// none of it yet. `before` is the dotted name still to be read in the value, `names` the names
/// of the fields down to it.
pub open spec fn along(
    copy: Copy,
    of: Typing,
    value: Value,
    before: Text,
    names: Seq<Text>,
    steps: Seq<Step>,
) -> Seq<Copy>
    decreases steps.len(),
{
    if steps.len() == 0 {
        seq![copy]
    } else {
        let (next, repeated) = stepped(of, steps[0]);
        let rest = steps.skip(1);
        match steps[0] {
            Step::Name(name) => {
                let full = dotted(before, name);
                let down = names.push(name);
                if !repeated {
                    along(copy, next, value, full, down, rest)
                } else {
                    let items = elements(looked(value, full));
                    if takes_list(rest) {
                        along(copy, next, Value::List(items), Seq::empty(), down, rest)
                    } else if copy.dom().contains(down) {
                        along(copy, next, item(items, copy[down] as int), Seq::empty(), down, rest)
                    } else if items.len() == 0 {
                        along(copy, next, Value::Missing, Seq::empty(), down, rest)
                    } else {
                        Seq::new(
                            items.len(),
                            |i: int|
                                along(
                                    copy.insert(down, i as nat),
                                    next,
                                    items[i],
                                    Seq::empty(),
                                    down,
                                    rest,
                                ),
                        ).flatten()
                    }
                }
            },
            Step::Key(key) => along(
                copy,
                next,
                keyed(looked(value, before), key),
                Seq::empty(),
                names,
                rest,
            ),
            Step::Place(at) => along(
                copy,
                next,
                item(elements(looked(value, before)), at),
                Seq::empty(),
                names,
                rest,
            ),
        }
    }
}

/// The copies that one read of a path of an event makes of one copy. A path with a key reads no
/// copy ("the map access will deterministic return the first value", expressions), nor does the
/// event's own id or time; a stage's or a data table's row has no repeated field.
pub open spec fn path_copies(from: From, event: Record, path: Path, copy: Copy) -> Seq<Copy> {
    let steps = steps_of(path);
    let under = rootless(steps);
    if from is Stage || from is Table || has_key(under) || own_column(from, steps) is Some {
        seq![copy]
    } else {
        along(
            copy,
            start(root_of(from, steps)),
            Value::Map(event),
            Seq::empty(),
            Seq::empty(),
            under,
        )
    }
}

/// The copies of an event for some reads, one after the other, from a copy that has some
/// elements already.
pub open spec fn copies_from(from: From, event: Record, read: Seq<Path>, start: Copy) -> Seq<Copy>
    decreases read.len(),
{
    if read.len() == 0 {
        seq![start]
    } else {
        copies_from(from, event, read.drop_last(), start).map_values(
            |c: Copy| path_copies(from, event, read.last(), c),
        ).flatten()
    }
}

/// The copies of an event for some reads.
pub open spec fn copies_of(from: From, event: Record, read: Seq<Path>) -> Seq<Copy> {
    copies_from(from, event, read, Map::empty())
}

/// The paths of a variable that are read on one copy.
pub open spec fn unnested_of(read: Seq<Use>, var: Text) -> Seq<Path> {
    read.filter(|u: Use| u.var == var && !u.listed && u.path is Some).map_values(
        |u: Use| u.path->Some_0,
    )
}

/// The paths that make copies of the events of a variable.
pub open spec fn unnested(query: Query, var: Text) -> Seq<Path> {
    unnested_of(all_uses(reading_parts(query)), var)
}

/// The calls of `group` in a part, in the order written.
pub open spec fn group_calls(part: Part) -> Seq<Call>
    decreases part,
{
    match part.is {
        Kind::Call(call) => if call.name@ == "group"@ {
            seq![call]
        } else {
            Seq::new(
                call.args@.len(),
                |i: int|
                    if 0 <= i < call.args@.len() {
                        match call.args@[i].value {
                            Some(v) => group_calls(v),
                            None => Seq::empty(),
                        }
                    } else {
                        Seq::empty()
                    },
            ).flatten()
        },
        Kind::Compare(a, _, b, _) => group_calls(*a) + group_calls(*b),
        Kind::In(a, _, _, _) => group_calls(*a),
        Kind::Not(of) => group_calls(*of),
        Kind::And(of) | Kind::Or(of) => Seq::new(
            of@.len(),
            |i: int|
                if 0 <= i < of@.len() {
                    group_calls(of@[i])
                } else {
                    Seq::empty()
                },
        ).flatten(),
        _ => Seq::empty(),
    }
}

/// The calls of `group` that a query reads.
pub open spec fn groups_read(query: Query) -> Seq<Call> {
    reading_parts(query).map_values(|p: Part| group_calls(p)).flatten()
}

/// The copies that some calls of `group` make of one copy: one for each value of each; one that
/// has none where a call has no value. Two calls of one key are one.
pub open spec fn group_copies(q: Asked, calls: Seq<Call>, copy: Copy) -> Seq<Copy>
    decreases calls.len(),
{
    if calls.len() == 0 {
        seq![copy]
    } else {
        group_copies(q, calls.drop_last(), copy).map_values(
            |c: Copy|
                {
                    let call = calls.last();
                    let values = group_values(q, call);
                    if c.dom().contains(group_key(call)) || values.len() == 0 {
                        seq![c]
                    } else {
                        Seq::new(values.len(), |i: int| c.insert(group_key(call), i as nat))
                    }
                },
        ).flatten()
    }
}

} // verus!
