//! What a path reads in the event of a variable: its source, the schema's type
//! step by step, the repeated fields on the way, and the zero value of a field
//! that is not there.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{joined, read_time, second, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, place, value_at};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Path, Step as Written};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{
    Asked, From, Root, Seen, Step, Typing, root_message, schema_field, untyped,
};

verus! {

/// A step of a path as the tree writes it.
pub open spec fn step_of(written: Written) -> Step {
    match written {
        Written::Name(name) => Step::Name(name@),
        Written::Key(key) => Step::Key(key@),
        Written::Number(at) => Step::Place(at as int),
    }
}

/// The steps of a path, as the tree writes them.
pub open spec fn steps_of(path: Path) -> Seq<Step> {
    path.steps@.map_values(|written: Written| step_of(written))
}

/// The source that a first name says: `udm`, `graph` or `detection`.
pub open spec fn root_named(name: Text) -> Option<Root> {
    if name == "udm"@ {
        Some(Root::Udm)
    } else if name == "graph"@ {
        Some(Root::Graph)
    } else if name == "detection"@ {
        Some(Root::Detection)
    } else {
        None
    }
}

/// The source that the steps begin with, where they say one and have a step
/// behind it.
pub open spec fn prefix(steps: Seq<Step>) -> Option<Root> {
    if steps.len() > 1 && steps[0] is Name {
        root_named(steps[0]->Name_0)
    } else {
        None
    }
}

/// The steps behind the source's name.
pub open spec fn rootless(steps: Seq<Step>) -> Seq<Step> {
    if prefix(steps) is Some {
        steps.skip(1)
    } else {
        steps
    }
}

/// The source of a path: the one it names, else the one its variable's rows
/// come from.
pub open spec fn root_of(from: From, steps: Seq<Step>) -> Root {
    match prefix(steps) {
        Some(root) => root,
        None => if from is Graph {
            Root::Graph
        } else if from is Detections {
            Root::Detection
        } else {
            Root::Udm
        },
    }
}

/// A field of a message: its type and whether it is repeated. A time is a
/// message of `seconds` and `nanos`, whole numbers. What the schema does not
/// have has no type.
pub open spec fn field_typing(message: Text, field: Text) -> (Typing, bool) {
    if message == "google.protobuf.Timestamp"@ && (field == "seconds"@ || field == "nanos"@) {
        (Typing::Int, false)
    } else {
        match schema_field(message, field) {
            Some(found) => found,
            None => (Typing::Unknown(dotted(message, field)), false),
        }
    }
}

/// The type behind one more step, and whether that step is a repeated field. A
/// key of a message of `key` and `value` has the type of `value`; any other key
/// gives text: "Map syntax can only return a string value" (expressions).
pub open spec fn stepped(of: Typing, step: Step) -> (Typing, bool) {
    match step {
        Step::Name(name) => match of {
            Typing::Message(message) => field_typing(message, name),
            Typing::Unknown(above) => (Typing::Unknown(dotted(above, name)), false),
            _ => (Typing::Unknown(name), false),
        },
        Step::Key(_) => match of {
            Typing::Message(message) => if schema_field(message, "key"@) is Some && schema_field(
                message,
                "value"@,
            ) is Some {
                (schema_field(message, "value"@)->Some_0.0, false)
            } else {
                (Typing::Text, false)
            },
            _ => (Typing::Text, false),
        },
        Step::Place(_) => (of, false),
    }
}

/// The type behind the steps.
pub open spec fn typed_after(of: Typing, steps: Seq<Step>) -> Typing
    decreases steps.len(),
{
    if steps.len() == 0 {
        of
    } else {
        typed_after(stepped(of, steps[0]).0, steps.skip(1))
    }
}

/// Whether a step on the way is a repeated field.
pub open spec fn repeats(of: Typing, steps: Seq<Step>) -> bool
    decreases steps.len(),
{
    steps.len() > 0 && (stepped(of, steps[0]).1 || repeats(stepped(of, steps[0]).0, steps.skip(1)))
}

/// The message that a source's paths start in.
pub open spec fn start(root: Root) -> Typing {
    Typing::Message(root_message(root))
}

/// A dotted name with one more name.
pub open spec fn dotted(before: Text, name: Text) -> Text {
    if before.len() == 0 {
        name
    } else {
        before + seq!['.'] + name
    }
}

/// What a value has under a dotted name; the value itself under none.
pub open spec fn looked(of: Value, name: Text) -> Value {
    if name.len() == 0 {
        of
    } else {
        column(of, name)
    }
}

/// The elements of a repeated field: none where it has no value.
pub open spec fn elements(of: Value) -> Seq<Value> {
    if of is Missing {
        Seq::empty()
    } else {
        listed(of)
    }
}

/// The element at a place. "An out-of-bounds element returns the default
/// value" (repeated fields): here none, which reads as the zero value.
pub open spec fn item(items: Seq<Value>, at: int) -> Value {
    if 0 <= at < items.len() {
        items[at]
    } else {
        Value::Missing
    }
}

/// The first entry at or behind `from` of a list of labels whose `key` it is;
/// the length of the list where none is.
pub open spec fn labelled(items: Seq<Value>, key: Text, from: nat) -> nat
    decreases items.len() - from,
{
    if from >= items.len() {
        items.len()
    } else if column(items[from as int], "key"@) == Value::Str(key) {
        from
    } else {
        labelled(items, key, from + 1)
    }
}

/// What a key has: a map's value under it, or the `value` of the first entry of
/// a list of labels whose `key` it is. "If a label has a duplicate key ... the
/// map access will deterministic return the first value" (expressions). A
/// key is read as written (profile, "letter case").
pub open spec fn keyed(of: Value, key: Text) -> Value {
    match of {
        Value::Map(entries) => value_at(entries, key),
        Value::List(items) => {
            let at = labelled(items, key, 0);
            if at < items.len() {
                column(items[at as int], "value"@)
            } else {
                Value::Missing
            }
        },
        _ => Value::Missing,
    }
}

/// Whether the next step takes the elements of a repeated field as one list: a
/// place or a key.
pub open spec fn takes_list(steps: Seq<Step>) -> bool {
    steps.len() > 0 && (steps[0] is Place || steps[0] is Key)
}

/// Every value that the steps lead to from a value, through each element of
/// each repeated field: the list of the original event, which `any` and `all`
/// test ("Expressions on repeated fields which use `any` or `all` operate on the
/// list in `event_original`", repeated fields). A field with no value gives `missing`, and a repeated
/// field with no element gives nothing. `before` is the dotted name that is
/// still to be read in the value.
pub open spec fn reached(of: Typing, value: Value, before: Text, steps: Seq<Step>) -> Seq<Value>
    decreases steps.len(),
{
    if steps.len() == 0 {
        seq![looked(value, before)]
    } else {
        let (next, repeated) = stepped(of, steps[0]);
        let rest = steps.skip(1);
        match steps[0] {
            Step::Name(name) => {
                let full = dotted(before, name);
                if !repeated {
                    reached(next, value, full, rest)
                } else {
                    let items = elements(looked(value, full));
                    if rest.len() == 0 {
                        items
                    } else if takes_list(rest) {
                        reached(next, Value::List(items), Seq::empty(), rest)
                    } else {
                        Seq::new(
                            items.len(),
                            |i: int| reached(next, items[i], Seq::empty(), rest),
                        ).flatten()
                    }
                }
            },
            Step::Key(key) => reached(next, keyed(looked(value, before), key), Seq::empty(), rest),
            Step::Place(at) => reached(
                next,
                item(elements(looked(value, before)), at),
                Seq::empty(),
                rest,
            ),
        }
    }
}

/// What one copy of the event has at the steps: "a repeated field gives one
/// copy of the event for each element" (profile, "lists"), and `copy` says which
/// element this one has, by the names down to the field. A field with no element
/// there gives `missing`, so its zero value: "An event with no element keeps one
/// copy, in which the field has its zero value" (the same).
pub open spec fn in_copy(
    copy: Map<Seq<Text>, nat>,
    of: Typing,
    value: Value,
    before: Text,
    names: Seq<Text>,
    steps: Seq<Step>,
) -> Value
    decreases steps.len(),
{
    if steps.len() == 0 {
        looked(value, before)
    } else {
        let (next, repeated) = stepped(of, steps[0]);
        let rest = steps.skip(1);
        match steps[0] {
            Step::Name(name) => {
                let full = dotted(before, name);
                let down = names.push(name);
                if !repeated {
                    in_copy(copy, next, value, full, down, rest)
                } else {
                    let items = elements(looked(value, full));
                    let found = if takes_list(rest) {
                        Value::List(items)
                    } else if rest.len() == 0 || copy.dom().contains(down) {
                        if copy.dom().contains(down) {
                            item(items, copy[down] as int)
                        } else {
                            Value::Missing
                        }
                    } else {
                        Value::Missing
                    };
                    in_copy(copy, next, found, Seq::empty(), down, rest)
                }
            },
            Step::Key(key) => in_copy(
                copy,
                next,
                keyed(looked(value, before), key),
                Seq::empty(),
                names,
                rest,
            ),
            Step::Place(at) => in_copy(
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

/// The value that a field of a type has where the event has none: "An absent
/// field reads as the zero value of its type: \"\" for text, 0 for a number,
/// false for a boolean, and the value numbered 0 of an enum. An entity's type is
/// the one enum whose page lists no such value: an absent one stays missing"
/// (profile, "missing"). The value numbered 0 is the list's first where that is
/// an `UNSPECIFIED` or `UNKNOWN` one. The zero value of a field that the
/// catalogue does not have is open, for each such field by itself ([`open_zero`]).
pub open spec fn zero(q: Asked, of: Typing) -> Value {
    match of {
        Typing::Text => Value::Str(Seq::empty()),
        Typing::Int => Value::Int(0),
        Typing::Real => Value::Real(0),
        Typing::Bool => Value::Bool(false),
        Typing::Enum(names) => if names.len() > 0 && unspecified(names[0]) {
            Value::Str(names[0])
        } else {
            Value::Missing
        },
        Typing::Message(_) => Value::Missing,
        Typing::Unknown(name) => (q.env.opened)(open_zero(name)).value,
    }
}

/// The open value that is the zero value of a field without a type.
pub open spec fn open_zero(name: Text) -> Text {
    "yaral:uncatalogued_type:"@ + name
}

/// Whether an enum's name is one of no value: it has `UNSPECIFIED` or `UNKNOWN`
/// in it.
pub open spec fn unspecified(name: Text) -> bool {
    opentide_semantics::text::contains(name, "UNSPECIFIED"@) || opentide_semantics::text::contains(
        name,
        "UNKNOWN"@,
    )
}

/// A value, or the zero value of its type where there is none.
pub open spec fn or_zero(q: Asked, of: Typing, value: Value) -> Value {
    if value is Missing {
        zero(q, of)
    } else {
        value
    }
}

/// The names of the steps, dotted: a column of a stage.
pub open spec fn named(steps: Seq<Step>) -> Text {
    joined(
        steps.map_values(
            |step: Step|
                match step {
                    Step::Name(name) => name,
                    Step::Key(key) => key,
                    Step::Place(_) => Seq::empty(),
                },
        ),
        seq!['.'],
    )
}

/// The event of a variable; of none, an empty one that is not there.
pub open spec fn seen(q: Asked, variable: Text) -> Seen {
    if q.of.dom().contains(variable) {
        q.of[variable]
    } else {
        Seen { from: From::Events, event: Seq::empty(), there: false, copy: Map::empty() }
    }
}

/// The record that paths are read in. "Any reference to fields on the event
/// variable yields a zero value" where there is no event (condition).
pub open spec fn record(of: Seen) -> Value {
    if of.there {
        Value::Map(of.event)
    } else {
        Value::Missing
    }
}

/// The type of a path of a variable. A stage's column has none here, by its own names.
pub open spec fn path_type(q: Asked, path: Path) -> Typing {
    let from = seen(q, path.of@).from;
    if from is Stage {
        untyped()
    } else {
        let steps = steps_of(path);
        typed_after(start(root_of(from, steps)), rootless(steps))
    }
}

/// The column of the source that a path is, where it is the event's own id or
/// time: `metadata.id` is `$id`, and `metadata.event_timestamp` is `$time`
/// (profile, "fields" and "time").
pub open spec fn own_column(from: From, steps: Seq<Step>) -> Option<Text> {
    let under = rootless(steps);
    if from is Events && root_of(from, steps) is Udm && under.len() == 2 && under[0] == Step::Name(
        "metadata"@,
    ) {
        if under[1] == Step::Name("id"@) {
            Some("$id"@)
        } else if under[1] == Step::Name("event_timestamp"@) {
            Some("$time"@)
        } else {
            None
        }
    } else {
        None
    }
}

/// The whole seconds of a time: "`timestamp.seconds` is a number of seconds"
/// (profile, "conversion"). Of a time that says none they are 0, the zero value of a number.
pub open spec fn seconds_of(time: Value) -> Value {
    match time {
        Value::Time(at) => Value::Int(at / second()),
        Value::Str(text) => match read_time(text) {
            Some(at) => Value::Int(at / second()),
            None => Value::Int(0),
        },
        Value::Map(entries) => match value_at(entries, "seconds"@) {
            Value::Missing => Value::Int(0),
            found => found,
        },
        _ => Value::Int(0),
    }
}

/// The first of several values that is there.
pub open spec fn first_there(values: Seq<Value>) -> Value
    decreases values.len(),
{
    if values.len() == 0 {
        Value::Missing
    } else if !(values[0] is Missing) {
        values[0]
    } else {
        first_there(values.skip(1))
    }
}

/// Whether a step is a key.
pub open spec fn has_key(steps: Seq<Step>) -> bool {
    exists|i: int| 0 <= i < steps.len() && (#[trigger] steps[i]) is Key
}

/// What the steps of a source's path read in one copy of an event. A key does
/// not unnest: it gives the first value there is among all the places it can
/// mean. A key gives text, so what is no text is none.
pub open spec fn read_at(q: Asked, of: Seen, root: Root, under: Seq<Step>) -> Value {
    let typed = typed_after(start(root), under);
    if has_key(under) {
        let found = first_there(reached(start(root), record(of), Seq::empty(), under));
        if under.last() is Key && typed is Text && !(found is Str) {
            zero(q, typed)
        } else {
            or_zero(q, typed, found)
        }
    } else {
        or_zero(
            q,
            typed,
            in_copy(of.copy, start(root), record(of), Seq::empty(), Seq::empty(), under),
        )
    }
}

/// What a path reads where no test says `any` or `all`: on one copy of the
/// event. A stage's column is named by the path's names. The `seconds` of a
/// time are those of the time: of the event's own time always, of another where
/// the event has no column of that name.
pub open spec fn field_value(q: Asked, path: Path) -> Value {
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    if of.from is Stage {
        if of.there && place(of.event, named(steps)) < 0 {
            // A column that the stage does not have: the module's box, told
            // the column's name.
            (q.said)("yaral.stage_field"@, seq![Value::Str(named(steps))])
        } else {
            looked(record(of), named(steps))
        }
    } else {
        let root = root_of(of.from, steps);
        let under = rootless(steps);
        match own_column(of.from, steps) {
            Some(name) => or_zero(q, typed_after(start(root), under), looked(record(of), name)),
            None => if asks_seconds(root, under) {
                match own_column(of.from, steps.drop_last()) {
                    // The event's own time, whatever else the event has.
                    Some(name) => seconds_of(looked(record(of), name)),
                    None => {
                        let raw = in_copy(
                            of.copy,
                            start(root),
                            record(of),
                            Seq::empty(),
                            Seq::empty(),
                            under,
                        );
                        if !(raw is Missing) {
                            raw
                        } else {
                            seconds_of(read_at(q, of, root, under.drop_last()))
                        }
                    },
                }
            } else {
                read_at(q, of, root, under)
            },
        }
    }
}

/// Whether the steps of a source's path ask for the whole seconds of a time.
pub open spec fn asks_seconds(root: Root, under: Seq<Step>) -> bool {
    under.len() > 1 && under.last() == Step::Name("seconds"@) && typed_after(
        start(root),
        under.drop_last(),
    ) == Typing::Message("google.protobuf.Timestamp"@)
}

/// The list that the steps of a source's path have in the original event. Where
/// an element lacks a field below it, the list has that field's zero value. The
/// `seconds` of a time are those of each time, as [`field_value`] reads them of
/// one.
pub open spec fn list_at(q: Asked, of: Seen, root: Root, under: Seq<Step>) -> Seq<Value> {
    let typed = typed_after(start(root), under);
    let found = reached(start(root), record(of), Seq::empty(), under);
    if asks_seconds(root, under) {
        let times = reached(start(root), record(of), Seq::empty(), under.drop_last());
        Seq::new(
            found.len(),
            |i: int|
                listed(
                    if !(found[i] is Missing) {
                        found[i]
                    } else {
                        seconds_of(times[i])
                    },
                ),
        ).flatten()
    } else {
        Seq::new(found.len(), |i: int| listed(or_zero(q, typed, found[i]))).flatten()
    }
}

/// The list that a path has in the original event, which `any`, `all` and the
/// functions of arrays take: "Expressions on repeated fields which use any or
/// all operate on the list in event_original" (repeated fields), not on a copy.
pub open spec fn whole(q: Asked, path: Path) -> Seq<Value> {
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    if of.from is Stage {
        elements(looked(record(of), named(steps)))
    } else {
        list_at(q, of, root_of(of.from, steps), rootless(steps))
    }
}

/// Whether a path goes through a repeated field, so that a function of arrays
/// takes its whole list.
pub open spec fn is_list(q: Asked, path: Path) -> bool {
    let steps = steps_of(path);
    repeats(start(root_of(seen(q, path.of@).from, steps)), rootless(steps))
}

/// The fields that a grouped field of a search stands for, as the search syntax
/// reference lists them ("Search grouped fields"); `None` for another name.
pub open spec fn grouped_names(name: Text) -> Option<Seq<Text>> {
    if name == "domain"@ {
        Some(
            seq![
                "about.administrative_domain"@,
                "about.asset.network_domain"@,
                "network.dns.questions.name"@,
                "network.dns_domain"@,
                "principal.administrative_domain"@,
                "principal.asset.network_domain"@,
                "target.administrative_domain"@,
                "target.asset.hostname"@,
                "target.asset.network_domain"@,
                "target.hostname"@,
            ],
        )
    } else if name == "email"@ {
        Some(
            seq![
                "intermediary.user.email_addresses"@,
                "network.email.from"@,
                "network.email.to"@,
                "principal.user.email_addresses"@,
                "security_result.about.user.email_addresses"@,
                "target.user.email_addresses"@,
            ],
        )
    } else if name == "file_path"@ {
        Some(
            seq![
                "principal.file.full_path"@,
                "principal.process.file.full_path"@,
                "principal.process.parent_process.file.full_path"@,
                "target.file.full_path"@,
                "target.process.file.full_path"@,
                "target.process.parent_process.file.full_path"@,
            ],
        )
    } else if name == "hash"@ {
        Some(
            seq![
                "about.file.md5"@,
                "about.file.sha1"@,
                "about.file.sha256"@,
                "principal.process.file.md5"@,
                "principal.process.file.sha1"@,
                "principal.process.file.sha256"@,
                "security_result.about.file.sha256"@,
                "target.file.md5"@,
                "target.file.sha1"@,
                "target.file.sha256"@,
                "target.process.file.md5"@,
                "target.process.file.sha1"@,
                "target.process.file.sha256"@,
            ],
        )
    } else if name == "hostname"@ {
        Some(
            seq![
                "intermediary.hostname"@,
                "observer.hostname"@,
                "principal.asset.hostname"@,
                "principal.hostname"@,
                "src.asset.hostname"@,
                "src.hostname"@,
                "target.asset.hostname"@,
                "target.hostname"@,
            ],
        )
    } else if name == "ip"@ {
        Some(
            seq![
                "intermediary.ip"@,
                "observer.ip"@,
                "principal.artifact.ip"@,
                "principal.asset.ip"@,
                "principal.ip"@,
                "src.artifact.ip"@,
                "src.asset.ip"@,
                "src.ip"@,
                "target.artifact.ip"@,
                "target.asset.ip"@,
                "target.ip"@,
            ],
        )
    } else if name == "namespace"@ {
        Some(seq!["principal.namespace"@, "src.namespace"@, "target.namespace"@])
    } else if name == "process_id"@ {
        Some(
            seq![
                "principal.process.parent_process.pid"@,
                "principal.process.parent_process.product_specific_process_id"@,
                "principal.process.pid"@,
                "principal.process.product_specific_process_id"@,
                "target.process.parent_process.pid"@,
                "target.process.parent_process.product_specific_process_id"@,
                "target.process.pid"@,
                "target.process.product_specific_process_id"@,
            ],
        )
    } else if name == "user"@ {
        Some(
            seq![
                "about.user.userid"@,
                "observer.user.userid"@,
                "principal.user.user_display_name"@,
                "principal.user.userid"@,
                "principal.user.windows_sid"@,
                "src.user.userid"@,
                "target.user.user_display_name"@,
                "target.user.userid"@,
                "target.user.windows_sid"@,
            ],
        )
    } else {
        None
    }
}

/// A dotted name as steps.
pub open spec fn name_steps(name: Text) -> Seq<Step> {
    split(name, seq!['.']).map_values(|part: Text| Step::Name(part))
}

/// The list of one field of a grouped field of a search, whose fields stand
/// without a variable.
pub open spec fn grouped_list(q: Asked, name: Text) -> Seq<Value> {
    list_at(q, seen(q, Seq::empty()), Root::Udm, name_steps(name))
}

/// What a data table's column is in the row that is looked at.
pub open spec fn column_value(q: Asked, table: Text, name: Text) -> Value {
    looked(record(seen(q, seq!['%'] + table)), name)
}

/// What a path is known by where `match` names it: its variable and its steps
/// behind the source's name.
pub open spec fn field_key(path: Path) -> (Text, Seq<Step>) {
    (path.of@, rootless(steps_of(path)))
}

} // verus!
