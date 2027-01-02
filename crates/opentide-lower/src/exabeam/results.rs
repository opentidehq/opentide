//! What the statements of an Exabeam search give, clause by clause, apart from their
//! lowering: the answers of the profile (`data/catalogs/exabeam/mir/profile.toml`) as
//! definitions. What a filter finds is `meaning`'s.
//!
//! A result is rows, and what a query can say of them: the names that it can read. A
//! statement takes the rows of the one before it and says which rows may come of them:
//! where Exabeam picks, as for the ten rows of a `LIMIT` that ties, or the order of
//! groups, each way is one. Where no page gives a form a meaning, Exabeam alone can say
//! them ([`is_boxed`]): `unread` lists those forms.
//!
//! A row may hold columns that no query can name and no result shows ([`hidden`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_exabeam::reading::Part;
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{
    Each, Function, Limited, Selected, Shows, Stage, Stages, Statement,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{mean, total};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Tuple, as_map, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{extreme, group_of, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, with_ints};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{reply, said_of_all, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::operand;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks as Matches, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, listed, one, own};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Dir, OnFailure, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::Holds;
#[cfg(verus_keep_ghost)]
use super::later::reads_later;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Named, before_name, body, field_among, field_of, field_of_event, holds, last_named,
    looks_in, lower, open_name, pattern_of, source_at, starts, unsaid_value, value_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, second};

verus! {

// ---- What there is
/// A row of a result.
pub ghost struct Row {
    /// Its columns.
    pub row: Record,
    /// What the last `ORDER-BY` sorts it by, a value for each of its fields.
    pub place: Seq<Value>,
}

/// What a query can say of the rows at hand.
pub ghost struct Known {
    /// The names that a statement gave their columns, in lower case, the last one of a
    /// name counting.
    pub shown: Seq<(Text, Named)>,
    /// Whether they have only the columns that a `SELECT` lists.
    pub closed: bool,
    /// The names of the rows that this `SELECT` read, where the rows have those too, for
    /// a later stage: under [`before_name`].
    pub before: Option<Seq<(Text, Named)>>,
    /// The direction of each field of the `ORDER-BY` that sorts them: whether it says
    /// `DESC`, where it says one.
    pub sorted: Option<Seq<Option<bool>>>,
    /// The name that `AS` gives the result.
    pub called: Option<Text>,
}

/// What a search is asked of.
pub ghost struct Setting {
    /// What Exabeam does where its pages do not say, and what the context tables hold.
    pub env: Env,
    /// The text of the query.
    pub query: Text,
    /// The events, which a search starts from.
    pub events: Seq<Row>,
    /// The field of the `FOREACH` around it, and its value there.
    pub each: Option<(Text, Value)>,
}

/// What is known of the events: they have the fields that events have.
pub open spec fn as_events() -> Known {
    Known { shown: Seq::empty(), closed: false, before: None, sorted: None, called: None }
}

/// What a filter, or a clause that reads fields, is asked of.
pub open spec fn asked(s: Setting, k: Known, row: Record) -> Asked {
    Asked {
        env: s.env,
        query: s.query,
        row,
        each: s.each,
        shown: k.shown,
        closed: k.closed,
        before: k.before,
    }
}

/// Whether the second of two is so, of what the profile leaves open.
pub open spec fn picks_second(e: Env, name: Text) -> bool {
    second(e, open_name(name))
}

/// Whether no query can name a column and no result shows it. An event has four of
/// that kind, which are its own: its time, its arrival, its identity and its source. What
/// a `SELECT` left out can be named in a later stage ([`is_before`]).
pub open spec fn hidden(name: Text) -> bool {
    own(name) && name != "$time"@ && name != "$arrived"@ && name != "$id"@ && name != "$source"@
        && !is_before(name)
}

/// Whether a column has what a `SELECT` read and does not show ([`before_name`]).
pub open spec fn is_before(name: Text) -> bool {
    starts(name, "$before"@)
}

/// Whether a row has what the one that it is made of has in each field that a stage
/// behind it reads and that its own columns (`left`) do not name. `had` says how that one
/// names its columns.
pub open spec fn has_before(
    after: Record,
    before: Record,
    had: Known,
    left: Known,
    later: Seq<Stage>,
) -> bool {
    forall|name: Text| #[trigger]
        reads_later(later, name) && last_named(left.shown, lower(name)) is None ==> {
            let of = field_among(had.shown, name);
            has(after, before_name(of.name), one(column(Value::Map(before), of.name)))
        }
}

/// Whether a column of a row has this value. One value in a list is that value.
pub open spec fn has(row: Record, name: Text, v: Value) -> bool {
    one(column(Value::Map(row), name)) == v
}

/// Whether two rows have the same under a name.
pub open spec fn same_at(a: Record, b: Record, name: Text) -> bool {
    &&& as_map(a).contains_key(name) == as_map(b).contains_key(name)
    &&& as_map(a).contains_key(name) ==> as_map(a)[name] == as_map(b)[name]
}

// ---- FROM
/// Whether a statement reads the result just before it: it has no `FROM`, or one with
/// the name that `AS` gave that result. "Any other FROM: no page describes it."
pub open spec fn reads_before(of: Statement, k: Known) -> bool {
    match (of.from, k.called) {
        (None, _) => true,
        (Some((name, _)), Some(called)) => lower(name@) == lower(called),
        _ => false,
    }
}

// ---- The columns of a SELECT
/// The columns that a statement shows: those of its `SELECT`, or, where it only groups,
/// the fields it groups by: "outputs a row for each value".
pub open spec fn listed_columns(of: Statement) -> Option<Seq<Selected>> {
    match (of.select, of.group) {
        (Some(select), _) => Some(select.columns@),
        (None, Some((keys, _))) => Some(
            keys@.map_values(|key: String| Selected { shows: Shows::Field(key), alias: None }),
        ),
        (None, None) => None,
    }
}

/// Whether a column is a function of a group's rows, or an extraction: one that has no
/// name of its own.
pub open spec fn is_made(of: Selected) -> bool {
    of.shows is Aggregate || of.shows is Extract
}

/// How many of some columns have no name: made, with no `AS`.
pub open spec fn nameless(of: Seq<Selected>) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        nameless(of.drop_last()) + if is_made(of.last()) && of.last().alias is None {
            1nat
        } else {
            0
        }
    }
}

/// What a column of the result is called: what `AS` says; a field its own name; and a
/// function of rows, where it is the only column without a name, `f0_`: "count columns
/// default to a heading of `f0_`". `None` where no page says.
pub open spec fn name_of(q: Asked, columns: Seq<Selected>, i: int) -> Option<Text> {
    match (columns[i].alias, columns[i].shows) {
        (Some(alias), _) => Some(alias@),
        (None, Shows::Field(written)) => {
            let of = field_of(q, written@);
            // A field that is one of an event's own four goes by the name it is read by.
            Some(
                if starts(of.name, "$"@) {
                    written@
                } else {
                    of.name
                },
            )
        },
        (None, Shows::Aggregate(..)) if nameless(columns) == 1 => Some("f0_"@),
        _ => None,
    }
}

/// The field that a column is, in any case, where it is one.
pub open spec fn field_at(q: Asked, of: Selected) -> Option<Text> {
    match of.shows {
        Shows::Field(written) => Some(lower(field_of(q, written@).name)),
        _ => None,
    }
}

/// Whether two columns have one name.
pub open spec fn name_twice(q: Asked, columns: Seq<Selected>, i: int, j: int) -> bool {
    name_of(q, columns, i) matches Some(a) && name_of(q, columns, j) matches Some(b) && lower(a)
        == lower(b)
}

/// Whether two columns that are not one field have one name, which no row can hold.
pub open spec fn clash(q: Asked, columns: Seq<Selected>) -> bool {
    exists|i: int, j: int|
        0 <= i < j < columns.len() && #[trigger] name_twice(q, columns, i, j) && !(field_at(
            q,
            columns[i],
        ) is Some && field_at(q, columns[i]) == field_at(q, columns[j]))
}

// ---- RGX_EXTRACT
/// How many groups a pattern captures, as the crate `regex_syntax` tells.
pub uninterp spec fn group_count(pattern: Text) -> nat;

/// The pattern of an extraction, as RE2 is given it, and whether it ignores case:
/// where it begins with `(?i)`.
pub open spec fn extracting(q: Asked, written: Text) -> Option<(Text, Case)> {
    match pattern_of(q, body(written)) {
        Some(pattern) => Some(
            if starts(pattern, "(?i)"@) {
                (pattern.skip(4), Case::Simple)
            } else {
                (pattern, Case::Exact)
            },
        ),
        None => None,
    }
}

/// Whether RE2 can be given what a string may hold, and each captures one group at
/// most, as RGX_EXTRACT asks.
pub open spec fn extracts(written: Text) -> bool {
    let of = body(written);
    let two = opentide_semantics::text::contains(of, r"\\"@) && !super::meaning::refused(of);
    let first = super::meaning::unescaped(of);
    &&& !super::meaning::refused(first) || two
    &&& !super::meaning::refused(first) ==> group_count(first) <= 1
    &&& two ==> group_count(of) <= 1
}

/// What an extraction takes from a text: the first match, whole, or what its group
/// captures there: "no page says whether RGX_EXTRACT takes the whole match or the capture
/// group". Nothing where nothing matches, or where the match has no such group.
pub open spec fn taken_from(q: Asked, pattern: Text, case: Case, s: Text) -> Value {
    let group = if group_count(pattern) > 0 && picks_second(q.env, "extract_group"@) {
        1nat
    } else {
        0
    };
    match regex_matches(Dialect::Re2, pattern, Seq::empty(), case, Matches::First, s) {
        Some(found) if found.len() > 0 => match group_of(found[0], CaptureGroup::Number(group)) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// What an extraction gives: of a field's text, of each of a list's, or, with no field,
/// of the raw log, which the fields of an event need not have: only Exabeam can say.
pub open spec fn extracted(q: Asked, field: Option<String>, written: Text) -> Value {
    match field {
        None => one(
            answer(
                q.env,
                "RGX_EXTRACT"@,
                seq![Value::Map(visible(q.row)), Value::Str(body(written))],
            ),
        ),
        Some(field) => {
            let v = value_of(q, field_of(q, field@));
            match extracting(q, written) {
                Some((pattern, case)) => of_each(
                    v,
                    |v: Value|
                        match as_text(v) {
                            Some(s) => taken_from(q, pattern, case, s),
                            None => Value::Missing,
                        },
                ),
                None => Value::Missing,
            }
        },
    }
}

/// What a function of a text gives of a value: of each of a list's, those that give
/// something in one list.
pub open spec fn of_each(v: Value, f: spec_fn(Value) -> Value) -> Value {
    match one(v) {
        Value::List(items) => one(
            Value::List(present(items.map_values(|v: Value| listed(f(v))).flatten())),
        ),
        v => one(f(v)),
    }
}

/// Whether a row is another with the columns that RGX_EXTRACT adds.
pub open spec fn with_extracted(q: Asked, columns: Seq<Selected>, after: Record) -> bool {
    &&& forall|i: int|
        0 <= i < columns.len() ==> ((#[trigger] columns[i]).shows matches Shows::Extract(
            field,
            written,
        ) ==> (columns[i].alias matches Some(alias) ==> has(
            after,
            alias@,
            beside_star(q, columns, alias@, extracted(q, field, written@)),
        )))
    &&& forall|name: Text|
        !hidden(name) && !is_extracted(columns, name) ==> #[trigger] same_at(after, q.row, name)
}

/// Whether a `SELECT` shows every column of the rows that it reads.
pub open spec fn shows_all(columns: Seq<Selected>) -> bool {
    exists|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).shows is Star
}

/// Whether the rows at hand have a column of this name.
pub open spec fn is_there(q: Asked, name: Text) -> bool {
    field_of(q, name).holds != Holds::Unknown || last_named(q.shown, lower(name)) is Some
}

/// What a column that `AS` names has where `*` shows one of that name too: what it is
/// itself, or what the row had, where it had something. "`SELECT *, a AS b` has two
/// columns b where the event has one: no page says whose value stays."
pub open spec fn beside_star(q: Asked, columns: Seq<Selected>, name: Text, own: Value) -> Value {
    if shows_all(columns) {
        kept_beside(q, name, own)
    } else {
        own
    }
}

/// The same where `*` stands beside it.
pub open spec fn kept_beside(q: Asked, name: Text, own: Value) -> Value {
    if picks_second(q.env, "alias_beside_star"@) && !(read_there(q, name) is Missing) {
        read_there(q, name)
    } else {
        own
    }
}

/// Whether an extraction has this name.
pub open spec fn is_extracted(columns: Seq<Selected>, name: Text) -> bool {
    exists|i: int|
        0 <= i < columns.len() && (#[trigger] columns[i]).shows is Extract && (
        columns[i].alias matches Some(alias) && alias@ == name)
}

/// The names of the extractions, which the filter and the clauses after it can read.
pub open spec fn extracted_names(columns: Seq<Selected>) -> Seq<(Text, Named)>
    decreases columns.len(),
{
    if columns.len() == 0 {
        Seq::empty()
    } else {
        let before = extracted_names(columns.drop_last());
        match (columns.last().shows, columns.last().alias) {
            (Shows::Extract(..), Some(alias)) => before.push(
                (
                    lower(alias@),
                    Named { name: alias@, holds: Holds::Text, unsaid: None, other: None },
                ),
            ),
            _ => before,
        }
    }
}

/// What a query can read of the rows with them.
pub open spec fn with_names(k: Known, columns: Seq<Selected>) -> Known {
    Known { shown: k.shown + extracted_names(columns), ..k }
}

// ---- WHERE
/// The other names that `AS` gives, which the filter of the same statement may not
/// know: "no page says whether a WHERE may read a name that AS gives in the same
/// statement, other than of RGX_EXTRACT". Read, the name of a field is that field; not
/// read, it is what the row has under it. Of the name of a function of rows, or of a field
/// that is open itself, no page says what such a read gives. A name that is a field of the rows is
/// that field.
pub open spec fn early_names(k: Known, columns: Seq<Selected>) -> Seq<(Text, Named)>
    decreases columns.len(),
{
    if columns.len() == 0 {
        Seq::empty()
    } else {
        let before = early_names(k, columns.drop_last());
        match (columns.last().shows, columns.last().alias) {
            (Shows::Extract(..), _) => before,
            (_, Some(alias)) if last_named(k.shown, lower(alias@)) is None && field_of_event(
                alias@,
            ).holds is Unknown => before.push((lower(alias@), early_name(k, columns.last()))),
            _ => before,
        }
    }
}

/// What such a name is of a column that `AS` names.
pub open spec fn early_name(k: Known, of: Selected) -> Named {
    let alias = of.alias->0@;
    let from = match of.shows {
        Shows::Field(written) => Some(field_of(asked_names(k), written@)),
        _ => None,
    };
    match from {
        Some(from) if from.unsaid is None && from.other is None => Named {
            other: Some((open_name("alias_in_where"@), alias)),
            ..from
        },
        _ => Named { unsaid: Some(lower(alias)), ..field_of_event(alias) },
    }
}

/// Whether every filter of a statement finds a row.
pub open spec fn passes(q: Asked, filters: Seq<(Part, ByteSpan)>) -> bool {
    forall|i: int| 0 <= i < filters.len() ==> holds(q, (#[trigger] filters[i]).0, 0)
}

/// The rows that the filters find.
pub open spec fn filtered(s: Setting, k: Known, of: Statement, rows: Seq<Row>) -> Seq<Row> {
    let k = match listed_columns(of) {
        Some(columns) => Known { shown: k.shown + early_names(k, columns), ..k },
        None => k,
    };
    rows.filter(|one: Row| passes(asked(s, k, one.row), of.filters@))
}

// ---- Groups
/// Whether a statement groups its rows: by `GROUP-BY`, or by a function of them.
pub open spec fn groups(of: Statement) -> bool {
    of.group is Some || (of.select matches Some(select) && exists|i: int|
        0 <= i < select.columns@.len() && (#[trigger] select.columns@[i]).shows is Aggregate)
}

/// The fields that a statement groups by.
pub open spec fn group_fields(of: Statement) -> Seq<String> {
    match of.group {
        Some((keys, _)) => keys@,
        None => Seq::empty(),
    }
}

/// Whether a column of the result is one that the statement groups by.
pub open spec fn is_key(q: Asked, fields: Seq<String>, of: Named) -> bool {
    exists|j: int|
        0 <= j < fields.len() && lower(#[trigger] field_of(q, fields[j]@).name) == lower(of.name)
}

/// Whether a grouping statement is one that has a meaning: it shows fields that it
/// groups by, extractions that it groups by, and functions of its rows; no function has
/// the name of a field it groups by; and what is DISTINCT shows every such field, as it
/// is then of itself.
pub open spec fn groups_plainly(q: Asked, of: Statement, columns: Seq<Selected>) -> bool {
    let fields = group_fields(of);
    &&& forall|i: int|
        0 <= i < columns.len() ==> match (#[trigger] columns[i]).shows {
            Shows::Star => false,
            Shows::Field(written) => is_key(q, fields, field_of(q, written@)),
            Shows::Extract(..) => columns[i].alias matches Some(alias) && is_key(
                q,
                fields,
                field_of(q, alias@),
            ),
            Shows::Aggregate(..) => name_of(q, columns, i) matches Some(name) ==> !exists|j: int|
                0 <= j < fields.len() && lower((#[trigger] field_of(q, fields[j]@)).name) == lower(
                    name,
                ),
        }
    &&& (of.select matches Some(select) && select.distinct) ==> forall|j: int|
        0 <= j < fields.len() ==> shows_key(q, columns, #[trigger] field_of(q, fields[j]@))
}

/// Whether some column shows a field.
pub open spec fn shows_key(q: Asked, columns: Seq<Selected>, key: Named) -> bool {
    exists|i: int|
        0 <= i < columns.len() && match (#[trigger] columns[i]).shows {
            Shows::Field(written) => lower(field_of(q, written@).name) == lower(key.name),
            Shows::Extract(..) => columns[i].alias matches Some(alias) && lower(alias@) == lower(
                key.name,
            ),
            _ => false,
        }
}

/// What a row is grouped by, of a field: its value, or its text in lower case: "no page
/// says whether GROUP-BY and DISTINCT put values that differ in case together".
pub open spec fn grouping(q: Asked, of: Named) -> Value {
    let v = value_of(q, of);
    if (of.holds is Text || of.holds is Unknown || of.holds is List) && picks_second(
        q.env,
        "group_case"@,
    ) {
        of_each(
            v,
            |v: Value|
                match as_text(v) {
                    Some(s) => Value::Str(unicode_lower(s, false)),
                    None => Value::Missing,
                },
        )
    } else {
        v
    }
}

/// Whether a key's value is one that a row has: its own, or, where the statement groups
/// by a list, one of its elements: "no page says whether [it] looks at its elements or
/// at the list".
pub open spec fn is_of(q: Asked, lists: bool, of: Named, v: Value) -> bool {
    let own = grouping(q, of);
    if lists && !picks_second(q.env, "group_lists"@) && own is List {
        if own->List_0.len() == 0 {
            v is Missing
        } else {
            exists|n: int| 0 <= n < own->List_0.len() && one(#[trigger] own->List_0[n]) == v
        }
    } else {
        own == v
    }
}

/// Whether one of some fields holds several values.
pub open spec fn has_list(keys: Seq<Named>) -> bool {
    exists|j: int| 0 <= j < keys.len() && (#[trigger] keys[j]).holds is List
}

/// Whether a row is of the group with this key. The guide's result of a GROUP-BY has a
/// row for the events without the field. Of a DISTINCT (`once`), a row without the value
/// of a field may be in none: "no page says whether [it] shows events without the key".
pub open spec fn is_in_group(
    s: Setting,
    k: Known,
    once: bool,
    row: Record,
    keys: Seq<Named>,
    of: Seq<Value>,
) -> bool {
    let lists = has_list(keys);
    &&& of.len() == keys.len()
    &&& forall|j: int|
        0 <= j < keys.len() ==> is_of(asked(s, k, row), lists, keys[j], #[trigger] of[j])
    &&& once && picks_second(s.env, "distinct_missing"@) ==> forall|j: int|
        0 <= j < of.len() ==> !((#[trigger] of[j]) is Missing)
}

/// Whether two keys are one.
pub open spec fn same_key(a: Seq<Value>, b: Seq<Value>) -> bool {
    as_keys(a) == as_keys(b)
}

/// A key as the result shows it: a whole number is that number, also where the event has
/// it as 3.0.
pub open spec fn as_numbers(of: Seq<Value>) -> Seq<Value> {
    of.map_values(|v: Value| with_ints(v))
}

/// Whether a row is of the group whose key is this one, or the same as it.
pub open spec fn belongs(
    s: Setting,
    k: Known,
    once: bool,
    row: Record,
    keys: Seq<Named>,
    of: Seq<Value>,
) -> bool {
    exists|v: Seq<Value>| #[trigger] is_in_group(s, k, once, row, keys, v) && same_key(v, of)
}

/// What a function gives of some values, one of each row that it reads: COUNT how many
/// have one, MIN and MAX "the lowest and highest number or text", SUM and AVG of those
/// that are numbers. Of none, COUNT gives 0 and the others nothing.
pub open spec fn function_of(of: Function, values: Seq<Value>) -> Value {
    let read = present(values);
    let numbers = present(
        read.map_values(
            |v: Value|
                match operand(v) {
                    Some(v) => v,
                    None => Value::Missing,
                },
        ),
    );
    match of {
        Function::Count => Value::Int(read.len() as int),
        Function::Min => extreme(read, false),
        Function::Max => extreme(read, true),
        Function::Sum => if numbers.len() == 0 {
            Value::Missing
        } else {
            total(numbers)
        },
        Function::Avg => if numbers.len() == 0 {
            Value::Missing
        } else {
            mean(numbers)
        },
    }
}

/// Whether a function gives this of some rows, read in some order. `COUNT(*)` counts
/// them.
pub open spec fn gives_of(
    s: Setting,
    k: Known,
    of: Function,
    field: Option<String>,
    rows: Seq<Row>,
    members: Seq<int>,
    v: Value,
) -> bool {
    match field {
        None => v == Value::Int(members.len() as int),
        Some(field) => exists|order: Seq<int>| #[trigger]
            is_order(order, members.len()) && v == function_of(
                of,
                order.map_values(
                    |n: int|
                        {
                            let q = asked(s, k, rows[members[n]].row);
                            value_of(q, field_of(q, field@))
                        },
                ),
            ),
    }
}

/// Whether these are the numbers of the rows of a group, each once.
pub open spec fn are_members(
    s: Setting,
    k: Known,
    once: bool,
    rows: Seq<Row>,
    keys: Seq<Named>,
    of: Seq<Value>,
    members: Seq<int>,
) -> bool {
    &&& forall|n: int, m: int|
        0 <= n < m < members.len() ==> #[trigger] members[n] != #[trigger] members[m]
    &&& forall|i: int| #[trigger]
        members.contains(i) <==> 0 <= i < rows.len() && belongs(s, k, once, rows[i].row, keys, of)
}

/// Whether a group shows this value of a field whose key is `of`. Texts that differ in
/// case may be one group, and the guide's result shows one as the events have it: which
/// of them is Exabeam's pick. Beside a field of several values, a group shows its key.
pub open spec fn is_shown_key(
    s: Setting,
    k: Known,
    rows: Seq<Row>,
    members: Seq<int>,
    keys: Seq<Named>,
    j: int,
    of: Value,
    v: Value,
) -> bool {
    if (keys[j].holds is Text || keys[j].holds is Unknown) && !has_list(keys) {
        exists|n: int|
            0 <= n < members.len() && v == value_of(
                asked(s, k, rows[#[trigger] members[n]].row),
                keys[j],
            )
    } else {
        v == of
    }
}

/// The value of a group's field: of the one in its key that has this name.
pub open spec fn key_value(
    s: Setting,
    k: Known,
    rows: Seq<Row>,
    members: Seq<int>,
    keys: Seq<Named>,
    of: Seq<Value>,
    field: Named,
    v: Value,
) -> bool {
    exists|j: int|
        0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(field.name)
            && is_shown_key(s, k, rows, members, keys, j, of[j], v)
}

/// Whether a column of the result has this value in the row of a group.
pub open spec fn is_shown_of_group(
    s: Setting,
    k: Known,
    column: Selected,
    rows: Seq<Row>,
    keys: Seq<Named>,
    of: Seq<Value>,
    members: Seq<int>,
    v: Value,
) -> bool {
    let q = asked(s, k, Seq::empty());
    match column.shows {
        Shows::Star => true,
        Shows::Field(written) => key_value(s, k, rows, members, keys, of, field_of(q, written@), v),
        Shows::Extract(..) => column.alias matches Some(alias) && key_value(
            s,
            k,
            rows,
            members,
            keys,
            of,
            field_of(q, alias@),
            v,
        ),
        Shows::Aggregate(function, field) => gives_of(s, k, function, field, rows, members, v),
    }
}

// ---- The result
/// Whether an earlier column has the name of this one, in any case: it is that one once
/// more, as two others of one name are not read ([`clash`]).
pub open spec fn is_again(names: Seq<Option<Text>>, i: int) -> bool {
    exists|j: int|
        0 <= j < i && ((#[trigger] names[j]) matches Some(a) && names[i] matches Some(b) && lower(a)
            == lower(b))
}

/// Whether a row has these columns.
pub open spec fn has_all(row: Record, names: Seq<Option<Text>>, values: Seq<Value>) -> bool {
    &&& names.len() == values.len()
    &&& forall|i: int|
        0 <= i < names.len() && !is_again(names, i) ==> ((#[trigger] names[i]) matches Some(name)
            ==> has(row, name, values[i]))
}

/// Whether a column of the result has this name, as it is first written.
pub open spec fn is_named(names: Seq<Option<Text>>, name: Text) -> bool {
    exists|i: int| 0 <= i < names.len() && #[trigger] names[i] == Some(name) && !is_again(names, i)
}

/// Whether a row has these columns and, but for what is hidden, no others.
pub open spec fn has_only(row: Record, names: Seq<Option<Text>>, values: Seq<Value>) -> bool {
    &&& has_all(row, names, values)
    &&& forall|name: Text| #[trigger]
        as_map(row).contains_key(name) ==> hidden(name) || is_before(name) || is_named(names, name)
}

/// Whether a row has the values of the columns that have no name a page gives: in columns
/// that no query can name.
pub open spec fn has_nameless(
    row: Record,
    columns: Seq<Selected>,
    names: Seq<Option<Text>>,
    values: Seq<Value>,
) -> bool {
    forall|i: int|
        0 <= i < columns.len() && is_made(#[trigger] columns[i]) && names[i] is None ==> exists|
            name: Text,
        | #[trigger]
            hidden(name) && has(row, name, values[i])
}

/// The names of the columns of a result.
pub open spec fn names_of(q: Asked, columns: Seq<Selected>) -> Seq<Option<Text>> {
    Seq::new(columns.len(), |i: int| name_of(q, columns, i))
}

/// The column, if any, that has a name in the result.
pub open spec fn has_name(q: Asked, columns: Seq<Selected>, i: int, name: Text) -> bool {
    0 <= i < columns.len() && !is_again(names_of(q, columns), i) && (name_of(
        q,
        columns,
        i,
    ) matches Some(shown) && lower(shown) == lower(name))
}

/// What a row of the result is sorted by, for one field of the `ORDER-BY`: the column of
/// the result that has this name, else what `beside` says of the field: no page says what
/// a sort by a field gives that the SELECT does not list, and it is read as the rows
/// have it.
pub open spec fn is_sorted_by(
    q: Asked,
    columns: Seq<Selected>,
    values: Seq<Value>,
    name: Text,
    beside: spec_fn(Named, Value) -> bool,
    v: Value,
) -> bool {
    &&& forall|i: int| #[trigger] has_name(q, columns, i, name) ==> v == values[i]
    &&& (forall|i: int| !#[trigger] has_name(q, columns, i, name)) ==> beside(field_of(q, name), v)
}

/// The fields of the `ORDER-BY` of a statement.
pub open spec fn order_fields(of: Statement) -> Seq<(String, Option<bool>)> {
    match of.order {
        Some((fields, _)) => fields@,
        None => Seq::empty(),
    }
}

/// Whether a read of a field that a group does not hand on may give this. No page says
/// what it does: Exabeam is asked, with a row that has what the group is grouped by.
pub open spec fn not_handed_on(
    s: Setting,
    k: Known,
    rows: Seq<Row>,
    members: Seq<int>,
    keys: Seq<Named>,
    of: Seq<Value>,
    name: Text,
    v: Value,
) -> bool {
    exists|row: Record|
        has_key(s, k, rows, members, keys, of, row) && v == one(
            #[trigger] unsaid_value(s.env, lower(name), row),
        )
}

/// Whether a row has the value of each field that a group is grouped by.
pub open spec fn has_key(
    s: Setting,
    k: Known,
    rows: Seq<Row>,
    members: Seq<int>,
    keys: Seq<Named>,
    of: Seq<Value>,
    row: Record,
) -> bool {
    forall|j: int|
        0 <= j < keys.len() ==> is_shown_key(
            s,
            k,
            rows,
            members,
            keys,
            j,
            of[j],
            one(column(Value::Map(row), (#[trigger] keys[j]).name)),
        )
}

/// Whether a row is what a statement makes of one row that it reads: its columns, or
/// all of them and these; and, where a later stage reads them, those of that row. "`SELECT *, a AS b` has two columns b where the event has one:
/// no page says whose value stays."
pub open spec fn is_made_of(
    s: Setting,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
    before: Record,
    after: Row,
) -> bool {
    let q = asked(s, k, before);
    let star = shows_all(columns);
    let fields = order_fields(of);
    &&& exists|values: Seq<Value>|
        #![trigger values.len()]
        {
            &&& values.len() == columns.len()
            &&& forall|i: int|
                0 <= i < columns.len() && !((#[trigger] columns[i]).shows is Star) ==> values[i]
                    == value_shown(q, columns, i)
            &&& if star {
                &&& has_all(after.row, names_of(q, columns), values)
                &&& forall|name: Text|
                    !hidden(name) && !is_named(names_of(q, columns), name) ==> #[trigger] same_at(
                        after.row,
                        before,
                        name,
                    )
            } else {
                has_only(after.row, names_of(q, columns), values)
            }
            &&& has_nameless(after.row, columns, names_of(q, columns), values)
            &&& carries(k, of, later) ==> has_before(
                after.row,
                before,
                k,
                selected(k, columns, true),
                later,
            )
            &&& after.place.len() == fields.len()
            &&& !star ==> forall|n: int|
                0 <= n < fields.len() ==> is_sorted_by(
                    q,
                    columns,
                    values,
                    (#[trigger] fields[n]).0@,
                    |field: Named, v: Value| v == value_of(q, field),
                    after.place[n],
                )
        }
    &&& star ==> forall|n: int|
        0 <= n < fields.len() ==> #[trigger] after.place[n] == read_there(
            asked(s, selected(k, columns, false), after.row),
            fields[n].0@,
        )
}

/// What a row has under a name of the query.
pub open spec fn read_there(q: Asked, name: Text) -> Value {
    value_of(q, field_of(q, name))
}

/// What a column of a `SELECT` shows of a row, which has the extractions already.
pub open spec fn value_shown(q: Asked, columns: Seq<Selected>, i: int) -> Value {
    match (columns[i].shows, columns[i].alias) {
        (Shows::Field(written), Some(alias)) => beside_star(
            q,
            columns,
            alias@,
            read_there(q, written@),
        ),
        (Shows::Field(written), None) => read_there(q, written@),
        (_, Some(alias)) => read_there(q, alias@),
        _ => Value::Missing,
    }
}

/// Whether a row is what a statement makes of the group with this key.
pub open spec fn is_made_of_group(
    s: Setting,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    rows: Seq<Row>,
    keys: Seq<Named>,
    key: Seq<Value>,
    after: Row,
) -> bool {
    let q = asked(s, k, Seq::empty());
    let fields = order_fields(of);
    exists|values: Seq<Value>, members: Seq<int>|
        #![trigger values.len(), members.len()]
        {
            &&& are_members(s, k, of.group is None, rows, keys, key, members)
            &&& values.len() == columns.len()
            &&& forall|i: int|
                0 <= i < columns.len() ==> is_shown_of_group(
                    s,
                    k,
                    #[trigger] columns[i],
                    rows,
                    keys,
                    key,
                    members,
                    values[i],
                )
            &&& has_only(after.row, names_of(q, columns), values)
            &&& has_nameless(after.row, columns, names_of(q, columns), values)
            &&& after.place.len() == fields.len()
            &&& forall|n: int|
                0 <= n < fields.len() ==> is_sorted_by(
                    q,
                    columns,
                    values,
                    (#[trigger] fields[n]).0@,
                    |field: Named, v: Value|
                        if is_among(keys, field) {
                            key_value(s, k, rows, members, keys, key, field, v)
                        } else {
                            not_handed_on(s, k, rows, members, keys, key, fields[n].0@, v)
                        },
                    after.place[n],
                )
        }
}

/// Whether some row has a key that the result shows as this one.
pub open spec fn has_row(
    s: Setting,
    k: Known,
    once: bool,
    before: Seq<Row>,
    keys: Seq<Named>,
    of: Seq<Value>,
) -> bool {
    exists|i: int, v: Seq<Value>|
        0 <= i < before.len() && #[trigger] is_in_group(s, k, once, before[i].row, keys, v) && of
            == as_numbers(v)
}

/// Whether a result has one row for each group: every row that has a key is in one of
/// them, no two are of one key, and none is empty. With no fields to group by, all rows
/// are one group, and of no rows there may be one: "no page says whether an aggregation
/// of no events gives a row".
pub open spec fn is_grouped_by(
    s: Setting,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    keys: Seq<Named>,
    before: Seq<Row>,
    after: Seq<Row>,
) -> bool {
    exists|found: Seq<Seq<Value>>|
        #![trigger found.len()]
        {
            &&& found.len() == after.len()
            &&& forall|g: int|
                0 <= g < found.len() ==> is_made_of_group(
                    s,
                    k,
                    of,
                    columns,
                    before,
                    keys,
                    found[g],
                    #[trigger] after[g],
                )
            &&& forall|g: int, h: int|
                0 <= g < h < found.len() ==> !same_key(#[trigger] found[g], #[trigger] found[h])
            &&& forall|i: int, v: Seq<Value>|
                0 <= i < before.len() && #[trigger] is_in_group(
                    s,
                    k,
                    of.group is None,
                    before[i].row,
                    keys,
                    v,
                ) ==> exists|g: int| 0 <= g < found.len() && same_key(v, #[trigger] found[g])
            &&& if keys.len() == 0 && before.len() == 0 {
                found.len() == if picks_second(s.env, "empty_aggregate"@) {
                    0nat
                } else {
                    1
                }
            } else {
                forall|g: int|
                    0 <= g < found.len() ==> #[trigger] has_row(
                        s,
                        k,
                        of.group is None,
                        before,
                        keys,
                        found[g],
                    )
            }
        }
}

/// The names of the columns of a result, which a statement after it can read: a name that
/// stands twice, in any case, is the first one ([`is_again`]).
pub open spec fn shown_names(q: Asked, columns: Seq<Selected>, n: int) -> Seq<(Text, Named)>
    decreases n,
{
    if n <= 0 || n > columns.len() {
        Seq::empty()
    } else {
        let (before, of) = (shown_names(q, columns, n - 1), columns[n - 1]);
        let holds = match of.shows {
            Shows::Field(written) => field_of(q, written@).holds,
            Shows::Aggregate(Function::Min | Function::Max, Some(field)) => field_of(
                q,
                field@,
            ).holds,
            Shows::Aggregate(..) => Holds::Number,
            _ => Holds::Text,
        };
        match name_of(q, columns, n - 1) {
            Some(name) if last_named(before, lower(name)) is None => before.push(
                (lower(name), Named { name, holds, unsaid: None, other: None }),
            ),
            _ => before,
        }
    }
}

/// Whether the rows of a statement have those that they are made of too, for the
/// stages behind it (`later`) to read what its `SELECT` left out: where each is made of one,
/// and that one has every field that a query can name.
pub open spec fn carries(k: Known, of: Statement, later: Seq<Stage>) -> bool {
    &&& later.len() > 0
    &&& !k.closed
    &&& !groups(of)
    &&& of.select matches Some(select) && !select.distinct && !shows_all(select.columns@)
}

/// What a query can read of a result with these columns: them, or with `*` what there
/// was too. `carried` says that the rows have those that they are made of.
pub open spec fn selected(k: Known, columns: Seq<Selected>, carried: bool) -> Known {
    let q = Asked {
        env: arbitrary(),
        query: arbitrary(),
        row: arbitrary(),
        each: arbitrary(),
        shown: k.shown,
        closed: k.closed,
        before: k.before,
    };
    let names = shown_names(q, columns, columns.len() as int);
    if shows_all(columns) {
        Known { shown: k.shown + names, sorted: None, called: None, ..k }
    } else {
        Known {
            shown: names,
            closed: true,
            before: if carried {
                Some(k.shown)
            } else {
                None
            },
            sorted: None,
            called: None,
        }
    }
}

/// The fields that a statement puts rows together by: those of its `GROUP-BY`, or, of a
/// `SELECT DISTINCT`, every column that it shows. A field that is written twice, in any
/// case, is one.
pub open spec fn keys_of(q: Asked, of: Statement, columns: Seq<Selected>) -> Seq<Named> {
    each_once(
        if groups(of) {
            group_fields(of).map_values(|field: String| field_of(q, field@))
        } else {
            columns.map_values(|column: Selected| read_by(q, column))
        },
    )
}

/// The field that a column of the result is read from, but for a function of rows.
pub open spec fn read_by(q: Asked, of: Selected) -> Named {
    match (of.shows, of.alias) {
        (Shows::Field(written), _) => field_of(q, written@),
        (_, Some(alias)) => field_of(q, alias@),
        _ => Named { name: Seq::empty(), holds: Holds::Text, unsaid: None, other: None },
    }
}

/// Some fields, the first of each name.
pub open spec fn each_once(of: Seq<Named>) -> Seq<Named>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let before = each_once(of.drop_last());
        if is_among(before, of.last()) {
            before
        } else {
            before.push(of.last())
        }
    }
}

/// Whether one of some fields has the name of another, in any case.
pub open spec fn is_among(of: Seq<Named>, one: Named) -> bool {
    exists|j: int| 0 <= j < of.len() && lower((#[trigger] of[j]).name) == lower(one.name)
}

/// Whether a statement is a `SELECT DISTINCT`.
pub open spec fn is_distinct(of: Statement) -> bool {
    of.select matches Some(select) && select.distinct
}

/// Whether these may be the rows that a statement selects, before a `DISTINCT` beside `*`
/// ([`makes`]).
pub open spec fn is_selected(
    s: Setting,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
    before: Seq<Row>,
    after: Seq<Row>,
) -> bool {
    if groups(of) || is_distinct(of) && !shows_all(columns) {
        let keys = keys_of(asked(s, k, Seq::empty()), of, columns);
        is_grouped_by(s, k, of, columns, keys, before, after)
    } else {
        &&& after.len() == before.len()
        &&& forall|i: int|
            0 <= i < before.len() ==> is_made_of(
                s,
                k,
                of,
                columns,
                later,
                before[i].row,
                #[trigger] after[i],
            )
    }
}

// ---- ORDER-BY and LIMIT
/// The rows of a result that no `SELECT` changes, sorted by these fields.
pub open spec fn sorted_by(
    s: Setting,
    k: Known,
    fields: Seq<(String, Option<bool>)>,
    rows: Seq<Row>,
) -> Seq<Row> {
    rows.map_values(
        |one: Row|
            Row {
                place: fields.map_values(
                    |field: (String, Option<bool>)|
                        {
                            let q = asked(s, k, one.row);
                            value_of(q, field_of(q, field.0@))
                        },
                ),
                ..one
            },
    )
}

/// What says where rows without the value go: each way of sorting has its own answer, as
/// a null may also be the lowest value, or the highest, whichever way it goes.
pub open spec fn nulls_of(down: Option<bool>) -> Text {
    match down {
        None => "order_nulls"@,
        Some(false) => "order_nulls:asc"@,
        Some(true) => "order_nulls:desc"@,
    }
}

/// The direction of each field that sorts: "no page says which way ORDER-BY sorts
/// without ASC or DESC", nor "where [it] puts rows without the value".
pub open spec fn ways(e: Env, of: Option<Seq<Option<bool>>>) -> Seq<(Dir, Place)> {
    match of {
        None => Seq::empty(),
        Some(of) => of.map_values(
            |down: Option<bool>|
                (
                    if down == Some(true) || (down is None && picks_second(e, "order_direction"@)) {
                        Dir::Desc
                    } else {
                        Dir::Asc
                    },
                    if picks_second(e, nulls_of(down)) {
                        Place::First
                    } else {
                        Place::Last
                    },
                ),
        ),
    }
}

/// Whether these are the first `n` rows of some in the order that sorts them, or all
/// when there are no more. Rows that tie, or that nothing sorts, come in any order.
pub open spec fn is_first(s: Setting, k: Known, n: nat, before: Seq<Row>, after: Seq<Row>) -> bool {
    let by = ways(s.env, k.sorted);
    exists|order: Seq<int>| #[trigger]
        is_order(order, before.len()) && (forall|i: int, j: int|
            #![trigger order[i], order[j]]
            0 <= i < j < order.len() ==> !(stands(
                by,
                as_keys(before[order[i]].place),
                as_keys(before[order[j]].place),
                by.len(),
            ) is After)) && after == Seq::new(
            if n < before.len() {
                n
            } else {
                before.len()
            },
            |i: int| before[order[i]],
        )
}

// ---- What no page gives a meaning
/// Whether these are the rows that Exabeam alone can say: what it answers for the text of
/// a form that no page gives a meaning, asked of the rows that it works on. What sorts
/// them is not said.
pub open spec fn is_boxed(s: Setting, at: ByteSpan, before: Seq<Row>, out: Seq<Row>) -> bool {
    exists|ask: Ask| #[trigger]
        is_asked_of(s, ask, at, before) && (said_of_all(
            reply(s.env, ask),
            None,
            ask.inputs,
        ) matches Ok(found) && found.map_values(|one: Tuple| one.row) == out.map_values(
            |one: Row| one.row,
        ))
}

/// Whether a box is asked for this form of these rows. A form that nobody can compute
/// gives no rows.
pub open spec fn is_asked_of(s: Setting, ask: Ask, at: ByteSpan, before: Seq<Row>) -> bool {
    &&& ask.call.on_failure == Some(OnFailure::Missing)
    &&& ask.args == seq![Value::Str(source_at(s.query, at))]
    &&& ask.inputs.len() == 1
    &&& ask.inputs[0].map_values(|one: Tuple| one.row) == before.map_values(|one: Row| one.row)
}

// ---- A statement
/// Whether no page says what a statement gives as a whole: a clause stands in it twice
/// or not as the guide has it; two columns have one name; it groups and shows what is no
/// field of the group; a `DISTINCT` compares an extraction that has no name; a pattern is none that RE2 takes, or captures more than one group;
/// a column reads a field that an extraction beside it has the name of, and no page says
/// which of the two it is; or a name begins with `$`.
pub open spec fn unread(k: Known, of: Statement) -> bool {
    match listed_columns(of) {
        None => false,
        Some(columns) => {
            let q = asked_names(with_names(k, columns));
            ||| exists|i: int|
                0 <= i < columns.len() && ((#[trigger] columns[i]).shows matches Shows::Extract(
                    _,
                    written,
                ) && !extracts(written@))
            ||| clash(q, columns)
            ||| groups(of) && !groups_plainly(q, of, columns)
            ||| !groups(of) && is_distinct(of) && !shows_all(columns) && takes_nameless(columns)
            ||| reads_either(asked_names(k), columns)
            ||| has_own_name(q, columns)
        },
    }
}

/// Whether some column is an extraction with no `AS`, which nothing names.
pub open spec fn takes_nameless(columns: Seq<Selected>) -> bool {
    exists|i: int|
        0 <= i < columns.len() && (#[trigger] columns[i]).shows is Extract
            && columns[i].alias is None
}

/// Whether a column has a name as those that a module keeps for its own.
pub open spec fn has_own_name(q: Asked, columns: Seq<Selected>) -> bool {
    exists|i: int|
        0 <= i < columns.len() && (#[trigger] name_of(q, columns, i) matches Some(name) && starts(
            name,
            "$"@,
        ))
}

/// Whether a column reads a field of the rows that an extraction beside it has the name
/// of.
pub open spec fn reads_either(q: Asked, columns: Seq<Selected>) -> bool {
    exists|i: int, j: int|
        #![trigger columns[i], columns[j]]
        0 <= i < columns.len() && 0 <= j < columns.len() && columns[j].shows is Extract && (
        columns[j].alias matches Some(alias) && is_there(q, alias@) && (field_read(
            columns[i],
        ) matches Some(name) && lower(name) == lower(alias@)))
}

/// The field that a column reads, but for an extraction.
pub open spec fn field_read(of: Selected) -> Option<Text> {
    match of.shows {
        Shows::Field(name) => Some(name@),
        Shows::Aggregate(_, Some(name)) => Some(name@),
        _ => None,
    }
}

/// What names are asked of: of no row.
pub open spec fn asked_names(k: Known) -> Asked {
    Asked {
        env: arbitrary(),
        query: arbitrary(),
        row: arbitrary(),
        each: arbitrary(),
        shown: k.shown,
        closed: k.closed,
        before: k.before,
    }
}

/// What a query can say of the result of a statement. `later` are the stages
/// behind it.
pub open spec fn after(k: Known, of: Statement, later: Seq<Stage>) -> Known {
    let start = start(k, of);
    let called = match of.alias {
        Some((name, _)) => Some(name@),
        None => None,
    };
    let sorted = match of.order {
        Some((fields, _)) => Some(fields@.map_values(|field: (String, Option<bool>)| field.1)),
        None => if listed_columns(of) is Some {
            None
        } else {
            start.sorted
        },
    };
    match listed_columns(of) {
        _ if unread(start, of) => as_events(),
        Some(columns) => {
            let named = with_names(start, columns);
            Known { sorted, called, ..selected(named, columns, carries(named, of, later)) }
        },
        None => Known { sorted, called, ..start },
    }
}

/// Whether these may be the rows of a statement that reads these rows: what `LIMIT`
/// leaves of what it selects and sorts, of the rows that its filters find.
pub open spec fn gives(
    s: Setting,
    k: Known,
    of: Statement,
    later: Seq<Stage>,
    before: Seq<Row>,
    out: Seq<Row>,
) -> bool {
    exists|made: Seq<Row>|
        {
            &&& #[trigger] makes(s, k, of, later, before, made)
            &&& match of.limit {
                Some((n, _)) => is_first(s, after(k, of, later), n as nat, made, out),
                None => out == made,
            }
        }
}

/// The same before its `LIMIT`.
pub open spec fn makes(
    s: Setting,
    k: Known,
    of: Statement,
    later: Seq<Stage>,
    before: Seq<Row>,
    made: Seq<Row>,
) -> bool {
    match listed_columns(of) {
        None => {
            let rows = filtered(s, k, of, before);
            made == match of.order {
                Some((fields, _)) => sorted_by(s, k, fields@, rows),
                None => rows,
            }
        },
        Some(columns) => {
            let named = with_names(k, columns);
            exists|wide: Seq<Row>, chosen: Seq<Row>|
                {
                    &&& #[trigger] is_widened(s, k, columns, before, wide)
                    &&& #[trigger] is_selected(
                        s,
                        named,
                        of,
                        columns,
                        later,
                        filtered(s, named, of, wide),
                        chosen,
                    )
                    &&& if !groups(of) && is_distinct(of) && shows_all(columns) {
                        // No page says which columns `DISTINCT` compares then.
                        is_boxed(s, of.select->0.at, chosen, made)
                    } else {
                        made == chosen
                    }
                }
        },
    }
}

/// Whether rows are others with the columns that RGX_EXTRACT adds.
pub open spec fn is_widened(
    s: Setting,
    k: Known,
    columns: Seq<Selected>,
    before: Seq<Row>,
    after: Seq<Row>,
) -> bool {
    &&& after.len() == before.len()
    &&& forall|i: int|
        0 <= i < before.len() ==> with_extracted(
            asked(s, k, before[i].row),
            columns,
            (#[trigger] after[i]).row,
        )
}

/// Where the `FROM` of a statement is written.
pub open spec fn from_at(of: Statement) -> ByteSpan {
    match of.from {
        Some((_, at)) => at,
        None => arbitrary(),
    }
}

/// Whether these may be the rows of a statement that is written at `at`, whether or not a
/// page says what they are. No page says what a `FROM` reads that names no result before
/// it.
pub open spec fn may_give(
    s: Setting,
    k: Known,
    of: Statement,
    at: ByteSpan,
    later: Seq<Stage>,
    before: Seq<Row>,
    out: Seq<Row>,
) -> bool {
    if unread(start(k, of), of) {
        is_boxed(s, at, before, out)
    } else if reads_before(of, k) {
        gives(s, k, of, later, before, out)
    } else {
        exists|read: Seq<Row>|
            is_boxed(s, from_at(of), before, read) && #[trigger] gives(
                s,
                as_events(),
                of,
                later,
                read,
                out,
            )
    }
}

// ---- FOREACH
/// The most values that `FOREACH` takes.
pub open spec fn most_values() -> nat {
    100_000
}

/// Whether a value is one of a field: "for each distinct value of the field". A list
/// gives each of its elements. A whole number is that number, also where the event has it
/// as 3.0.
pub open spec fn is_value_of(q: Asked, field: Named, v: Value) -> bool {
    let own = value_of(q, field);
    &&& !(v is Missing)
    &&& match own {
        Value::List(items) => exists|n: int|
            0 <= n < items.len() && with_ints(one(#[trigger] items[n])) == v,
        _ => with_ints(own) == v,
    }
}

/// Whether these are the values that `FOREACH` runs for: every one of the field, once,
/// or as many of them as it takes.
pub open spec fn are_values(
    s: Setting,
    k: Known,
    field: Text,
    rows: Seq<Row>,
    values: Seq<Value>,
) -> bool {
    &&& forall|n: int, m: int|
        0 <= n < m < values.len() ==> key(#[trigger] values[n]) != key(#[trigger] values[m])
    &&& forall|n: int|
        0 <= n < values.len() ==> is_value_among(s, k, field, rows, #[trigger] values[n])
    &&& values.len() <= most_values()
    &&& values.len() < most_values() ==> forall|v: Value| #[trigger]
        is_value_among(s, k, field, rows, v) ==> exists|n: int|
            0 <= n < values.len() && key(#[trigger] values[n]) == key(v)
}

/// Whether some row has this value.
pub open spec fn is_value_among(
    s: Setting,
    k: Known,
    field: Text,
    rows: Seq<Row>,
    v: Value,
) -> bool {
    exists|i: int|
        0 <= i < rows.len() && {
            let q = asked(s, k, (#[trigger] rows[i]).row);
            is_value_of(q, field_of(q, field), v)
        }
}

/// The statement that `FOREACH` repeats, where it is one that it takes: one that shows
/// the rows it reads, one by one, and names nothing.
pub open spec fn repeated(of: Each) -> Option<Statement> {
    match of.inner {
        Some(inner) => match inner.says {
            Stages::Statement(of) => if groups(of) || of.order is Some || of.from is Some
                || of.alias is Some || (of.select matches Some(select) && select.distinct) {
                None
            } else {
                Some(of)
            },
            _ => None,
        },
        None => None,
    }
}

/// Whether two rows have the same columns, but for those that are hidden.
pub open spec fn same_row(a: Row, b: Row) -> bool {
    a.place == b.place && forall|name: Text|
        !hidden(name) ==> #[trigger] same_at(a.row, b.row, name)
}

/// Whether rows are these, one for one.
pub open spec fn same_rows(a: Seq<Row>, b: Seq<Row>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> same_row(#[trigger] a[i], b[i])
}

/// Whether these are as many as `n` of some rows, each once.
pub open spec fn is_some_of(n: nat, before: Seq<Row>, after: Seq<Row>) -> bool {
    exists|order: Seq<int>| #[trigger]
        is_order(order, before.len()) && after == Seq::new(
            if n < before.len() {
                n
            } else {
                before.len()
            },
            |i: int| before[order[i]],
        )
}

/// Whether these may be the rows of `FOREACH field [ … ]`: for each value of the field
/// what the statement gives of the events, `@field` being that value, one after the
/// other.
pub open spec fn gives_each(
    s: Setting,
    k: Known,
    of: Each,
    before: Seq<Row>,
    out: Seq<Row>,
) -> bool {
    match (of.field, repeated(of)) {
        (Some(field), Some(inner)) => repeats(
            s,
            k,
            field@,
            match of.limit {
                Limited::Rows(most, _) => Some(most as nat),
                _ => None,
            },
            |s: Setting, found: Seq<Row>|
                may_give(s, as_events(), inner, of.inner->0.at, Seq::empty(), s.events, found),
            before,
            out,
        ),
        _ => true,
    }
}

/// The same of what `inner` says that the statement may give. "No page says whether the
/// LIMIT after FOREACH counts for each value or for the whole result."
pub open spec fn repeats(
    s: Setting,
    k: Known,
    field: Text,
    most: Option<nat>,
    inner: spec_fn(Setting, Seq<Row>) -> bool,
    before: Seq<Row>,
    out: Seq<Row>,
) -> bool {
    exists|values: Seq<Value>, found: Seq<Seq<Row>>|
        #![trigger values.len(), found.len()]
        {
            &&& are_values(s, k, field, before, values)
            &&& found.len() == values.len()
            &&& forall|n: int|
                0 <= n < values.len() ==> inner(
                    Setting { each: Some((field, values[n])), ..s },
                    #[trigger] found[n],
                )
            &&& match most {
                None => same_rows(out, found.flatten()),
                Some(most) => if picks_second(s.env, "foreach_limit"@) {
                    exists|left: Seq<Seq<Row>>|
                        {
                            &&& left.len() == found.len()
                            &&& forall|n: int|
                                0 <= n < found.len() ==> is_some_of(
                                    most,
                                    found[n],
                                    #[trigger] left[n],
                                )
                            &&& same_rows(out, #[trigger] left.flatten())
                        }
                } else {
                    exists|left: Seq<Row>| #[trigger]
                        is_some_of(most, found.flatten(), left) && same_rows(out, left)
                },
            }
        }
}

// ---- A search
/// Whether no page says what a stage gives. `preceded` says that rows were found before
/// it: `FOREACH` takes its values from them.
pub open spec fn unread_stage(k: Known, of: Stage, preceded: bool) -> bool {
    match of.says {
        Stages::Statement(_) => false,
        Stages::Each(each) => !preceded || each.field is None || each.limit is Unread || repeated(
            each,
        ) is None,
        Stages::Unread => true,
    }
}

/// Whether these may be the rows of a stage that reads these rows.
pub open spec fn stage_gives(
    s: Setting,
    k: Known,
    of: Stage,
    preceded: bool,
    later: Seq<Stage>,
    before: Seq<Row>,
    out: Seq<Row>,
) -> bool {
    if unread_stage(k, of, preceded) {
        is_boxed(s, of.at, before, out)
    } else {
        match of.says {
            Stages::Statement(statement) => may_give(s, k, statement, of.at, later, before, out),
            Stages::Each(each) => gives_each(s, k, each, before, out),
            Stages::Unread => false,
        }
    }
}

/// What a query can say of the result of a stage.
pub open spec fn stage_after(k: Known, of: Stage, preceded: bool, later: Seq<Stage>) -> Known {
    if unread_stage(k, of, preceded) {
        as_events()
    } else {
        match of.says {
            Stages::Statement(of) => after(k, of, later),
            Stages::Each(each) => match repeated(each) {
                Some(inner) => Known {
                    sorted: None,
                    called: None,
                    ..after(as_events(), inner, Seq::empty())
                },
                None => as_events(),
            },
            Stages::Unread => as_events(),
        }
    }
}

/// What a query can say of the result of the first `n` stages.
pub open spec fn known(stages: Seq<Stage>, preceded: bool, n: int) -> Known
    decreases n,
{
    if n <= 0 || n > stages.len() {
        as_events()
    } else {
        stage_after(
            known(stages, preceded, n - 1),
            stages[n - 1],
            preceded || n > 1,
            stages.skip(n),
        )
    }
}

/// Any rows. It names the rows between two stages, for a proof to give them: a recursive
/// function cannot.
pub open spec fn is_between(rows: Seq<Row>) -> bool {
    true
}

/// Whether these may be the rows of the first `n` stages, which start from these rows.
pub open spec fn stages_give(
    s: Setting,
    stages: Seq<Stage>,
    preceded: bool,
    n: int,
    start: Seq<Row>,
    out: Seq<Row>,
) -> bool
    decreases n,
{
    if n <= 0 || n > stages.len() {
        out == start
    } else {
        exists|before: Seq<Row>|
            {
                &&& #[trigger] is_between(before)
                &&& stages_give(s, stages, preceded, n - 1, start, before)
                &&& stage_gives(
                    s,
                    known(stages, preceded, n - 1),
                    stages[n - 1],
                    preceded || n > 1,
                    stages.skip(n),
                    before,
                    out,
                )
            }
    }
}

/// Whether a stage has a `LIMIT` of its own.
pub open spec fn has_limit(k: Known, of: Stage, preceded: bool) -> bool {
    !unread_stage(k, of, preceded) && match of.says {
        Stages::Statement(of) => of.limit is Some && !unread(start(k, of), of),
        Stages::Each(each) => each.limit is Rows,
        Stages::Unread => false,
    }
}

/// What a query can say of the rows that a statement reads.
pub open spec fn start(k: Known, of: Statement) -> Known {
    if reads_before(of, k) {
        k
    } else {
        as_events()
    }
}

/// Whether a filter somewhere in a stage looks in a context table.
pub open spec fn stage_looks_in(k: Known, of: Stage, preceded: bool, table: Text) -> bool {
    let filters = if unread_stage(k, of, preceded) {
        Seq::empty()
    } else {
        match of.says {
            Stages::Statement(of) => filters_read(start(k, of), of),
            Stages::Each(each) => match repeated(each) {
                Some(inner) => filters_read(as_events(), inner),
                None => Seq::empty(),
            },
            Stages::Unread => Seq::empty(),
        }
    };
    any_looks_in(filters, table)
}

/// Whether one of some filters looks in a context table.
pub open spec fn any_looks_in(filters: Seq<(Part, ByteSpan)>, table: Text) -> bool {
    exists|i: int| 0 <= i < filters.len() && looks_in((#[trigger] filters[i]).0, table)
}

/// The filters of a statement that has a meaning.
pub open spec fn filters_read(k: Known, of: Statement) -> Seq<(Part, ByteSpan)> {
    if unread(k, of) {
        Seq::empty()
    } else {
        of.filters@
    }
}

/// The rows that a search returns where its last statement has no `LIMIT`.
pub open spec fn default_rows() -> nat {
    3000
}

/// Whether these may be the rows of a search: a filter, where it begins with one, and
/// its stages. "The search returns no results when a context table has no records."
pub open spec fn search_gives(
    s: Setting,
    filter: Option<Part>,
    stages: Seq<Stage>,
    out: Seq<Row>,
) -> bool {
    let preceded = filter is Some;
    let many = stages.len() as int;
    let start = s.events.filter(
        |one: Row| filter matches Some(of) ==> holds(asked(s, as_events(), one.row), of, 0),
    );
    let empty = exists|table: Text| #[trigger]
        looks_anywhere(filter, stages, table) && (s.env.references)(table).len() == 0;
    exists|found: Seq<Row>|
        {
            let rows = if empty {
                Seq::empty()
            } else {
                found
            };
            let k = known(stages, preceded, many);
            &&& #[trigger] stages_give(s, stages, preceded, many, start, found)
            &&& if many > 0 && has_limit(
                known(stages, preceded, many - 1),
                stages[many - 1],
                preceded || many > 1,
            ) {
                out == rows
            } else {
                is_first(s, k, default_rows(), rows, out)
            }
        }
}

/// Whether a filter of the search looks in a context table.
pub open spec fn looks_anywhere(filter: Option<Part>, stages: Seq<Stage>, table: Text) -> bool {
    ||| filter matches Some(of) && looks_in(of, table)
    ||| exists|i: int|
        0 <= i < stages.len() && #[trigger] nth_looks_in(stages, filter is Some, i, table)
}

/// Whether one of the `i`th stage does.
pub open spec fn nth_looks_in(stages: Seq<Stage>, preceded: bool, i: int, table: Text) -> bool {
    stage_looks_in(known(stages, preceded, i), stages[i], preceded || i > 0, table)
}

} // verus!
