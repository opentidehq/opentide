//! KQL's functions: those whose meaning depends on their arguments, and the
//! others by the profile's rows. Each is given what its arguments come to,
//! their types, and those of them that are constants.
use super::super::as_list::Unlisted;
#[cfg(verus_keep_ghost)]
use super::super::tree::{Argument, Says};
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::texts::text_of;
#[cfg(verus_keep_ghost)]
use super::times::{difference, moved, of_time, part, period_size, run_moved, stamp, starts_a_bin};
#[cfg(verus_keep_ghost)]
use super::values::{
    Rowed, anything, as_written, bind, bind_both, by_box, by_row, converted, either,
    either_revived, indexed, mapped, of_all, readings, row_for, text_box,
};
#[cfg(verus_keep_ghost)]
use super::{Asked, either_type, found, loose, number_type, read, type_named, whole_type};
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just, told_truth, told_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{captured, group_text, numbered_group, rewritten, swapped};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, json_text, shown, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, fraction, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, digits_value, find, fold, joined, read_pattern, regex_matches, split,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ what is asked of a call
/// Whether every argument is a value: not named, `*` or a table.
pub(in crate::kql) open spec fn all_values(args: Seq<Argument>) -> bool {
    forall|i: int| 0 <= i < args.len() ==> #[trigger] args[i] is Of
}

/// The type that `typeof(…)` names. As measured, in any letter case: `typeof(LONG)` is a `long`,
/// where a declaration (`datatable(a:LONG)`) is refused (#6145). Kusto's analyser 12.4.1 refuses
/// it in `typeof` too (KS160), and the engine does not.
pub(in crate::kql) open spec fn typeof_of(a: Argument) -> Option<Type> {
    match a {
        Argument::Of(e) => match e.says {
            Says::Call(c) => if c.name@ == "typeof"@ && c.args@.len() == 1 {
                match c.args@[0] {
                    Argument::Of(of) => match of.says {
                        Says::Name(n) => Some(type_named(fold(Case::Ascii, n.text@))),
                        _ => None,
                    },
                    _ => None,
                }
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

/// The type that a last argument of a call asks for, if it is a `typeof`.
pub(in crate::kql) open spec fn typed_by(args: Seq<Argument>) -> Option<Type> {
    if args.len() > 3 {
        typeof_of(args[3])
    } else if args.len() > 2 {
        typeof_of(args[2])
    } else {
        None
    }
}

/// Whether a name is `parse_json`'s.
pub(in crate::kql) open spec fn is_parse_json(name: Text) -> bool {
    name == "parse_json"@ || name == "todynamic"@ || name == "parsejson"@
}

/// The type that a conversion function gives.
pub(in crate::kql) open spec fn conversion_target(name: Text) -> Option<Type> {
    if name == "tostring"@ {
        Some(Type::Str)
    } else if name == "toint"@ {
        Some(Type::Int)
    } else if name == "tolong"@ {
        Some(Type::Long)
    } else if name == "toreal"@ || name == "todouble"@ || name == "todecimal"@ {
        Some(Type::Real)
    } else if name == "tobool"@ || name == "toboolean"@ {
        Some(Type::Bool)
    } else if name == "todatetime"@ {
        Some(Type::Time)
    } else if name == "totimespan"@ || name == "totime"@ {
        Some(Type::Span)
    } else if name == "toguid"@ {
        Some(Type::Guid)
    } else {
        None
    }
}

/// The type of one of all of some.
pub(in crate::kql) open spec fn any_type(types: Seq<Type>) -> Type
    decreases types.len(),
{
    if types.len() == 0 {
        Type::Unknown
    } else if types.len() == 1 {
        types[0]
    } else {
        either_type(any_type(types.drop_last()), types.last())
    }
}

/// The type of `case(if, then, …, else)`: of one of its values.
pub(in crate::kql) open spec fn case_type(types: Seq<Type>) -> Type
    decreases types.len(),
{
    if types.len() < 3 {
        if types.len() > 0 {
            types.last()
        } else {
            Type::Unknown
        }
    } else {
        either_type(types[1], case_type(types.skip(2)))
    }
}

/// Whether a period that the query writes is the week, in any case.
pub(in crate::kql) open spec fn of_weeks(c: Option<Value>) -> bool {
    c matches Some(Value::Str(p)) && fold(Case::Ascii, p) == "week"@
}

/// The type of `bin`: a `long` of two whole numbers, a `real` where one of two
/// numbers is, else the first's.
pub(in crate::kql) open spec fn binned_type(types: Seq<Type>) -> Type {
    if types.len() == 0 {
        Type::Unknown
    } else if types.len() == 1 {
        types[0]
    } else if whole_type(types[0]) && whole_type(types[1]) {
        Type::Long
    } else if number_type(types[0]) && number_type(types[1]) {
        Type::Real
    } else {
        types[0]
    }
}

/// The type a function of KQL gives.
pub(in crate::kql) open spec fn builtin_type(
    rows: RowsSay,
    name: Text,
    types: Seq<Type>,
    first_constant: Option<Value>,
    typed: Option<Type>,
    columns: Seq<(Text, Type)>,
) -> Type {
    let first = if types.len() > 0 {
        types[0]
    } else {
        Type::Unknown
    };
    if conversion_target(name) is Some {
        conversion_target(name)->0
    } else if name == "abs"@ && types.len() == 1 && first == Type::Int {
        // As measured, `abs` of an `int` is a `long`.
        Type::Long
    } else if name == "round"@ && whole_type(first) {
        // Kusto's analyser 12.4.1: `round(i)` is an `int`, `round(l)`,
        // `round(l, 2)` and `round(5)` a `long`.
        first
    } else if is_parse_json(name) || name == "split"@ || name == "extract_all"@ || name
        == "extractall"@ || name == "bag_pack"@ || name == "pack"@ || name == "pack_dictionary"@
        || name == "pack_array"@ || name == "range"@ || name == "array_slice"@ {
        Type::Dyn
    } else if (name == "iff"@ || name == "iif"@) && types.len() == 3 {
        either_type(types[1], types[2])
    } else if name == "case"@ {
        case_type(types)
    } else if name == "coalesce"@ {
        any_type(types)
    } else if name == "strcat"@ || name == "strcat_delim"@ || name == "substring"@ || name
        == "replace_string"@ || name == "replace"@ || name == "replace_regex"@ || name == "trim"@
        || name == "trim_start"@ || name == "trim_end"@ || name == "format_datetime"@ {
        Type::Str
    } else if name == "extract"@ || name == "extract_json"@ || name == "extractjson"@ {
        match typed {
            Some(ty) => ty,
            None => Type::Str,
        }
    } else if name == "isnull"@ || name == "isnotnull"@ || name == "notnull"@ || name == "isempty"@
        || name == "isnotempty"@ || name == "notempty"@ || name == "not"@ {
        Type::Bool
    } else if name == "now"@ || name == "ago"@ || name == "datetime_add"@ || name
        == "ingestion_time"@ {
        Type::Time
    } else if name == "bin"@ || name == "floor"@ {
        binned_type(types)
    } else if name == "toscalar"@ || name == "materialize"@ {
        first
    } else if name == "column_ifexists"@ || name == "columnifexists"@ {
        match first_constant {
            Some(Value::Str(column)) if found(columns, doubled(column)) is Some => found(
                columns,
                doubled(column),
            )->0,
            _ => if types.len() > 1 {
                types[1]
            } else {
                Type::Unknown
            },
        }
    } else if name == "datetime_diff"@ && of_weeks(first_constant) {
        Type::Real
    } else if name == "datetime_diff"@ || name == "datetime_part"@ || name == "datepart"@ {
        Type::Long
    } else {
        match row_for(rows, "function"@, name, types.len()) {
            Some(row) => match row.gives {
                Some(gives) => if gives == "all"@ {
                    any_type(types)
                } else if gives == "first"@ {
                    first
                } else {
                    type_named(gives)
                },
                None => Type::Unknown,
            },
            None => Type::Unknown,
        }
    }
}

// ------------------------------------------------------------------ conversions, null and empty
/// `to…(a)`: the row of the conversion. `todecimal` of a text is null for
/// "nan", which `toreal` reads.
pub(in crate::kql) open spec fn to_call(
    q: Asked,
    name: Text,
    a: Comes,
    from: Type,
    to: Type,
) -> Comes {
    if name == "todecimal"@ && (from == Type::Str || loose(from)) {
        by_row(
            q,
            "conversion"@,
            "text::decimal"@,
            seq![converted(q, a, from, Type::Str), converted(q, a, from, Type::Real)],
        )
    } else {
        converted(q, a, from, to)
    }
}

/// `parse_json(tostring(x))`: x, but for a text, which is parsed.
pub(in crate::kql) open spec fn reparsed(q: Asked, x: Comes) -> Comes {
    either_revived(by_row(q, "conversion"@, "dynamic::reparsed"@, seq![x]))
}

/// `parse_json`: of a text the row's, its strings read as KQL reads JSON
/// ([`either_revived`]); of a `dynamic` itself, also where it is a string. As
/// measured, `"x"` is the text "x", "" and `null` are null, and `{a:1}` and
/// `[1,` stay texts. A column of no known type may be a string, which is
/// parsed.
///
/// A text that names a key twice, and one of a number past the greatest double,
/// is what the engine is asked (the row's box): KQL reads the last over rows
/// (`print` of constants reads the first, and its `tostring` has both), and an
/// infinity (#6159).
///
/// Known difference (#5624): a `dynamic` string that the query writes may also
/// be parsed.
pub(in crate::kql) open spec fn parsed(q: Asked, a: Comes, from: Type, written: bool) -> Comes {
    if from == Type::Str {
        either_revived(by_row(q, "function"@, "parse_json"@, seq![a]))
    } else if from == Type::Unknown || (from == Type::Dyn && written) {
        either(a, reparsed(q, a))
    } else {
        a
    }
}

/// The other truth value; null stays.
pub(in crate::kql) open spec fn denied(v: Value) -> Value {
    match one(v) {
        Value::Bool(b) => Value::Bool(!b),
        _ => Value::Missing,
    }
}

/// The outcomes of a test that is a value: anything else is null.
pub(in crate::kql) open spec fn as_test(may: Comes) -> Comes {
    told_value(told_truth(may))
}

/// `isnull(a)`: "a `string` is never null", whatever it is, so its row reads nothing.
pub(in crate::kql) open spec fn null_of(q: Asked, a: Comes, ty: Type) -> Comes {
    by_row(
        q,
        "conversion"@,
        null_row(ty),
        if ty == Type::Str {
            Seq::empty()
        } else {
            seq![a]
        },
    )
}

/// `isempty(a)`.
pub(in crate::kql) open spec fn empty_of(q: Asked, a: Comes, ty: Type) -> Comes {
    by_row(q, "conversion"@, empty_row(ty), seq![a])
}

/// The row of `isnull`. As measured, `[]` is not null, which a `dynamic` may hold.
pub(in crate::kql) open spec fn null_row(ty: Type) -> Text {
    if ty == Type::Str {
        "isnull::string"@
    } else if ty == Type::Unknown {
        "isnull::unknown"@
    } else if ty == Type::Dyn {
        "isnull::dynamic"@
    } else {
        "isnull::other"@
    }
}

/// `isempty`.
pub(in crate::kql) open spec fn empty_row(ty: Type) -> Text {
    if ty == Type::Str {
        "isempty::string"@
    } else if loose(ty) {
        "isempty::dynamic"@
    } else {
        "isempty::other"@
    }
}

// ------------------------------------------------------------------ choices and joined texts
/// Whether a value is true.
pub(in crate::kql) open spec fn is_true(v: Value) -> bool {
    one(v) == Value::Bool(true)
}

/// A value of a choice as the choice's type: the typed side wins, and a
/// `dynamic` is converted to it.
///
/// Known difference (#5624): a `dynamic` beside a number, a `bool` or a time
/// in `iff`, `case` or `coalesce` may stay as it is.
pub(in crate::kql) open spec fn taken(q: Asked, a: Comes, from: Type, to: Type) -> Comes {
    let made = converted(q, a, from, to);
    if loose(from) && (number_type(to) || to == Type::Bool || to == Type::Time || to
        == Type::Span) {
        either(made, a)
    } else {
        made
    }
}

/// `case` from the argument with this number on: the value after the first
/// condition that is true, else the last.
pub(in crate::kql) open spec fn case_from(
    q: Asked,
    args: Seq<Comes>,
    types: Seq<Type>,
    to: Type,
    i: nat,
) -> Comes
    decreases args.len() - i,
{
    if i + 2 < args.len() {
        let then = taken(q, args[i + 1int], types[i + 1int], to);
        let rest = case_from(q, args, types, to, i + 2);
        bind(
            converted(q, args[i as int], types[i as int], Type::Bool),
            |c: Value|
                if is_true(c) {
                    then
                } else {
                    rest
                },
        )
    } else {
        taken(q, args[i as int], types[i as int], to)
    }
}

/// The first value that is neither null nor "", and where all are one of
/// those, the last as it is.
pub(in crate::kql) open spec fn first_present(values: Seq<Value>) -> Value
    decreases values.len(),
{
    if values.len() == 0 {
        Value::Missing
    } else if values.len() == 1 {
        values[0]
    } else if values[0] is Missing || values[0] == Value::Str(Seq::empty()) {
        first_present(values.drop_first())
    } else {
        values[0]
    }
}

/// The texts of some values joined with a separator.
pub(in crate::kql) open spec fn joined_values(values: Seq<Value>, by: Text) -> Value {
    Value::Str(joined(values.map_values(|v: Value| text_of(v)), by))
}

/// What the values of a call come to as texts.
pub(in crate::kql) open spec fn as_texts(
    q: Asked,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Seq<Comes> {
    Seq::new(
        args.len(),
        |i: int|
            as_written(converted(q, args[i], types[i], Type::Str), types[i], Type::Str, consts[i]),
    )
}

/// Texts one after another.
pub(in crate::kql) open spec fn joined_all(texts: Seq<Comes>) -> Comes {
    of_all(texts, joining())
}

/// What makes one text of some with the first of them between each two of the others.
pub(in crate::kql) open spec fn delimiting() -> spec_fn(Seq<Value>) -> Value {
    |v: Seq<Value>| joined_values(v.drop_first(), text_of(v[0]))
}

/// What makes one text of some.
pub(in crate::kql) open spec fn joining() -> spec_fn(Seq<Value>) -> Value {
    |v: Seq<Value>| joined_values(v, Seq::empty())
}

/// What `replace_string` makes of a text, the text looked for and the one in its place: an
/// empty text is in none.
pub(in crate::kql) open spec fn swapped_of(v: Seq<Value>) -> Value {
    if text_of(v[1]).len() == 0 {
        Value::Str(text_of(v[0]))
    } else {
        Value::Str(swapped(text_of(v[0]), text_of(v[1]), text_of(v[2]), Case::Exact, false))
    }
}

/// `replace_string`.
pub(in crate::kql) open spec fn swapped_all(texts: Seq<Comes>) -> Comes {
    of_all(texts, swapping())
}

/// What makes [`swapped_of`] of some.
pub(in crate::kql) open spec fn swapping() -> spec_fn(Seq<Value>) -> Value {
    |v: Seq<Value>| swapped_of(v)
}

// ------------------------------------------------------------------ parts of texts
/// A place in something of this length, kept inside it.
pub(in crate::kql) open spec fn clamped(at: int, low: int, high: int) -> int {
    if at < low {
        low
    } else if at > high {
        high
    } else {
        at
    }
}

/// `substring`: from a place counted from 0, from the end when negative, so
/// many characters or all. A character is a code point. As measured, a start
/// outside the text, also one further back than it is long, gives "" (Microsoft's
/// page says only that a negative one counts from the end), and so does a
/// negative length.
pub(in crate::kql) open spec fn cut_text(s: Text, start: int, count: Option<int>) -> Text {
    let from = if start < 0 {
        start + s.len()
    } else {
        start
    };
    if 0 <= from <= s.len() {
        let to = match count {
            Some(n) => clamped(from + n, from, s.len() as int),
            None => s.len() as int,
        };
        s.subrange(from, to)
    } else {
        Seq::empty()
    }
}

/// A place or a count in a text: a whole number. Of a `bool` nothing is said:
/// Kusto's analyser 12.4.1 refuses one there (KS134 of `substring(s, true)` and
/// `substring(s, 1, true)`), and no answer of Kusto's engine is recorded.
pub(in crate::kql) open spec fn placed(v: Value) -> Option<int> {
    whole(v)
}

/// `substring(s, start)` and `substring(s, start, count)`.
pub(in crate::kql) open spec fn substring(s: Comes, args: Seq<Comes>) -> Comes {
    bind(
        s,
        |s: Value|
            bind(
                args[1],
                |start: Value|
                    match placed(start) {
                        // As measured, of a null start or count "".
                        None => if one(start) is Missing {
                            just(Value::Str(Seq::empty()))
                        } else {
                            anything()
                        },
                        Some(start) => if args.len() < 3 {
                            just(Value::Str(cut_text(text_of(s), start, None)))
                        } else {
                            bind(
                                args[2],
                                |count: Value|
                                    match placed(count) {
                                        None => if one(count) is Missing {
                                            just(Value::Str(Seq::empty()))
                                        } else {
                                            anything()
                                        },
                                        Some(n) => just(
                                            Value::Str(cut_text(text_of(s), start, Some(n))),
                                        ),
                                    },
                            )
                        },
                    },
            ),
    )
}

/// `split(s, by)` and `split(s, by, at)`: the parts, or the one at a place as a
/// list, and past the end null. As measured: the place -1 is all of them; so is
/// one below it over rows, where `print` of constants gives null; over rows a
/// null place is all of them too, where `print` takes it for 0; and an empty
/// delimiter gives the whole text as the one part.
pub(in crate::kql) open spec fn split_text(s: Comes, by: Comes, args: Seq<Comes>) -> Comes {
    bind(
        s,
        |s: Value|
            bind(
                by,
                |by: Value|
                    {
                        let parts = split(text_of(s), text_of(by)).map_values(
                            |p: Text| Value::Str(p),
                        );
                        if args.len() < 3 {
                            just(Value::List(parts))
                        } else {
                            bind(args[2], |at: Value| part_at(parts, at))
                        }
                    },
            ),
    )
}

/// What the third argument of `split` picks of the parts.
pub(in crate::kql) open spec fn part_at(parts: Seq<Value>, at: Value) -> Comes {
    let all = just(Value::List(parts));
    match whole(at) {
        Some(at) => if at == -1 {
            all
        } else if at < -1 {
            either(all, just(Value::Missing))
        } else if at < parts.len() {
            just(Value::List(seq![parts[at]]))
        } else {
            just(Value::Missing)
        },
        None => if at is Missing {
            either(all, just(Value::List(parts.take(1))))
        } else {
            anything()
        },
    }
}

/// The rewrite of `replace_regex`, where `\1` is a group and `\\` a `\`, as
/// the definition of a module writes it, where `$1` is a group. Any other `\`
/// stays, with what follows it.
pub(in crate::kql) open spec fn dollars(rewrite: Text) -> Text
    decreases rewrite.len(),
{
    if rewrite.len() == 0 {
        rewrite
    } else if rewrite.len() >= 2 && rewrite[0] == '\\' && '0' <= rewrite[1] <= '9' {
        seq!['$', rewrite[1]] + dollars(rewrite.skip(2))
    } else if rewrite.len() >= 2 && rewrite[0] == '\\' && rewrite[1] == '\\' {
        seq!['\\'] + dollars(rewrite.skip(2))
    } else if rewrite[0] == '$' {
        seq!['$', '$'] + dollars(rewrite.skip(1))
    } else {
        seq![rewrite[0]] + dollars(rewrite.skip(1))
    }
}

/// Whether a rewrite has a `\` that no group's number follows, which a module
/// may decline.
pub(in crate::kql) open spec fn odd_rewrite(rewrite: Text) -> bool {
    exists|i: int|
        0 <= i < rewrite.len() && #[trigger] rewrite[i] == '\\' && !(i + 1 < rewrite.len() && '0'
            <= rewrite[i + 1] <= '9')
}

/// `replace_regex(s, pattern, rewrite)`: every match.
pub(in crate::kql) open spec fn replaced_pattern(s: Comes, pattern: Text, rewrite: Text) -> Comes {
    bind(
        s,
        |s: Value|
            match regex_matches(
                Dialect::Kusto,
                pattern,
                Seq::empty(),
                Case::Exact,
                Asks::Groups,
                text_of(s),
            ) {
                Some(matches) => just(
                    Value::Str(rewritten(text_of(s), matches, dollars(rewrite), 0, false)),
                ),
                None => anything(),
            },
    )
}

/// `extract(pattern, group, s)`: the group of the first match, group 0 being
/// all of it; "" without a match.
pub(in crate::kql) open spec fn extracted(s: Comes, pattern: Text, group: nat) -> Comes {
    bind(
        s,
        |s: Value|
            match regex_matches(
                Dialect::Kusto,
                pattern,
                Seq::empty(),
                Case::Exact,
                Asks::First,
                text_of(s),
            ) {
                Some(matches) => just(
                    Value::Str(
                        if matches.len() == 0 {
                            Seq::empty()
                        } else {
                            group_text(numbered_group(matches[0], group))
                        },
                    ),
                ),
                None => anything(),
            },
    )
}

/// The same, null where no match has the group.
pub(in crate::kql) open spec fn grouped(s: Comes, pattern: Text, group: nat) -> Comes {
    bind(
        s,
        |s: Value|
            match regex_matches(
                Dialect::Kusto,
                pattern,
                Seq::empty(),
                Case::Exact,
                Asks::First,
                text_of(s),
            ) {
                Some(matches) => just(
                    if matches.len() == 0 {
                        Value::Missing
                    } else {
                        match numbered_group(matches[0], group) {
                            Some(of) => Value::Str(of),
                            None => Value::Missing,
                        }
                    },
                ),
                None => anything(),
            },
    )
}

/// `extract(pattern, group, s, typeof(dynamic))`. As measured, Kusto has two answers, by where in
/// its plan the call is made (#6145): over the rows of a table as they are stored, the group's
/// text, `"5"` (a time where it is one), and null where no match has the group; over a value that
/// is no row's, over rows that an earlier stage gathered or cut (`summarize`, `join`, `sort`,
/// `take`, `top`, `distinct`, `serialize`, `partition`), and of a column that the query gives one
/// value (`extend`, `where s == "…"`), what `parse_json` reads in it, `5`.
///
/// Known difference (#5624): a module has the first for every column and for a text that the query
/// computes, and the second for a text that the query writes alone.
pub(in crate::kql) open spec fn extracted_dynamic(
    q: Asked,
    s: Comes,
    pattern: Text,
    group: nat,
) -> Comes {
    either(
        either_revived(grouped(s, pattern, group)),
        parsed(q, extracted(s, pattern, group), Type::Str, false),
    )
}

/// `extract_all(pattern, s)` of a pattern with one group: the group of each
/// match, and null without one. Of more groups it is unsaid.
pub(in crate::kql) open spec fn extracted_all(s: Comes, pattern: Text) -> Comes {
    match read_pattern(Dialect::Kusto, pattern, Seq::empty(), Case::Exact, Asks::Groups) {
        Some(read) if read.groups == 1 => bind(
            s,
            |s: Value|
                match regex_matches(
                    Dialect::Kusto,
                    pattern,
                    Seq::empty(),
                    Case::Exact,
                    Asks::Groups,
                    text_of(s),
                ) {
                    Some(matches) => {
                        let found = captured(matches, CaptureGroup::Number(1));
                        just(
                            if found.len() == 0 {
                                Value::Missing
                            } else {
                                Value::List(found)
                            },
                        )
                    },
                    None => anything(),
                },
        ),
        _ => anything(),
    }
}

// ------------------------------------------------------------------ a JSON path
/// Where the next step of a path starts, from `from` on.
pub(in crate::kql) open spec fn next_step(path: Text, from: nat) -> nat
    decreases path.len() - from,
{
    if from >= path.len() || path[from as int] == '.' || path[from as int] == '[' {
        from
    } else {
        next_step(path, from + 1)
    }
}

/// The steps of a path after its `$`: `.name`, `['name']` and `[0]`.
pub(in crate::kql) open spec fn path_steps(path: Text) -> Option<Seq<Value>>
    decreases path.len(),
{
    if path.len() == 0 {
        Some(Seq::empty())
    } else {
        let (step, end) = if path[0] == '.' {
            let end = next_step(path, 1);
            (Some(Value::Str(path.subrange(1, end as int))), end)
        } else if path.len() > 2 && path[0] == '[' && (path[1] == '\'' || path[1] == '"') {
            match find(path, seq![path[1], ']'], 2) {
                Some(close) => (Some(Value::Str(path.subrange(2, close as int))), close + 2),
                None => (None, 0),
            }
        } else if path[0] == '[' {
            match find(path, seq![']'], 1) {
                Some(close) => {
                    let digits = path.subrange(1, close as int);
                    if digits.len() > 0 && forall|i: int|
                        0 <= i < digits.len() ==> '0' <= #[trigger] digits[i] <= '9' {
                        (Some(Value::Int(digits_value(digits) as int)), close + 1)
                    } else {
                        (None, 0)
                    }
                },
                None => (None, 0),
            }
        } else {
            (None, 0)
        };
        if step is Some && 0 < end <= path.len() {
            match path_steps(path.skip(end as int)) {
                Some(rest) => Some(seq![step->0] + rest),
                None => None,
            }
        } else {
            None
        }
    }
}

/// What a value has at the end of a path's steps, each a member or an element
/// as of a `dynamic`.
pub(in crate::kql) open spec fn walked(v: Comes, steps: Seq<Value>) -> Comes
    decreases steps.len(),
{
    if steps.len() == 0 {
        v
    } else {
        walked(indexed(v, Type::Dyn, false, just(steps[0])), steps.drop_first())
    }
}

/// What a text of JSON holds, by the row that opens one: nothing of a text that is none, and of one
/// that a module does not read (a key twice, a number past the greatest double) what the engine is
/// asked (#6159).
pub(in crate::kql) open spec fn json_held(q: Asked, s: Comes) -> Comes {
    by_row(q, "conversion"@, "string::json"@, seq![s])
}

/// The member of an object under a name, the last of that name.
pub(in crate::kql) open spec fn member_of(items: Seq<(Text, Json)>, name: Text) -> Option<Json>
    decreases items.len(),
{
    if items.len() == 0 {
        None
    } else if items.last().0 == name {
        Some(items.last().1)
    } else {
        member_of(items.drop_last(), name)
    }
}

/// What the JSON itself has at the end of a path's steps, where `null` is
/// apart from nothing.
pub(in crate::kql) open spec fn json_at(j: Json, steps: Seq<Value>) -> Option<Json>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Some(j)
    } else {
        match (j, steps[0]) {
            (Json::Object(items), Value::Str(name)) => match member_of(items, name) {
                Some(x) => json_at(x, steps.drop_first()),
                None => None,
            },
            (Json::List(items), Value::Int(n)) => if 0 <= n < items.len() {
                json_at(items[n], steps.drop_first())
            } else {
                None
            },
            _ => None,
        }
    }
}

/// The text that KQL gives of a number with a fraction or an exponent, a list
/// or a bag at the end of a path: over rows as the JSON writes it (`1.50`), of
/// constants as KQL writes the value. None where nobody says.
pub(in crate::kql) uninterp spec fn json_written(text: Text, steps: Seq<Value>) -> Option<Text>;

/// Whether an outcome is what stands at a path, as the JSON writes it.
pub(in crate::kql) open spec fn written_out(text: Text, steps: Seq<Value>, f: Fate<Value>) -> bool {
    json_written(text, steps) matches Some(s) && f == Ok::<Value, Stop>(Value::Str(s))
}

/// What else `extract_json` may give of a text: "null" of a `null` at the path, and a
/// number with a fraction, a list or a bag as the JSON writes it. So is a zero: `-0` is `"-0"`.
pub(in crate::kql) open spec fn path_written(text: Text, steps: Seq<Value>) -> Comes {
    |f: Fate<Value>|
        read_json(text) matches Some(j) && match json_at(j, steps) {
            Some(Json::Null) => f == Ok::<Value, Stop>(Value::Str("null"@)),
            Some(Json::Real(_)) | Some(Json::List(_)) | Some(Json::Object(_)) => written_out(
                text,
                steps,
                f,
            ),
            Some(Json::Int(n)) => n == 0 && written_out(text, steps, f),
            _ => false,
        }
}

/// What stands at a path of a text of JSON, as `tostring` gives it: "" of nothing. Of a key that
/// a text names twice the last is read, as measured over rows.
pub(in crate::kql) open spec fn path_said(q: Asked, s: Comes, steps: Seq<Value>) -> Comes {
    mapped(
        converted(q, walked(json_held(q, s), steps), Type::Dyn, Type::Str),
        |v: Value|
            if v is Missing {
                Value::Str(Seq::empty())
            } else {
                v
            },
    )
}

/// `extract_json`: `tostring` of what stands at the path, and "null" of a `null`.
///
/// Known difference (#5624): a `null` at the path may read as absent, and a
/// number (`-0` too), a list or a bag may be written as a module writes it, not as the
/// JSON does ([`json_written`]).
pub(in crate::kql) open spec fn at_path(q: Asked, s: Comes, steps: Seq<Value>) -> Comes {
    either(path_said(q, s, steps), bind(s, |v: Value| path_written(text_of(v), steps)))
}

// ------------------------------------------------------------------ trims and arrays
/// Without one match of the pattern at the start, as measured.
pub(in crate::kql) open spec fn without_start(pattern: Text, s: Text) -> Option<Text> {
    match regex_matches(
        Dialect::Kusto,
        "^(?:"@ + pattern + ")"@,
        Seq::empty(),
        Case::Exact,
        Asks::First,
        s,
    ) {
        Some(matches) => Some(
            if matches.len() > 0 && matches[0].start == 0 && matches[0].end <= s.len() {
                s.skip(matches[0].end as int)
            } else {
                s
            },
        ),
        None => None,
    }
}

/// Without one match of the pattern at the end.
pub(in crate::kql) open spec fn without_end(pattern: Text, s: Text) -> Option<Text> {
    match regex_matches(
        Dialect::Kusto,
        "(?:"@ + pattern + ")$"@,
        Seq::empty(),
        Case::Exact,
        Asks::First,
        s,
    ) {
        Some(matches) => Some(
            if matches.len() > 0 && matches[0].start <= s.len() && matches[0].end == s.len() {
                s.take(matches[0].start as int)
            } else {
                s
            },
        ),
        None => None,
    }
}

/// `trim`, `trim_start` and `trim_end`.
pub(in crate::kql) open spec fn trimmed(name: Text, pattern: Text, s: Comes) -> Comes {
    bind(
        s,
        |s: Value|
            {
                let start = if name == "trim_end"@ {
                    Some(text_of(s))
                } else {
                    without_start(pattern, text_of(s))
                };
                let end = match start {
                    Some(t) => if name == "trim_start"@ {
                        Some(t)
                    } else {
                        without_end(pattern, t)
                    },
                    None => None,
                };
                match end {
                    Some(t) => just(Value::Str(t)),
                    None => anything(),
                }
            },
    )
}

/// `array_slice(a, start, end)`: both ends inside, negative from the end, and
/// what is no array is null. Measured.
pub(in crate::kql) open spec fn sliced(v: Value, start: int, end: int) -> Value {
    match v {
        Value::List(items) => {
            let n = items.len() as int;
            let from = clamped(
                if start < 0 {
                    start + n
                } else {
                    start
                },
                0,
                n,
            );
            let to = clamped(
                if end < 0 {
                    end + n + 1
                } else {
                    end + 1
                },
                from,
                n,
            );
            Value::List(items.subrange(from, to))
        },
        _ => Value::Missing,
    }
}

/// So many numbers, times or spans, a step apart; null where the step leads
/// away from the end.
pub(in crate::kql) open spec fn steps_of(
    from: int,
    to: int,
    step: int,
    make: spec_fn(int) -> Value,
) -> Value {
    let up = step > 0 && from <= to;
    let down = step < 0 && from >= to;
    if up || down {
        let count = if up {
            (to - from) / step + 1
        } else {
            (from - to) / (-step) + 1
        };
        Value::List(Seq::new(count as nat, |i: int| make(from + i * step)))
    } else {
        Value::Missing
    }
}

/// `range(from, to)` and `range(from, to, step)` of constants.
pub(in crate::kql) open spec fn range_of(from: Value, to: Value, step: Option<Value>) -> Option<
    Value,
> {
    match (from, to, step) {
        (Value::Int(a), Value::Int(b), None) => Some(steps_of(a, b, 1, |n: int| Value::Int(n))),
        (Value::Int(a), Value::Int(b), Some(Value::Int(s))) if s != 0 => Some(
            steps_of(a, b, s, |n: int| Value::Int(n)),
        ),
        (Value::Time(a), Value::Time(b), Some(Value::Duration(s))) if s != 0 => Some(
            steps_of(a, b, s, |n: int| Value::Time(n)),
        ),
        (Value::Duration(a), Value::Duration(b), Some(Value::Duration(s))) if s != 0 => Some(
            steps_of(a, b, s, |n: int| Value::Duration(n)),
        ),
        _ => None,
    }
}

// ------------------------------------------------------------------ bags
/// The bag of keys and values in turn; a null value stays and a key "" is
/// left out, as measured.
pub(in crate::kql) open spec fn bag(values: Seq<Value>) -> Record
    decreases values.len(),
{
    if values.len() < 2 {
        Seq::empty()
    } else {
        let before = bag(values.take(values.len() - 2));
        let key = text_of(values[values.len() - 2]);
        if key.len() == 0 {
            before
        } else {
            with(before, key, values.last())
        }
    }
}

/// Whether a bag is given a key "", which a module may decline.
pub(in crate::kql) open spec fn empty_key(consts: Seq<Option<Value>>) -> bool {
    exists|i: int|
        0 <= i < consts.len() && i % 2 == 0 && #[trigger] consts[i] == Some(
            Value::Str(Seq::empty()),
        )
}

/// Whether every key of a bag is a constant.
pub(in crate::kql) open spec fn keys_written(consts: Seq<Option<Value>>) -> bool {
    consts.len() % 2 == 0 && forall|i: int|
        0 <= i < consts.len() && i % 2 == 0 ==> (#[trigger] consts[i] matches Some(Value::Str(_)))
}

// ------------------------------------------------------------------ `bin`
/// Whether a width is a number or a span that is not positive.
pub(in crate::kql) open spec fn not_positive(w: Value) -> bool {
    match w {
        Value::Int(k) => k <= 0,
        Value::Duration(k) => k <= 0,
        _ => false,
    }
}

/// Whether a width is a `real` that is not above 0.
pub(in crate::kql) open spec fn real_not_positive(w: Value) -> bool {
    w is Real && fraction(w).0 <= 0
}

/// Whether a whole number of a period is a length that 64 bits of
/// nanoseconds hold; a period of months always is.
pub(in crate::kql) open spec fn length_fits(period: Text, n: int) -> bool {
    match period_size(period) {
        Some(size) => fits(n * size),
        None => true,
    }
}

/// `round(x)` and `round(x, digits)` of a whole number. With no digits, or with
/// digits of 0 or more, the number itself, of its type: "the rounded number to
/// the specified precision", and Kusto's analyser types it as the number. With
/// fewer than 0, or digits that are no whole number (a null), the answer is
/// open: Microsoft's page shows only `real`s there (`round(21.5, -1)` is 20),
/// so the row `round::2` or the box. The digits are read by their value, so
/// `round(5, 1+1)` is 5; Kusto's analyser accepts it and `round(5, int(null))`,
/// typed `long`, and refuses only digits of a column (KS129).
pub(in crate::kql) open spec fn rounded_whole(
    q: Asked,
    args: Seq<Comes>,
    types: Seq<Type>,
) -> Comes {
    if args.len() == 1 {
        args[0]
    } else {
        let open = either(by_its_row(q, "round"@, args, types), by_box(q, "round"@, args));
        bind(
            args[1],
            |digits: Value|
                match one(digits) {
                    Value::Int(k) => if k >= 0 {
                        args[0]
                    } else {
                        open
                    },
                    _ => open,
                },
        )
    }
}

/// `bin(v, w)` of such a width, as measured: of a whole number or a span by a
/// negative one the width times the rounded-down quotient; of 0, and of a
/// `datetime`, null.
pub(in crate::kql) open spec fn binned_back(v: Value, w: Value) -> Value {
    match (one(v), w) {
        (Value::Int(a), Value::Int(b)) => if b < 0 {
            Value::Int(((-a) / (-b)) * b)
        } else {
            Value::Missing
        },
        (Value::Duration(a), Value::Duration(b)) => if b < 0 {
            Value::Duration(((-a) / (-b)) * b)
        } else {
            Value::Missing
        },
        _ => Value::Missing,
    }
}

/// What a row of `bin` that takes the start of one bin gives of such a start. Whichever that
/// is, the bins are the same (`checks::lemma_same_bins`); the first, in the year 1, is a time
/// that no module can write.
pub(in crate::kql) open spec fn binned_from(
    q: Asked,
    row: Text,
    v: Comes,
    w: Comes,
    width: Value,
) -> Comes {
    |f: Fate<Value>|
        exists|at: int| #[trigger]
            starts_a_bin(at, width) && by_row(
                q,
                "function"@,
                row,
                seq![v, w, just(Value::Time(at))],
            )(f)
}

// ------------------------------------------------------------------ the call
/// A function by its row, its arguments converted to the row's types; the box
/// of its name where the profile has none for it.
pub(in crate::kql) open spec fn by_its_row(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
) -> Comes {
    match row_for(q.rows, "function"@, name, args.len()) {
        Some(of) => by_row(
            q,
            "function"@,
            name,
            Seq::new(
                args.len(),
                |i: int|
                    if of.takes.len() == 0 {
                        args[i]
                    } else {
                        let want = if i < of.takes.len() {
                            of.takes[i]
                        } else {
                            of.takes.last()
                        };
                        if want == "any"@ {
                            args[i]
                        } else {
                            converted(q, args[i], types[i], type_named(want))
                        }
                    },
            ),
        ),
        None => by_box(q, name, args),
    }
}

// ------------------------------------------------------------------ a value that is no list
/// Whether a function reads this argument as a list: both of the set and the array that it
/// puts together, else the one it looks into (#6021).
pub(in crate::kql) open spec fn reads_a_list(name: Text, i: int) -> bool {
    ||| name == "array_concat"@ || name == "array_concat::made"@ || name == "set_union"@
    ||| i == 0 && (name == "array_length"@ || name == "arraylength"@ || name == "array_index_of"@
        || name == "set_has_element"@)
}

/// What such an argument that is no list counts as, by the function.
pub(in crate::kql) open spec fn unlisted(name: Text) -> Unlisted {
    if name == "array_length"@ || name == "arraylength"@ {
        Unlisted::Nothing
    } else if name == "array_index_of"@ || name == "set_has_element"@ {
        Unlisted::Bag
    } else {
        Unlisted::Empty
    }
}

/// A list, or nothing, as such an argument; of any other value what [`Unlisted`] says. As
/// measured: `array_length` of a number, a text or a bag is null, `array_concat` and
/// `set_union` of one count `[]`, and `array_index_of` is -1 and `set_has_element` false, also
/// where the value looked for is null, which of a list gives null. An empty bag stands for
/// such a value there: the two rows tell it from a list, and find no text or number in it.
pub(in crate::kql) open spec fn list_or(kind: Unlisted, v: Value) -> Value {
    if v is List || v is Missing {
        v
    } else {
        match kind {
            Unlisted::Nothing => Value::Missing,
            Unlisted::Empty => Value::List(Seq::empty()),
            Unlisted::Bag => Value::Map(Seq::empty()),
        }
    }
}

/// What such an argument comes to, of this type, where the query writes this constant or
/// none. A value of no loose type is never a list, and KQL refuses the call.
///
/// Of what is no constant both the value and [`list_or`] of it are allowed: a column whose
/// lists are not known gives a list of one as its element, and the meaning does not know which
/// column that is.
pub(in crate::kql) open spec fn as_listed(
    kind: Unlisted,
    a: Comes,
    ty: Type,
    c: Option<Value>,
) -> Comes {
    if !loose(ty) {
        a
    } else {
        match c {
            Some(v) => if v is List {
                a
            } else if v is Missing {
                either(a, mapped(a, |v: Value| list_or(kind, v)))
            } else {
                mapped(a, |v: Value| list_or(kind, v))
            },
            None => either(a, mapped(a, |v: Value| list_or(kind, v))),
        }
    }
}

/// The arguments of a call, each that is read as a list as [`as_listed`].
pub(in crate::kql) open spec fn listed_arguments(
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Seq<Comes> {
    Seq::new(
        args.len(),
        |i: int|
            if reads_a_list(name, i) {
                as_listed(unlisted(name), args[i], types[i], consts[i])
            } else {
                args[i]
            },
    )
}

/// A function by its row, of the arguments as it reads them.
pub(in crate::kql) open spec fn by_listed_row(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
) -> Comes {
    by_its_row(q, name, listed_arguments(name, args, types, consts), types)
}

/// Whether a function reads other rows than its own.
pub(in crate::kql) open spec fn is_window(name: Text) -> bool {
    name == "prev"@ || name == "next"@ || name == "row_number"@ || name == "row_cumsum"@
}

/// What a function of KQL comes to. `typed` is the type a `typeof` asks for.
pub(in crate::kql) open spec fn builtin(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    typed: Option<Type>,
) -> Comes {
    let n = args.len();
    let to = builtin_type(
        q.rows,
        name,
        types,
        if n > 0 {
            consts[0]
        } else {
            None
        },
        typed,
        q.columns,
    );
    let text = |i: int|
        as_written(converted(q, args[i], types[i], Type::Str), types[i], Type::Str, consts[i]);
    let time = |i: int| converted(q, args[i], types[i], Type::Time);
    let texts = as_texts(q, args, types, consts);
    if conversion_target(name) is Some {
        if n == 1 {
            as_written(to_call(q, name, args[0], types[0], to), types[0], to, consts[0])
        } else {
            anything()
        }
    } else if is_parse_json(name) && n == 1 {
        parsed(q, args[0], types[0], written[0])
    } else if (name == "isnull"@ || name == "isnotnull"@ || name == "notnull"@) && n == 1 {
        let null = as_test(null_of(q, args[0], types[0]));
        if name == "isnull"@ {
            null
        } else {
            mapped(null, |v: Value| denied(v))
        }
    } else if (name == "isempty"@ || name == "isnotempty"@ || name == "notempty"@) && n == 1 {
        let empty = as_test(empty_of(q, args[0], types[0]));
        if name == "isempty"@ {
            empty
        } else {
            mapped(empty, |v: Value| denied(v))
        }
    } else if name == "not"@ && n == 1 {
        mapped(converted(q, args[0], types[0], Type::Bool), |v: Value| denied(v))
    } else if (name == "iff"@ || name == "iif"@) && n == 3 {
        case_from(q, args, types, to, 0)
    } else if name == "case"@ && n >= 3 && n % 2 == 1 {
        case_from(q, args, types, to, 0)
    } else if name == "coalesce"@ && n >= 1 {
        of_all(
            Seq::new(n, |i: int| taken(q, args[i], types[i], to)),
            |v: Seq<Value>| first_present(v),
        )
    } else if name == "strcat"@ && n >= 1 {
        joined_all(texts)
    } else if name == "strcat_delim"@ && n >= 2 {
        of_all(texts, delimiting())
    } else if name == "now"@ && n == 0 {
        just(Value::Time(q.now))
    } else if name == "now"@ && n == 1 {
        run_moved(q.now, Operation::Add, args[0], consts[0])
    } else if name == "ago"@ && n == 1 {
        run_moved(q.now, Operation::Subtract, args[0], consts[0])
    } else if name == "ingestion_time"@ && n == 0 {
        just(one(column(Value::Map(q.row), "$arrived"@)))
    } else if (name == "bin"@ || name == "floor"@) && n == 2 && consts[1] is Some {
        let width = consts[1]->0;
        let rows = if types[0] == Type::Time {
            binned_from(q, "bin::datetime"@, args[0], args[1], width)
        } else if loose(types[0]) {
            binned_from(q, "bin::unknown"@, args[0], args[1], width)
        } else {
            by_row(q, "function"@, "bin::other"@, seq![args[0], args[1]])
        };
        let back = either(mapped(args[0], |v: Value| binned_back(v, width)), by_box(q, name, args));
        if types[0] == Type::Dyn {
            // Kusto's analyser 12.4.1 refuses a `dynamic` value: KS127 of
            // `bin(d, 1h)`, KS137 of `bin(d, 2)` and `bin(d, 1.5)`.
            anything()
        } else if not_positive(width) && (whole_type(types[0]) || types[0] == Type::Time || types[0]
            == Type::Span) {
            back
        } else if not_positive(width) && loose(types[0]) {
            either(rows, back)
        } else if real_not_positive(width) || not_positive(width) {
            // Open: of a `real` width below 0, or 0, and of a `real` value
            // by a whole width that is not above 0, no answer of Kusto is
            // recorded ("a negative size gives null", Microsoft's page), so
            // the box of the call is meant too.
            either(rows, by_box(q, name, args))
        } else {
            rows
        }
    } else if (name == "column_ifexists"@ || name == "columnifexists"@) && n == 2 {
        match consts[0] {
            Some(Value::Str(column)) => match found(q.columns, doubled(column)) {
                Some(ty) => read(q, doubled(column), ty),
                None => if q.open {
                    either(read(q, doubled(column), Type::Unknown), args[1])
                } else {
                    args[1]
                },
            },
            _ => anything(),
        }
    } else if (name == "toscalar"@ || name == "materialize"@) && n == 1 {
        args[0]
    } else if name == "substring"@ && (n == 2 || n == 3) {
        // A start below 0 or one that is no constant may be left to KQL,
        // by the box of the call.
        let cut = substring(text(0), args);
        if consts[1] matches Some(Value::Int(k)) && k >= 0 {
            cut
        } else {
            either(cut, text_box(q, name, args))
        }
    } else if name == "split"@ && (n == 2 || n == 3) {
        split_text(text(0), text(1), args)
    } else if name == "replace_string"@ && n == 3 {
        swapped_all(texts)
    } else if (name == "replace_regex"@ || name == "replace"@) && n == 3 {
        // As measured, `replace("b", "-", s)` has the text last, `replace_regex(s, "b", "-")` first.
        let (of, what, new) = if name == "replace"@ {
            (2int, 0int, 1int)
        } else {
            (0int, 1int, 2int)
        };
        match (consts[what], consts[new]) {
            (Some(Value::Str(pattern)), Some(Value::Str(rewrite))) => {
                let replaced = replaced_pattern(text(of), pattern, rewrite);
                if odd_rewrite(rewrite) {
                    either(replaced, text_box(q, name, args))
                } else {
                    replaced
                }
            },
            _ => anything(),
        }
    } else if name == "extract"@ && (n == 3 || (n == 4 && typed is Some)) {
        match (consts[0], consts[1]) {
            (Some(Value::Str(pattern)), Some(Value::Int(group))) if group >= 0 => {
                let found = extracted(text(2), pattern, group as nat);
                if n == 4 && to == Type::Dyn {
                    extracted_dynamic(q, text(2), pattern, group as nat)
                } else if n == 4 {
                    converted(q, found, Type::Str, to)
                } else {
                    found
                }
            },
            _ => anything(),
        }
    } else if (name == "extract_all"@ || name == "extractall"@) && n == 2 {
        match consts[0] {
            Some(Value::Str(pattern)) => extracted_all(text(1), pattern),
            _ => anything(),
        }
    } else if (name == "extract_json"@ || name == "extractjson"@) && (n == 2 || (n == 3
        && typed is Some)) {
        match consts[0] {
            Some(Value::Str(path)) => if path.len() > 0 && path[0] == '$' && path_steps(
                path.drop_first(),
            ) is Some {
                let steps = path_steps(path.drop_first())->0;
                let found = at_path(q, text(1), steps);
                let typed_found = if n == 3 && to == Type::Dyn {
                    // As measured, a text there is read too: `{"a":"{}"}` gives a bag.
                    parsed(q, found, Type::Str, false)
                } else if n == 3 {
                    converted(q, found, Type::Str, to)
                } else {
                    found
                };
                either(
                    typed_found,
                    if to == Type::Str {
                        text_box(q, name, args)
                    } else {
                        by_box(q, name, args)
                    },
                )
            } else {
                anything()
            },
            _ => anything(),
        }
    } else if (name == "trim"@ || name == "trim_start"@ || name == "trim_end"@) && n == 2 {
        match consts[0] {
            Some(Value::Str(pattern)) => trimmed(name, pattern, text(1)),
            _ => anything(),
        }
    } else if name == "array_slice"@ && n == 3 {
        match (consts[1], consts[2]) {
            (Some(Value::Int(start)), Some(Value::Int(end))) => {
                let cut = mapped(
                    readings(args[0], types[0], written[0], true),
                    |v: Value| sliced(v, start, end),
                );
                // Bounds counted from different ends may be left to KQL.
                if (start < 0) != (end < 0) {
                    either(cut, by_box(q, name, args))
                } else {
                    cut
                }
            },
            _ => anything(),
        }
    } else if name == "format_datetime"@ && n == 2 {
        match consts[1] {
            Some(Value::Str(format)) => bind(
                time(0),
                |t: Value|
                    match one(t) {
                        Value::Time(at) => match stamp(format, at) {
                            Some(s) => just(Value::Str(s)),
                            None => anything(),
                        },
                        Value::Missing => just(Value::Str(Seq::empty())),
                        _ => anything(),
                    },
            ),
            _ => anything(),
        }
    } else if name == "datetime_add"@ && n == 3 {
        // As measured, a length past 292 years still moves the time:
        // `datetime_add('second', 10000000000, datetime(1700-01-01))` is
        // 2016-11-20T17:46:40Z, not null. A length that 64 bits of
        // nanoseconds do not hold may be left to KQL, by the box of the call.
        // The period is read in any letter case, as Microsoft's page writes
        // it: `Year`, `Day`.
        // Of two stops, the one `both` reports.
        match consts[0] {
            Some(Value::Str(period)) => bind_both(
                args[1],
                time(2),
                |k: Value, t: Value|
                    match whole(k) {
                        Some(k) => {
                            let unit = fold(Case::Ascii, period);
                            let at = of_time(just(t), |at: int| moved(unit, k, at));
                            if length_fits(unit, k) {
                                at
                            } else {
                                either(at, by_box(q, name, args))
                            }
                        },
                        None => anything(),
                    },
            ),
            _ => anything(),
        }
    } else if name == "datetime_diff"@ && n == 3 {
        match consts[0] {
            Some(Value::Str(period)) => difference(time(1), time(2), period),
            _ => anything(),
        }
    } else if (name == "datetime_part"@ || name == "datepart"@) && n == 2 {
        // The part is read in any letter case, as Microsoft's page writes it:
        // `Year`, `DayOfYear`.
        match consts[0] {
            Some(Value::Str(name)) => part(time(1), fold(Case::Ascii, name)),
            _ => anything(),
        }
    } else if (name == "bag_pack"@ || name == "pack"@ || name == "pack_dictionary"@)
        && keys_written(consts) {
        let packed = of_all(args, |v: Seq<Value>| Value::Map(bag(v)));
        if empty_key(consts) {
            either(packed, by_box(q, name, args))
        } else {
            packed
        }
    } else if name == "pack_array"@ {
        of_all(args, |v: Seq<Value>| Value::List(v))
    } else if name == "range"@ && (n == 2 || n == 3) {
        if consts[0] is Some && consts[1] is Some && (n == 2 || consts[2] is Some) {
            match range_of(
                consts[0]->0,
                consts[1]->0,
                if n == 3 {
                    consts[2]
                } else {
                    None
                },
            ) {
                Some(list) => if list is Missing {
                    either(just(list), by_box(q, name, args))
                } else {
                    just(list)
                },
                None => anything(),
            }
        } else {
            // Of bounds the query does not write: KQL's, by the box of the call.
            by_box(q, name, args)
        }
    } else if is_window(name) {
        // What the rows around it give is `meaning::window`'s; a call is not
        // asked of this.
        by_box(q, name, args)
    } else if name == "round"@ && (n == 1 || n == 2) && whole_type(types[0]) {
        rounded_whole(q, args, types)
    } else {
        by_listed_row(q, name, args, types, consts)
    }
}

} // verus!
