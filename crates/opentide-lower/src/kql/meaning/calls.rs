//! KQL's functions: those whose meaning depends on their arguments, and the
//! others by the profile's rows. Each is given what its arguments come to,
//! their types, and those of them that are constants.
#[cfg(verus_keep_ghost)]
use super::super::tree::{Argument, Says};
#[cfg(verus_keep_ghost)]
use super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::texts::text_of;
#[cfg(verus_keep_ghost)]
use super::times::{moved, of_time, part_of, period_of, stamp};
#[cfg(verus_keep_ghost)]
use super::values::{
    Rowed, anything, bind, by_row, converted, either, indexed, mapped, of_all, readings, row_of,
};
#[cfg(verus_keep_ghost)]
use super::{Asked, either_type, found, loose, read, type_named};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{captured, group_text, numbered_group, rewritten, swapped};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{json_text, shown, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, decimal, digits_value, find, joined, read_pattern, regex_matches, second, split,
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

/// The type that `typeof(…)` names.
pub(in crate::kql) open spec fn typeof_of(a: Argument) -> Option<Type> {
    match a {
        Argument::Of(e) => match e.says {
            Says::Call(c) => if c.name@ == "typeof"@ && c.args@.len() == 1 {
                match c.args@[0] {
                    Argument::Of(of) => match of.says {
                        Says::Name(n) => Some(type_named(n.text@)),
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

/// The name of the row a function has for this many arguments: `name::2`
/// before `name`.
pub(in crate::kql) open spec fn row_name(name: Text, arguments: nat) -> Text {
    let counted = name + "::"@ + decimal(arguments);
    if row_of("function"@, counted) is Some {
        counted
    } else {
        name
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

/// The type a function of KQL gives.
pub(in crate::kql) open spec fn builtin_type(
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
    } else if name == "bin"@ || name == "floor"@ || name == "toscalar"@ || name == "materialize"@ {
        first
    } else if name == "column_ifexists"@ || name == "columnifexists"@ {
        match first_constant {
            Some(Value::Str(column)) if found(columns, column) is Some => found(columns, column)->0,
            _ => if types.len() > 1 {
                types[1]
            } else {
                Type::Unknown
            },
        }
    } else if name == "datetime_diff"@ || name == "datetime_part"@ || name == "datepart"@ {
        Type::Long
    } else {
        match row_of("function"@, row_name(name, types.len())) {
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
    by_row(q, "conversion"@, "dynamic::reparsed"@, seq![x])
}

/// `parse_json`: of a text the row's; of a `dynamic` itself, or what its text
/// is parsed to. As measured, `"x"` is the text "x", "" and `null` are null, and
/// `{a:1}` and `[1,` stay texts. Of a key that a text names twice the last is
/// read over rows (`print` of constants reads the first, and its `tostring` has
/// both): the row says which.
pub(in crate::kql) open spec fn parsed(q: Asked, a: Comes, from: Type) -> Comes {
    if from == Type::Str {
        by_row(q, "function"@, row_name("parse_json"@, 1), seq![a])
    } else if loose(from) {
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

/// `isnull`: "a `string` is never null".
pub(in crate::kql) open spec fn null_row(ty: Type) -> Text {
    if ty == Type::Str {
        "isnull::string"@
    } else if ty == Type::Unknown {
        "isnull::unknown"@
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
        let then = converted(q, args[i + 1int], types[i + 1int], to);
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
        converted(q, args[i as int], types[i as int], to)
    }
}

/// The first value that is not null, and of strings not "".
pub(in crate::kql) open spec fn first_present(values: Seq<Value>, text: bool) -> Value
    decreases values.len(),
{
    if values.len() == 0 {
        if text {
            Value::Str(Seq::empty())
        } else {
            Value::Missing
        }
    } else if values[0] is Missing || (text && one(values[0]) == Value::Str(Seq::empty())) {
        first_present(values.drop_first(), text)
    } else {
        values[0]
    }
}

/// The texts of some values joined with a separator.
pub(in crate::kql) open spec fn joined_values(values: Seq<Value>, by: Text) -> Value {
    Value::Str(joined(values.map_values(|v: Value| text_of(v)), by))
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

/// `substring(s, start)` and `substring(s, start, count)`.
pub(in crate::kql) open spec fn substring(s: Comes, args: Seq<Comes>) -> Comes {
    bind(
        s,
        |s: Value|
            bind(
                args[1],
                |start: Value|
                    match whole(start) {
                        None => anything(),
                        Some(start) => if args.len() < 3 {
                            just(Value::Str(cut_text(text_of(s), start, None)))
                        } else {
                            bind(
                                args[2],
                                |count: Value|
                                    match whole(count) {
                                        None => anything(),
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

/// The rewrite of `replace_regex`, where `\1` is a group, as the definition of
/// a module writes it, where `$1` is.
pub(in crate::kql) open spec fn dollars(rewrite: Text) -> Text
    decreases rewrite.len(),
{
    if rewrite.len() == 0 {
        rewrite
    } else if rewrite.len() >= 2 && rewrite[0] == '\\' && '0' <= rewrite[1] <= '9' {
        seq!['$', rewrite[1]] + dollars(rewrite.skip(2))
    } else if rewrite.len() >= 2 && rewrite[0] == '\\' && rewrite[1] != '$' {
        seq![rewrite[1]] + dollars(rewrite.skip(2))
    } else if rewrite[0] == '$' {
        seq!['$', '$'] + dollars(rewrite.skip(1))
    } else {
        seq![rewrite[0]] + dollars(rewrite.skip(1))
    }
}

/// `replace_regex(s, pattern, rewrite)`: every match.
pub(in crate::kql) open spec fn replaced_pattern(s: Comes, pattern: Text, rewrite: Text) -> Comes {
    bind(
        s,
        |s: Value|
            match regex_matches(
                Dialect::Re2,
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
                Dialect::Re2,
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

/// `extract_all(pattern, s)` of a pattern with one group: the group of each
/// match, and null without one. Of more groups it is unsaid.
pub(in crate::kql) open spec fn extracted_all(s: Comes, pattern: Text) -> Comes {
    match read_pattern(Dialect::Re2, pattern, Seq::empty(), Case::Exact, Asks::Groups) {
        Some(read) if read.groups == 1 => bind(
            s,
            |s: Value|
                match regex_matches(
                    Dialect::Re2,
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

/// The text of what a path leads to; "" of nothing.
pub(in crate::kql) open spec fn path_text(v: Value) -> Value {
    match v {
        Value::Missing => Value::Str(Seq::empty()),
        Value::Str(s) => Value::Str(s),
        v => Value::Str(json_text(shown(v))),
    }
}

/// `extract_json`: what stands at the path, as a text; "" without it. Of a key
/// that a text names twice the last is read, as measured over rows.
pub(in crate::kql) open spec fn at_path(text: Text, steps: Seq<Value>) -> Comes {
    match read_json(text) {
        Some(j) => mapped(
            readings(walked(just(value_of(j)), steps), Type::Dyn, false, false),
            |v: Value| path_text(v),
        ),
        None => just(Value::Str(Seq::empty())),
    }
}

// ------------------------------------------------------------------ trims and arrays
/// Without one match of the pattern at the start, as measured.
pub(in crate::kql) open spec fn without_start(pattern: Text, s: Text) -> Option<Text> {
    match regex_matches(
        Dialect::Re2,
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
        Dialect::Re2,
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

/// So many numbers, times or spans, a step apart.
pub(in crate::kql) open spec fn steps_of(
    from: int,
    to: int,
    step: int,
    make: spec_fn(int) -> Value,
) -> Value {
    let count = if step > 0 && from <= to {
        (to - from) / step + 1
    } else if step < 0 && from >= to {
        (from - to) / (-step) + 1
    } else {
        0
    };
    Value::List(Seq::new(count as nat, |i: int| make(from + i * step)))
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
/// The bag of keys and values in turn; a null value stays, as measured.
pub(in crate::kql) open spec fn bag(values: Seq<Value>) -> Record
    decreases values.len(),
{
    if values.len() < 2 {
        Seq::empty()
    } else {
        let before = bag(values.take(values.len() - 2));
        with(before, text_of(values[values.len() - 2]), values.last())
    }
}

/// Whether every key of a bag is a constant.
pub(in crate::kql) open spec fn keys_written(consts: Seq<Option<Value>>) -> bool {
    consts.len() % 2 == 0 && forall|i: int|
        0 <= i < consts.len() && i % 2 == 0 ==> (#[trigger] consts[i] matches Some(Value::Str(_)))
}

// ------------------------------------------------------------------ the call
/// A function by its row, its arguments converted to the row's types.
pub(in crate::kql) open spec fn by_its_row(
    q: Asked,
    name: Text,
    args: Seq<Comes>,
    types: Seq<Type>,
) -> Comes {
    let row = row_name(name, args.len());
    match row_of("function"@, row) {
        Some(of) => by_row(
            q,
            "function"@,
            row,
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
        None => anything(),
    }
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
    let text = |i: int| converted(q, args[i], types[i], Type::Str);
    let time = |i: int| converted(q, args[i], types[i], Type::Time);
    let texts = Seq::new(n, |i: int| text(i));
    if conversion_target(name) is Some {
        if n == 1 {
            to_call(q, name, args[0], types[0], to)
        } else {
            anything()
        }
    } else if is_parse_json(name) && n == 1 {
        parsed(q, args[0], types[0])
    } else if (name == "isnull"@ || name == "isnotnull"@ || name == "notnull"@) && n == 1 {
        let null = by_row(q, "conversion"@, null_row(types[0]), seq![args[0]]);
        if name == "isnull"@ {
            null
        } else {
            mapped(null, |v: Value| denied(v))
        }
    } else if (name == "isempty"@ || name == "isnotempty"@ || name == "notempty"@) && n == 1 {
        let empty = by_row(q, "conversion"@, empty_row(types[0]), seq![args[0]]);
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
            Seq::new(n, |i: int| converted(q, args[i], types[i], to)),
            |v: Seq<Value>| first_present(v, to == Type::Str),
        )
    } else if name == "strcat"@ && n >= 1 {
        of_all(texts, |v: Seq<Value>| joined_values(v, Seq::empty()))
    } else if name == "strcat_delim"@ && n >= 2 {
        of_all(texts, |v: Seq<Value>| joined_values(v.drop_first(), text_of(v[0])))
    } else if name == "now"@ && n == 0 {
        just(Value::Time(q.now))
    } else if name == "now"@ && n == 1 {
        mapped(args[0], |d: Value| arithmetic(Operation::Add, Value::Time(q.now), d))
    } else if name == "ago"@ && n == 1 {
        mapped(args[0], |d: Value| arithmetic(Operation::Subtract, Value::Time(q.now), d))
    } else if name == "ingestion_time"@ && n == 0 {
        just(one(column(Value::Map(q.row), "$arrived"@)))
    } else if (name == "bin"@ || name == "floor"@) && n == 2 && consts[1] is Some {
        // "Counted from the year 1: `bin(t, 7d)` is the Monday."
        let origin = just(Value::Time(-62_135_596_800 * second()));
        if types[0] == Type::Time {
            by_row(q, "function"@, "bin::datetime"@, seq![args[0], args[1], origin])
        } else if loose(types[0]) {
            by_row(q, "function"@, "bin::unknown"@, seq![args[0], args[1], origin])
        } else {
            by_row(q, "function"@, "bin::other"@, seq![args[0], args[1]])
        }
    } else if (name == "column_ifexists"@ || name == "columnifexists"@) && n == 2 {
        match consts[0] {
            Some(Value::Str(column)) => match found(q.columns, column) {
                Some(ty) => read(q, column, ty),
                None => if q.open {
                    either(read(q, column, Type::Unknown), args[1])
                } else {
                    args[1]
                },
            },
            _ => anything(),
        }
    } else if (name == "toscalar"@ || name == "materialize"@) && n == 1 {
        args[0]
    } else if name == "substring"@ && (n == 2 || n == 3) {
        substring(text(0), args)
    } else if name == "split"@ && (n == 2 || n == 3) {
        split_text(text(0), text(1), args)
    } else if name == "replace_string"@ && n == 3 {
        of_all(
            texts,
            |v: Seq<Value>|
                if text_of(v[1]).len() == 0 {
                    Value::Str(text_of(v[0]))
                } else {
                    Value::Str(
                        swapped(text_of(v[0]), text_of(v[1]), text_of(v[2]), Case::Exact, false),
                    )
                },
        )
    } else if (name == "replace_regex"@ || name == "replace"@) && n == 3 {
        match (consts[1], consts[2]) {
            (Some(Value::Str(pattern)), Some(Value::Str(rewrite))) => replaced_pattern(
                text(0),
                pattern,
                rewrite,
            ),
            _ => anything(),
        }
    } else if name == "extract"@ && (n == 3 || (n == 4 && typed is Some)) {
        match (consts[0], consts[1]) {
            (Some(Value::Str(pattern)), Some(Value::Int(group))) if group >= 0 => {
                let found = extracted(text(2), pattern, group as nat);
                if n == 4 {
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
                let found = bind(text(1), |s: Value| at_path(text_of(s), steps));
                if n == 3 {
                    converted(q, found, Type::Str, to)
                } else {
                    found
                }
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
            (Some(Value::Int(start)), Some(Value::Int(end))) => mapped(
                readings(args[0], types[0], written[0], true),
                |v: Value| sliced(v, start, end),
            ),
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
        match consts[0] {
            Some(Value::Str(period)) => bind(
                args[1],
                |k: Value|
                    match whole(k) {
                        Some(k) => of_time(time(2), |at: int| moved(period, k, at)),
                        None => anything(),
                    },
            ),
            _ => anything(),
        }
    } else if name == "datetime_diff"@ && n == 3 {
        // The first less the second, by the boundaries between them.
        match consts[0] {
            Some(Value::Str(period)) => bind(
                time(1),
                |a: Value|
                    match one(a) {
                        Value::Time(a) => of_time(
                            time(2),
                            |b: int|
                                match (period_of(period, a), period_of(period, b)) {
                                    (Some(x), Some(y)) => Some(Value::Int(x - y)),
                                    _ => None,
                                },
                        ),
                        Value::Missing => just(Value::Missing),
                        _ => anything(),
                    },
            ),
            _ => anything(),
        }
    } else if (name == "datetime_part"@ || name == "datepart"@) && n == 2 {
        match consts[0] {
            Some(Value::Str(part)) => of_time(
                time(1),
                |at: int|
                    match part_of(part, at) {
                        Some(k) => Some(Value::Int(k)),
                        None => None,
                    },
            ),
            _ => anything(),
        }
    } else if (name == "bag_pack"@ || name == "pack"@ || name == "pack_dictionary"@)
        && keys_written(consts) {
        of_all(args, |v: Seq<Value>| Value::Map(bag(v)))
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
                Some(list) => just(list),
                None => anything(),
            }
        } else {
            anything()
        }
    } else if is_window(name) {
        // later
        anything()
    } else {
        by_its_row(q, name, args, types)
    }
}

} // verus!
