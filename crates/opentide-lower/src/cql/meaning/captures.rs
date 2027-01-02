//! What the named groups of a regular expression give an event: each is a field of its
//! name (functions-regex: "Fields with the names of the groups will be added to the
//! events").
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{
    Arg, Asks as Is, Call, Compared, Filter, Given, Kind, Operand, Regex, Sign, arg_written,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::numbered_group;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, regex_matches};
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::answer;

#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::Captures;
#[cfg(verus_keep_ghost)]
use super::{
    Asked, DEPTH, Event, all_flags, args_of, argument, column_of, dialect, event_value, field,
    form_args, found, known_flags, module_flags, name_length, open_name, quote_ends, read_pattern,
    regex_case, room, starts_insensitive,
};

verus! {

// ---- Which groups there are
/// The named groups of a regular expression with their numbers, where so many groups
/// stand before it: "Capturing groups are numbered by counting their opening
/// parentheses from left to right", the named ones among them
/// (java.util.regex.Pattern, "Group number"). What is a group is as `plain_groups` has
/// it, also in an expression that it does not read.
pub open spec fn numbered(s: Text, classes: nat, count: nat) -> Seq<(Text, nat)>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '\\' {
        if s.len() == 1 {
            Seq::empty()
        } else if s[1] == 'Q' {
            let end = quote_ends(s, 2);
            if 2 <= end <= s.len() {
                numbered(s.skip(end as int), classes, count)
            } else {
                Seq::empty()
            }
        } else {
            numbered(s.skip(2), classes, count)
        }
    } else {
        let rest = s.skip(1);
        let inside: nat = if s[0] == '[' {
            classes + 1
        } else if s[0] == ']' && classes > 0 {
            (classes - 1) as nat
        } else {
            classes
        };
        if s[0] == '(' && classes == 0 {
            match name_length(rest) {
                Some(n) => if 3 <= n <= rest.len() {
                    seq![(rest.subrange(2, n - 1), count + 1)] + numbered(
                        rest.skip(n as int),
                        inside,
                        count + 1,
                    )
                } else {
                    Seq::empty()
                },
                // `(?:`, `(?=` and the like capture nothing.
                None => numbered(
                    rest,
                    inside,
                    if rest.len() > 0 && rest[0] == '?' {
                        count
                    } else {
                        count + 1
                    },
                ),
            }
        } else {
            numbered(rest, inside, count)
        }
    }
}

/// Those of a pattern as the query writes it.
pub open spec fn groups_named(p: Text) -> Seq<(Text, nat)> {
    numbered(
        if starts_insensitive(p) {
            p.skip(4)
        } else {
            p
        },
        0,
        0,
    )
}

// ---- What one takes
/// What a group takes from a value: its text in the first match, "Match at most one
/// event" (functions-regex, `repeat`). `Missing` where there is no match, or where the
/// group took no part in it.
pub open spec fn first_group(q: Asked, v: Value, pattern: Text, flags: Text, n: nat) -> Value {
    match (as_text(v), read_pattern(pattern)) {
        (Some(s), Some(plain)) => match regex_matches(
            dialect(),
            plain,
            module_flags(flags),
            regex_case(q, all_flags(pattern, flags)),
            Asks::First,
            s,
        ) {
            Some(of) => if of.len() > 0 {
                match numbered_group(of[0], n) {
                    Some(t) => Value::Str(t),
                    None => Value::Missing,
                }
            } else {
                Value::Missing
            },
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// The event as a search that names no field has it: every column of the row with its
/// name, or the values alone where they were kept before a stage that changed the rows.
pub open spec fn named_event(q: Asked) -> Value {
    if q.cols.event is Kept {
        event_value(q)
    } else {
        Value::Map(visible(q.row))
    }
}

/// What a group has where no page says from which field it is taken: LogScale's answer
/// for the `@rawstring` of the row, the expression, the group and the event
/// ([`named_event`]), so two events that differ in any of them are each asked for.
pub open spec fn said_group(q: Asked, pattern: Text, flags: Text, n: nat) -> Value {
    one(
        answer(
            q.env,
            "a free-text group"@,
            seq![
                field(q, "@rawstring"@),
                Value::Str(read_pattern(pattern)->0),
                Value::Bool(all_flags(pattern, flags).contains('i')),
                Value::Int(n as int),
                named_event(q),
            ],
        ),
    )
}

/// What a group takes in a search that names no field: "extract the data into a new
/// field from the original `@rawstring`" (syntax-regex-diffs). Where the expression is
/// found in another field alone, or `@rawstring` is no longer the original, no page says
/// what it takes ([`said_group`]).
pub open spec fn free_group(q: Asked, pattern: Text, flags: Text, n: nat) -> Value {
    let raw = field(q, "@rawstring"@);
    if from_raw(q) && found(q, raw, pattern, flags) {
        first_group(q, raw, pattern, flags, n)
    } else {
        said_group(q, pattern, flags, n)
    }
}

/// Whether the row still has the `@rawstring` of its event.
pub open spec fn from_raw(q: Asked) -> bool {
    &&& !(q.cols.event is Lost)
    &&& !q.cols.made.contains(column_of("@rawstring"@))
    &&& !q.cols.elements.contains_key("@rawstring"@)
}

/// What a group takes of an expression that is itself a box: LogScale's answer about
/// that expression and that name.
pub open spec fn unsaid_group(q: Asked, name: Text, at: ByteSpan) -> Value {
    one(answer(q.env, "regex group"@, form_args(q, at).push(Value::Str(name))))
}

// ---- What those of an expression take
/// The groups of an expression that is looked for in one value.
pub open spec fn groups_of(pattern: Text, flags: Text, of: spec_fn(Asked) -> Value) -> Captures {
    groups_named(pattern).map_values(
        |g: (Text, nat)| (g.0, |q: Asked| first_group(q, of(q), pattern, flags, g.1)),
    )
}

/// Those of one that is looked for in the whole event.
pub open spec fn free_groups_of(pattern: Text, flags: Text) -> Captures {
    groups_named(pattern).map_values(
        |g: (Text, nat)| (g.0, |q: Asked| free_group(q, pattern, flags, g.1)),
    )
}

/// Those of one that is a box.
pub open spec fn boxed_groups(pattern: Text, at: ByteSpan) -> Captures {
    groups_named(pattern).map_values(|g: (Text, nat)| (g.0, |q: Asked| unsaid_group(q, g.0, at)))
}

/// Whether an expression is one that is read, and not a box.
pub open spec fn is_read(pattern: Text, flags: Text) -> bool {
    known_flags(flags) && read_pattern(pattern) is Some
}

// ---- Those of a filter
/// The groups of `field = /regex/`. One that is `!=` keeps events without a match, so
/// nothing is taken.
pub open spec fn field_groups(name: Text, sign: Sign, r: Regex, at: ByteSpan) -> Captures {
    match sign {
        Sign::Ne => Seq::empty(),
        Sign::Eq => if is_read(r.pattern@, r.flags@) {
            groups_of(r.pattern@, r.flags@, |q: Asked| field(q, name))
        } else {
            boxed_groups(r.pattern@, at)
        },
        _ => boxed_groups(r.pattern@, at),
    }
}

/// Those of a comparison: only one with an expression has any.
pub open spec fn compared_groups(of: Compared, at: ByteSpan) -> Captures {
    match (of.field, of.value) {
        (Some(name), Operand::Regex(r)) => field_groups(name@, of.sign, r, at),
        _ => Seq::empty(),
    }
}

/// The groups of a search that names no field.
pub open spec fn free_groups(of: Operand, at: ByteSpan) -> Captures {
    match of {
        Operand::Regex(r) => if is_read(r.pattern@, r.flags@) {
            free_groups_of(r.pattern@, r.flags@)
        } else {
            boxed_groups(r.pattern@, at)
        },
        _ => Seq::empty(),
    }
}

/// The groups of a filter, in the order in which it writes them. A `not` keeps events
/// that its operand does not hold of, and takes nothing. A filter deeper than we read
/// is one box, and what its groups take is not said here.
pub open spec fn named_groups(filter: Filter, depth: nat) -> Captures
    decreases room(depth), 0nat, 0nat,
{
    if depth >= DEPTH {
        Seq::empty()
    } else {
        match filter.is {
            Is::And(of) => groups_in(of@, of@.len(), depth + 1),
            Is::Or(of) => groups_in(of@, of@.len(), depth + 1),
            Is::Field(of) => compared_groups(of, filter.at),
            Is::Free(of) => free_groups(of, filter.at),
            _ => Seq::empty(),
        }
    }
}

/// Those of the first so many of some filters.
pub open spec fn groups_in(of: Seq<Filter>, n: nat, depth: nat) -> Captures
    decreases room(depth), 1nat, n,
{
    if n == 0 || n > of.len() {
        Seq::empty()
    } else {
        groups_in(of, (n - 1) as nat, depth) + named_groups(of[n - 1], depth)
    }
}

// ---- Those of `regex()`
/// What a call writes for a parameter as a text, `left_out` where it has no such
/// argument; none for what is no text of its own, as `?p`.
pub open spec fn spelled_or(call: Call, name: Text, left_out: Text) -> Option<Text> {
    match argument(args_of(call), name) {
        None => Some(left_out),
        Some(arg) => match arg.is {
            Given::Expr(x) => if x.is is Parameter {
                None
            } else {
                arg_written(arg)
            },
            _ => arg_written(arg),
        },
    }
}

/// The groups of `regex()`, which looks in `field`, and in `@rawstring` where it names
/// none (functions-regex). None is known where a parameter gives the expression, its
/// flags or its field: such a call is a box.
pub open spec fn regex_groups(call: Call) -> Captures {
    match (
        argument(args_of(call), "regex"@),
        spelled_or(call, "regex"@, Seq::empty()),
        spelled_or(call, "flags"@, "m"@),
        spelled_or(call, "field"@, "@rawstring"@),
    ) {
        (Some(_), Some(pattern), Some(flags), Some(name)) => groups_of(
            pattern,
            flags,
            |q: Asked| field(q, name),
        ),
        _ => Seq::empty(),
    }
}

} // verus!
