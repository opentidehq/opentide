//! What a condition of Falco means, apart from its lowering: the profile's
//! answers (`data/catalogs/falco/mir/profile.toml`) as definitions.
//!
//! A condition is true or false of an event. Two things it can ask are no part of
//! the event, the names an address has in DNS and the events around this one, so
//! what is said here is what a condition *may* come to: `may(q, e, true)` that it
//! may hold, and `may(q, e, false)` that it may not. For any other condition just
//! one of the two is true. Of a condition that Falco refuses nothing is said.
//!
//! Falco does not load every condition that has a value here. It refuses an
//! `evt.type` constant that is no event type, a transformer on `evt.type` or
//! `syscall.type` and a field on their right, a constant of 256 bytes or more, a
//! NUL in a constant of a field that is no byte buffer, a field on either side of
//! a comparison where `tolower`, `toupper` or `basename` made it of a field that
//! takes none on the other side, `val` inside a transformer, a macro that names a
//! macro defined after it, and the network `::/0`. No alert of a rule that loads
//! is wrong for this. The other way round, a prefix length past 255 or with a
//! blank before it (`/264`, `/ 8`), which Falco reads in 8 bits, and `concat` of
//! a `len`, count here as refused, and the host answers for them.
//!
//! Nothing here speaks of a module, and the lowering is proved to say the same.
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use opentide_falco::exceptions::{Exception, Item, Strs};
#[cfg(verus_keep_ghost)]
use opentide_falco::expr::{Expr, Span};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::length;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::find;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    As, Case, Depends, Dialect, OnFailure, Repeats, Span as Over, TextUnit, Wildcards,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Definitions;
#[cfg(verus_keep_ghost)]
use super::field::{Many, Transformer, Ty};
#[cfg(verus_keep_ghost)]
pub use super::fnmatch::is_globbed;
#[cfg(verus_keep_ghost)]
pub use super::globbed::{beyond_glob, glob_regex, under_regex};
#[cfg(verus_keep_ghost)]
use super::operator::{Join, Operator, Sign};
#[cfg(verus_keep_ghost)]
use crate::called::{after_last, how_many, in_case, over_each, per_text, together};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
#[cfg(verus_keep_ghost)]
use crate::tested::{against, decided};
#[cfg(verus_keep_ghost)]
use crate::told::exact::answered;
#[cfg(verus_keep_ghost)]
use crate::told::{second, there};

verus! {

/// What a condition is asked of.
pub ghost struct Asked {
    /// What the host answers where nobody else can say.
    pub env: Env,
    /// The tokenizers a module declares by itself; the language uses none of them.
    pub own: Map<Text, Text>,
    /// What the rule gives beside its condition.
    pub rule: Definitions,
    /// The event.
    pub row: Record,
}

/// The text a condition is written in, and how far on its places are.
pub ghost struct Page {
    /// The condition as it is written.
    pub text: Text,
    /// How far the places of the parsed condition are past those in the text.
    pub shift: nat,
}

// What a rule defines, and what Falco's own rules do. Each is looked up by a
// function that is trusted to, and tested.
/// The event source of a rule.
pub open spec fn source_of(d: Definitions) -> Text {
    d.source@
}

/// Whether no macro and no list of the rule is missing among its definitions.
pub open spec fn is_complete(d: Definitions) -> bool {
    d.complete
}

/// The condition of a macro of Falco's default rules, for a source.
pub uninterp spec fn default_macro(source: Text, name: Text) -> Option<Text>;

/// The condition of a macro. The name `opentide_falco::TUNED_RULE` is the
/// condition a fragment is added to. Else the rule's own macro of a name stands
/// before that of Falco's default rules, which Falco loads first.
pub open spec fn macro_text(d: Definitions, name: Text) -> Option<Text> {
    if name == opentide_falco::TUNED_RULE@ {
        text_in(d.appends_to)
    } else if d.macros.deep_view().dom().contains(name) {
        Some(d.macros.deep_view()[name])
    } else if d.default_rules {
        default_macro(source_of(d), name)
    } else {
        None
    }
}

/// The condition a text is once Falco has put the items of the rule's lists in
/// the places of their names, as libsinsp's parser reads it; `None` where Falco
/// refuses it, and where the lists make the text longer than `opentide-falco`
/// takes. Places are in the text as written. The number is how far on they are:
/// more than 0 for a text that starts with `and` or `or`. The loader and the
/// parser are `opentide_falco::condition_with`.
pub uninterp spec fn condition_in(d: Definitions, text: Text) -> Option<(Expr, nat)>;

/// What a page has at a place, without the blanks around it.
pub uninterp spec fn wording(page: Page, at: Span) -> Text;

/// Whether an item is in quotes.
pub open spec fn is_quoted(item: Text) -> bool {
    item.len() > 0 && (item[0] == '"' || item[0] == '\'')
}

// Fields.
/// What Falco's table of fields says of a field with its argument.
pub ghost enum Found {
    /// Nobody listed the fields of the source.
    NoTable,
    /// The source has no such field.
    Nowhere,
    /// The field does not take the argument, or needs one.
    Refused,
    /// The field.
    Field(Row),
}

/// A row of that table.
pub ghost struct Row {
    /// Its name, without the argument.
    pub base: Text,
    /// libsinsp's name for its type.
    pub declared: Text,
    /// Whether it is a list.
    pub list: bool,
    /// Whether it cannot be on the right of a comparison (`EPF_NO_RHS`).
    pub no_rhs: bool,
    /// Whether no transformer takes it (`EPF_NO_TRANSFORMER`).
    pub no_transformer: bool,
}

/// Falco's table of fields: libsinsp's and the plugins'.
pub uninterp spec fn table_of_fields(source: Text, name: Text, arg: Option<Text>) -> Found;

/// The type a libsinsp type name says, which is how a value is read. Every name
/// that is not here is of texts.
pub open spec fn type_of(name: Text) -> Ty {
    if name == "BOOL"@ {
        Ty::Bool
    } else if name == "INT8"@ {
        Ty::Number { signed: true, bits: 8 }
    } else if name == "INT16"@ {
        Ty::Number { signed: true, bits: 16 }
    } else if name == "INT32"@ || name == "DOUBLE"@ {
        // A real field takes a whole number of 32 bits.
        Ty::Number { signed: true, bits: 32 }
    } else if name == "INT64"@ || name == "FD"@ || name == "PID"@ || name == "ERRNO"@ {
        Ty::Number { signed: true, bits: 64 }
    } else if name == "UINT8"@ || name == "FLAGS8"@ || name == "ENUMFLAGS8"@ || name == "SIGTYPE"@ {
        Ty::Number { signed: false, bits: 8 }
    } else if name == "UINT16"@ || name == "FLAGS16"@ || name == "ENUMFLAGS16"@ || name
        == "SYSCALLID"@ {
        Ty::Number { signed: false, bits: 16 }
    } else if name == "UINT32"@ || name == "FLAGS32"@ || name == "ENUMFLAGS32"@ || name == "MODE"@
        || name == "UID"@ || name == "GID"@ {
        Ty::Number { signed: false, bits: 32 }
    } else if name == "UINT64"@ || name == "RELTIME"@ || name == "ABSTIME"@ {
        Ty::Number { signed: false, bits: 64 }
    } else if name == "PORT"@ {
        Ty::Port
    } else if name == "IPADDR"@ || name == "IPV4ADDR"@ || name == "IPV6ADDR"@ {
        Ty::Address
    } else if name == "IPNET"@ || name == "IPV4NET"@ || name == "IPV6NET"@ {
        Ty::Network
    } else if name == "BYTEBUF"@ {
        Ty::Bytes
    } else if name == "DYN"@ {
        Ty::Unknown
    } else {
        Ty::Text
    }
}

/// What libsinsp knows of a side of a comparison when it loads the rule.
pub ghost struct Sort {
    /// The type, which says how a value is read.
    pub ty: Ty,
    /// libsinsp's name for the type, which two fields have to share.
    pub declared: Text,
    /// How many values it has, and how a comparison reads them.
    pub many: Many,
    /// `fd.types` can be an empty list, which exists and is in every set.
    pub may_be_empty: bool,
    /// Whether it cannot be on the right of a comparison.
    pub no_rhs: bool,
    /// Whether no transformer takes it.
    pub no_transformer: bool,
    /// Its name as it is written, where it is a field.
    pub field: Option<Text>,
    /// Whether `tolower`, `toupper` or `basename` made it.
    pub changed: bool,
    /// Whether it is a list, or may be one: nobody listed its field.
    pub may_list: bool,
}

/// What a side of a comparison is.
pub ghost enum Side {
    /// Falco refuses the rule.
    Refused,
    /// Falco reads it, and what it gives is not said here, by the name of what
    /// is not. The host answers for the test.
    Beyond(Beyond),
    /// Falco reads it, and this is what libsinsp knows of it.
    Known(Sort),
}

/// What only the host can answer, and what its answer depends on.
pub ghost struct Beyond {
    /// The name the host is asked by.
    pub name: Text,
    /// What the answer depends on.
    pub reads: Depends,
    /// Whether equal inputs give equal answers.
    pub repeats: Repeats,
}

/// One that the event decides, and nothing else.
pub open spec fn by_event(name: Text) -> Beyond {
    Beyond { name, reads: Depends::Args, repeats: Repeats::Always }
}

/// One that anything may decide.
pub open spec fn by_anything(name: Text) -> Beyond {
    Beyond { name, reads: Depends::Outside, repeats: Repeats::Never }
}

/// A field as it is written, with its argument.
pub open spec fn written_field(name: Text, arg: Option<Text>) -> Text {
    match arg {
        Some(arg) => name + "["@ + arg + "]"@,
        None => name,
    }
}

/// The fields of a process's ancestors: without an index they ask of any
/// ancestor.
pub open spec fn is_ancestor(base: Text) -> bool {
    base == "proc.aname"@ || base == "proc.apid"@ || base == "proc.aexe"@ || base
        == "proc.aexepath"@ || base == "proc.acmdline"@ || base == "proc.aenv"@
}

/// The argument of a field as libsinsp keeps it. It reads the index of an
/// ancestor field with `sscanf` into 32 bits and takes -1 as no index, so that
/// `proc.aname[-1]` is `proc.aname`.
pub open spec fn index_of(name: Text, arg: Option<Text>) -> Option<Text> {
    match arg {
        Some(of) if is_ancestor(name) && name != "proc.aenv"@ && (whole(of) matches Some(n)
            && wrapped(in_64_bits(n, true), true, 32) == -1) => None,
        _ => arg,
    }
}

/// How many values a field has: `fd.ip`, `fd.port`, `fd.proto` and `fd.net` are
/// lists of both ends, and the ancestor fields without an index are lists of the
/// ancestors.
pub open spec fn many_of(row: Row, indexed: bool) -> Many {
    if row.base == "fd.ip"@ || row.base == "fd.port"@ || row.base == "fd.proto"@ {
        Many::Ends
    } else if row.base == "fd.net"@ {
        Many::Nets
    } else if is_ancestor(row.base) && !indexed {
        Many::Ancestors
    } else if row.list {
        Many::List
    } else {
        Many::One
    }
}

/// A field of the event.
pub open spec fn field_side(d: Definitions, name: Text, arg: Option<Text>) -> Side {
    let kept = index_of(name, arg);
    let written = written_field(name, kept);
    match table_of_fields(source_of(d), name, arg) {
        Found::NoTable => Side::Known(
            Sort {
                ty: Ty::Unknown,
                declared: Seq::empty(),
                many: Many::One,
                may_be_empty: false,
                no_rhs: false,
                no_transformer: false,
                field: Some(written),
                changed: false,
                may_list: true,
            },
        ),
        Found::Nowhere => Side::Beyond(by_anything(written)),
        Found::Refused => Side::Refused,
        Found::Field(row) => if row.base == "evt.around"@ {
            // The events around this one.
            Side::Beyond(by_anything(row.base))
        } else if row.base == "evt.rawarg"@ {
            // Its type is the argument's, which the event says.
            Side::Beyond(by_event(row.base))
        } else if row.base == "proc.aenv"@ && kept is Some {
            // Which ancestors an argument picks is not documented.
            Side::Beyond(by_event(written))
        } else {
            Side::Known(
                Sort {
                    ty: type_of(row.declared),
                    declared: row.declared,
                    many: many_of(row, kept is Some),
                    may_be_empty: row.base == "fd.types"@ && kept is None,
                    no_rhs: row.no_rhs,
                    no_transformer: row.no_transformer,
                    field: Some(written),
                    changed: false,
                    may_list: many_of(row, kept is Some) is List,
                },
            )
        },
    }
}

/// A value that a transformer or a constant is: one text, or one number.
pub open spec fn plain_sort(ty: Ty, declared: Text) -> Sort {
    Sort {
        ty,
        declared,
        many: Many::One,
        may_be_empty: false,
        no_rhs: false,
        no_transformer: false,
        field: None,
        changed: false,
        may_list: false,
    }
}

/// One text.
pub open spec fn a_text() -> Side {
    Side::Known(plain_sort(Ty::Text, "CHARBUF"@))
}

/// What `len` gives.
pub open spec fn a_count() -> Side {
    Side::Known(plain_sort(Ty::Number { signed: false, bits: 64 }, "UINT64"@))
}

/// An argument of a transformer.
pub open spec fn argument(of: Side) -> Side {
    match of {
        Side::Known(sort) if sort.no_transformer => Side::Refused,
        _ => of,
    }
}

/// `tolower`, `toupper` and `basename` take texts, one or a list, and keep the
/// type of the field.
pub open spec fn changed(of: Side) -> Side {
    match argument(of) {
        Side::Known(sort) => if (sort.ty is Text || sort.ty is Unknown) && (sort.many is One
            || sort.many is List) {
            Side::Known(
                Sort {
                    ty: Ty::Text,
                    declared: if sort.declared.len() == 0 {
                        "CHARBUF"@
                    } else {
                        sort.declared
                    },
                    many: sort.many,
                    may_be_empty: sort.may_be_empty,
                    no_rhs: false,
                    no_transformer: false,
                    field: None,
                    changed: true,
                    may_list: sort.may_list,
                },
            )
        } else {
            Side::Refused
        },
        other => other,
    }
}

/// `len` takes a text, whose bytes it counts, or a list, whose values.
pub open spec fn counted(of: Side) -> Side {
    match argument(of) {
        Side::Known(sort) => if sort.many is List {
            a_count()
        } else if sort.many is One && (sort.ty is Text || sort.ty is Bytes) {
            a_count()
        } else if sort.ty is Unknown {
            // The one or the other, and nobody says which.
            Side::Beyond(by_event("len"@))
        } else {
            Side::Refused
        },
        other => other,
    }
}

/// A part of `concat`, of the list that `join` takes, or its separator.
pub open spec fn part(within: Text, of: Side) -> Side {
    match argument(of) {
        Side::Known(sort) => if sort.many is One && (sort.ty is Text || sort.ty is Unknown) {
            a_text()
        } else if within == "join"@ && (sort.many is List || sort.ty is Number || sort.ty is Port) {
            // `join` puts a list among its parts and prints a number as its
            // field is shown, some in octal. The one or the other is not said.
            Side::Beyond(by_event("join"@))
        } else {
            Side::Refused
        },
        other => other,
    }
}

/// The separator of `join`, which is a part of `concat`. `tolower`, `toupper`
/// and `basename` end a text with a NUL, `join` keeps it between the parts, and a
/// comparison reads such a result up to the NUL or past it, as its operator
/// reads texts. The host answers.
pub open spec fn separator(of: Side) -> Side {
    match (part("concat"@, of), of) {
        (Side::Known(_), Side::Known(sort)) if sort.changed => Side::Beyond(by_anything("join"@)),
        (other, _) => other,
    }
}

/// A transformer by its name.
pub open spec fn transformer_in(name: Text) -> Option<Transformer> {
    if name == "val"@ {
        Some(Transformer::Val)
    } else if name == "tolower"@ {
        Some(Transformer::Lower)
    } else if name == "toupper"@ {
        Some(Transformer::Upper)
    } else if name == "basename"@ {
        Some(Transformer::Basename)
    } else if name == "len"@ {
        Some(Transformer::Len)
    } else if name == "concat"@ {
        Some(Transformer::Concat)
    } else if name == "join"@ {
        Some(Transformer::Join)
    } else if name == "b64"@ {
        Some(Transformer::Base64)
    } else if name == "getopt"@ {
        Some(Transformer::GetOpt)
    } else {
        None
    }
}

/// What a side is.
pub open spec fn side(d: Definitions, e: Expr) -> Side
    decreases e,
{
    match e {
        Expr::Field { name, arg, .. } => field_side(d, name@, text_in(arg)),
        Expr::Value(..) => a_text(),
        // `getopt` is the one that takes an argument in brackets.
        Expr::Transformer { arg: Some(_), .. } => Side::Beyond(by_event("getopt"@)),
        Expr::Transformer { name, values, arg: None, .. } => match transformer_in(name@) {
            None => Side::Refused,
            Some(Transformer::GetOpt) => Side::Beyond(by_event("getopt"@)),
            Some(Transformer::Base64) => Side::Beyond(by_event("b64"@)),
            Some(Transformer::Val) => if values@.len() == 1 && values@[0] is Field {
                side(d, values@[0])
            } else {
                Side::Refused
            },
            Some(
                Transformer::Lower
                | Transformer::Upper
                | Transformer::Basename,
            ) => if values@.len() == 1 {
                changed(side(d, values@[0]))
            } else {
                Side::Refused
            },
            Some(Transformer::Len) => if values@.len() != 1 {
                Side::Refused
            } else {
                match values@[0] {
                    Expr::TransformerList(items, _) => if items@.len() == 0 {
                        a_count()
                    } else {
                        Side::Refused
                    },
                    _ => counted(side(d, values@[0])),
                }
            },
            Some(Transformer::Concat) => if values@.len() < 2 {
                Side::Refused
            } else if exists|i: int|
                0 <= i < values@.len() && part(
                    "concat"@,
                    side(d, #[trigger] values@[i]),
                ) is Refused {
                Side::Refused
            } else if exists|i: int|
                0 <= i < values@.len() && part(
                    "concat"@,
                    side(d, #[trigger] values@[i]),
                ) is Beyond {
                Side::Beyond(by_anything("concat"@))
            } else {
                a_text()
            },
            Some(Transformer::Join) => if values@.len() != 2 {
                Side::Refused
            } else {
                match values@[1] {
                    Expr::TransformerList(items, _) => {
                        let by = separator(side(d, values@[0]));
                        if by is Refused || exists|i: int|
                            0 <= i < items@.len() && part(
                                "join"@,
                                side(d, #[trigger] items@[i]),
                            ) is Refused {
                            Side::Refused
                        } else if by is Beyond || (items@.len() <= 1 && !(values@[0] is Value))
                            || exists|i: int|
                            0 <= i < items@.len() && part(
                                "join"@,
                                side(d, #[trigger] items@[i]),
                            ) is Beyond {
                            // Whether a separator that nothing needs has to be
                            // there is not said.
                            Side::Beyond(by_anything("join"@))
                        } else {
                            a_text()
                        }
                    },
                    _ => join_of(separator(side(d, values@[0])), argument(side(d, values@[1]))),
                }
            },
        },
        _ => Side::Refused,
    }
}

/// `join` of a list field, with a separator.
pub open spec fn join_of(by: Side, list: Side) -> Side {
    let fits = match list {
        Side::Known(sort) => sort.many is List,
        Side::Beyond(_) => true,
        Side::Refused => false,
    };
    if by is Refused || !fits {
        Side::Refused
    } else if by is Beyond || list is Beyond {
        Side::Beyond(by_anything("join"@))
    } else {
        a_text()
    }
}

/// A text that may not be there.
pub open spec fn text_in(of: Option<String>) -> Option<Text> {
    match of {
        Some(of) => Some(of@),
        None => None,
    }
}

/// What `tolower`, `toupper` and `basename` make of a text.
pub open spec fn changing(how: Transformer, s: Text) -> Value {
    Value::Str(
        match how {
            Transformer::Lower => in_case(s, false),
            Transformer::Upper => in_case(s, true),
            // The part after the last `/`.
            _ => after_last(s, '/'),
        },
    )
}

/// The same of a value: of each of a list.
pub open spec fn change_of(how: Transformer, list: bool, v: Value) -> Value {
    if list {
        over_each(v, |x: Value| per_text(x, |s: Text| changing(how, s)))
    } else {
        per_text(v, |s: Text| changing(how, s))
    }
}

/// The length in bytes of a text, or the size of a list.
pub open spec fn length_of(list: bool, v: Value) -> Value {
    if list {
        how_many(v)
    } else {
        per_text(v, |s: Text| int_value(length(s, TextUnit::Byte) as int))
    }
}

/// Whether a side is known to be a list.
pub open spec fn is_list(of: Side) -> bool {
    of matches Side::Known(sort) && sort.many is List
}

/// Some values with another between them: a text, where all of them have one.
pub open spec fn with_a_separator(values: Seq<Value>, by: Value) -> Value {
    per_text(by, |by: Text| together(values, by))
}

/// The value of a side that is known, for an event. Fields are columns named as
/// written, with the argument that libsinsp keeps.
pub open spec fn value(d: Definitions, row: Record, e: Expr) -> Value
    decreases e, 0nat,
{
    match e {
        Expr::Field { name, arg, .. } => one(
            column(Value::Map(row), written_field(name@, index_of(name@, text_in(arg)))),
        ),
        Expr::Value(text, _) => Value::Str(text@),
        Expr::Transformer { name, values, .. } => match transformer_in(name@) {
            Some(Transformer::Val) if values@.len() == 1 => value(d, row, values@[0]),
            Some(Transformer::Len) if values@.len() == 1 => match values@[0] {
                Expr::TransformerList(..) => Value::Int(0),
                _ => length_of(is_list(side(d, values@[0])), value(d, row, values@[0])),
            },
            Some(Transformer::Concat) => together(
                values_in(d, row, values, values@.len()),
                Seq::empty(),
            ),
            Some(Transformer::Join) if values@.len() == 2 => match values@[1] {
                Expr::TransformerList(items, _) => with_a_separator(
                    values_in(d, row, items, items@.len()),
                    value(d, row, values@[0]),
                ),
                _ => with_a_separator(listed(value(d, row, values@[1])), value(d, row, values@[0])),
            },
            Some(how) if values@.len() == 1 => change_of(
                how,
                is_list(side(d, values@[0])),
                value(d, row, values@[0]),
            ),
            _ => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// The values of the first so many of some sides.
pub open spec fn values_in(d: Definitions, row: Record, of: Vec<Expr>, n: nat) -> Seq<Value>
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        Seq::empty()
    } else {
        values_in(d, row, of, (n - 1) as nat).push(value(d, row, of@[n - 1]))
    }
}

// Constants.
/// The value of some decimal digits; `None` where one of them is no digit.
pub open spec fn decimal(s: Text) -> Option<nat>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(0)
    } else {
        match decimal(s.drop_last()) {
            Some(n) if '0' <= s.last() <= '9' => Some(
                n * 10 + (s.last() as nat - '0' as nat) as nat,
            ),
            _ => None,
        }
    }
}

/// The blanks that C's readers of numbers pass over.
pub open spec fn is_blank(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\u{b}' || c == '\u{c}'
}

/// A text from its first character on that is no blank.
pub open spec fn unblanked(s: Text) -> Text
    decreases s.len(),
{
    if s.len() > 0 && is_blank(s[0]) {
        unblanked(s.skip(1))
    } else {
        s
    }
}

/// A whole number as C reads it (`sscanf`): blanks and a sign may stand before
/// it. `None` where it is none.
pub open spec fn whole(s: Text) -> Option<int> {
    let s = unblanked(s);
    let signed = s.len() > 0 && (s[0] == '-' || s[0] == '+');
    let digits = if signed {
        s.skip(1)
    } else {
        s
    };
    match decimal(digits) {
        Some(n) if digits.len() > 0 => Some(
            if signed && s[0] == '-' {
                -n
            } else {
                n as int
            },
        ),
        _ => None,
    }
}

/// It in the 64 bits C reads it in: the greatest or the least of them where it is
/// past those, and below 0 without a sign counted back from the greatest.
pub open spec fn in_64_bits(n: int, signed: bool) -> int {
    if signed {
        if n > i64::MAX {
            i64::MAX as int
        } else if n < i64::MIN {
            i64::MIN as int
        } else {
            n
        }
    } else if n > u64::MAX || -n > u64::MAX {
        u64::MAX as int
    } else {
        n % 0x1_0000_0000_0000_0000
    }
}

/// A number that does not fit the bits of its field wraps round.
pub open spec fn wrapped(n: int, signed: bool, bits: u8) -> int {
    let all = vstd::arithmetic::power2::pow2(bits as nat) as int;
    let kept = n % all;
    if signed && kept >= all / 2 {
        kept - all
    } else {
        kept
    }
}

/// What a constant is for a field.
pub ghost enum Reading {
    /// Any other value that does not fit refuses the rule.
    Refused,
    /// A number that a module has no room for.
    TooGreat,
    /// It may be the name of a list that nobody gave.
    AList,
    /// The value it is read as.
    Is(Value),
}

/// Whether a text is an address in its written form.
pub uninterp spec fn is_address(s: Text) -> bool;

/// A network in its written form, with its length as a number; `None` where a
/// text is none. A network needs `/`.
pub uninterp spec fn network_in(s: Text) -> Option<Text>;

/// Whether a letter is one of `a` to `z`, in either case.
pub open spec fn is_letter(c: char) -> bool {
    'a' <= c <= 'z' || 'A' <= c <= 'Z'
}

/// Whether a text could be a name: letters, digits and `_`, no digit first.
pub open spec fn is_name(s: Text) -> bool {
    &&& s.len() > 0
    &&& !('0' <= s[0] <= '9')
    &&& forall|i: int|
        0 <= i < s.len() ==> is_letter(#[trigger] s[i]) || s[i] == '_' || '0' <= s[i] <= '9'
}

/// Whether a text could be the name of a service: visible characters, a letter
/// among them.
pub open spec fn is_service(s: Text) -> bool {
    &&& exists|i: int| 0 <= i < s.len() && is_letter(#[trigger] s[i])
    &&& forall|i: int| 0 <= i < s.len() ==> '!' <= #[trigger] s[i] <= '~'
}

/// The port of a service, which the host that runs Falco looks up.
pub open spec fn port_of(e: Env, service: Text) -> Value {
    (e.opened)(a_port(service)).value
}

/// The name a module has for that choice, one for each service.
pub open spec fn a_port(service: Text) -> Text {
    "falco:service_port:"@ + service
}

/// A constant as the type of its field reads it, whether or not a list is missing.
pub open spec fn typed(e: Env, ty: Ty, s: Text) -> Reading {
    match ty {
        Ty::Text | Ty::Bytes | Ty::Unknown => Reading::Is(Value::Str(s)),
        Ty::Number { signed, bits } => match whole(s) {
            Some(n) => {
                let n = wrapped(in_64_bits(n, signed), signed, bits);
                if n > i64::MAX {
                    Reading::TooGreat
                } else {
                    Reading::Is(Value::Int(n))
                }
            },
            None => Reading::Refused,
        },
        Ty::Port => match decimal(s) {
            Some(n) if n <= i32::MAX => Reading::Is(Value::Int(n as int % 0x1_0000)),
            _ => if is_service(s) {
                Reading::Is(port_of(e, s))
            } else {
                Reading::Refused
            },
        },
        Ty::Bool => if s == "true"@ {
            Reading::Is(Value::Bool(true))
        } else if s == "false"@ {
            Reading::Is(Value::Bool(false))
        } else {
            Reading::Refused
        },
        Ty::Address => if is_address(s) {
            Reading::Is(
                match read_network(s) {
                    Some((six, n, None)) => Value::Ip(six, n),
                    _ => Value::Missing,
                },
            )
        } else {
            Reading::Refused
        },
        Ty::Network => match network_in(s) {
            Some(of) => Reading::Is(Value::Str(of)),
            None => Reading::Refused,
        },
    }
}

/// Whether a constant that its field does not read may be the name of a list:
/// one of a field that takes no text. Names of services have no underscore.
pub open spec fn may_be_a_list(d: Definitions, ty: Ty, s: Text) -> bool {
    !is_complete(d) && is_name(s) && match ty {
        Ty::Text | Ty::Bytes | Ty::Unknown => false,
        Ty::Port => s.contains('_'),
        _ => true,
    }
}

/// A constant of a rule as the type of its field reads it.
pub open spec fn reading(e: Env, d: Definitions, ty: Ty, s: Text) -> Reading {
    match typed(e, ty, s) {
        Reading::Refused if may_be_a_list(d, ty, s) => Reading::AList,
        Reading::Is(v) if ty is Port && decimal(s) is None && may_be_a_list(
            d,
            ty,
            s,
        ) => Reading::AList,
        other => other,
    }
}

// What stands on the right.
/// The right side of a comparison.
pub ghost enum Right {
    /// A name that no list has, where there may be one that nobody gave.
    Unresolved(Text),
    /// Constants: one text, or the items of a list.
    Texts(Seq<Text>),
    /// A field.
    Of(Expr),
}

/// The texts of the values of a list.
pub open spec fn texts_in(of: Seq<(String, Span)>) -> Seq<Text> {
    of.map_values(|one: (String, Span)| one.0@)
}

/// The right side of a comparison, in the condition that the lists' items
/// already stand in. `listed` says whether the operator takes a list there: a
/// bare word there may be a list that nobody gave.
pub open spec fn right_of(d: Definitions, page: Page, e: Expr, listed: bool) -> Right {
    match e {
        Expr::Value(text, at) => if wording(page, at) == text@ && listed && !is_complete(d) {
            Right::Unresolved(text@)
        } else {
            Right::Texts(seq![text@])
        },
        Expr::List(items, _) => Right::Texts(texts_in(items@)),
        _ => Right::Of(e),
    }
}

// Operators.
/// An operator and its modifier, as they are written: `startswith anyof`.
pub open spec fn operator_in(op: Text) -> Option<Operator> {
    let (base, modifier) = match find(op, " "@, 0) {
        Some(at) => (op.take(at as int), Some(op.skip(at as int + 1))),
        None => (op, None),
    };
    let sign = sign_in(base);
    let modifier = match modifier {
        None => Some(None),
        Some(of) => match join_in(of) {
            Some(of) => Some(Some(of)),
            None => None,
        },
    };
    match (sign, modifier) {
        (Some(sign), Some(modifier)) => Some(Operator { sign, modifier }),
        _ => None,
    }
}

/// A modifier.
pub open spec fn join_in(of: Text) -> Option<Join> {
    if of == "anyof"@ {
        Some(Join::Any)
    } else if of == "allof"@ {
        Some(Join::All)
    } else if of == "oneof"@ {
        Some(Join::One)
    } else {
        None
    }
}

/// An operator.
pub open spec fn sign_in(base: Text) -> Option<Sign> {
    if base == "="@ || base == "=="@ {
        Some(Sign::Eq)
    } else if base == "!="@ {
        Some(Sign::Ne)
    } else if base == "<"@ {
        Some(Sign::Lt)
    } else if base == "<="@ {
        Some(Sign::Le)
    } else if base == ">"@ {
        Some(Sign::Gt)
    } else if base == ">="@ {
        Some(Sign::Ge)
    } else if base == "contains"@ {
        Some(Sign::Contains(false))
    } else if base == "icontains"@ {
        Some(Sign::Contains(true))
    } else if base == "startswith"@ {
        Some(Sign::Starts)
    } else if base == "endswith"@ {
        Some(Sign::Ends)
    } else if base == "bcontains"@ {
        Some(Sign::HexContains)
    } else if base == "bstartswith"@ {
        Some(Sign::HexStarts)
    } else if base == "glob"@ {
        Some(Sign::Glob(false))
    } else if base == "iglob"@ {
        Some(Sign::Glob(true))
    } else if base == "regex"@ {
        Some(Sign::Regex)
    } else if base == "pmatch"@ {
        Some(Sign::Under)
    } else if base == "in"@ {
        Some(Sign::In)
    } else if base == "intersects"@ {
        Some(Sign::Intersects)
    } else {
        None
    }
}

/// Whether an operator takes a list: one with a modifier does too.
pub open spec fn takes_list(op: Operator) -> bool {
    op.modifier is Some || op.sign is In || op.sign is Intersects || op.sign is Under
}

/// Whether an operator asks for equality or membership: `=`, `!=`, `in` or `intersects`.
pub open spec fn is_equality(of: Sign) -> bool {
    of is Eq || of is Ne || of is In || of is Intersects
}

/// Whether an operator compares by order: `<`, `<=`, `>` or `>=`.
pub open spec fn is_order(of: Sign) -> bool {
    of is Lt || of is Le || of is Gt || of is Ge
}

/// Whether libsinsp compares values of a type with an operator
/// (`flt_is_comparable` in `filter_compare.cpp`).
pub open spec fn comparable(of: Sign, ty: Ty) -> bool {
    match ty {
        Ty::Text | Ty::Unknown => !(of is HexContains || of is HexStarts),
        Ty::Number { .. } | Ty::Port => is_equality(of) || is_order(of),
        Ty::Bool | Ty::Address | Ty::Network => is_equality(of),
        Ty::Bytes => is_equality(of) || of == Sign::Contains(false) || of is Starts || of is Ends
            || of is HexContains || of is HexStarts,
    }
}

/// Whether Falco compares a side with constants so.
pub open spec fn allowed(op: Operator, sort: Sort) -> bool {
    &&& comparable(
        op.sign,
        sort.ty,
    )
    // A list field "only supports operators 'exists', 'in' and 'intersects'".
    &&& sort.many is List ==> op.sign is In || op.sign is Intersects
    &&& sort.many is Ends ==> op.sign is Eq || op.sign is Ne || op.sign is In || is_order(op.sign)
        && sort.ty is Port
    // Only an operator of numbers or of lists takes no modifier.
    &&& op.modifier is Some ==> !(op.sign is In || op.sign is Intersects || op.sign is Under
        || is_order(op.sign))
}

// Patterns. Each is what its operator matches, written for the regular
// expressions or the globs of a module. What a glob and a path are written as
// is in `globbed`. `found` proves that it finds what `fnmatch` and `is_under` say,
// so that [`how`] asks a glob and a path for what the C library and `pmatch` do.
/// Whether a glob has a `\` that a module's globs and `fnmatch` read two ways.
/// Both read one before `\`, `*` or `?` as that character. Before any other
/// character `fnmatch` reads the character alone and a module's globs keep the
/// `\`, and with one at the very end `fnmatch` matches nothing.
pub open spec fn odd_escape(p: Text) -> bool
    decreases p.len(),
{
    if p.len() == 0 {
        false
    } else if p[0] != '\\' {
        odd_escape(p.skip(1))
    } else if p.len() > 1 && (p[1] == '\\' || p[1] == '*' || p[1] == '?') {
        odd_escape(p.skip(2))
    } else {
        true
    }
}

/// Whether a glob is written for a module as a regular expression.
pub open spec fn needs_a_regex(pattern: Text) -> bool {
    beyond_glob(pattern) || odd_escape(pattern)
}

/// Whether two of the paths of a `pmatch` have a glob. libsinsp keeps such
/// components of the paths in a hash table, and once one of them fits, compares
/// the next one of the table with the component after it
/// (`match_components_glob`), so that which paths it finds depends on the order
/// of the table. The host answers.
pub open spec fn two_globbed(paths: Seq<Text>) -> bool {
    exists|i: int, j: int|
        0 <= i < j < paths.len() && is_globbed(#[trigger] paths[i]) && is_globbed(
            #[trigger] paths[j],
        )
}

/// A `regex` of Falco, which RE2 reads in its POSIX mode, as a module writes it
/// for the default mode; `None` where the POSIX mode refuses what the default
/// one takes. What both refuse, such as a count over 1,000 or `[b-a]`, is
/// written through, and the module's pattern is then one that is not read. The
/// two modes read a quantifier after a quantifier differently: `x+?` is `(x+)?`
/// in the POSIX mode, which is how a POSIX pattern is meant, and a lazy `+` in
/// the default one. So what is written is each item with its first quantifier,
/// and each one more joined or put around `(?:...)`
/// ([`posix::item`](super::posix::item)).
pub open spec fn posix_regex(pattern: Text) -> Option<Text> {
    match super::posix::level(pattern) {
        Some((written, rest)) => if rest.len() == 0 {
            Some(written)
        } else {
            None
        },
        None => None,
    }
}

/// Whether a path has no component, so that every path is under it.
pub open spec fn is_root(path: Text) -> bool {
    forall|i: int| 0 <= i < path.len() ==> #[trigger] path[i] == '/'
}

/// The text whose bytes some hexadecimal digits say.
pub ghost enum Bytes {
    /// They are no pairs of digits.
    Refused,
    /// The bytes are no text.
    NoText,
    /// The text the digits say.
    Text(Text),
}

/// The digits are the bytes.
pub uninterp spec fn bytes_in(digits: Text) -> Bytes;

/// How one value is compared with one constant.
pub ghost struct Test {
    /// The operator of a module that compares.
    pub op: means::Op,
    /// How letter case counts.
    pub case: Case,
    /// What both are read as first.
    pub to: Option<As>,
}

/// The letters `A` to `Z` count in either case where an operator says so.
pub open spec fn case_of(folds: bool) -> Case {
    if folds {
        Case::Ascii
    } else {
        Case::Exact
    }
}

/// A test on a regular expression over the whole of a text.
pub open spec fn regex(flags: Text) -> means::Op {
    means::Op::Regex(means::Choice::Set(Dialect::Re2), flags, means::Choice::Set(Over::Whole))
}

/// How an operator compares, and what its constants say.
pub ghost enum How {
    /// Falco refuses the rule.
    Refused,
    /// What it asks is not said here.
    Beyond,
    /// Every value of the field meets one of the constants.
    Always,
    /// A module's operator, how letter case counts, and the constants it takes.
    Test(means::Op, Case, Seq<Text>),
}

/// How an operator compares the values of a type with some texts.
pub open spec fn how(of: Sign, ty: Ty, texts: Seq<Text>) -> How {
    let each = |read: spec_fn(Text) -> Option<Text>| texts.map_values(|s: Text| read(s)->0);
    match of {
        Sign::Eq | Sign::Ne | Sign::In | Sign::Intersects => if ty is Network {
            // On networks `=` is `cidr`.
            How::Test(means::Op::Cidr, Case::Exact, texts)
        } else {
            How::Test(means::Op::Eq, Case::Exact, texts)
        },
        Sign::Lt => How::Test(means::Op::Lt, Case::Exact, texts),
        Sign::Le => How::Test(means::Op::Le, Case::Exact, texts),
        Sign::Gt => How::Test(means::Op::Gt, Case::Exact, texts),
        Sign::Ge => How::Test(means::Op::Ge, Case::Exact, texts),
        Sign::Contains(folds) => How::Test(means::Op::Contains, case_of(folds), texts),
        Sign::Starts => How::Test(means::Op::Prefix, Case::Exact, texts),
        Sign::Ends => How::Test(means::Op::Suffix, Case::Exact, texts),
        Sign::HexContains | Sign::HexStarts => {
            let op = if of is HexContains {
                means::Op::Contains
            } else {
                means::Op::Prefix
            };
            if exists|i: int| 0 <= i < texts.len() && bytes_in(#[trigger] texts[i]) is Refused {
                How::Refused
            } else if exists|i: int|
                0 <= i < texts.len() && bytes_in(#[trigger] texts[i]) is NoText {
                How::Beyond
            } else {
                How::Test(op, Case::Exact, texts.map_values(|s: Text| bytes_in(s)->Text_0))
            }
        },
        Sign::Glob(folds) => if forall|i: int|
            0 <= i < texts.len() ==> !needs_a_regex(#[trigger] texts[i]) {
            How::Test(
                means::Op::Glob(means::Choice::Set(Wildcards::StarMark)),
                case_of(folds),
                texts,
            )
        } else if exists|i: int|
            0 <= i < texts.len() && glob_regex(#[trigger] texts[i], folds) is None {
            How::Beyond
        } else {
            How::Test(regex("s"@), case_of(folds), each(|s: Text| glob_regex(s, folds)))
        },
        // `^` and `$` also match at line breaks.
        Sign::Regex => if exists|i: int|
            0 <= i < texts.len() && posix_regex(#[trigger] texts[i]) is None {
            How::Refused
        } else {
            How::Test(regex("m"@), Case::Exact, each(|s: Text| posix_regex(s)))
        },
        Sign::Under => if exists|i: int| 0 <= i < texts.len() && is_root(#[trigger] texts[i]) {
            How::Always
        } else if two_globbed(texts) || exists|i: int|
            0 <= i < texts.len() && under_regex(#[trigger] texts[i]) is None {
            How::Beyond
        } else {
            How::Test(regex("s"@), Case::Exact, each(|s: Text| under_regex(s)))
        },
    }
}

/// What the values of a field and the constants are read as for a test. Falco
/// refuses a rule that asks an operator on texts of a field of numbers, so a
/// field of no known type holds texts where one is asked.
pub open spec fn read_as(ty: Ty, op: means::Op) -> Option<As> {
    match ty {
        Ty::Number { .. } | Ty::Port => Some(As::Number),
        Ty::Bool => Some(As::Bool),
        Ty::Address => Some(As::Ip),
        Ty::Unknown => if op is Contains || op is Prefix || op is Suffix || op is Glob
            || op is Regex {
            Some(As::Str)
        } else {
            None
        },
        _ => None,
    }
}

// Comparisons.
/// Whether something is said of every one of some values, or of one of them.
pub open spec fn of_them(values: Seq<Value>, every: bool, is: spec_fn(Value) -> bool) -> bool {
    if every {
        forall|i: int| 0 <= i < values.len() ==> is(#[trigger] values[i])
    } else {
        exists|i: int| 0 <= i < values.len() && is(#[trigger] values[i])
    }
}

/// Whether the operator says that a value and a constant are not the same.
pub open spec fn holds_beside(q: Asked, t: Test, not: bool, a: Value, c: Value) -> bool {
    decided(q.env, q.own, t.op, t.case, t.to, a, c, !not)
}

/// Whether the values of a side stand so beside those of the other: every one or
/// one of the side's, each beside every one or one of the others. A comparison
/// on a field the event does not have is false, also for `!=`. Beside no others there is
/// nothing to compare: every one of them holds and none does. No condition asks for every
/// one of none, since `!=` takes one value and a modifier over no values is false.
pub open spec fn stands(
    q: Asked,
    t: Test,
    not: bool,
    v: Value,
    every: bool,
    others: Seq<Value>,
    each: bool,
) -> bool {
    let of = listed(one(v));
    if others.len() == 0 {
        each
    } else {
        of.len() > 0 && of_them(
            of,
            every,
            |a: Value| of_them(others, each, |c: Value| holds_beside(q, t, not, a, c)),
        )
    }
}

/// Whether an operator asks every value of a side, and not one of them: `in` of
/// a list asks that each is in the set, and `!=` that neither end is equal, but
/// for the ancestors, where it asks whether some ancestor differs. A field of no
/// known type may be a list.
pub open spec fn asks_every(sort: Sort, sign: Sign) -> bool {
    if sign is In {
        sort.many is List || sort.many is One && sort.ty is Unknown
    } else {
        sign is Ne && !(sort.many is Ancestors)
    }
}

/// Whether a side stands so beside the constants: the modifier says beside how
/// many of them. Without one it is one of them, and for `!=` every one. No
/// operator of a list field takes a modifier, so an empty list asks for none.
pub open spec fn compared(
    q: Asked,
    sort: Sort,
    op: Operator,
    t: Test,
    v: Value,
    cs: Seq<Value>,
) -> bool {
    let (not, every) = (op.sign is Ne, asks_every(sort, op.sign));
    let beside = |cs: Seq<Value>, each: bool|
        if sort.may_be_empty && every && op.modifier is None {
            !(v is Missing) && forall|i: int|
                0 <= i < listed(v).len() ==> stands(
                    q,
                    t,
                    not,
                    #[trigger] listed(v)[i],
                    every,
                    cs,
                    each,
                )
        } else {
            stands(q, t, not, v, every, cs, each)
        };
    match op.modifier {
        None => beside(against(cs), not),
        Some(Join::Any) => beside(against(cs), false),
        Some(Join::All) => beside(against(cs), true),
        // The number of values that hold is one.
        Some(Join::One) => just_one(cs, |c: Value| beside(against(seq![c]), not)),
    }
}

/// Whether something is said of exactly one of some values.
pub open spec fn just_one(values: Seq<Value>, is: spec_fn(Value) -> bool) -> bool {
    crate::called::holding(values, is) == 1
}

/// What a test may come to that only the host can answer: of these values, and
/// at one place of the condition or another.
pub open spec fn host_says(q: Asked, of: Beyond, args: Seq<Value>, b: bool) -> bool {
    exists|ask: Ask| #[trigger]
        asked_so(ask, of, args) && (answered(q.env, ask) matches Ok(t) && b == (t is True))
}

/// Whether the host is asked this.
pub open spec fn asked_so(ask: Ask, of: Beyond, args: Seq<Value>) -> bool {
    &&& ask.call.name == of.name
    &&& ask.call.reads == of.reads
    &&& ask.call.repeats == of.repeats
    &&& ask.call.on_failure == Some(OnFailure::Missing)
    &&& ask.args == args
    &&& ask.inputs == Seq::<Table>::empty()
}

/// The whole event.
pub open spec fn event(q: Asked) -> Value {
    Value::Map(visible(q.row))
}

/// The fields whose value is a name in DNS.
pub open spec fn is_dns(sort: Sort) -> bool {
    sort.field matches Some(name) && (name == "fd.cip.name"@ || name == "fd.sip.name"@ || name
        == "fd.lip.name"@ || name == "fd.rip.name"@)
}

/// The constants of a comparison, read by the type of the field.
pub ghost enum Constants {
    /// A constant does not fit its field, so Falco refuses the rule.
    Refused,
    /// A constant is a number that a module has no room for.
    TooGreat,
    /// The name of a list that nobody gave.
    AList(Text),
    /// The values that all of them are read as.
    Are(Seq<Value>),
}

/// The first of some constants that is no value decides.
pub open spec fn constants(e: Env, d: Definitions, ty: Ty, of: Seq<Text>) -> Constants
    decreases of.len(),
{
    if of.len() == 0 {
        Constants::Are(Seq::empty())
    } else {
        match constants(e, d, ty, of.drop_last()) {
            Constants::Are(before) => match reading(e, d, ty, of.last()) {
                Reading::Refused => Constants::Refused,
                Reading::TooGreat => Constants::TooGreat,
                Reading::AList => Constants::AList(of.last()),
                Reading::Is(v) => Constants::Are(before.push(v)),
            },
            other => other,
        }
    }
}

/// Every one of some texts read as a type, where each can be.
pub open spec fn all_typed(e: Env, ty: Ty, of: Seq<Text>) -> Option<Seq<Value>> {
    if forall|i: int| 0 <= i < of.len() ==> typed(e, ty, #[trigger] of[i]) is Is {
        Some(of.map_values(|s: Text| typed(e, ty, s)->Is_0))
    } else {
        None
    }
}

/// The whole numbers of 64 bits.
pub open spec fn long() -> Ty {
    Ty::Number { signed: true, bits: 64 }
}

/// Where the type of a field is not known, its values compare as texts, or as
/// the numbers, booleans, addresses or networks that the constants are written
/// as: the first type that all of them are of; `None` where they are texts.
pub open spec fn as_written(e: Env, t: Test, of: Seq<Text>) -> Option<(Test, Seq<Value>)> {
    let ordered = t.op is Lt || t.op is Le || t.op is Gt || t.op is Ge;
    if of.len() == 0 || !(ordered || t.op is Eq) {
        None
    } else if all_typed(e, long(), of) is Some {
        Some((Test { to: Some(As::Number), ..t }, all_typed(e, long(), of)->0))
    } else if ordered {
        None
    } else if all_typed(e, Ty::Bool, of) is Some {
        Some((Test { to: Some(As::Bool), ..t }, all_typed(e, Ty::Bool, of)->0))
    } else if all_typed(e, Ty::Address, of) is Some {
        Some((Test { to: Some(As::Ip), ..t }, all_typed(e, Ty::Address, of)->0))
    } else if all_typed(e, Ty::Network, of) is Some {
        Some((Test { op: means::Op::Cidr, to: None, ..t }, all_typed(e, Ty::Network, of)->0))
    } else {
        None
    }
}

/// The names a module has for what nobody says.
pub open spec fn type_open(field: Option<Text>) -> Text {
    "falco:field_type:"@ + match field {
        Some(name) => name,
        None => Seq::empty(),
    }
}

/// `fd.ip in` and `proc.apid in` hold of no event in Falco 0.45.2, which
/// compares the length of the value too and takes it to be 0.
pub open spec fn never_in(sort: Sort, sign: Sign) -> bool {
    ||| sort.many is Ends && sort.ty is Address && sign is In
    ||| sort.many is Ancestors && sort.ty is Number && (sign is In || sign is Intersects)
}

/// libsinsp's `tolower`, `toupper` and `basename` end each text with a NUL and
/// count it in the length (`string_transformer`). `in` and `intersects` strip it
/// from one value on the left, and neither from the values of a list nor from
/// those of a field on the right, so that they find none of them. A later
/// version may strip it there too, so the host answers.
pub open spec fn keeps_a_nul(left: Sort, sign: Sign, right: Option<Sort>) -> bool {
    (sign is In || sign is Intersects) && (left.changed && left.may_list || (right matches Some(of)
        && of.changed))
}

/// Whether libsinsp searches the bytes of a value among the bytes of the
/// constants and not among their networks: for `= anyof` and `!= allof` on
/// `fd.cnet`, `fd.snet`, `fd.lnet` and `fd.rnet` it looks an address up in a set
/// of networks, so that the one never holds and the other always does. A later
/// version may compare them, so the host answers.
pub open spec fn searches_bytes(sort: Sort, op: Operator) -> bool {
    sort.ty is Network && sort.many is One && match op.modifier {
        Some(Join::Any) => op.sign is Eq,
        Some(Join::All) => op.sign is Ne,
        _ => false,
    }
}

/// What a test of the event says.
pub ghost enum Says {
    /// Falco refuses the rule, so nothing is said of it.
    Refused,
    /// What the host answers for these values.
    Host(Beyond, Seq<Value>),
    /// Whether the test holds.
    Is(bool),
}

/// An operator without its modifier, as it is written.
pub open spec fn base_of(op: Text) -> Text {
    match find(op, " "@, 0) {
        Some(at) => op.take(at as int),
        None => op,
    }
}

/// The fields of both ends and the ancestor fields read only the first value
/// after a modifier, and `fd.net in` reads only the first too.
pub open spec fn reads_the_first(sort: Sort, op: Operator) -> bool {
    sort.many is Nets || (sort.many is Ends || sort.many is Ancestors) && op.modifier is Some
}

/// Whether a side of a sort, with this value, stands so beside these constants.
pub open spec fn beside_constants(
    q: Asked,
    sort: Sort,
    op: Operator,
    t: Test,
    v: Value,
    cs: Seq<Value>,
) -> bool {
    if reads_the_first(sort, op) && cs.len() > 0 {
        compared(q, sort, Operator { modifier: None, ..op }, t, v, seq![cs[0]])
    } else {
        compared(q, sort, op, t, v, cs)
    }
}

/// A comparison of a side that is known with constants. `v` is its value, and
/// `whole` the text of the comparison.
pub open spec fn with_constants(
    q: Asked,
    sort: Sort,
    name: Text,
    op: Operator,
    v: Value,
    texts: Seq<Text>,
    whole: Text,
) -> Says {
    let host = |of: Text| Says::Host(by_anything(of), seq![v, Value::Str(whole)]);
    if !allowed(op, sort) || !takes_list(op) && texts.len() != 1 {
        Says::Refused
    } else if op.modifier is Some && texts.len() == 0 {
        // No values is false, also after `allof`.
        Says::Is(false)
    } else if is_dns(sort) {
        // Without the name in the event, the addresses the constant has in DNS
        // are asked.
        host("fd.sip.name"@)
    } else if sort.many is Nets && op.sign is Intersects {
        // It is asked of a listening socket, and of no other.
        host(name)
    } else if keeps_a_nul(sort, op.sign, None) || searches_bytes(sort, op) {
        host(name)
    } else {
        match how(op.sign, sort.ty, texts) {
            How::Refused => Says::Refused,
            How::Beyond => host(name),
            How::Always => Says::Is(there(v)),
            How::Test(asks, case, texts) => with_a_test(
                q,
                sort,
                name,
                op,
                Test { op: asks, case, to: read_as(sort.ty, asks) },
                v,
                texts,
                whole,
            ),
        }
    }
}

/// The same once it is known which test the operator is.
pub open spec fn with_a_test(
    q: Asked,
    sort: Sort,
    name: Text,
    op: Operator,
    t: Test,
    v: Value,
    texts: Seq<Text>,
    whole: Text,
) -> Says {
    let host = |of: Text| Says::Host(by_anything(of), seq![v, Value::Str(whole)]);
    match constants(q.env, q.rule, sort.ty, texts) {
        Constants::Refused => Says::Refused,
        Constants::TooGreat => host(name),
        Constants::AList(list) => host(list),
        Constants::Are(cs) => {
            let other = as_written(q.env, t, texts);
            let (t2, cs2) = other->0;
            Says::Is(
                if sort.ty is Unknown && other is Some && second(q.env, type_open(sort.field)) {
                    beside_constants(q, sort, op, t2, v, cs2)
                } else if never_in(sort, op.sign) && second(q.env, "falco:in_of_numbers"@) {
                    false
                } else {
                    beside_constants(q, sort, op, t, v, cs)
                },
            )
        },
    }
}

/// Whether Falco compares two fields so.
pub open spec fn allowed_beside(op: Operator, left: Sort, right: Sort) -> bool {
    &&& op.modifier is None
    &&& !left.no_rhs && !right.no_rhs
    &&& !(op.sign is Under || op.sign is Regex)
    &&& !(left.ty is Network)
    &&& left.ty is Unknown || right.ty is Unknown || left.declared == right.declared && left.many
        == right.many
    &&& comparable(op.sign, left.ty)
    &&& op.sign is In || op.sign is Intersects || left.many is One && right.many is One
}

/// A comparison of two sides that are known, with these values: it is false when
/// either side is missing.
pub open spec fn with_a_field(
    q: Asked,
    left: Sort,
    right: Sort,
    name: Text,
    op: Operator,
    v: Value,
    other: Value,
    whole: Text,
) -> Says {
    if !allowed_beside(op, left, right) {
        Says::Refused
    } else {
        match how(op.sign, left.ty, Seq::empty()) {
            // A pattern, or digits, that only the event has, and a NUL that stays.
            _ if op.sign is Glob || op.sign is HexContains || op.sign is HexStarts || keeps_a_nul(
                left,
                op.sign,
                Some(right),
            ) => Says::Host(by_anything(name), seq![v, other, Value::Str(whole)]),
            How::Test(asks, case, _) => {
                let t = Test { op: asks, case, to: read_as(left.ty, asks) };
                let not = op.sign is Ne;
                Says::Is(stands(q, t, not, v, asks_every(left, op.sign), against(seq![other]), not))
            },
            _ => Says::Refused,
        }
    }
}

/// What the host answers of the event and the text of a test.
pub open spec fn of_event(q: Asked, of: Beyond, whole: Text) -> Says {
    Says::Host(of, seq![event(q), Value::Str(whole)])
}

/// `field op value`, or `field op val(field)`.
pub open spec fn comparison(
    q: Asked,
    page: Page,
    left: Expr,
    op: Text,
    right: Expr,
    at: Span,
) -> Says {
    let whole = wording(page, at);
    match (side(q.rule, left), operator_in(op)) {
        (Side::Refused, _) | (_, None) => Says::Refused,
        (Side::Beyond(of), Some(_)) => of_event(q, of, whole),
        (Side::Known(sort), Some(operator)) => with_a_right(
            q,
            sort,
            base_of(op),
            operator,
            value(q.rule, q.row, left),
            right_of(q.rule, page, right, takes_list(operator)),
            whole,
        ),
    }
}

/// A comparison of a side that is known with what stands on the right.
pub open spec fn with_a_right(
    q: Asked,
    sort: Sort,
    name: Text,
    op: Operator,
    v: Value,
    right: Right,
    whole: Text,
) -> Says {
    match right {
        Right::Unresolved(list) => Says::Host(by_anything(list), seq![v, Value::Str(whole)]),
        Right::Texts(texts) => with_constants(q, sort, name, op, v, texts, whole),
        Right::Of(right) => match side(q.rule, right) {
            Side::Refused => Says::Refused,
            Side::Beyond(of) => of_event(q, of, whole),
            Side::Known(other) => with_a_field(
                q,
                sort,
                other,
                name,
                op,
                v,
                value(q.rule, q.row, right),
                whole,
            ),
        },
    }
}

/// `field exists`.
pub open spec fn existence(q: Asked, page: Page, left: Expr, at: Span) -> Says {
    match side(q.rule, left) {
        Side::Refused => Says::Refused,
        Side::Beyond(of) => of_event(q, of, wording(page, at)),
        Side::Known(sort) => Says::Is(
            if sort.many is Ends || sort.many is Nets || is_dns(sort) {
                // That the event has a file descriptor.
                there(one(column(Value::Map(q.row), "fd.type"@)))
            } else if sort.may_be_empty {
                !(value(q.rule, q.row, left) is Missing)
            } else {
                there(value(q.rule, q.row, left))
            },
        ),
    }
}

/// What a test may come to.
pub open spec fn may_say(q: Asked, says: Says, b: bool) -> bool {
    match says {
        Says::Refused => true,
        Says::Host(of, args) => host_says(q, of, args, b),
        Says::Is(holds) => holds == b,
    }
}

/// How deep the macros of a rule may nest. What needs more has no
/// meaning here, so nothing that is proved holds of it by accident.
pub ghost struct Room {
    /// How many more macros may nest one in another.
    pub macros: nat,
}

/// What a condition may come to for an event. `not` is two-valued.
///
/// `within` has the macros it is in: Falco refuses a macro that calls itself.
pub open spec fn may(q: Asked, page: Page, e: Expr, b: bool, within: Seq<Text>, room: Room) -> bool
    decreases room.macros, e,
{
    match e {
        Expr::And(of, _) => if b {
            forall|i: int|
                0 <= i < of@.len() ==> may(q, page, #[trigger] of@[i], true, within, room)
        } else {
            exists|i: int|
                0 <= i < of@.len() && may(q, page, #[trigger] of@[i], false, within, room)
        },
        Expr::Or(of, _) => if b {
            exists|i: int| 0 <= i < of@.len() && may(q, page, #[trigger] of@[i], true, within, room)
        } else {
            forall|i: int|
                0 <= i < of@.len() ==> may(q, page, #[trigger] of@[i], false, within, room)
        },
        Expr::Not(of, _) => may(q, page, *of, !b, within, room),
        Expr::Identifier(name, _) => match macro_text(q.rule, name@) {
            None => host_says(q, by_anything(name@), seq![event(q)], b),
            Some(text) => if within.contains(name@) {
                true
            } else {
                match condition_in(q.rule, text) {
                    // A fragment (`and ..`) is no condition.
                    Some((of, shift)) if shift == 0 => room.macros > 0 && may(
                        q,
                        Page { text, shift: 0 },
                        of,
                        b,
                        within.push(name@),
                        Room { macros: (room.macros - 1) as nat },
                    ),
                    _ => true,
                }
            },
        },
        Expr::Unary { left, op, span, .. } => op@ != "exists"@ || may_say(
            q,
            existence(q, page, *left, span),
            b,
        ),
        Expr::Binary { left, op, right, span, .. } => may_say(
            q,
            comparison(q, page, *left, op@, *right, span),
            b,
        ),
        // The parser makes a condition of nothing else.
        _ => true,
    }
}

/// What Falco writes for an exception of a rule.
pub ghost enum Wrote {
    /// It says nothing, and adds nothing to the condition.
    Nothing,
    /// An exception that Falco refuses refuses the rule.
    Refused,
    /// It adds values to an exception that nobody gave.
    NotGiven,
    /// The text of the condition it writes.
    Text(Text),
}

// What Falco's rule loader reads of an exception and writes for it:
// `rule_loader_reader.cpp`, `validate_exception_info` in
// `rule_loader_collector.cpp`, and `build_rule_exception_infos` in
// `rule_loader_compiler.cpp`.
/// "Value must be non-empty": whether a value is an empty text, or holds one.
/// Falco lets a YAML `null` be, which an [`Item`] does not tell from an empty
/// text.
pub open spec fn holds_empty(of: Item) -> bool
    decreases of,
{
    match of {
        Item::Scalar(of) => of@.len() == 0,
        Item::List(all) => exists|i: int| 0 <= i < all@.len() && holds_empty(#[trigger] all@[i]),
    }
}

/// The same of a `fields` or a `comps`.
pub open spec fn has_empty_text(of: Option<Strs>) -> bool {
    match of {
        Some(Strs::One(of)) => of@.len() == 0,
        Some(Strs::Many(all)) => exists|i: int|
            0 <= i < all@.len() && (#[trigger] all@[i])@.len() == 0,
        None => false,
    }
}

/// Whether the reader refuses an exception: it reads each of its texts first.
pub open spec fn reader_refuses(of: Exception) -> bool {
    has_empty_text(of.fields) || has_empty_text(of.comps) || exists|i: int|
        0 <= i < of.values@.len() && holds_empty(#[trigger] of.values@[i])
}

/// Whether a `fields` or a `comps` is given (`is_valid`): an empty list is as
/// good as none.
pub open spec fn is_given(of: Option<Strs>) -> bool {
    match of {
        Some(Strs::One(of)) => of@.len() > 0,
        Some(Strs::Many(of)) => of@.len() > 0,
        None => false,
    }
}

/// The blanks that `normalize_comp` strips.
pub open spec fn is_comp_blank(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// "Strips leading and trailing ASCII whitespace from a comp string".
pub open spec fn comp_normalized(s: Text) -> Text
    decreases s.len(),
{
    if s.len() > 0 && is_comp_blank(s[0]) {
        comp_normalized(s.skip(1))
    } else if s.len() > 0 && is_comp_blank(s.last()) {
        comp_normalized(s.drop_last())
    } else {
        s
    }
}

/// libsinsp's operators that take a list (`supported_operators(true)`).
pub open spec fn is_list_operator(op: Text) -> bool {
    op == "intersects"@ || op == "in"@ || op == "pmatch"@
}

/// The string operators (`s_binary_str_ops`), the ones that take `oneof`,
/// `anyof` or `allof`.
pub open spec fn takes_modifier(op: Text) -> bool {
    op == "="@ || op == "=="@ || op == "!="@ || op == "contains"@ || op == "icontains"@ || op
        == "bcontains"@ || op == "startswith"@ || op == "bstartswith"@ || op == "endswith"@ || op
        == "glob"@ || op == "iglob"@ || op == "regex"@
}

/// All of libsinsp's operators (`supported_operators()`).
pub open spec fn is_operator(op: Text) -> bool {
    op == "exists"@ || op == "<="@ || op == "<"@ || op == ">="@ || op == ">"@ || takes_modifier(op)
        || is_list_operator(op)
}

/// Where the first blank of a text is; its length where it has none.
pub open spec fn first_blank(s: Text) -> nat
    decreases s.len(),
{
    if s.len() == 0 || s[0] == ' ' {
        0
    } else {
        1 + first_blank(s.skip(1))
    }
}

/// `is_str_operator_with_modifier`: an operator that takes one, the first
/// blank, and a modifier, as in `startswith oneof`.
pub open spec fn is_modified(op: Text) -> bool {
    let at = first_blank(op) as int;
    at < op.len() && takes_modifier(op.take(at)) && {
        let by = op.skip(at + 1);
        by == "oneof"@ || by == "anyof"@ || by == "allof"@
    }
}

/// `quote_item`: `"` goes around an item that has a blank, unless a quote
/// starts it.
pub open spec fn quoted_item(item: Text) -> Text {
    if item.contains(' ') && !is_quoted(item) {
        "\""@ + item + "\""@
    } else {
        item
    }
}

/// `paren_item`: round brackets go around an item, unless one starts it.
pub open spec fn in_parens(item: Text) -> Text {
    if item.len() > 0 && item[0] == '(' {
        item
    } else {
        "("@ + item + ")"@
    }
}

/// The text Falco reads in an entry: a list has none of its own.
pub open spec fn word_of(of: Item) -> Text {
    match of {
        Item::Scalar(of) => of@,
        Item::List(_) => Seq::empty(),
    }
}

/// Some values, each quoted, with `, ` between them. Falco asks whether it has
/// written anything yet (`istr == "("`), so no `, ` follows nothing.
pub open spec fn listing(of: Seq<Item>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        let before = listing(of.drop_last());
        let next = quoted_item(word_of(of.last()));
        if before.len() == 0 {
            next
        } else {
            before + ", "@ + next
        }
    }
}

/// What stands on the right in a row: a list in brackets, and a single value in
/// brackets where the operator takes a list, else quoted.
pub open spec fn value_in_row(comp: Text, of: Item) -> Text {
    match of {
        Item::List(of) => "("@ + listing(of@) + ")"@,
        Item::Scalar(of) => if is_list_operator(comp) || is_modified(comp) {
            in_parens(of@)
        } else {
            quoted_item(of@)
        },
    }
}

/// The first so many checks of a row, joined by `and`. Falco puts a blank before
/// each field (`icond += " " + field.item`).
pub open spec fn row_checks(fields: Seq<Text>, comps: Seq<Text>, row: Seq<Item>, n: nat) -> Text
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let k = n - 1;
        let check = " "@ + fields[k] + " "@ + comps[k] + " "@ + value_in_row(comps[k], row[k]);
        if k == 0 {
            check
        } else {
            row_checks(fields, comps, row, k as nat) + " and "@ + check
        }
    }
}

/// The items of a row; a row that is one value has none.
pub open spec fn items_in(row: Item) -> Seq<Item> {
    match row {
        Item::List(of) => of@,
        Item::Scalar(_) => Seq::empty(),
    }
}

/// The rows, each in brackets, joined by `or`.
pub open spec fn rows_text(fields: Seq<Text>, comps: Seq<Text>, rows: Seq<Item>) -> Text
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let row = "("@ + row_checks(fields, comps, items_in(rows.last()), fields.len()) + ")"@;
        if rows.len() == 1 {
            row
        } else {
            rows_text(fields, comps, rows.drop_last()) + " or "@ + row
        }
    }
}

/// The text for one field. `comps` is `in` where it is not given, and then
/// "comps must be one of (in, pmatch, intersects) or a modifier operator". Every
/// value is one text.
pub open spec fn one_field_text(field: Text, comps: Option<Strs>, values: Seq<Item>) -> Wrote {
    let comp = match comps {
        Some(Strs::One(of)) => Some(comp_normalized(of@)),
        // "Fields and comps must both be strings".
        Some(Strs::Many(of)) if of@.len() > 0 => None,
        _ => Some("in"@),
    };
    match comp {
        Some(comp) if is_list_operator(comp) || is_modified(comp) => if exists|i: int|
            0 <= i < values.len() && (#[trigger] values[i]) is List {
            // "Expected values array to contain a list of strings".
            Wrote::Refused
        } else if values.len() == 0 {
            Wrote::Nothing
        } else {
            Wrote::Text("("@ + field + " "@ + comp + " ("@ + listing(values) + "))"@)
        },
        _ => Wrote::Refused,
    }
}

/// The comps of some fields: `=` for each where none is given. A single text is
/// no list of them, so it has none.
pub open spec fn comps_of(comps: Option<Strs>, fields: nat) -> Seq<Text> {
    match comps {
        Some(Strs::One(_)) => Seq::empty(),
        Some(Strs::Many(of)) if of@.len() > 0 => Seq::new(
            of@.len(),
            |i: int| comp_normalized(of@[i]@),
        ),
        _ => Seq::new(fields, |i: int| "="@),
    }
}

/// The text for a list of fields: as many comps, each an operator, and as many
/// items in each row.
pub open spec fn tuples_text(fields: Seq<Text>, comps: Option<Strs>, rows: Seq<Item>) -> Wrote {
    let comps = comps_of(comps, fields.len());
    if fields.len() == 0 || comps.len() != fields.len() {
        // "Fields and comps lists must have equal length".
        Wrote::Refused
    } else if exists|i: int|
        0 <= i < comps.len() && !is_operator(#[trigger] comps[i]) && !is_modified(comps[i]) {
        Wrote::Refused
    } else if exists|i: int|
        0 <= i < rows.len() && items_in(#[trigger] rows[i]).len() != fields.len() {
        // "Fields and values lists must have equal length".
        Wrote::Refused
    } else if rows.len() == 0 {
        Wrote::Nothing
    } else {
        Wrote::Text("("@ + rows_text(fields, comps, rows) + ")"@)
    }
}

/// The text of an exception. An exception without `fields` adds values to one of
/// the same name, which has its `fields` and `comps`: it may not give `comps`,
/// and nobody gave the other here.
///
/// Whether the source has a field is not asked here (`is_valid_lhs_field`):
/// that is for the comparisons of the text.
pub open spec fn exception_text(of: Exception) -> Wrote {
    if reader_refuses(of) {
        Wrote::Refused
    } else {
        match of.fields {
            Some(Strs::One(field)) => one_field_text(field@, of.comps, of.values@),
            Some(Strs::Many(fields)) => tuples_text(views(fields@), of.comps, of.values@),
            None => if is_given(of.comps) {
                // "Can not append exception comps to existing exception".
                Wrote::Refused
            } else if of.values@.len() == 0 {
                Wrote::Nothing
            } else {
                Wrote::NotGiven
            },
        }
    }
}

/// Whether an exception may hold of an event.
pub open spec fn may_except(q: Asked, of: Exception, b: bool, room: Room) -> bool {
    match exception_text(of) {
        Wrote::Nothing => !b,
        Wrote::Refused => true,
        Wrote::NotGiven => host_says(q, by_anything("exceptions"@), seq![event(q)], b),
        Wrote::Text(text) => match condition_in(q.rule, text) {
            Some((of, shift)) if shift == 0 => may(
                q,
                Page { text, shift: 0 },
                of,
                b,
                Seq::empty(),
                room,
            ),
            _ => true,
        },
    }
}

/// A text from its first character on that `lex_blank` of libsinsp does not
/// skip.
pub open spec fn past_blanks(s: Text) -> Text
    decreases s.len(),
{
    if s.len() > 0 && (s[0] == ' ' || s[0] == '\t' || s[0] == '\u{8}' || s[0] == '\r' || s[0]
        == '\n') {
        past_blanks(s.skip(1))
    } else {
        s
    }
}

/// Whether a fragment joins its condition with `or`.
pub open spec fn joins_with_or(fragment: Text) -> bool {
    let of = past_blanks(fragment);
    of.len() >= 2 && of[0] == 'o' && of[1] == 'r'
}

/// Whether the condition that a fragment is appended to stays one part of the
/// whole. Falco joins the two texts with a blank and reads them as one
/// condition. `or` binds last, so what stands before an appended `or` is one
/// part. An appended `and` joins only the last part of a condition that is an
/// `or`, so the condition has to be given, be one by itself and be no `or`.
pub open spec fn stays_whole(d: Definitions, fragment: Text) -> bool {
    joins_with_or(fragment) || match d.appends_to {
        Some(base) => match condition_in(d, base@) {
            Some((of, shift)) => shift == 0 && !(of is Or),
            None => false,
        },
        None => false,
    }
}

// What Falco joins. It builds one text of a rule, the condition, what is
// appended to it and `(condition) and not (exception)` for each exception, and
// only then puts the items of each list in the places of its name
// (`build_rule_exception_infos` and `resolve_list` in
// `rule_loader_compiler.cpp`). Here each of the texts is read apart, which is
// the same where no name stands across or in what joins them, and no exception
// ends the parentheses around it. A condition that does not read by itself has
// no value here and `lower` refuses it, also where the parentheses that Falco
// writes around a condition with exceptions let Falco load it, as they do
// `evt.num > 0) or (evt.num = 0`.
/// A character that parts two words of a condition, or groups them.
pub open spec fn parts_words(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\u{8}' || c == '(' || c == ')'
}

/// Whether a list's name can stand only inside one of those texts, and is none
/// of the words that join them.
pub open spec fn plain_name(name: Text) -> bool {
    &&& name.len() > 0
    &&& forall|i: int| 0 <= i < name.len() ==> !parts_words(#[trigger] name[i])
    &&& name != "and"@
    &&& name != "or"@
    &&& name != "not"@
}

/// The same of each of the rule's own lists. Those of Falco's default rules
/// have such names.
pub open spec fn plain_lists(d: Definitions) -> bool {
    forall|i: int| 0 <= i < d.lists@.len() ==> plain_name((#[trigger] d.lists@[i]).0@)
}

/// Whether a `not` before a text negates all of it. A value such as `a)or(b`
/// ends the parentheses that Falco writes around an exception, and `and not`
/// then takes only what stands before that.
pub open spec fn one_part(d: Definitions, text: Text) -> bool {
    match condition_in(d, "not "@ + text) {
        Some((of, shift)) => shift == 0 && of is Not,
        None => false,
    }
}

/// The same of the text of an exception, where it has one.
pub open spec fn stays_apart(d: Definitions, of: Exception) -> bool {
    exception_text(of) matches Wrote::Text(text) ==> one_part(d, text)
}

/// The same of each of the rule's exceptions.
pub open spec fn all_stay_apart(d: Definitions) -> bool {
    forall|i: int| 0 <= i < d.exceptions@.len() ==> stays_apart(d, #[trigger] d.exceptions@[i])
}

/// Whether an exception that deploy adds to a rule may hold of an event. Where
/// its parts cannot be read apart, only the host says.
pub open spec fn may_added(q: Asked, of: Exception, b: bool, room: Room) -> bool {
    if exception_text(of) is Nothing {
        !b
    } else if !plain_lists(q.rule) {
        host_says(q, by_anything("lists"@), seq![event(q)], b)
    } else if !stays_apart(q.rule, of) {
        host_says(q, by_anything("exceptions"@), seq![event(q)], b)
    } else {
        may_except(q, of, b, room)
    }
}

/// What the condition of a rule may come to, a text of its own or one that is
/// appended to the condition of another.
pub open spec fn may_meet(q: Asked, text: Text, b: bool, room: Room) -> bool {
    match condition_in(q.rule, text) {
        Some((_, shift)) if shift > 0 && !stays_whole(q.rule, text) => host_says(
            q,
            by_anything("tuned_rule_condition"@),
            seq![event(q)],
            b,
        ),
        Some((of, shift)) => may(q, Page { text, shift }, of, b, Seq::empty(), room),
        None => true,
    }
}

/// Whether an event may pass the first so many exceptions of a rule: none of them
/// holds of it.
pub open spec fn may_pass(q: Asked, n: nat, b: bool, room: Room) -> bool {
    if b {
        forall|i: int| 0 <= i < n ==> may_except(q, #[trigger] q.rule.exceptions@[i], false, room)
    } else {
        exists|i: int| 0 <= i < n && may_except(q, #[trigger] q.rule.exceptions@[i], true, room)
    }
}

/// Whether a rule may alert on an event, or may not: the condition and not (the
/// exception as Falco writes it), one for each exception. Where those parts
/// cannot be read apart, only the host says.
pub open spec fn may_alert(q: Asked, text: Text, b: bool, room: Room) -> bool {
    let all = q.rule.exceptions@.len();
    if !plain_lists(q.rule) {
        host_says(q, by_anything("lists"@), seq![event(q)], b)
    } else if !all_stay_apart(q.rule) {
        host_says(q, by_anything("exceptions"@), seq![event(q)], b)
    } else if b {
        may_meet(q, text, true, room) && may_pass(q, all, true, room)
    } else {
        may_meet(q, text, false, room) || may_pass(q, all, false, room)
    }
}

} // verus!
