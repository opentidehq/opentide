//! What a query of Kibana means, clause by clause, apart from its lowering: the
//! profile's answers (`data/catalogs/kuery/mir/answers.toml`) as definitions.
//!
//! Each clause holds for a document or does not. Nothing here speaks of a
//! module, and the lowering is proved to say the same.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Stands, Written, beside, is_literal, is_ranged, itself, sign_of};
#[cfg(verus_keep_ghost)]
use crate::kuery::Mapped;
#[cfg(verus_keep_ghost)]
use crate::lucene::meaning::{digit, digits_in, of_wildcards};
#[cfg(verus_keep_ghost)]
use crate::pattern::{is_like, views};
#[cfg(verus_keep_ghost)]
pub use crate::texts::address::{odd, odd_address};
#[cfg(verus_keep_ghost)]
pub use crate::texts::number::{Cut, cut_in, milliseconds_in, no_number, past_all, whole_in};
#[cfg(verus_keep_ghost)]
pub use crate::texts::words::{never_in_a_word, unsure, word_expression, words_of};
#[cfg(verus_keep_ghost)]
use crate::told::{child, one_meets, says_so, second, there};
#[cfg(verus_keep_ghost)]
use opentide_kuery::reading::{Literal, Order, Part, Reader, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Choice, Op};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Span, WordPart};
use vstd::prelude::*;

verus! {

/// What a clause is asked of.
pub ghost struct Asked {
    /// What the index answers where nobody else can say.
    pub env: Env,
    /// The tokenizers a module declares by itself; the language uses none of them.
    pub own: Map<Text, Text>,
    /// Who reads the query.
    pub reader: Reader,
    /// Whether every index holds documents of ECS.
    pub ecs: bool,
    /// The time of the run, which `now` is.
    pub now: int,
    /// The document's columns.
    pub row: Record,
    /// The document, or the element of a nested field.
    pub of: Value,
    /// The path of that field; none for the document.
    pub path: Option<Text>,
}

/// The sources that some indices are: `events` when nobody says.
pub open spec fn sources(indices: Seq<&str>) -> Seq<Text> {
    if indices.len() == 0 {
        seq!["events"@]
    } else {
        indices.map_values(|name: &str| name@)
    }
}

/// Whether indices hold documents of ECS, by their names: Elastic's own naming.
pub uninterp spec fn hold_ecs(indices: Seq<&str>) -> bool;

/// The one field a name is of: "a name with a wildcard is a box", as is one that
/// Elasticsearch reads with its escapes in ways of its own.
pub open spec fn one_field(reader: Reader, name: Literal) -> Option<Text> {
    if name.pieces@.len() == 1 && name.pieces@[0]@.len() > 0 && !(reader is Elasticsearch
        && name.escaped) {
        Some(name.pieces@[0]@)
    } else {
        None
    }
}

/// "The elements of a path": none where the document has no value there.
pub open spec fn elements(v: Value) -> Seq<Value> {
    if v is Missing {
        Seq::empty()
    } else {
        listed(v)
    }
}

/// "Every clause is true or false."
pub open spec fn holds(q: Asked, part: Part) -> bool
    decreases part,
{
    match part.says {
        Says::Or(of) => exists|i: int| 0 <= i < of@.len() && holds(q, #[trigger] of@[i]),
        Says::And(of) => forall|i: int| 0 <= i < of@.len() ==> holds(q, #[trigger] of@[i]),
        // "One of a field without a value is false, and `not` turns that to true."
        Says::Not(of) => !holds(q, *of),
        // "`path:{ … }` asks all of its clauses of one element."
        Says::Nested(path, of) => match one_field(q.reader, path) {
            Some(name) => {
                let all = elements(value_of(q, name));
                exists|i: int|
                    0 <= i < all.len() && holds(
                        Asked { of: #[trigger] all[i], path: Some(full(q, name)), ..q },
                        *of,
                    )
            },
            None => answered_nested(q, path, holds(q, *of)),
        },
        Says::Range(name, order, value) => in_range(q, name, order, value),
        Says::Value(name, value) => found(q, name, value),
    }
}

/// The whole name of a field: "whose names are its keys".
pub open spec fn full(q: Asked, name: Text) -> Text {
    match q.path {
        Some(path) => path + seq!['.'] + name,
        None => name,
    }
}

/// The column a module has for a field: "`@timestamp` is $time", and a name that
/// begins with `$` has one more, for a module's own columns begin so.
pub open spec fn column_of(name: Text) -> Text {
    if name == "@timestamp"@ {
        "$time"@
    } else {
        doubled(name)
    }
}

/// "The clauses, whose names are its keys": each between two dots.
pub open spec fn keys(name: Text) -> Seq<Text>
    decreases name.len(),
{
    if name.len() == 0 {
        seq![Seq::empty()]
    } else {
        let before = keys(name.drop_last());
        if name.last() == '.' {
            before.push(Seq::empty())
        } else {
            before.drop_last().push(before.last().push(name.last()))
        }
    }
}

/// What an element has under some keys, one in the other.
pub open spec fn under_keys(v: Value, of: Seq<Text>) -> Value
    decreases of.len(),
{
    if of.len() == 0 {
        v
    } else {
        child(under_keys(v, of.drop_last()), of.last())
    }
}

/// The value that a clause is asked of.
pub open spec fn value_of(q: Asked, name: Text) -> Value {
    match q.path {
        None => one(column(q.of, column_of(name))),
        Some(_) => under_keys(q.of, keys(name)),
    }
}

/// Whether a character of a literal is written after a `\\`, for the query reads
/// it as itself only so. A `?` is one where the literal has an escape, which
/// tells it from a wildcard of `KQL()`.
pub open spec fn marked_off(c: char, quoted: bool, escaped: bool) -> bool {
    c == '\\' || c == '"' || !quoted && (c == '*' || c == '(' || c == ')' || c == ':' || c == '<'
        || c == '>' || c == '{' || c == '}' || c == '?' && escaped)
}

/// A text of a literal as the query writes it.
pub open spec fn written(text: Text, quoted: bool, escaped: bool) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        let before = written(text.drop_last(), quoted, escaped);
        if marked_off(text.last(), quoted, escaped) {
            before.push('\\').push(text.last())
        } else {
            before.push(text.last())
        }
    }
}

/// The texts of a literal, each as written, with its wildcards between them.
pub open spec fn starred(pieces: Seq<String>, quoted: bool, escaped: bool) -> Text
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::empty()
    } else if pieces.len() == 1 {
        written(pieces[0]@, quoted, escaped)
    } else {
        starred(pieces.drop_last(), quoted, escaped) + seq!['*'] + written(
            pieces.last()@,
            quoted,
            escaped,
        )
    }
}

/// A literal as a box has it: as the query would write it, so that `"a b"` is
/// not `a b`, and `foo\*` not `foo*`.
pub open spec fn shown(of: Literal) -> Text {
    let text = starred(of.pieces@, of.quoted, of.escaped);
    if of.quoted {
        seq!['"'] + text + seq!['"']
    } else {
        text
    }
}

/// What only the index can say: "a box". It holds where the index says so.
pub open spec fn index_says(q: Asked, name: Text, args: Seq<Value>) -> bool {
    says_so(q.env, name, args)
}

/// The event as a box is given it: each column by its name.
pub open spec fn event(row: Record) -> Value {
    Value::Map(visible(row))
}

/// The element that a clause of a nested field is asked of; nothing for the
/// document.
pub open spec fn element(q: Asked) -> Seq<Value> {
    if q.path is None {
        Seq::empty()
    } else {
        seq![q.of]
    }
}

/// What only the index can say of the document: it is asked of the event, then
/// of what the query writes, and of the element where the clause is in one.
pub open spec fn event_says(q: Asked, name: Text, args: Seq<Value>) -> bool {
    index_says(q, name, seq![event(q.row)] + (args + element(q)))
}

/// "A path with a wildcard": the index finds the fields in the document, and is
/// told whether the clauses hold.
pub open spec fn answered_nested(q: Asked, path: Literal, of: bool) -> bool {
    event_says(q, "nested"@, seq![Value::Str(shown(path)), Value::Bool(of)])
}

/// How the index is asked for an order.
pub open spec fn order_of(order: Order) -> crate::index::Order {
    match order {
        Order::Lt => crate::index::Order::Lt,
        Order::Le => crate::index::Order::Le,
        Order::Gt => crate::index::Order::Gt,
        Order::Ge => crate::index::Order::Ge,
    }
}

/// Whether a field has a value before or after one.
pub open spec fn in_range(q: Asked, name: Literal, order: Order, value: Literal) -> bool {
    match one_field(q.reader, name) {
        Some(name) if value.pieces@.len() == 1 => ranges(
            q,
            full(q, name),
            value_of(q, name),
            kind(full(q, name), q.ecs),
            order_of(order),
            value,
        ),
        // A name or a value with a wildcard.
        _ => event_says(
            q,
            sign_of(order_of(order)),
            seq![Value::Str(shown(name)), Value::Str(shown(value))],
        ),
    }
}

/// The same of a field and a text.
pub open spec fn ranges(
    q: Asked,
    name: Text,
    v: Value,
    kind: Mapped,
    order: crate::index::Order,
    value: Literal,
) -> bool {
    let text = value.pieces@[0]@;
    let asked = index_says(q, sign_of(order), seq![v, Value::Str(shown(value))]);
    if kind is Other {
        // "A field that holds others", and one of the index, which the event has
        // no column for.
        event_says(q, sign_of(order), seq![Value::Str(name), Value::Str(shown(value))])
    } else if text == "null"@ && !value.quoted && q.reader is Kibana {
        // "A range without an end", which every value is in.
        asked
    } else {
        match kind {
            // "A `wildcard` field mistakes the bound itself" where it is not of
            // ASCII, and where no end is above it.
            Mapped::Value(Ty::Text, true) if !ascii(text) || of_wildcards(name) && above(
                order,
            ) => asked,
            // "One past the numbers of its type fails the search", and a `float`
            // "keeps 24 bits" of one of more than six digits.
            Mapped::Value(ty, _) => if (ty is Int || ty is Long) && past_all(text) || ty is Double
                && digits_in(text) > 6 {
                asked
            } else {
                ordered(q, name, v, ty, order, text, value.quoted)
            },
            // "Past 64 bits, and an odd network", as beside a type.
            Mapped::Unknown => if past_all(text) || left_to_index(text) || second(
                q.env,
                undecided("mapping"@, name),
            ) {
                asked
            } else {
                ordered(q, name, v, Ty::Unknown, order, text, value.quoted)
            },
            _ => asked,
        }
    }
}

/// Whether only the index can say what a text is beside a field whose type is not known:
/// a network that it refuses, or a number that a `long` field may not read as the
/// double nearest to it.
pub open spec fn left_to_index(text: Text) -> bool {
    odd_address(text) || !(cut_in(text) is Nearest)
}

/// Whether no whole number is what `:` looks for with a text: it is past 64 bits, or a
/// fraction puts it past an end of them.
pub open spec fn finds_no_whole(text: Text) -> bool {
    past_all(text) || cut_in(text) is End
}

/// Whether an order has a lower end and no upper one.
pub open spec fn above(order: crate::index::Order) -> bool {
    order is Gt || order is Ge
}

/// Whether a field is a `constant_keyword` one, by how it is mapped: of the two
/// whose patterns are of the whole value, the one that is no `wildcard`.
pub open spec fn constant(name: Text, kind: Mapped) -> bool {
    kind matches Mapped::Value(Ty::Text, true) && !of_wildcards(name)
}

/// Whether some text of a pattern has a `*`.
pub open spec fn has_star(pieces: Seq<Text>) -> bool {
    exists|i: int, j: int|
        0 <= i < pieces.len() && 0 <= j < pieces[i].len() && #[trigger] pieces[i][j] == '*'
}

/// The same beside a field of a type.
pub open spec fn ordered(
    q: Asked,
    name: Text,
    v: Value,
    ty: Ty,
    order: crate::index::Order,
    text: Text,
    quoted: bool,
) -> bool {
    let of = literal_of(text, quoted, ty);
    is_ranged(
        q.env,
        q.own,
        Value::Time(q.now),
        v,
        ty,
        order,
        itself(of),
        bound_of(of, ty, text),
        second(q.env, undecided("version"@, name)),
    )
}

/// What a bound stands for. "A version bound of one part" is a number also where
/// a field may be a version.
pub open spec fn bound_of(of: Written, ty: Ty, text: Text) -> Seq<Stands> {
    if ty is Unknown && one_part(text) {
        stands_for(of, ty).push(Stands::Version)
    } else {
        stands_for(of, ty)
    }
}

/// Whether a text is digits alone.
pub open spec fn one_part(text: Text) -> bool {
    text.len() > 0 && forall|i: int| 0 <= i < text.len() ==> digit(#[trigger] text[i])
}

/// Whether every character of a text is of ASCII.
pub open spec fn ascii(text: Text) -> bool {
    forall|i: int| 0 <= i < text.len() ==> (#[trigger] text[i]) as u32 <= 0x7f
}

/// The literal that a text is beside a field of a type.
pub open spec fn literal_of(text: Text, quoted: bool, ty: Ty) -> Written {
    if !quoted && (text == "true"@ || text == "false"@) {
        Written::Bool(text == "true"@)
    } else {
        let number = match ty {
            Ty::Time | Ty::Unknown => milliseconds_in(text),
            // A fraction or an exponent that the nearest double does not show is cut by
            // the digits.
            Ty::Int | Ty::Long => match cut_in(text) {
                Cut::Whole(n) | Cut::End(n) => Some(n),
                _ => whole_in(text),
            },
            _ => None,
        };
        match number {
            Some(n) => Written::Int(n),
            None => Written::Text(text),
        }
    }
}

/// What it stands for there.
pub open spec fn stands_for(of: Written, ty: Ty) -> Seq<Stands> {
    match (of, ty) {
        // "No number is `true`", and Elasticsearch refuses to look for one.
        (Written::Bool(_), Ty::Int | Ty::Long | Ty::Double) => seq![Stands::Unread],
        (Written::Text(text), Ty::Ip) if odd(text) => seq![Stands::Unread],
        _ => beside(of, ty),
    }
}

/// Whether an unquoted text is no value of a type, by which `KQL()` finds nothing
/// where Kibana's query fails.
pub open spec fn never_a(text: Text, ty: Ty) -> bool {
    match ty {
        Ty::Int | Ty::Long | Ty::Double => no_number(text),
        Ty::Bool => true,
        Ty::Ip => !text.contains('/') && !text.contains('%'),
        _ => false,
    }
}

/// To be a reading that the index is not asked for.
pub open spec fn is_read() -> spec_fn(Stands) -> bool {
    |one: Stands| !(one is Unread)
}

/// Whether a value is a text beside a field of a type.
pub open spec fn equals(q: Asked, v: Value, ty: Ty, text: Text, quoted: bool, drops: bool) -> bool {
    let of = literal_of(text, quoted, ty);
    let all = stands_for(of, ty);
    is_literal(
        q.env,
        q.own,
        v,
        ty,
        itself(of),
        if drops {
            all.filter(is_read())
        } else {
            all
        },
    )
}

/// "Wildcards alone", and not between quotes.
pub open spec fn anything(of: Literal) -> bool {
    of.pieces@.len() > 1 && forall|i: int|
        0 <= i < of.pieces@.len() ==> (#[trigger] of.pieces@[i])@.len() == 0
}

/// Whether a value is asked for.
pub open spec fn found(q: Asked, name: Option<Literal>, value: Literal) -> bool {
    let any = !value.quoted && anything(value);
    let named = match name {
        Some(name) => !anything(name),
        None => false,
    };
    if !named {
        // "A value without a field: `true` for `*`, and else a box, for it is
        // looked for in every field." In a group Kibana asks for a field by the
        // name of `null`.
        if any && value.pieces@.len() == 2 && (q.path is None || !(q.reader is Kibana)) {
            true
        } else {
            event_says(q, "multi_match"@, seq![Value::Str(shown(value))])
        }
    } else {
        match one_field(q.reader, name->0) {
            // "A name with a wildcard goes by the fields of the data view."
            None => event_says(
                q,
                "fields"@,
                seq![Value::Str(shown(name->0)), Value::Str(shown(value))],
            ),
            Some(name) => has(
                q,
                full(q, name),
                value_of(q, name),
                kind(full(q, name), q.ecs),
                value,
            ),
        }
    }
}

/// How ECS maps a field of this name, where the indices hold its documents:
/// data, which the lowering looks up and nothing here states.
pub uninterp spec fn kind(name: Text, ecs: bool) -> Mapped;

/// What the lowering calls a value that the index's mapping decides.
pub open spec fn undecided(name: Text, field: Text) -> Text {
    "kuery:"@ + name + ":"@ + field
}

/// Whether a field has a value that is asked for.
pub open spec fn has(q: Asked, name: Text, v: Value, kind: Mapped, value: Literal) -> bool {
    let any = !value.quoted && anything(value);
    let asked = asked(q, v, value);
    if kind is Other {
        // "A field that holds others", and one of the index: the event has no
        // column for it, so the index is told its name.
        event_says(q, ":"@, seq![Value::Str(name), Value::Str(shown(value))])
    } else if kind is Rounded && !any {
        // One "which the index rounds".
        asked
    } else if any {
        // "`present` for `*` alone". More than one asks a field cut into words
        // for any word.
        if value.pieces@.len() == 2 {
            there(v)
        } else {
            match kind {
                Mapped::Words => some_word(q, v),
                Mapped::Unknown => if second(q.env, undecided("mapping"@, name)) {
                    some_word(q, v)
                } else {
                    there(v)
                },
                Mapped::Value(Ty::Text, _) => there(v),
                _ => asked,
            }
        }
    } else if value.pieces@.len() != 1 {
        like(q, name, v, kind, value)
    } else if value.pieces@[0]@ == "null"@ && !value.quoted && q.reader is Kibana {
        // "A box for `null`."
        index_says(q, ":"@, seq![v, Value::Missing])
    } else {
        same(q, name, v, kind, value)
    }
}

/// Whether a value has a word at all: "letters, digits", and no `_` alone.
pub open spec fn some_word(q: Asked, v: Value) -> bool {
    a_word(q.env, q.own, v)
}

/// The same, for every language whose fields that analyzer cuts: a letter or a digit of
/// ASCII is in a token. A text without one has a token where it has one of the many other
/// characters that are ("makes a word of a symbol such as an emoji, and one of each
/// character of a script without spaces"), which only the index says.
pub open spec fn a_word(e: Env, own: Map<Text, Text>, v: Value) -> bool {
    if exactly(e, own, v, beyond_ascii_alone()) {
        says_so(e, "wildcard"@, seq![v, Value::Str("*"@)])
    } else {
        exactly(e, own, v, "[0-9A-Za-z]"@)
    }
}

/// A text with a character beyond ASCII and no letter or digit of ASCII.
pub open spec fn beyond_ascii_alone() -> Text {
    r"\A[^0-9A-Za-z]*[\x{80}-\x{10ffff}][^0-9A-Za-z]*\z"@
}

/// Whether a value has a match of a regular expression, in any letter case.
pub open spec fn matched(e: Env, own: Map<Text, Text>, v: Value, pattern: Text) -> bool {
    one_meets(
        e,
        own,
        Op::Regex(Choice::Set(Dialect::Pcre), ""@, Choice::Set(Span::Part)),
        Case::Simple,
        v,
        seq![Value::Str(pattern)],
    )
}

/// The same in its letter case.
pub open spec fn exactly(e: Env, own: Map<Text, Text>, v: Value, pattern: Text) -> bool {
    one_meets(
        e,
        own,
        Op::Regex(Choice::Set(Dialect::Pcre), ""@, Choice::Set(Span::Part)),
        Case::Exact,
        v,
        seq![Value::Str(pattern)],
    )
}

/// A character beyond those of whose values the analyzer's tokens are a module's words,
/// folded: ASCII, a no-break space, the dashes from U+2010 to U+2015, the curly double
/// quotes, and the letters before U+0530 (Latin and Cyrillic) but for `İ`, `ı`, `ſ`, `µ`
/// and those of Greek. Every other character may be cut otherwise: the analyzer "lowercases the tokens"
/// one character at a time, as Java's `Character.toLowerCase` (`İ` is `i`, `ſ` stays, where
/// a module folds `ſ` to `s`), it cuts by the word tables of Unicode 12 (a letter added since,
/// such as U+10570, parts a word or is none), and it makes a token of a symbol such as `©`
/// or an emoji, which parts a phrase. Measured on Elasticsearch 9.5.6: the analyzer cuts each
/// of these characters, between and beside the others, into the words that a module cuts.
pub open spec fn not_followed() -> Text {
    r"[^\x{0}-\x{7f}\x{a0}\x{aa}\x{ba}\x{c0}-\x{d6}\x{d8}-\x{f6}\x{f8}-\x{12f}\x{132}-\x{17e}\x{180}-\x{2c1}\x{2c6}-\x{2d1}\x{2e0}-\x{2e4}\x{2ec}\x{2ee}\x{400}-\x{481}\x{48a}-\x{52f}\x{2010}-\x{2015}\x{201c}-\x{201d}]"@
}

/// A word that may be longer than the 255 characters of UTF-16 at which "the standard
/// tokenizer" cuts it into tokens, in a value of the characters above, each one of UTF-16:
/// 256 in a row that are no white space and none of the marks of ASCII that end a word. A word
/// of those characters is such a run, so one of 255 is a token whole, and one of 256 is not
/// (measured: 255 `x` is one token, 256 `x` two).
pub open spec fn long_word() -> Text {
    r"[^\t-\r !#-&(-+\-/<-@\[-^`{-~]{256}"@
}

/// Whether the tokens of a value may be other than the words a module's test of words cuts
/// it into, folded: then only the index says what it finds.
pub open spec fn unlike_tokens(e: Env, own: Map<Text, Text>, v: Value) -> bool {
    exactly(e, own, v, not_followed() + "|"@ + long_word())
}

/// Whether a word of a query is longer than 255 characters, which the analyzer cuts into
/// several tokens, any of which an unquoted value finds.
pub open spec fn too_long(words: Seq<Text>) -> bool {
    exists|i: int| 0 <= i < words.len() && (#[trigger] words[i]).len() > 255
}

/// The same for a module's regular expression of a word, whose `\w` is of ASCII: a value
/// with a character beyond ASCII is the index's too.
pub open spec fn unlike_ascii_tokens(e: Env, own: Map<Text, Text>, v: Value) -> bool {
    exactly(e, own, v, r"[\x{80}-\x{10ffff}]|"@ + long_word())
}

/// Whether a character is "a letter that has two lower-case forms": the index
/// lowers a text letter by letter, which keeps `ς` and `σ` apart.
pub open spec fn folds_apart(c: char) -> bool {
    ||| c == 'İ' || c == 'ı' || c == 'ſ' || c == 'µ' || c == 'ẞ'
    ||| c == '\u{212a}' || c == '\u{212b}'
    ||| '\u{370}' <= c <= '\u{3ff}'
    ||| '\u{1f00}' <= c <= '\u{1fff}'
}

/// Some words with a space between them.
pub open spec fn in_a_row(words: Seq<Text>) -> Text
    decreases words.len(),
{
    if words.len() == 0 {
        Seq::empty()
    } else if words.len() == 1 {
        words[0]
    } else {
        in_a_row(words.drop_last()) + seq![' '] + words.last()
    }
}

/// "An unquoted value finds any of its words, a quoted one all of them in a row",
/// whatever their letter case. A text without a word finds nothing. Where the value's
/// tokens may be other than a module's words, only the index says.
pub open spec fn worded(e: Env, own: Map<Text, Text>, v: Value, text: Text, quoted: bool) -> bool {
    let name = if quoted {
        "match_phrase"@
    } else {
        "match"@
    };
    match words_of(text) {
        None => says_so(e, name, seq![v, Value::Str(text)]),
        Some(words) => if words.len() == 0 {
            false
        } else if too_long(words) || unlike_tokens(e, own, v) {
            says_so(e, name, seq![v, Value::Str(text)])
        } else if quoted {
            one_meets(
                e,
                own,
                Op::Word(Choice::Set("uax29"@), Choice::Set(WordPart::Phrase)),
                Case::Simple,
                v,
                seq![Value::Str(in_a_row(words))],
            )
        } else {
            one_meets(
                e,
                own,
                Op::Word(Choice::Set("uax29"@), Choice::Set(WordPart::Whole)),
                Case::Simple,
                v,
                words.map_values(|word: Text| Value::Str(word)),
            )
        },
    }
}

/// Whether a character parts the words of a pattern.
pub open spec fn blank(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\u{3000}'
}

/// Some words of a pattern, each as the texts between its wildcards, with the
/// characters of a text behind them.
pub open spec fn with_text(words: Seq<Seq<Text>>, text: Text) -> Seq<Seq<Text>>
    decreases text.len(),
{
    if text.len() == 0 {
        words
    } else {
        let before = with_text(words, text.drop_last());
        let word = before.last();
        if blank(text.last()) {
            before.push(seq![Seq::empty()])
        } else {
            before.drop_last().push(word.drop_last().push(word.last().push(text.last())))
        }
    }
}

/// A pattern cut at each blank, also where nothing is between two.
pub open spec fn cut_at_blanks(pieces: Seq<Text>) -> Seq<Seq<Text>>
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        seq![seq![Seq::empty()]]
    } else {
        let before = cut_at_blanks(pieces.drop_last());
        let begun = if pieces.len() == 1 {
            before
        } else {
            before.drop_last().push(before.last().push(Seq::empty()))
        };
        with_text(begun, pieces.last())
    }
}

/// Whether a word of a pattern has a character or a wildcard.
pub open spec fn some_word_at_all(word: Seq<Text>) -> bool {
    word.len() != 1 || word[0].len() > 0
}

/// "Each part between spaces."
pub open spec fn apart(pieces: Seq<Text>) -> Seq<Seq<Text>> {
    cut_at_blanks(pieces).filter(|word: Seq<Text>| some_word_at_all(word))
}

/// Whether a text is an operator, in any letter case.
pub open spec fn operator(text: Text) -> bool {
    let lower = fold(Case::Ascii, text);
    lower == "and"@ || lower == "or"@ || lower == "not"@
}

/// "Where an escape makes an operator of a word (`foo \\AND b*`)."
pub open spec fn has_operator(words: Seq<Seq<Text>>) -> bool {
    words.len() > 1 && exists|i: int|
        0 <= i < words.len() && (#[trigger] words[i]).len() == 1 && operator(words[i][0])
}

/// Whether some text of a pattern has a blank.
pub open spec fn spaced(pieces: Seq<Text>) -> bool {
    exists|i: int, j: int|
        0 <= i < pieces.len() && 0 <= j < pieces[i].len() && blank(#[trigger] pieces[i][j])
}

/// Whether some text of a pattern has a `?`.
pub open spec fn marked(pieces: Seq<Text>) -> bool {
    exists|i: int, j: int|
        0 <= i < pieces.len() && 0 <= j < pieces[i].len() && #[trigger] pieces[i][j] == '?'
}

/// What the index is asked whole.
pub open spec fn asked(q: Asked, v: Value, value: Literal) -> bool {
    index_says(q, ":"@, seq![v, Value::Str(shown(value))])
}

/// "Words without `*` that follow each other are one", with a space between
/// them.
pub open spec fn grouped(words: Seq<Seq<Text>>) -> Seq<Seq<Text>>
    decreases words.len(),
{
    if words.len() == 0 {
        Seq::empty()
    } else {
        let before = grouped(words.drop_last());
        let word = words.last();
        if word.len() == 1 && words.len() > 1 && words[words.len() - 2].len() == 1 {
            before.drop_last().push(seq![before.last()[0] + seq![' '] + word[0]])
        } else {
            before.push(word)
        }
    }
}

/// "From `KQL()`, of a `wildcard` field each part between spaces is a pattern of
/// its own", and the words between two of them are one.
pub open spec fn like_each(q: Asked, v: Value, value: Literal) -> bool {
    let words = apart(views(value.pieces@));
    let each = grouped(words);
    if has_operator(words) {
        asked(q, v, value)
    } else {
        exists|i: int| 0 <= i < each.len() && is_like(v, #[trigger] each[i])
    }
}

/// "In a field cut into words": one of them is like one of the pattern's.
pub open spec fn like_words(q: Asked, v: Value, value: Literal) -> bool {
    let words = apart(views(value.pieces@));
    if has_operator(words) || exists|i: int|
        0 <= i < words.len() && !followed(#[trigger] words[i]) {
        asked(q, v, value)
    } else {
        exists|i: int| 0 <= i < words.len() && word_like(q.env, q.own, v, #[trigger] words[i])
    }
}

/// Whether a value is like a pattern.
pub open spec fn like(q: Asked, name: Text, v: Value, kind: Mapped, value: Literal) -> bool {
    let pieces = views(value.pieces@);
    // "From `KQL()` a `?` in a pattern is a wildcard too and an escaped character
    // is not looked for as itself, which are boxes."
    if q.reader is Elasticsearch && (value.escaped || marked(pieces)) {
        asked(q, v, value)
    } else {
        // "Kibana asks for the whole pattern": only `KQL()` cuts it.
        let cut = q.reader is Elasticsearch && spaced(pieces);
        match kind {
            Mapped::Value(Ty::Text, words) => if constant(name, kind) && has_star(pieces) {
                // A `*` that is escaped is a wildcard to it too.
                asked(q, v, value)
            } else if words && cut {
                like_each(q, v, value)
            } else {
                is_like(v, pieces)
            },
            Mapped::Words => like_words(q, v, value),
            Mapped::Unknown => if second(q.env, undecided("mapping"@, name)) {
                like_words(q, v, value)
            } else if cut && second(q.env, undecided("patterns"@, name)) {
                like_each(q, v, value)
            } else {
                is_like(v, pieces)
            },
            _ => asked(q, v, value),
        }
    }
}

/// Whether a word of a pattern is one `*` and nothing else.
pub open spec fn one_star(word: Seq<Text>) -> bool {
    word.len() == 2 && word[0].len() == 0 && word[1].len() == 0
}

/// Whether every character of a word of a pattern is followed. A word without a
/// wildcard is a text, whose words are asked for.
pub open spec fn followed(word: Seq<Text>) -> bool {
    word.len() == 1 || one_star(word) || never_in_a_word(word) is Some
}

/// Whether a text is one word by itself.
pub open spec fn whole_word(text: Text) -> bool {
    words_of(text) == Some(seq![text])
}

/// The texts of a pattern between its first and its last that have a character.
pub open spec fn middle(pieces: Seq<Text>) -> Seq<Text> {
    pieces.subrange(1, pieces.len() - 1).filter(|text: Text| text.len() > 0)
}

/// Whether a value has a word like a word of a pattern: "`word` where the pattern
/// begins or ends one or both, a `regex` of a word else, `false` where it has a
/// character no word has". A part that is one `*` asks for a value, with a word
/// or without one.
pub open spec fn word_like(e: Env, own: Map<Text, Text>, v: Value, word: Seq<Text>) -> bool {
    if word.len() == 1 {
        worded(e, own, v, word[0], false)
    } else if one_star(word) {
        there(v)
    } else {
        like_word(e, own, v, word)
    }
}

/// The same of one with a wildcard. Where a text of it is longer than a token, where the
/// value's tokens may be other than a module's words, or where a regular expression of a
/// word, whose `\w` is of ASCII, is asked of a value beyond ASCII, only the index says.
pub open spec fn like_word(e: Env, own: Map<Text, Text>, v: Value, word: Seq<Text>) -> bool {
    let (first, last, between) = (word[0], word.last(), middle(word));
    let begins = Op::Word(Choice::Set("uax29"@), Choice::Set(WordPart::Prefix));
    let ends = Op::Word(Choice::Set("uax29"@), Choice::Set(WordPart::Suffix));
    let has = |op: Op, text: Text| one_meets(e, own, op, Case::Simple, v, seq![Value::Str(text)]);
    let asked = says_so(e, "word_like"@, seq![v, Value::Str(joined(word, seq!['*']))]);
    if too_long(word) {
        asked
    } else if never_in_a_word(word) == Some(true) {
        false
    } else if first.len() == 0 && between.len() == 0 && last.len() == 0 {
        a_word(e, own, v)
    } else if between.len() == 0 && last.len() == 0 && whole_word(first) {
        if unlike_tokens(e, own, v) {
            asked
        } else {
            has(begins, first)
        }
    } else if between.len() == 0 && first.len() == 0 && whole_word(last) {
        if unlike_tokens(e, own, v) {
            asked
        } else {
            has(ends, last)
        }
    } else if between.len() == 1 && first.len() == 0 && last.len() == 0 && whole_word(between[0]) {
        if unlike_tokens(e, own, v) {
            asked
        } else {
            has(Op::Contains, between[0])
        }
    } else if unlike_ascii_tokens(e, own, v) {
        asked
    } else {
        matched(e, own, v, word_expression(word))
    }
}

/// Whether a value is one that a text without a wildcard stands for.
pub open spec fn same(q: Asked, name: Text, v: Value, kind: Mapped, value: Literal) -> bool {
    let text = value.pieces@[0]@;
    let words = worded(q.env, q.own, v, text, value.quoted);
    match kind {
        Mapped::Words => words,
        Mapped::Value(ty, _) => if (ty is Int || ty is Long) && finds_no_whole(text) {
            // No whole number is.
            false
        } else if constant(name, kind) && text.contains('*') {
            // "A `constant_keyword` field takes a `*` as a wildcard", also between
            // quotes.
            asked(q, v, value)
        } else {
            let drops = q.reader is Elasticsearch && !value.quoted && never_a(text, ty);
            if ty is Double && digits_in(text) > 6 && !no_number(text) {
                asked(q, v, value)
            } else {
                equals(q, v, ty, text, value.quoted, drops)
            }
        },
        _ => if second(q.env, undecided("mapping"@, name)) {
            words
        } else if left_to_index(text) {
            asked(q, v, value)
        } else {
            equals(q, v, Ty::Unknown, text, value.quoted, false)
        },
    }
}

/// The parts of a connective, where a clause is this one.
pub open spec fn linked(part: Part, all: bool) -> Option<Vec<Part>> {
    match part.says {
        Says::And(of) if all => Some(of),
        Says::Or(of) if !all => Some(of),
        _ => None,
    }
}

/// What holds of each of some clauses, for what they are asked of.
pub type Hold = spec_fn(Asked) -> Seq<bool>;

/// Whether each part of a chain holds, whatever the parentheses in it.
pub open spec fn flat(q: Asked, part: Part, all: bool) -> Seq<bool>
    decreases part, 1nat, 0nat,
{
    match linked(part, all) {
        Some(of) => upto(q, part, all, of@.len()),
        None => seq![holds(q, part)],
    }
}

/// The same of its first `n` parts.
pub open spec fn upto(q: Asked, part: Part, all: bool, n: nat) -> Seq<bool>
    decreases part, 0nat, n,
{
    match part.says {
        Says::And(of) if all && 0 < n <= of@.len() => upto(q, part, all, (n - 1) as nat) + flat(
            q,
            of@[n - 1],
            all,
        ),
        Says::Or(of) if !all && 0 < n <= of@.len() => upto(q, part, all, (n - 1) as nat) + flat(
            q,
            of@[n - 1],
            all,
        ),
        _ => Seq::empty(),
    }
}

/// What a connective says of its parts.
pub proof fn lemma_and(q: Asked, part: Part)
    requires
        part.says is And,
    ensures
        holds(q, part) == (forall|i: int|
            0 <= i < linked(part, true)->0@.len() ==> #[trigger] holds(
                q,
                linked(part, true)->0@[i],
            )),
{
    let of = linked(part, true)->0@;
    if holds(q, part) {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] holds(q, of[i]) by {
            let one = of[i];
        }
    }
    if !holds(q, part) {
        let i = choose|i: int| 0 <= i < of.len() && !holds(q, #[trigger] of[i]);
        assert(!holds(q, of[i]));
    }
}

/// The same of `or`.
proof fn lemma_or(q: Asked, part: Part)
    requires
        part.says is Or,
    ensures
        holds(q, part) == (exists|i: int|
            0 <= i < linked(part, false)->0@.len() && #[trigger] holds(
                q,
                linked(part, false)->0@[i],
            )),
{
    let of = linked(part, false)->0@;
    if holds(q, part) {
        let i = choose|i: int| 0 <= i < of.len() && holds(q, #[trigger] of[i]);
        assert(holds(q, of[i]));
    }
    if exists|i: int| 0 <= i < of.len() && #[trigger] holds(q, of[i]) {
        let i = choose|i: int| 0 <= i < of.len() && #[trigger] holds(q, of[i]);
        let one = of[i];
    }
}

/// A chain of `and` holds when each of its parts does.
pub proof fn lemma_flat_all(q: Asked, part: Part)
    ensures
        holds(q, part) == (forall|i: int|
            0 <= i < flat(q, part, true).len() ==> flat(q, part, true)[i]),
    decreases part, 1nat, 0nat,
{
    let each = flat(q, part, true);
    if let Says::And(of) = part.says {
        lemma_and(q, part);
        lemma_upto_all(q, part, of@.len());
        assert(linked(part, true) == Some(of));
        assert(each == upto(q, part, true, of@.len()));
    } else {
        assert(linked(part, true) is None);
        assert(each == seq![holds(q, part)]);
        assert(each.len() == 1 && each[0] == holds(q, part));
    }
}

proof fn lemma_upto_all(q: Asked, part: Part, n: nat)
    requires
        part.says matches Says::And(of) && n <= of@.len(),
    ensures
        (forall|i: int| 0 <= i < n ==> #[trigger] holds(q, linked(part, true)->0@[i])) == (forall|
            i: int,
        |
            0 <= i < upto(q, part, true, n).len() ==> upto(q, part, true, n)[i]),
    decreases part, 0nat, n,
{
    if n > 0 {
        let of = linked(part, true)->0;
        let (before, last) = (upto(q, part, true, (n - 1) as nat), flat(q, of@[n - 1], true));
        lemma_upto_all(q, part, (n - 1) as nat);
        lemma_flat_all(q, of@[n - 1]);
        lemma_both_all(before, last);
    }
}

proof fn lemma_both_all(a: Seq<bool>, b: Seq<bool>)
    ensures
        (forall|i: int| 0 <= i < (a + b).len() ==> (a + b)[i]) == ((forall|i: int|
            0 <= i < a.len() ==> a[i]) && (forall|i: int| 0 <= i < b.len() ==> b[i])),
{
    let c = a + b;
    if forall|i: int| 0 <= i < c.len() ==> c[i] {
        assert forall|i: int| 0 <= i < a.len() implies a[i] by {
            assert(c[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies b[i] by {
            assert(c[a.len() + i]);
        }
    }
}

/// A chain of `or` holds when one of its parts does.
pub proof fn lemma_flat_any(q: Asked, part: Part)
    ensures
        holds(q, part) == (exists|i: int|
            0 <= i < flat(q, part, false).len() && flat(q, part, false)[i]),
    decreases part, 1nat, 0nat,
{
    let each = flat(q, part, false);
    if let Says::Or(of) = part.says {
        lemma_or(q, part);
        lemma_upto_any(q, part, of@.len());
        assert(linked(part, false) == Some(of));
        assert(each == upto(q, part, false, of@.len()));
    } else {
        assert(linked(part, false) is None);
        assert(each == seq![holds(q, part)]);
        assert(each.len() == 1 && each[0] == holds(q, part));
    }
}

proof fn lemma_upto_any(q: Asked, part: Part, n: nat)
    requires
        part.says matches Says::Or(of) && n <= of@.len(),
    ensures
        (exists|i: int| 0 <= i < n && #[trigger] holds(q, linked(part, false)->0@[i])) == (exists|
            i: int,
        |
            0 <= i < upto(q, part, false, n).len() && upto(q, part, false, n)[i]),
    decreases part, 0nat, n,
{
    if n > 0 {
        let of = linked(part, false)->0;
        let (before, last) = (upto(q, part, false, (n - 1) as nat), flat(q, of@[n - 1], false));
        lemma_upto_any(q, part, (n - 1) as nat);
        lemma_flat_any(q, of@[n - 1]);
        lemma_both_any(before, last);
        if exists|i: int| 0 <= i < n && #[trigger] holds(q, of@[i]) {
            let i = choose|i: int| 0 <= i < n && #[trigger] holds(q, of@[i]);
            assert(i == n - 1 || i < n - 1);
        }
    }
}

proof fn lemma_both_any(a: Seq<bool>, b: Seq<bool>)
    ensures
        (exists|i: int| 0 <= i < (a + b).len() && (a + b)[i]) == ((exists|i: int|
            0 <= i < a.len() && a[i]) || (exists|i: int| 0 <= i < b.len() && b[i])),
{
    let c = a + b;
    if exists|i: int| 0 <= i < a.len() && a[i] {
        let i = choose|i: int| 0 <= i < a.len() && a[i];
        assert(c[i]);
    }
    if exists|i: int| 0 <= i < b.len() && b[i] {
        let i = choose|i: int| 0 <= i < b.len() && b[i];
        assert(c[a.len() + i]);
    }
    if exists|i: int| 0 <= i < c.len() && c[i] {
        let i = choose|i: int| 0 <= i < c.len() && c[i];
        assert(if i < a.len() {
            a[i]
        } else {
            b[i - a.len()]
        });
    }
}

} // verus!
