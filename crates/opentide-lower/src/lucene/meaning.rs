//! What a query in Lucene's syntax means to each product, clause by clause, apart
//! from its lowering: the profiles' answers (`data/catalogs/lucene/mir/`) as
//! definitions.
//!
//! A clause holds for a document or does not, or is no clause at all. Nothing
//! here speaks of a module, and the lowering is proved to say the same.
//!
//! Only ghost code: a normal build has none of it.

#[cfg(verus_keep_ghost)]
use super::carbon_black::Typed;
#[cfg(verus_keep_ghost)]
use super::{Kept, Loose, Schemed, Taken};
#[cfg(verus_keep_ghost)]
use crate::esql::value::{Ty, doubled};
#[cfg(verus_keep_ghost)]
use crate::glob::{self, Part as Shape};
#[cfg(verus_keep_ghost)]
use crate::index::Order;
#[cfg(verus_keep_ghost)]
use crate::indexed::{
    Stands, Written, beside, is_address, is_literal, is_ranged, itself, number_in, some_value,
};
#[cfg(verus_keep_ghost)]
use crate::kuery::Mapped;
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::{
    a_word, ascii, bound_of, event, folds_apart, kind, like_word, literal_of, never_in_a_word, odd,
    odd_address, one_part, past_all, stands_for, unsure, whole_word, worded, words_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::{one_meets, says_so, second, there};
#[cfg(verus_keep_ghost)]
use opentide_lucene::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_lucene::reading::{Bit, Bound, Clause, Name, Part, Query, Role, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Choice, Op};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect as Grammar, Span};
use vstd::prelude::*;

verus! {

/// What a query is asked of.
pub ghost struct Asked {
    /// What the index answers where nobody else can say.
    pub env: Env,
    /// The tokenizers a module declares by itself; the language uses none of them.
    pub own: Map<Text, Text>,
    /// The product that reads the query.
    pub dialect: Dialect,
    /// Whether every index holds documents of ECS.
    pub ecs: bool,
    /// The time of the run, which `now` is.
    pub now: int,
    /// The document's columns.
    pub row: Record,
}

/// What only the product can say: "a box". It holds where the product says so.
pub open spec fn product_says(q: Asked, name: Text, args: Seq<Value>) -> bool {
    says_so(q.env, name, args)
}

/// The name of a value that the index's mapping decides, for each field.
pub open spec fn undecided(name: Text, field: Text) -> Text {
    "lucene:"@ + name + ":"@ + field
}

/// The whole query: "a query of nothing else finds nothing".
pub open spec fn holds(q: Asked, part: Part) -> bool {
    said(q, part, true) == Some(true)
}

/// Whether a part holds: "every clause is true or false". None for one that "is no
/// clause", as "a text without a word" is where the field is cut into words.
pub open spec fn said(q: Asked, part: Part, top: bool) -> Option<bool>
    decreases part,
{
    match part.says {
        Says::Asks(name, query) => clause(q, name, query),
        Says::List { of, mixed } => if unstated(q.dialect, of@, mixed, top) {
            Some(product_says(q, "AND, OR"@, seq![event(q.row), list_shown(part)]))
        } else if forall|i: int|
            0 <= i < of@.len() ==> said(q, (#[trigger] of@[i]).part, false) is None {
            None
        } else {
            Some(
                {
                    // "`AND` requires the clauses beside it."
                    &&& forall|i: int|
                        0 <= i < of@.len() && (#[trigger] of@[i]).role is Must ==> said(
                            q,
                            of@[i].part,
                            false,
                        ) != Some(
                            false,
                        )
                    // "A list of nothing but `NOT` finds the rest."
                    &&& forall|i: int|
                        0 <= i < of@.len() && (#[trigger] of@[i]).role is Not ==> said(
                            q,
                            of@[i].part,
                            false,
                        ) != Some(
                            true,
                        )
                    // "One of the clauses is enough", and "beside a required clause
                    // one that is not changes only the score".
                    &&& {
                        ||| exists|i: int|
                            0 <= i < of@.len() && (#[trigger] of@[i]).role is Must && said(
                                q,
                                of@[i].part,
                                false,
                            ) is Some
                        ||| forall|i: int|
                            0 <= i < of@.len() && (#[trigger] of@[i]).role is Should ==> said(
                                q,
                                of@[i].part,
                                false,
                            ) is None
                        ||| exists|i: int|
                            0 <= i < of@.len() && (#[trigger] of@[i]).role is Should && said(
                                q,
                                of@[i].part,
                                false,
                            ) == Some(true)
                    }
                },
            )
        },
    }
}

/// Whether a part may be no clause: a text that may have no word, which a distance
/// makes a clause whatever it has, and for Elasticsearch a prefix of such a text.
/// Carbon Black leaves no clause out.
pub open spec fn gone(dialect: Dialect, part: Part) -> bool
    decreases part,
{
    match part.says {
        Says::Asks(_, Query::Text { text, quoted, near }) => !(dialect is CarbonBlack) && !fuzzed(
            quoted,
            near,
        ) && (wordless(text@) || unsure(text@)),
        Says::Asks(_, Query::Like(bits)) => dialect is Elastic && (prefix(bits@) matches Some(text)
            && (wordless(text) || unsure(text))),
        Says::Asks(..) => false,
        Says::List { of, .. } => forall|i: int|
            0 <= i < of@.len() ==> gone(dialect, (#[trigger] of@[i]).part),
    }
}

/// Whether some clause of a list has a role.
pub open spec fn some_are(of: Seq<Clause>, role: Role) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).role == role
}

/// Whether a part has a clause of a field that may be none.
pub open spec fn lacking(dialect: Dialect, part: Part, field: Text) -> bool
    decreases part,
{
    match part.says {
        Says::Asks(Some(name), _) => name.text@ == field && gone(dialect, part),
        Says::Asks(None, _) => false,
        Says::List { of, .. } => exists|i: int|
            0 <= i < of@.len() && lacking(dialect, (#[trigger] of@[i]).part, field),
    }
}

/// The same of one of the clauses of a list.
pub open spec fn some_lack(dialect: Dialect, of: Seq<Clause>, field: Text) -> bool {
    exists|i: int| 0 <= i < of.len() && lacking(dialect, (#[trigger] of[i]).part, field)
}

/// "A list in which more than eight fields have a clause that may be none": nine
/// that differ.
pub open spec fn crowded(dialect: Dialect, of: Seq<Clause>) -> bool {
    exists|fields: Seq<Text>|
        fields.len() > 8 && #[trigger] fields.no_duplicates() && forall|k: int|
            0 <= k < fields.len() ==> some_lack(dialect, of, #[trigger] fields[k])
}

/// The lists that are a box, for "nobody states them".
pub open spec fn unstated(dialect: Dialect, of: Seq<Clause>, mixed: bool, top: bool) -> bool {
    // "A list that has both `AND` and `OR`, and one of nothing but `NOT` within
    // another, are boxes" for Carbon Black.
    ||| dialect is CarbonBlack && (mixed || (!top && forall|i: int|
        0 <= i < of.len() ==> (
        #[trigger] of[i]).role is Not))
    // More fields than a module says it of: whether such a list is a clause would
    // be written at each list it is in.
    ||| crowded(
        dialect,
        of,
    )
    // Optional clauses beside required ones that may all be none, by which they
    // would count.
    ||| some_are(of, Role::Must) && some_are(of, Role::Should) && forall|i: int|
        0 <= i < of.len() && (#[trigger] of[i]).role is Must ==> gone(
            dialect,
            of[i].part,
        )
    // "`AND` then requires the one kept before it": where the clause just before it
    // is none, that is an earlier one, which may be optional as the query writes it.
    ||| exists|i: int, j: int, k: int|
        0 <= i < j < k < of.len() && (#[trigger] of[i]).role is Should && !((
        #[trigger] of[j]).role is Should) && gone(dialect, of[j].part) && !((
        #[trigger] of[k]).role is Should)
}

/// The column a module has for a field.
pub open spec fn column_of(dialect: Dialect, name: Text) -> Text {
    let time = match dialect {
        // "`timestamp` is $time."
        Dialect::Graylog => name == "timestamp"@,
        // A clause of a date is a box, and no field of it is the time of the event.
        Dialect::CarbonBlack => false,
        // "`@timestamp` is $time."
        _ => name == "@timestamp"@,
    };
    if time {
        "$time"@
    } else {
        doubled(name)
    }
}

/// The value of a field.
pub open spec fn value_of(q: Asked, name: Text) -> Value {
    one(column(Value::Map(q.row), column_of(q.dialect, name)))
}

/// Whether a field of ECS is a `wildcard` one, of those that ECS keeps so or as a
/// `constant_keyword`: data, which the lowering looks up.
pub uninterp spec fn of_wildcards(name: Text) -> bool;

/// What the Graylog Schema says of a field: data too.
pub uninterp spec fn schemed(name: Text) -> Schemed;

/// Whether a text begins with another.
pub open spec fn begins(text: Text, with: Text) -> bool {
    text.len() >= with.len() && text.take(with.len() as int) == with
}

/// How the index keeps a field.
pub open spec fn kept(q: Asked, name: Text) -> Kept {
    if q.dialect is Graylog {
        if name == "timestamp"@ {
            Kept::Stamp
        } else if name == "message"@ || name == "full_message"@ {
            Kept::Words
        } else if name == "source"@ {
            Kept::Folded
        } else if name == "streams"@ || begins(name, "_"@) || begins(name, "gl2_"@) {
            // "Of the server and not of the message."
            Kept::Other
        } else {
            // "May be kept so or as any other: which is open."
            match schemed(name) {
                Schemed::Cut if second(q.env, undecided("schema"@, name)) => Kept::Words,
                Schemed::Lowered if second(q.env, undecided("schema"@, name)) => Kept::Folded,
                _ => Kept::Whole(Ty::Unknown),
            }
        }
    } else {
        match kind(name, q.ecs) {
            Mapped::Value(ty, false) => Kept::Whole(ty),
            Mapped::Value(_, true) => if of_wildcards(name) {
                Kept::Wildcard
            } else {
                Kept::Constant
            },
            Mapped::Words => Kept::Words,
            Mapped::Rounded => Kept::Rounded,
            Mapped::Other => Kept::Other,
            // "Where a field's type is not known": which of the two is open.
            Mapped::Unknown => if second(q.env, undecided("mapping"@, name)) {
                Kept::Words
            } else {
                Kept::Whole(Ty::Unknown)
            },
        }
    }
}

/// Whether a query is `*` alone.
pub open spec fn anything(query: Query) -> bool {
    query matches Query::Like(bits) && lone(bits@)
}

/// Whether a pattern is one `*`.
pub open spec fn lone(bits: Seq<Bit>) -> bool {
    bits.len() == 1 && bits[0] is Run
}

/// The field that a clause asks, where it is one of its own values: not every field
/// (`*`), nor several (a name with a `*`), nor `_exists_`.
pub open spec fn field_of(q: Asked, name: Option<Name>) -> Option<Text> {
    match name {
        Some(name) if name.text@ != "*"@ && !name.pattern && name.text@.len() > 0 && !(
        q.dialect is CarbonBlack) && name.text@ != "_exists_"@ => Some(name.text@),
        _ => None,
    }
}

/// Whether a distance is more than none: `foo~2`, and `~` alone.
pub open spec fn far(near: Option<String>) -> bool {
    near matches Some(n) && n@ != "0"@
}

/// Whether a text is a fuzzy query: it has a distance, also `~0`, and no quotes.
pub open spec fn fuzzed(quoted: bool, near: Option<String>) -> bool {
    near is Some && !quoted
}

/// The text of a prefix: a pattern whose one wildcard is a `*` after all of it.
pub open spec fn prefix(bits: Seq<Bit>) -> Option<Text> {
    if bits.len() == 2 && bits[1] is Run {
        match bits[0] {
            Bit::Is(text) => Some(text@),
            _ => None,
        }
    } else {
        None
    }
}

/// Whether a text is written so that a sign before it makes it a range: "not within
/// quotes".
pub open spec fn bare(quoted: bool, near: Option<String>) -> bool {
    !quoted && near is None
}

/// "A text without a word is no clause" of a field that is cut into words. For
/// Elasticsearch "a prefix whose text has no word" is none either.
pub open spec fn no_clause(q: Asked, name: Text, query: Query) -> bool {
    kept(q, name) is Words && match query {
        Query::Text { text, quoted, near } => wordless(text@) && !(bare(quoted, near) && one_sided(
            text@,
        ) is Some) && !fuzzed(quoted, near),
        Query::Like(bits) => q.dialect is Elastic && (prefix(bits@) matches Some(text) && wordless(
            text,
        )),
        _ => false,
    }
}

/// Whether a clause holds: `field:query`, or a query alone.
pub open spec fn clause(q: Asked, name: Option<Name>, query: Query) -> Option<bool> {
    if field_of(q, name) matches Some(field) && no_clause(q, field, query) {
        None
    } else {
        Some(asks(q, name, query))
    }
}

/// The same of what is a clause.
pub open spec fn asks(q: Asked, name: Option<Name>, query: Query) -> bool {
    match name {
        Some(name) if name.text@ != "*"@ => if name.pattern || name.text@.len() == 0 {
            // "A name with a `*`": a box.
            product_says(
                q,
                "fields"@,
                with_query(seq![event(q.row), Value::Str(name.text@)], query),
            )
        } else if q.dialect is CarbonBlack {
            process(q, name.text@, query)
        } else if name.text@ == "_exists_"@ {
            exists_for(q, query)
        } else {
            has(q, name.text@, value_of(q, name.text@), kept(q, name.text@), query)
        },
        // "A text without a field: `true` for `*`, and else a box, for it is looked
        // for in the default fields."
        _ => anything(query) || product_says(
            q,
            "multi_match"@,
            with_query(seq![event(q.row)], query),
        ),
    }
}

/// Whether a field has a value that a query asks for.
pub open spec fn has(q: Asked, name: Text, v: Value, how: Kept, query: Query) -> bool {
    if how is Other {
        // "A field that holds others", and one of the index or the server, which
        // the event has no column for: the product is asked the clause whole, of
        // the event and the field's name.
        product_says(q, ":"@, with_query(seq![event(q.row), Value::Str(name)], query))
    } else {
        match query {
            Query::Text { text, quoted, near } => texted(q, name, v, how, text@, quoted, near),
            Query::Like(bits) => like(q, v, how, bits@),
            Query::Regexp(body) => expressed(q, v, how, body@),
            Query::Range(low, high) => in_range(q, name, v, how, end_of(low), end_of(high)),
        }
    }
}

/// `_exists_:f`: "whether there is a value".
pub open spec fn exists_for(q: Asked, query: Query) -> bool {
    match query {
        Query::Text { text, near: None, .. } if text@.len() > 0 && !text@.contains('*') => {
            let v = value_of(q, text@);
            if kept(q, text@) is Other {
                product_says(q, "_exists_"@, seq![event(q.row), Value::Str(text@)])
            } else if kept(q, text@) is Rounded {
                product_says(q, "_exists_"@, seq![v])
            } else {
                there(v)
            }
        },
        _ => product_says(q, "_exists_"@, with_query(seq![event(q.row)], query)),
    }
}

/// What the product is asked whole: a field and a text of the query.
pub open spec fn boxed(q: Asked, name: Text, v: Value, text: Text) -> bool {
    product_says(q, name, seq![v, Value::Str(text)])
}

/// "A range with one end": the operator a text begins with, and what follows it.
/// "A `>` or `<` alone is a text", and "`>=` alone is `>` of `=`."
pub open spec fn one_sided(text: Text) -> Option<(Order, Text)> {
    if text.len() > 2 && text[0] == '>' && text[1] == '=' {
        Some((Order::Ge, text.skip(2)))
    } else if text.len() > 2 && text[0] == '<' && text[1] == '=' {
        Some((Order::Le, text.skip(2)))
    } else if text.len() > 1 && text[0] == '>' {
        Some((Order::Gt, text.skip(1)))
    } else if text.len() > 1 && text[0] == '<' {
        Some((Order::Lt, text.skip(1)))
    } else {
        None
    }
}

/// `field:text`.
pub open spec fn texted(
    q: Asked,
    name: Text,
    v: Value,
    how: Kept,
    text: Text,
    quoted: bool,
    near: Option<String>,
) -> bool {
    match one_sided(text) {
        // "Also where the sign is escaped, and not within quotes."
        Some((order, end)) if bare(quoted, near) => sided(q, name, v, how, order, end),
        _ => match near {
            Some(distance) if !quoted => fuzzy(q, v, how, text, distance@),
            _ => equals(q, v, how, text, quoted, near),
        },
    }
}

/// What the product is asked whole with a distance: a field, a text and the
/// distance.
pub open spec fn near_to(q: Asked, name: Text, v: Value, text: Text, distance: Text) -> bool {
    product_says(q, name, seq![v, Value::Str(text), Value::Str(distance)])
}

/// The values within a distance of a text: the product's to say.
pub open spec fn in_distance(q: Asked, v: Value, text: Text, distance: Text) -> bool {
    near_to(q, "fuzzy"@, v, text, distance)
}

/// The distance that a query writes: `0` where it writes none.
pub open spec fn distance_of(near: Option<String>) -> Text {
    match near {
        Some(distance) => distance@,
        None => "0"@,
    }
}

/// A phrase that only the product can say.
pub open spec fn phrased(q: Asked, v: Value, text: Text, near: Option<String>) -> bool {
    near_to(q, "match_phrase"@, v, text, distance_of(near))
}

/// `field:text~distance`: "without quotes a fuzzy query, also `~0`".
pub open spec fn fuzzy(q: Asked, v: Value, how: Kept, text: Text, distance: Text) -> bool {
    match how {
        // "A field that is not of a text finds nothing, whatever the distance."
        Kept::Stamp
        | Kept::Whole(Ty::Int | Ty::Long | Ty::Double | Ty::Bool | Ty::Ip | Ty::Time) => false,
        // "A field of versions, and one that the index rounds, are boxes."
        Kept::Whole(Ty::Version) | Kept::Rounded => in_distance(q, v, text, distance),
        _ if distance != "0"@ => in_distance(q, v, text, distance),
        // "The word that is the text, which is lowered and not cut, so a text of two
        // words finds nothing."
        Kept::Words => if whole_word(text) {
            worded(q.env, q.own, v, text, false)
        } else {
            words_of(text) is None && in_distance(q, v, text, distance)
        },
        Kept::Folded => if folds_some(text) {
            boxed(q, ":"@, v, text)
        } else {
            folded(q, v, text)
        },
        // "The value that is the text exactly, as a text only, also for a `*` in a
        // `constant_keyword` field."
        Kept::Whole(_) | Kept::Wildcard | Kept::Constant | Kept::Other => glob::is_like(
            v,
            seq![Shape::Is(text)],
            Case::Exact,
        ),
    }
}

/// The same for `field:>text`.
pub open spec fn sided(q: Asked, name: Text, v: Value, how: Kept, order: Order, end: Text) -> bool {
    let bound = End {
        text: if end == "*"@ {
            None
        } else {
            Some(end)
        },
        within: order is Ge || order is Le,
    };
    let none = End { text: None, within: bound.within };
    if order is Gt || order is Ge {
        in_range(q, name, v, how, bound, none)
    } else {
        in_range(q, name, v, how, none, bound)
    }
}

/// Whether a text has no word: the analyzer leaves nothing of it.
///
/// `words_of` gives the words of a text whose every character is followed: those
/// of ASCII, the Latin and Cyrillic letters before U+0530, a no-break space,
/// dashes and curly double quotes. It gives none for any other, such as a Greek
/// letter, `İ`, `ı`, `ſ`, `µ` or a letter of another script.
pub open spec fn wordless(text: Text) -> bool {
    words_of(text) == Some(Seq::<Text>::empty())
}

/// Whether a text is nothing or one word by itself.
pub open spec fn word_or_none(text: Text) -> bool {
    text.len() == 0 || whole_word(text)
}

/// Whether a text has "a letter that has two lower-case forms".
pub open spec fn folds_some(text: Text) -> bool {
    exists|i: int| 0 <= i < text.len() && folds_apart(#[trigger] text[i])
}

/// Whether a field has a text that is another in any letter case.
pub open spec fn folded(q: Asked, v: Value, text: Text) -> bool {
    one_meets(q.env, q.own, Op::Eq, Case::Simple, v, seq![Value::Str(text)])
}

/// Whether a field has a value that a text is.
pub open spec fn equals(
    q: Asked,
    v: Value,
    how: Kept,
    text: Text,
    quoted: bool,
    near: Option<String>,
) -> bool {
    match how {
        // "After a phrase the distance is one of words, and nothing for a field that
        // keeps its values whole."
        Kept::Words => if far(near) && !word_or_none(text) || quoted && words_of(text) is None {
            phrased(q, v, text, near)
        } else {
            worded(q.env, q.own, v, text, quoted)
        },
        Kept::Folded => if folds_some(text) {
            boxed(q, ":"@, v, text)
        } else {
            folded(q, v, text)
        },
        // Its `*` is a wildcard also between quotes.
        Kept::Constant if text.contains('*') => boxed(q, ":"@, v, text),
        Kept::Wildcard | Kept::Constant => is_read(q, v, Ty::Text, read(text, quoted, Ty::Text)),
        Kept::Stamp => is_read(q, v, Ty::Time, stamped(text)),
        // "A network that the index refuses" is a box where the field may be of any
        // type, as in Kibana's language.
        Kept::Whole(ty) if ty is Unknown && odd_address(text) => boxed(q, ":"@, v, text),
        Kept::Whole(ty) => is_read(q, v, ty, read(text, quoted, ty)),
        Kept::Rounded | Kept::Other => if quoted {
            phrased(q, v, text, near)
        } else {
            boxed(q, ":"@, v, text)
        },
    }
}

/// What a text is to a field of a type: a literal and all it stands for. None for
/// one that the field cannot read, which "finds nothing, and the search goes on".
pub type Reads = Option<(Written, Seq<Stands>)>;

/// Whether a field has a value that a text is read as.
pub open spec fn is_read(q: Asked, v: Value, ty: Ty, of: Reads) -> bool {
    match of {
        Some((of, all)) => is_literal(q.env, q.own, v, ty, itself(of), all),
        None => false,
    }
}

/// A text that only the index reads.
pub open spec fn index_reads(text: Text) -> Reads {
    Some((Written::Text(text), seq![Stands::Unread]))
}

/// What Kibana's own language would read, whose literals the index reads alike.
pub open spec fn plainly_read(text: Text, quoted: bool, ty: Ty) -> Reads {
    let of = literal_of(text, quoted, ty);
    Some((of, stands_for(of, ty)))
}

/// Whether a character is a digit from 0 to 9.
pub open spec fn digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

/// How many digits a text has.
pub open spec fn digits_in(text: Text) -> nat
    decreases text.len(),
{
    if text.len() == 0 {
        0
    } else {
        digits_in(text.drop_last()) + if digit(text.last()) {
            1nat
        } else {
            0
        }
    }
}

/// A text without the blanks around it.
pub uninterp spec fn trimmed(text: Text) -> Text;

/// The number without the suffix that Java reads after one: `5d`, `5f`.
pub uninterp spec fn unsuffixed(text: Text) -> Text;

/// Whether a text is "from `now`" or has date math in it.
pub uninterp spec fn has_maths(text: Text) -> bool;

/// How the index reads a text beside a date that is none as `date_in` has them: a
/// whole number is milliseconds. So is a number with a fraction, which is left
/// to the index to read: `7.0` and `7.9` find the seventh millisecond.
pub uninterp spec fn loose_in(text: Text) -> Loose;

/// "The index reads a text as one of the field's type."
pub open spec fn read(text: Text, quoted: bool, ty: Ty) -> Reads {
    match ty {
        // "A number past those of the field's type finds nothing." No field of ECS is
        // `integer` or `short`, which take more texts than `long` does.
        Ty::Int | Ty::Long => if past_all(text) || number_in(text) is None {
            None
        } else {
            plainly_read(text, quoted, ty)
        },
        Ty::Double => fraction(text),
        Ty::Bool => if text == "true"@ || text == "false"@ {
            plainly_read(text, quoted, ty)
        } else {
            None
        },
        Ty::Ip => if odd(text) || text.contains('%') {
            index_reads(text)
        } else if is_address(text) {
            plainly_read(text, true, ty)
        } else {
            None
        },
        Ty::Time => dated(text),
        _ => plainly_read(text, quoted, ty),
    }
}

/// The same of a number with a fraction. "One of more than six digits is a box, for
/// the index may keep 24 bits of it."
pub open spec fn fraction(text: Text) -> Reads {
    let plain = unsuffixed(trimmed(text));
    if digits_in(plain) > 6 && number_in(plain) is Some {
        index_reads(text)
    } else if number_in(plain) is Some {
        let of = Written::Text(plain);
        Some((of, beside(of, Ty::Double)))
    } else if java_word(text) {
        // Java reads hexadecimal ones, `Infinity` and `NaN` too.
        index_reads(text)
    } else {
        None
    }
}

/// Whether a text has a letter of a number that Java reads and `number_in` does
/// not: the `x` of a hexadecimal one, or the capital of `Infinity` or `NaN`.
pub open spec fn java_word(text: Text) -> bool {
    text.contains('x') || text.contains('X') || text.contains('I') || text.contains('N')
}

/// The same of a time.
pub open spec fn dated(text: Text) -> Reads {
    let of = literal_of(text, true, Ty::Time);
    if !stands_for(of, Ty::Time).contains(Stands::Unread) {
        Some((of, stands_for(of, Ty::Time)))
    } else {
        match loose_in(text) {
            Loose::Millis(n) => {
                let of = Written::Int(n as int);
                Some((of, beside(of, Ty::Time)))
            },
            Loose::Index => index_reads(text),
            Loose::Never => None,
        }
    }
}

/// The time in ISO 8601 that a text is in the one format of Graylog's own field.
pub uninterp spec fn iso_in(text: Text) -> Option<Text>;

/// "`timestamp` is asked in its one format, or from `now`; any other text finds
/// nothing."
pub open spec fn stamped(text: Text) -> Reads {
    match iso_in(text) {
        Some(iso) => read(iso, true, Ty::Time),
        None => if has_maths(text) {
            read(text, true, Ty::Time)
        } else {
            None
        },
    }
}

/// The parts of a pattern: "`*`" is any run and "`?`" one character.
pub open spec fn shape(bits: Seq<Bit>) -> Seq<Shape> {
    bits.map_values(|bit: Bit| of_bit(bit))
}

/// The same of one.
pub open spec fn of_bit(bit: Bit) -> Shape {
    match bit {
        Bit::Is(text) => Shape::Is(text@),
        Bit::Run => Shape::Run,
        Bit::One => Shape::One,
    }
}

/// Whether a field has a text like a pattern.
pub open spec fn is_like(v: Value, bits: Seq<Bit>, case: Case) -> bool {
    glob::is_like(v, shape(bits), case)
}

/// A pattern as a text.
pub open spec fn pattern_of(bits: Seq<Bit>) -> Text {
    glob::pattern_of(shape(bits))
}

/// An end of a range as a box shows it.
pub open spec fn shown(end: Option<Text>) -> Text {
    match end {
        Some(text) => text,
        None => "*"@,
    }
}

/// A text with a `\` before each space and each `\`: it has no other space.
pub open spec fn unspaced(text: Text) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text.last() == ' ' || text.last() == '\\' {
        unspaced(text.drop_last()).push('\\').push(text.last())
    } else {
        unspaced(text.drop_last()).push(text.last())
    }
}

/// The text of a query as a box shows it. The first space that no `\` is before
/// parts the ends of a range.
pub open spec fn written(query: Query) -> Text {
    match query {
        Query::Text { text, .. } => text@,
        Query::Like(bits) => pattern_of(bits@),
        Query::Regexp(body) => "/"@ + body@ + "/"@,
        Query::Range(low, high) => unspaced(shown(end_of(low).text)) + " TO "@ + unspaced(
            shown(end_of(high).text),
        ),
    }
}

/// The brackets of a range: whether each end is in it.
pub open spec fn brackets(low: bool, high: bool) -> Text {
    if low && high {
        "[]"@
    } else if low {
        "[}"@
    } else if high {
        "{]"@
    } else {
        "{}"@
    }
}

/// What kind of query it is, with the distance that follows it. Two kinds may
/// have one text: `"a"`, `a` and `a~1`.
pub open spec fn manner(query: Query) -> Text {
    match query {
        Query::Text { quoted, near, .. } => {
            let kind = if quoted {
                "phrase"@
            } else {
                "term"@
            };
            match near {
                Some(distance) => kind + "~"@ + distance@,
                None => kind,
            }
        },
        Query::Like(_) => "wildcard"@,
        Query::Regexp(_) => "regexp"@,
        Query::Range(low, high) => brackets(low.within, high.within),
    }
}

/// What shows a whole query to the product: what stands before it, its text and
/// its kind.
pub open spec fn with_query(before: Seq<Value>, query: Query) -> Seq<Value> {
    before.push(Value::Str(written(query))).push(Value::Str(manner(query)))
}

/// The field of a clause, in words.
pub open spec fn field_words(name: Option<Name>) -> Seq<Text> {
    match name {
        Some(name) => seq![
            if name.pattern {
                "fields"@
            } else {
                "field"@
            },
            name.text@,
        ],
        None => seq!["alone"@],
    }
}

/// What a clause is to its list, in a word.
pub open spec fn role_word(role: Role) -> Text {
    match role {
        Role::Must => "must"@,
        Role::Should => "should"@,
        Role::Not => "not"@,
    }
}

/// All that a part of a query says, word by word: a clause's field, text and
/// kind; a list's clauses between brackets, each after its role.
pub open spec fn words_in(part: Part) -> Seq<Text>
    decreases part, 0nat,
{
    match part.says {
        Says::Asks(name, query) => field_words(name).push(written(query)).push(manner(query)),
        Says::List { of, mixed } => seq![
            if mixed {
                "mixed("@
            } else {
                "("@
            },
        ] + words_of_clauses(of, of@.len()).push(")"@),
    }
}

/// The same of the first clauses of a list.
pub open spec fn words_of_clauses(of: Vec<Clause>, n: nat) -> Seq<Text>
    decreases of, n,
{
    if 0 < n <= of@.len() {
        words_of_clauses(of, (n - 1) as nat).push(role_word(of@[n - 1].role)) + words_in(
            of@[n - 1].part,
        )
    } else {
        Seq::empty()
    }
}

/// What shows a list to the product.
pub open spec fn list_shown(part: Part) -> Value {
    Value::List(words_in(part).map_values(|word: Text| Value::Str(word)))
}

/// Whether a pattern is wildcards for any run alone.
pub open spec fn runs(bits: Seq<Bit>) -> bool {
    forall|i: int| 0 <= i < bits.len() ==> (#[trigger] bits[i]) is Run
}

/// Whether some text of a pattern is so.
pub open spec fn some_text(bits: Seq<Bit>, is: spec_fn(Text) -> bool) -> bool {
    exists|i: int| 0 <= i < bits.len() && ((#[trigger] bits[i]) matches Bit::Is(text) && is(text@))
}

/// The texts between the `*` of a pattern. None where it has a `?`.
pub open spec fn between_runs(bits: Seq<Bit>) -> Option<Seq<Text>>
    decreases bits.len(),
{
    if bits.len() == 0 {
        Some(seq![Seq::empty()])
    } else {
        match (between_runs(bits.drop_last()), bits.last()) {
            (Some(all), Bit::Is(text)) => Some(all.drop_last().push(all.last() + text@)),
            (Some(all), Bit::Run) => Some(all.push(Seq::empty())),
            _ => None,
        }
    }
}

/// `field:te*xt`.
pub open spec fn like(q: Asked, v: Value, how: Kept, bits: Seq<Bit>) -> bool {
    let asked = boxed(q, "wildcard"@, v, pattern_of(bits));
    if lone(bits) && !(how is Rounded) {
        // "`present` for `*` alone."
        there(v)
    } else {
        match how {
            Kept::Words => if runs(bits) {
                a_word(q.env, q.own, v)
            } else {
                like_words(q, v, bits)
            },
            Kept::Wildcard => if runs(bits) {
                there(v)
            } else if !some_text(bits, |text: Text| true) {
                // The index finds an empty text by `?*`.
                asked
            } else {
                is_like(v, bits, Case::Exact)
            },
            Kept::Constant => if runs(bits) {
                there(v)
            } else if some_text(bits, |text: Text| text.contains('*')) {
                // An escaped `*` is a wildcard there.
                asked
            } else {
                is_like(v, bits, Case::Exact)
            },
            Kept::Folded => if runs(bits) {
                there(v)
            } else if some_text(bits, |text: Text| folds_some(text)) {
                asked
            } else {
                is_like(v, bits, Case::Simple)
            },
            Kept::Whole(Ty::Text) if runs(bits) => there(v),
            Kept::Whole(Ty::Text | Ty::Unknown) => is_like(v, bits, Case::Exact),
            // "A field of versions has patterns of its own."
            Kept::Whole(Ty::Version) | Kept::Rounded | Kept::Other => asked,
            // "No other type than a text has patterns, and one finds nothing there."
            Kept::Whole(_) | Kept::Stamp => false,
        }
    }
}

/// "In a field cut into words, `word` or a `regex` of a word. A box there for one
/// with `?`, and for Elasticsearch, which Kibana has cut patterns into words, for
/// one that is more than a word."
pub open spec fn like_words(q: Asked, v: Value, bits: Seq<Bit>) -> bool {
    let asked = boxed(q, "wildcard"@, v, pattern_of(bits));
    match between_runs(bits) {
        Some(all) => if all.len() < 2 || (q.dialect is Elastic && exists|i: int|
            0 <= i < all.len() && !word_or_none(#[trigger] all[i])) || never_in_a_word(
            all,
        ) is None {
            asked
        } else {
            like_word(q.env, q.own, v, all)
        },
        None => asked,
    }
}

/// What reading an expression leaves: the text so far, whether the last character
/// is escaped, whether it opens a group, and whether a `?` stood after one.
pub open spec fn grouping(body: Text) -> (Text, bool, bool, bool)
    decreases body.len(),
{
    if body.len() == 0 {
        (Seq::empty(), false, false, false)
    } else {
        let (out, slashed, opened, any) = grouping(body.drop_last());
        let (c, marks) = (body.last(), opened && body.last() == '?');
        (
            if marks {
                out.push('\\').push(c)
            } else {
                out.push(c)
            },
            c == '\\' && !slashed,
            c == '(' && !slashed,
            any || marks,
        )
    }
}

/// An expression whose groups have no options: a `?` after a parenthesis is itself
/// to Lucene. None where that may be within quotes.
pub open spec fn grouped(body: Text) -> Option<Text> {
    let (out, _, _, any) = grouping(body);
    if any && body.contains('"') {
        None
    } else {
        Some(out)
    }
}

/// What Lucene does with an expression, in the release under Graylog or the one now.
/// Both read `~` before an item as "not" that item, as the module does.
pub uninterp spec fn taken(body: Text, old: bool) -> Taken;

/// A text in lower case, as the index lowers an expression.
pub uninterp spec fn lowered(text: Text) -> Text;

/// Whether a field has a text that is an expression's: "of the whole value".
pub open spec fn matches_whole(q: Asked, v: Value, case: Case, body: Text) -> bool {
    one_meets(
        q.env,
        q.own,
        Op::Regex(Choice::Set(Grammar::Lucene), "s"@, Choice::Set(Span::Whole)),
        case,
        v,
        seq![Value::Str(body)],
    )
}

/// `field:/te.*xt/`.
pub open spec fn expressed(q: Asked, v: Value, how: Kept, body: Text) -> bool {
    let asked = boxed(q, "regexp"@, v, body);
    match grouped(body) {
        None => asked,
        Some(own) => match how {
            // "One of another type than a text finds nothing."
            Kept::Stamp => false,
            // "A box for a field cut into words, whose words it is asked of."
            Kept::Whole(Ty::Version) | Kept::Words | Kept::Rounded | Kept::Other => asked,
            Kept::Whole(ty) if !(ty is Text || ty is Unknown) => false,
            // Such a field finds nothing for most expressions with a `~`, which a
            // `keyword` one reads as "not".
            Kept::Wildcard if own.len() == 0 || own.contains('~') => asked,
            Kept::Folded if folds_some(own) => asked,
            _ => match taken(own, q.dialect is Graylog) {
                // "One that Lucene refuses finds nothing."
                Taken::No => false,
                Taken::Unsure => asked,
                Taken::Yes => if how is Folded {
                    // "A regular expression of it is lowered whole, so its `\D` is
                    // `\d`."
                    matches_whole(q, v, Case::Simple, lowered(own))
                } else {
                    matches_whole(q, v, Case::Exact, own)
                },
            },
        },
    }
}

/// An end of a range: "`*` is no end".
pub ghost struct End {
    /// The value, where there is one.
    pub text: Option<Text>,
    /// Whether the value itself is in the range.
    pub within: bool,
}

/// The end that a query writes.
pub open spec fn end_of(bound: Bound) -> End {
    End {
        text: match bound.text {
            Some(text) => Some(text@),
            None => None,
        },
        within: bound.within,
    }
}

/// Whether an end is a network that the index refuses.
pub open spec fn odd_end(end: End) -> bool {
    end.text matches Some(text) && odd_address(text)
}

/// Whether an end is none, or of ASCII.
pub open spec fn plain_end(end: End) -> bool {
    end.text matches Some(text) ==> ascii(text)
}

/// How a value stands to the lower end of a range.
pub open spec fn from_low(end: End) -> Order {
    if end.within {
        Order::Ge
    } else {
        Order::Gt
    }
}

/// How a value stands to its upper end.
pub open spec fn to_high(end: End) -> Order {
    if end.within {
        Order::Le
    } else {
        Order::Lt
    }
}

/// The type by whose order a field is asked for a range; none for one that is a box.
pub open spec fn order_type(how: Kept) -> Option<Ty> {
    match how {
        Kept::Wildcard | Kept::Constant => Some(Ty::Text),
        Kept::Whole(ty) => Some(ty),
        Kept::Stamp => Some(Ty::Time),
        Kept::Folded | Kept::Words | Kept::Rounded | Kept::Other => None,
    }
}

/// `field:[low TO high]`.
pub open spec fn in_range(q: Asked, name: Text, v: Value, how: Kept, low: End, high: End) -> bool {
    let asked = product_says(
        q,
        "range"@,
        seq![
            v,
            Value::Str(shown(low.text)),
            Value::Str(shown(high.text)),
            Value::Str(brackets(low.within, high.within)),
        ],
    );
    let every = low.text is None && high.text is None;
    if how is Wildcard && (high.text is None || !plain_end(low) || !plain_end(high)) {
        // It "leaves out a value that begins past U+00FF where no end is above it",
        // and such an end itself.
        asked
    } else if every && how is Words {
        // "For a field cut into words, `f:[* TO *]` asks for a word."
        a_word(q.env, q.own, v)
    } else if every && !(how is Rounded) {
        there(v)
    } else {
        match order_type(how) {
            // "Of words a box."
            None => asked,
            // "An empty text as an end is a box."
            Some(ty) if (ty is Text || ty is Unknown) && (low.text == Some(Seq::<char>::empty())
                || high.text == Some(Seq::<char>::empty())) => asked,
            // So is a range with a network that the index refuses.
            Some(ty) if ty is Unknown && (odd_end(low) || odd_end(high)) => asked,
            Some(ty) => between(
                q,
                name,
                v,
                ty,
                ended(how, ty, from_low(low), low),
                ended(how, ty, to_high(high), high),
            ),
        }
    }
}

/// What an end of a range is read as.
pub open spec fn end_read(how: Kept, ty: Ty, text: Text) -> Reads {
    if how is Stamp {
        stamped(text)
    } else if ty is Unknown && one_part(text) {
        // "A version bound of one part" leaves the `version` type open.
        let of = literal_of(text, false, ty);
        Some((of, bound_of(of, ty, text)))
    } else {
        read(text, false, ty)
    }
}

/// An end that is one: how a value stands to it, and what it is read as.
pub type Edge = Option<(Order, Reads)>;

/// The same of an end of a query.
pub open spec fn ended(how: Kept, ty: Ty, order: Order, end: End) -> Edge {
    match end.text {
        Some(text) => Some((order, end_read(how, ty, text))),
        None => None,
    }
}

/// Whether one value stands so to an end of a range, where there is one.
pub open spec fn stands_to(q: Asked, name: Text, ty: Ty, edge: Edge, one: Value) -> bool {
    match edge {
        Some((order, Some((of, all)))) => is_ranged(
            q.env,
            q.own,
            Value::Time(q.now),
            one,
            ty,
            order,
            itself(of),
            all,
            second(q.env, undecided("version"@, name)),
        ),
        // "One with an end the type cannot have finds nothing."
        Some((_, None)) => false,
        None => true,
    }
}

/// "The order of the values, both ends asked of one value."
pub open spec fn between(q: Asked, name: Text, v: Value, ty: Ty, low: Edge, high: Edge) -> bool {
    if low is Some && high is Some {
        some_value(
            v,
            |one: Value| stands_to(q, name, ty, low, one) && stands_to(q, name, ty, high, one),
        )
    } else if low is None && high is None {
        there(v)
    } else {
        stands_to(q, name, ty, low, v) && stands_to(q, name, ty, high, v)
    }
}

/// "A field has the type the vendor gives it", of those it does not mark as cut into
/// parts.
pub uninterp spec fn typed_by_vendor(name: Text) -> Typed;

/// Whether a text is digits, with a `-` before them or not, and one of 64 bits.
pub uninterp spec fn whole_number(text: Text) -> bool;

/// Whether a text is one address.
pub uninterp spec fn one_address(text: Text) -> bool;

/// Whether a text has a character that separates the parts of a path: "`\` and `/`
/// are the same character, so a text with one of them is a box".
pub open spec fn parted(text: Text) -> bool {
    text.contains('/') || text.contains('\\')
}

/// Whether an end of a range is none, or a whole number.
pub open spec fn whole_end(end: End) -> bool {
    end.text matches Some(text) ==> whole_number(text)
}

/// An end of a range of numbers.
pub open spec fn numbered(order: Order, end: End) -> Edge {
    match end.text {
        Some(text) => Some((order, plainly_read(text, true, Ty::Long))),
        None => None,
    }
}

/// A clause of Carbon Black Cloud's process search.
pub open spec fn process(q: Asked, name: Text, query: Query) -> bool {
    let v = value_of(q, name);
    let asked = product_says(q, ":"@, with_query(seq![v], query));
    // "That it keeps the other texts whole is not stated either: open."
    let whole = !second(q.env, undecided("words"@, name));
    if anything(query) {
        // "`f:*` asks whether there is a value."
        there(v)
    } else {
        match (typed_by_vendor(name), query) {
            (Typed::Whole, Query::Text { text, near: None, .. }) if whole_number(text@) => is_read(
                q,
                v,
                Ty::Long,
                plainly_read(text@, true, Ty::Long),
            ),
            // "Numbers are in their own order."
            (Typed::Whole, Query::Range(low, high)) if whole_end(end_of(low)) && whole_end(
                end_of(high),
            ) => between(
                q,
                name,
                v,
                Ty::Long,
                numbered(from_low(end_of(low)), end_of(low)),
                numbered(to_high(end_of(high)), end_of(high)),
            ),
            (Typed::Bool, Query::Text { text, near: None, .. }) if text@ == "true"@ || text@
                == "false"@ => is_read(q, v, Ty::Bool, plainly_read(text@, true, Ty::Bool)),
            (Typed::Address, Query::Text { text, near: None, .. }) if one_address(text@) || (
            text@.contains('/') && !odd(text@)) => is_read(
                q,
                v,
                Ty::Ip,
                plainly_read(text@, true, Ty::Ip),
            ),
            // "Search lowers the text of the query and of the field."
            (Typed::Text, Query::Text { text, near: None, .. }) if text@.len() > 0 && !parted(text@)
                && whole => folded(q, v, text@),
            (Typed::Text, Query::Like(bits)) if !parted(pattern_of(bits@)) && whole => is_like(
                v,
                bits@,
                Case::Simple,
            ),
            // "A text that is none of the field's type", "ranges of texts and dates",
            // "regular expressions", a distance, and a field cut into parts, "in a way
            // that is not stated in full", or that the vendor does not list.
            _ => asked,
        }
    }
}

} // verus!
