//! What a clause of an exclusion filter means to Elasticsearch, for one event:
//! the `term` and `wildcard` queries and the two `bool` queries that deploy sends.
//! It is read from Elastic's reference pages and measured against Elasticsearch
//! 9.5.6, never from the translation, which is proved to say the same.
//!
//! The event is the document. Where the index holds something else, what the
//! document has is compared, and Elasticsearch can answer otherwise:
//!
//! - a value of another kind than its field: a number or a boolean in a field of
//!   texts, which the index keeps as a text, and a text in a field of numbers or
//!   booleans, which it reads as one (`"22"`, `"false"`, and `""` as false);
//! - a number that the index rounds (in a `float`) or cuts (`1.5` is 1 in a
//!   field of whole numbers), and the sign of a zero, which `double` and `float`
//!   keep and a comparison does not;
//! - a number of four digits in a `date` field, which the index reads as a year;
//! - a value past `ignore_above`, which the index does not hold;
//! - the one value of a `constant_keyword` field that the document leaves out;
//! - what the mapping adds to the document: a `normalizer`, a `null_value`, a
//!   `copy_to`;
//! - a list within a list, which the index holds as one list and a module does not,
//!   and a field that the document writes both as `a.b` and as `b` within `a`.
//!
//! A field whose type nobody gave is taken for a keyword, a text, or what the kind
//! of its value says. Where the index has another type for it, that decides: beside a
//! date, a number or an address, a `wildcard` or a `term` with `case_insensitive`
//! was measured to fail the search, so the rule finds nothing at all, where a text of
//! the document that is alike is found here; a date is found by its day and an address
//! by its network; and a `constant_keyword` reads the `*` of a `term` as a wildcard and
//! lowers every letter.
//!
//! The functions that Kibana's meaning shares answer as the index does, in a field
//! cut into words or of addresses, or leave a document to it (#5712):
//!
//! - the analyzer lowers a token letter by letter, and a module's test of words
//!   folds case: `İstanbul` has the token `istanbul`, and `ſam` the token `ſam`.
//!   It cuts by the word tables of Unicode 12, and makes a token of a symbol such
//!   as `©`. Where a value has a character beyond those that the words of a module
//!   were measured to follow, or a word of more than 255 characters, which the
//!   index cuts into several tokens, only the index says what a test of words finds;
//! - a module's regular expression takes only ASCII letters and digits for those
//!   of a word, so a value beyond ASCII is the index's there too: `stra*e` and
//!   `Straße`;
//! - an IPv4 address that a document writes as IPv6 (`::ffff:10.9.9.9`) is the
//!   IPv4 one to the index, and so it is to a module.
//!
//! Only ghost code: a normal build has none of it.

#[cfg(verus_keep_ghost)]
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::glob::{Part as Shape, is_like, shape};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Stands, Written, boolean_in, is_literal, itself, text_of};
#[cfg(verus_keep_ghost)]
use crate::kuery::Mapped;
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::{
    column_of, constant, cut_in, event, finds_no_whole, kind, left_to_index, like_word, literal_of,
    never_in_a_word, past_all, stands_for, whole_word, worded, words_of,
};
#[cfg(verus_keep_ghost)]
use crate::lucene::meaning::{digits_in, of_wildcards};
#[cfg(verus_keep_ghost)]
use crate::told::{one_meets, says_so, second};
#[cfg(verus_keep_ghost)]
use opentide_core::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{glob, int_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{Mapping, one_to_one, simple_fold, unicode_lower};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one, scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

verus! {

/// What a clause is asked of.
pub ghost struct Asked {
    /// What the index answers where nobody else can say.
    pub env: Env,
    /// The tokenizers a module declares by itself; a filter uses none of them.
    pub own: Map<Text, Text>,
    /// Whether the rule's query is one of Lucene, and else one of Kibana's.
    pub lucene: bool,
    /// Whether every index holds documents of ECS.
    pub ecs: bool,
    /// The event's columns.
    pub row: Record,
}

/// A `term` or a `wildcard` clause, taken apart.
pub ghost struct Leaf {
    /// Whether it is a `wildcard` one.
    pub wild: bool,
    /// The field it asks.
    pub field: Text,
    /// Its `value`.
    pub value: Json,
    /// Its `case_insensitive`, which "Defaults to `false`".
    pub caseless: bool,
}

/// The text of a number that is not a whole one, as Elasticsearch writes it,
/// which is named here and not defined.
pub uninterp spec fn real_text(bits: u64) -> Text;

/// The literal that a value of a clause is.
pub open spec fn written(value: Json) -> Written {
    match value {
        Json::Bool(is) => Written::Bool(is),
        Json::Int(n) => Written::Int(n as int),
        Json::UInt(n) => Written::Int(n as int),
        Json::Float(x) => Written::Real(x.to_bits_spec(), real_text(x.to_bits_spec())),
        Json::Str(text) => Written::Text(text@),
        _ => Written::Null,
    }
}

/// The member of an object that has this key and no other.
pub open spec fn only(json: Json, key: Text) -> Option<Json> {
    match json {
        Json::Object(members) => if members@.len() == 1 && members@[0].0@ == key {
            Some(members@[0].1)
        } else {
            None
        },
        _ => None,
    }
}

/// The clauses of a `bool` `filter`: "The clause (query) must appear in matching
/// documents", each of them.
pub open spec fn filter_of(clause: Json) -> Option<Seq<Json>> {
    match only(clause, "bool"@) {
        Some(body) => match only(body, "filter"@) {
            Some(Json::Array(all)) => Some(all@),
            _ => None,
        },
        None => None,
    }
}

/// The clauses of a `bool` `should` with `minimum_should_match: 1`, the "number
/// [...] of should clauses returned documents must match".
pub open spec fn should_of(clause: Json) -> Option<Seq<Json>> {
    match only(clause, "bool"@) {
        Some(Json::Object(body)) => if body@.len() == 2 && body@[0].0@ == "should"@ && body@[1].0@
            == "minimum_should_match"@ && (body@[1].1 matches Json::Int(n) && n == 1) {
            match body@[0].1 {
                Json::Array(any) => Some(any@),
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// The body of a `term` or `wildcard` of one field: its `value`, and after it its
/// `case_insensitive` where it has one.
pub open spec fn body_of(wild: bool, of: Json) -> Option<Leaf> {
    match of {
        Json::Object(fields) => if fields@.len() == 1 {
            match fields@[0].1 {
                Json::Object(body) => if body@.len() == 1 && body@[0].0@ == "value"@ {
                    Some(Leaf { wild, field: fields@[0].0@, value: body@[0].1, caseless: false })
                } else if body@.len() == 2 && body@[0].0@ == "value"@ && body@[1].0@
                    == "case_insensitive"@ {
                    match body@[1].1 {
                        Json::Bool(caseless) => Some(
                            Leaf { wild, field: fields@[0].0@, value: body@[0].1, caseless },
                        ),
                        _ => None,
                    }
                } else {
                    None
                },
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// A clause that is a `term` or a `wildcard` one.
pub open spec fn leaf_of(clause: Json) -> Option<Leaf> {
    match only(clause, "term"@) {
        Some(of) => body_of(false, of),
        None => match only(clause, "wildcard"@) {
            Some(of) => body_of(true, of),
            None => None,
        },
    }
}

/// The parts of a pattern, where "`?`" is "any single character", "`*`" is "zero
/// or more characters", and, as measured, a `\` makes the character after it
/// itself, whichever it is, and is itself at the end.
pub open spec fn pattern_parts(pattern: Text) -> Seq<Shape>
    decreases pattern.len(),
{
    if pattern.len() == 0 {
        Seq::empty()
    } else if pattern[0] == '\\' && pattern.len() > 1 {
        seq![Shape::Is(seq![pattern[1]])] + pattern_parts(pattern.skip(2))
    } else {
        let first = if pattern[0] == '*' {
            Shape::Run
        } else if pattern[0] == '?' {
            Shape::One
        } else {
            Shape::Is(seq![pattern[0]])
        };
        seq![first] + pattern_parts(pattern.skip(1))
    }
}

/// Whether a `?` of a pattern stands unescaped, which deploy never sends.
pub open spec fn has_mark(pattern: Text) -> bool {
    exists|i: int|
        0 <= i < pattern_parts(pattern).len() && (#[trigger] pattern_parts(pattern)[i]) is One
}

/// Whether a `\` ends a pattern with nothing to escape, which a `wildcard` field
/// was measured to read otherwise than a `keyword` field does.
pub open spec fn dangling(pattern: Text) -> bool
    decreases pattern.len(),
{
    if pattern.len() == 0 {
        false
    } else if pattern[0] == '\\' {
        pattern.len() == 1 || dangling(pattern.skip(2))
    } else {
        dangling(pattern.skip(1))
    }
}

/// Whether deploy sends such a value: a scalar to `term`, and to `wildcard` a
/// text whose every `?` is escaped.
pub open spec fn value_sent(leaf: Leaf) -> bool {
    if leaf.wild {
        leaf.value matches Json::Str(text) && !has_mark(text@)
    } else {
        leaf.value is Str || leaf.value is Bool || leaf.value is Int || leaf.value is UInt
            || leaf.value is Float
    }
}

/// Whether a clause is one that deploy sends, with no more `bool`s in one another
/// than this.
pub open spec fn sent_within(clause: Json, depth: nat) -> bool
    decreases depth,
{
    match filter_of(clause) {
        Some(all) => depth > 0 && forall|i: int|
            0 <= i < all.len() ==> sent_within(#[trigger] all[i], (depth - 1) as nat),
        None => match should_of(clause) {
            Some(any) => depth > 0 && forall|i: int|
                0 <= i < any.len() ==> sent_within(#[trigger] any[i], (depth - 1) as nat),
            None => leaf_of(clause) matches Some(leaf) && value_sent(leaf),
        },
    }
}

/// Whether a clause has a shape that deploy sends; [`lemma_filter`],
/// [`lemma_should`] and [`lemma_leaf`] say it of each shape.
pub open spec fn is_sent(clause: Json) -> bool {
    exists|depth: nat| #[trigger] sent_within(clause, depth)
}

/// The same as [`holds`], of no more `bool`s in one another than this.
pub open spec fn holds_within(q: Asked, clause: Json, depth: nat) -> bool
    decreases depth,
{
    match filter_of(clause) {
        // "Each query defined under a `filter` acts as a logical \"AND\"", and none
        // was measured to leave every document.
        Some(all) => depth > 0 && forall|i: int|
            0 <= i < all.len() ==> holds_within(q, #[trigger] all[i], (depth - 1) as nat),
        None => match should_of(clause) {
            // "Each query defined under a `should` acts as a logical \"OR\"", but an
            // empty `should` was measured to match every document.
            Some(any) => depth > 0 && (any.len() == 0 || exists|i: int|
                0 <= i < any.len() && holds_within(q, #[trigger] any[i], (depth - 1) as nat)),
            None => leaf_of(clause) matches Some(leaf) && value_sent(leaf) && leaf_holds(q, leaf),
        },
    }
}

/// Whether the event meets a clause; [`lemma_filter`], [`lemma_should`] and
/// [`lemma_leaf`] say it of each shape.
pub open spec fn holds(q: Asked, clause: Json) -> bool {
    exists|depth: nat| #[trigger] holds_within(q, clause, depth)
}

/// What only the index can say, which is also what a clause is where
/// Elasticsearch was measured to fail the search for it.
pub open spec fn asked(q: Asked, wild: bool, v: Value, text: Text) -> bool {
    says_so(
        q.env,
        if wild {
            "wildcard"@
        } else {
            "term"@
        },
        seq![v, Value::Str(text)],
    )
}

/// The name of the choice that says a field of unknown mapping is cut into words.
pub open spec fn mapping_of(q: Asked, name: Text) -> Text {
    if q.lucene {
        crate::lucene::meaning::undecided("mapping"@, name)
    } else {
        crate::kuery::meaning::undecided("mapping"@, name)
    }
}

/// Whether a field is one of `text` or `match_only_text`, whose values the index
/// "Divides [...] into individual words, called tokens".
pub open spec fn cut_into_words(q: Asked, name: Text, how: Mapped) -> bool {
    how is Words || how is Unknown && second(q.env, mapping_of(q, name))
}

/// Whether the event meets a `term` or a `wildcard` clause.
pub open spec fn leaf_holds(q: Asked, leaf: Leaf) -> bool {
    let name = leaf.field;
    let how = kind(name, q.ecs);
    let text = text_of(written(leaf.value));
    let v = one(column(Value::Map(q.row), column_of(name)));
    if how is Other {
        // A field the event has no column for, such as `_id`, `_index` or one
        // that holds others.
        says_so(
            q.env,
            if leaf.wild {
                "wildcard"@
            } else {
                "term"@
            },
            seq![event(q.row), Value::Str(name), Value::Str(text)],
        )
    } else if leaf.wild {
        matching(q, name, v, how, text, leaf.caseless)
    } else {
        term(q, name, v, how, leaf.value, leaf.caseless)
    }
}

/// `term`: "Returns documents that contain an exact term in a provided field."
pub open spec fn term(
    q: Asked,
    name: Text,
    v: Value,
    how: Mapped,
    value: Json,
    caseless: bool,
) -> bool {
    let text = text_of(written(value));
    if cut_into_words(q, name, how) {
        token(q, v, text, caseless, false, text)
    } else {
        match how {
            Mapped::Unknown => any_term(q, v, value, caseless),
            // A `constant_keyword` field was measured to take a `*` of a `term`
            // for any run of characters.
            Mapped::Value(Ty::Text, _) => if constant(name, how) && text.contains('*') {
                asked(q, false, v, text)
            } else {
                same_text(
                    q,
                    v,
                    text,
                    if caseless {
                        Case::Ascii
                    } else {
                        Case::Exact
                    },
                )
            },
            Mapped::Value(ty, _) => typed_term(q, v, ty, value, caseless),
            _ => asked(q, false, v, text),
        }
    }
}

/// Whether a value of the field is the text, where `case_insensitive` was measured
/// to take A to Z for a to z and no other letter for another. Elastic's page of
/// the `keyword` type says Unicode's simple case folding instead, as planned for
/// the Stack and so far true of Serverless alone.
pub open spec fn same_text(q: Asked, v: Value, text: Text, case: Case) -> bool {
    one_meets(q.env, q.own, Op::Eq, case, v, seq![Value::Str(text)])
}

/// What a value of a clause reads as beside a field of a type.
pub open spec fn read_as(value: Json, ty: Ty) -> Written {
    match value {
        Json::Str(text) => literal_of(text@, true, ty),
        _ => written(value),
    }
}

/// Whether a value is a number past 2 to the 53rd that is not written as a whole
/// one. A `long` field was measured to read such a number as the whole number that
/// Java writes it as, by the fewest digits that give the double back:
/// `9223372036854774784.0` as a number finds nothing, and as a text the document
/// that has it.
pub open spec fn past_exact(value: Json) -> bool {
    match value {
        Json::Float(x) => {
            let end = 0x20_0000_0000_0000 * two_to(1074);
            scaled(x.to_bits_spec()) > end || scaled(x.to_bits_spec()) < -end
        },
        _ => false,
    }
}

/// Whether only the index can say what a value is to a field whose type nobody
/// gave. A text is, where it is one that Kibana's `:` leaves to the index, or a
/// number past the least of 64 bits: the double nearest to
/// `-9223372036854775809` is that least one, and a `long` field was measured to
/// find nothing by it. A whole number past 64 signed bits is too, which a module
/// holds no value of: a `long` field was measured to find nothing by it, and an
/// `unsigned_long`, a `double` or a `keyword` one finds it.
pub open spec fn unsure_of(value: Json) -> bool {
    let text = text_of(written(value));
    value is Str && (left_to_index(text) || past_all(text) && text[0] == '-') || past_exact(value)
        || (value matches Json::UInt(n) && n > i64::MAX)
}

/// `term` of a field that keeps its values whole and whose type nobody gave: with
/// `case_insensitive` only a text or a boolean can answer, for the search was
/// measured to fail on a number, a date or an address.
pub open spec fn any_term(q: Asked, v: Value, value: Json, caseless: bool) -> bool {
    let text = text_of(written(value));
    let of = read_as(value, Ty::Unknown);
    if caseless {
        same_text(q, v, text, Case::Ascii) || (boolean_in(text) matches Some(is) && one_meets(
            q.env,
            q.own,
            Op::Eq,
            Case::Exact,
            v,
            seq![Value::Bool(is)],
        ))
    } else if unsure_of(value) {
        asked(q, false, v, text)
    } else {
        is_literal(q.env, q.own, v, Ty::Unknown, itself(of), stands_for(of, Ty::Unknown))
    }
}

/// `term` of a field of numbers, dates, booleans, addresses or versions, which
/// reads the value as one of its own.
pub open spec fn typed_term(q: Asked, v: Value, ty: Ty, value: Json, caseless: bool) -> bool {
    let text = text_of(written(value));
    let of = read_as(value, ty);
    let all = stands_for(of, ty);
    if !(ty is Int || ty is Long || ty is Double || ty is Bool || ty is Time || ty is Ip
        || ty is Version) {
        asked(q, false, v, text)
    } else if caseless && !(ty is Bool) {
        // "[f] field which is of type [long], does not support case insensitive
        // term queries"; a `version` field answers, but never with a valid
        // version.
        asked(q, false, v, text)
    } else if ty is Version && !(value is Str) || ty is Time && value is Float {
        // A number fails a `version` field, and some fractions a `date` field.
        asked(q, false, v, text)
    } else if ty is Long && past_exact(value) || ty is Int && value is Str && cut_in(
        text,
    ) is Whole {
        // An `integer` field was measured to read a text as the nearest double:
        // `22.999999999999999999` is 23 to it, and 22 to a `long` one.
        asked(q, false, v, text)
    } else if (ty is Int || ty is Long) && !(value is Float) && finds_no_whole(text) {
        // No whole number of 64 bits is it, and nothing was found, also by
        // `9223372036854775807.5`. No field of ECS is an `unsigned_long`, which
        // holds larger ones.
        false
    } else if ty is Double && digits_in(text) > 6 {
        // A `float` has "24" significant bits, "7.22" digits.
        asked(q, false, v, text)
    } else if exists|i: int|
        0 <= i < all.len() && ((#[trigger] all[i]) is Unread || all[i] is Moment
            || all[i] is Beyond) {
        // A time that no module can write, such as the year 1000, is one that a
        // document can have, and was measured to be found.
        asked(q, false, v, text)
    } else {
        is_literal(q.env, q.own, v, ty, itself(of), all)
    }
}

/// Whether a text is written as a token of the analyzer could be, which
/// "Lowercases the tokens", as measured letter by letter: each character is its
/// own lower case, but for one from A to Z where case is ignored. A word of more
/// than 255 characters was measured to be cut, so no token is longer.
pub open spec fn in_token_case(text: Text, caseless: bool) -> bool {
    text.len() <= 255 && forall|i: int|
        0 <= i < text.len() ==> one_to_one(Mapping::Lower, #[trigger] text[i]) == text[i]
            || caseless && text[i] as u32 <= 0x7f
}

/// Whether a text has a letter in lower case that case folding takes for another,
/// as `ſ` for `s` and `ς` for `σ`. A token keeps it, which a module's test of
/// words does not, so only the index can say.
pub open spec fn two_formed(text: Text) -> bool {
    exists|i: int|
        0 <= i < text.len() && one_to_one(Mapping::Lower, #[trigger] text[i]) == text[i]
            && simple_fold(text[i]) != text[i]
}

/// Whether a token of the field is the text, which "The `term` query does not
/// analyze".
pub open spec fn token(
    q: Asked,
    v: Value,
    text: Text,
    caseless: bool,
    wild: bool,
    sent: Text,
) -> bool {
    if words_of(text) is None {
        asked(q, wild, v, sent)
    } else if !(whole_word(text) && in_token_case(text, caseless)) {
        false
    } else if two_formed(text) {
        asked(q, wild, v, sent)
    } else {
        worded(q.env, q.own, v, text, false)
    }
}

/// `wildcard`: "Returns documents that contain terms matching a wildcard
/// pattern."
pub open spec fn matching(
    q: Asked,
    name: Text,
    v: Value,
    how: Mapped,
    pattern: Text,
    caseless: bool,
) -> bool {
    if cut_into_words(q, name, how) {
        token_like(q, v, pattern, caseless)
    } else {
        match how {
            Mapped::Unknown => whole_like(v, pattern, caseless),
            Mapped::Value(Ty::Text, _) => if constant(name, how) && caseless {
                lowered_like(v, pattern)
            } else if of_wildcards(name) && dangling(pattern) {
                asked(q, true, v, pattern)
            } else {
                whole_like(v, pattern, caseless)
            },
            // "Can only use wildcard queries on keyword, text and wildcard fields".
            _ => asked(q, true, v, pattern),
        }
    }
}

/// Whether a whole value is like the pattern, A to Z as a to z where case is
/// ignored; an empty pattern was measured to find nothing, not even an empty text.
pub open spec fn whole_like(v: Value, pattern: Text, caseless: bool) -> bool {
    pattern.len() > 0 && is_like(
        v,
        pattern_parts(pattern),
        if caseless {
            Case::Ascii
        } else {
            Case::Exact
        },
    )
}

/// The same of a `constant_keyword` field with `case_insensitive`, which was
/// measured to lower both texts whole, as Unicode does: `É` is `é`, a `Σ` at the
/// end of a word is `ς`.
pub open spec fn lowered_like(v: Value, pattern: Text) -> bool {
    pattern.len() > 0 && exists|i: int|
        0 <= i < listed(one(v)).len() && (one(#[trigger] listed(one(v))[i]) matches Value::Str(s)
            && glob(
            unicode_lower(s, true),
            shape(pattern_parts(unicode_lower(pattern, true)), Case::Exact),
        ))
}

/// The texts of a pattern between its `*`s.
pub open spec fn between_runs(parts: Seq<Shape>) -> Seq<Text>
    decreases parts.len(),
{
    if parts.len() == 0 {
        seq![Seq::empty()]
    } else {
        let before = between_runs(parts.drop_last());
        match parts.last() {
            Shape::Run => before.push(Seq::empty()),
            Shape::Is(text) => before.drop_last().push(before.last() + text),
            Shape::One => before.drop_last().push(before.last().push('?')),
        }
    }
}

/// `wildcard` of a field cut into words, whose pattern is not analyzed and is
/// matched with one token at a time.
pub open spec fn token_like(q: Asked, v: Value, pattern: Text, caseless: bool) -> bool {
    let texts = between_runs(pattern_parts(pattern));
    if texts.len() == 1 {
        token(q, v, texts[0], caseless, true, pattern)
    } else if forall|i: int| 0 <= i < texts.len() ==> (#[trigger] texts[i]).len() == 0 {
        // `*` alone asks for a token, which `日本` and `😀` have and a module's
        // test of a word does not see.
        asked(q, true, v, pattern)
    } else if never_in_a_word(texts) is None {
        asked(q, true, v, pattern)
    } else if exists|i: int| 0 <= i < texts.len() && !in_token_case(#[trigger] texts[i], caseless) {
        false
    } else if exists|i: int| 0 <= i < texts.len() && two_formed(#[trigger] texts[i]) {
        asked(q, true, v, pattern)
    } else {
        like_word(q.env, q.own, v, texts)
    }
}

/// A clause that is deploy's within some depth is so within any greater one.
pub proof fn lemma_sent_deeper(clause: Json, less: nat, more: nat)
    requires
        sent_within(clause, less),
        less <= more,
    ensures
        sent_within(clause, more),
    decreases less,
{
    if let Some(all) = filter_of(clause) {
        assert forall|i: int| 0 <= i < all.len() implies sent_within(
            #[trigger] all[i],
            (more - 1) as nat,
        ) by {
            lemma_sent_deeper(all[i], (less - 1) as nat, (more - 1) as nat);
        }
    } else if let Some(any) = should_of(clause) {
        assert forall|i: int| 0 <= i < any.len() implies sent_within(
            #[trigger] any[i],
            (more - 1) as nat,
        ) by {
            lemma_sent_deeper(any[i], (less - 1) as nat, (more - 1) as nat);
        }
    }
}

/// A clause that holds within some depth does so within any greater one.
pub proof fn lemma_holds_deeper(q: Asked, clause: Json, less: nat, more: nat)
    requires
        holds_within(q, clause, less),
        less <= more,
    ensures
        holds_within(q, clause, more),
    decreases less,
{
    if let Some(all) = filter_of(clause) {
        assert forall|i: int| 0 <= i < all.len() implies holds_within(
            q,
            #[trigger] all[i],
            (more - 1) as nat,
        ) by {
            lemma_holds_deeper(q, all[i], (less - 1) as nat, (more - 1) as nat);
        }
    } else if let Some(any) = should_of(clause) {
        if any.len() > 0 {
            let i = choose|i: int|
                0 <= i < any.len() && holds_within(q, #[trigger] any[i], (less - 1) as nat);
            lemma_holds_deeper(q, any[i], (less - 1) as nat, (more - 1) as nat);
        }
    }
}

/// One depth that serves all of some clauses of deploy's.
proof fn lemma_sent_depth(all: Seq<Json>) -> (depth: nat)
    requires
        forall|i: int| 0 <= i < all.len() ==> is_sent(#[trigger] all[i]),
    ensures
        forall|i: int| 0 <= i < all.len() ==> sent_within(#[trigger] all[i], depth),
    decreases all.len(),
{
    if all.len() == 0 {
        0
    } else {
        let before = all.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies is_sent(#[trigger] before[i]) by {
            assert(before[i] == all[i]);
        }
        let others = lemma_sent_depth(before);
        assert(is_sent(all[all.len() - 1]));
        let own = choose|depth: nat| #[trigger] sent_within(all.last(), depth);
        let depth = if own > others {
            own
        } else {
            others
        };
        assert forall|i: int| 0 <= i < all.len() implies sent_within(#[trigger] all[i], depth) by {
            if i < before.len() {
                assert(before[i] == all[i]);
                lemma_sent_deeper(all[i], others, depth);
            } else {
                lemma_sent_deeper(all[i], own, depth);
            }
        }
        depth
    }
}

/// One depth that serves all of some clauses that hold.
proof fn lemma_holds_depth(q: Asked, all: Seq<Json>) -> (depth: nat)
    requires
        forall|i: int| 0 <= i < all.len() ==> holds(q, #[trigger] all[i]),
    ensures
        forall|i: int| 0 <= i < all.len() ==> holds_within(q, #[trigger] all[i], depth),
    decreases all.len(),
{
    if all.len() == 0 {
        0
    } else {
        let before = all.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies holds(q, #[trigger] before[i]) by {
            assert(before[i] == all[i]);
        }
        let others = lemma_holds_depth(q, before);
        assert(holds(q, all[all.len() - 1]));
        let own = choose|depth: nat| #[trigger] holds_within(q, all.last(), depth);
        let depth = if own > others {
            own
        } else {
            others
        };
        assert forall|i: int| 0 <= i < all.len() implies holds_within(
            q,
            #[trigger] all[i],
            depth,
        ) by {
            if i < before.len() {
                assert(before[i] == all[i]);
                lemma_holds_deeper(q, all[i], others, depth);
            } else {
                lemma_holds_deeper(q, all[i], own, depth);
            }
        }
        depth
    }
}

/// A `bool` `filter` holds when each of its clauses does.
pub proof fn lemma_filter(q: Asked, clause: Json)
    requires
        filter_of(clause) is Some,
    ensures
        holds(q, clause) <==> forall|i: int|
            0 <= i < filter_of(clause)->0.len() ==> holds(q, #[trigger] filter_of(clause)->0[i]),
        is_sent(clause) <==> forall|i: int|
            0 <= i < filter_of(clause)->0.len() ==> is_sent(#[trigger] filter_of(clause)->0[i]),
{
    let all = filter_of(clause)->0;
    if holds(q, clause) {
        let depth = choose|depth: nat| #[trigger] holds_within(q, clause, depth);
        assert forall|i: int| 0 <= i < all.len() implies holds(q, #[trigger] all[i]) by {
            assert(holds_within(q, all[i], (depth - 1) as nat));
        }
    }
    if forall|i: int| 0 <= i < all.len() ==> holds(q, #[trigger] all[i]) {
        let depth = lemma_holds_depth(q, all);
        assert(holds_within(q, clause, depth + 1));
    }
    if is_sent(clause) {
        let depth = choose|depth: nat| #[trigger] sent_within(clause, depth);
        assert forall|i: int| 0 <= i < all.len() implies is_sent(#[trigger] all[i]) by {
            assert(sent_within(all[i], (depth - 1) as nat));
        }
    }
    if forall|i: int| 0 <= i < all.len() ==> is_sent(#[trigger] all[i]) {
        let depth = lemma_sent_depth(all);
        assert(sent_within(clause, depth + 1));
    }
}

/// A `bool` `should` holds when one of its clauses does, or it has none.
pub proof fn lemma_should(q: Asked, clause: Json)
    requires
        should_of(clause) is Some,
    ensures
        holds(q, clause) <==> should_of(clause)->0.len() == 0 || exists|i: int|
            0 <= i < should_of(clause)->0.len() && holds(q, #[trigger] should_of(clause)->0[i]),
        is_sent(clause) <==> forall|i: int|
            0 <= i < should_of(clause)->0.len() ==> is_sent(#[trigger] should_of(clause)->0[i]),
{
    let any = should_of(clause)->0;
    assert(filter_of(clause) is None);
    if holds(q, clause) {
        let depth = choose|depth: nat| #[trigger] holds_within(q, clause, depth);
        if any.len() > 0 {
            let i = choose|i: int|
                0 <= i < any.len() && holds_within(q, #[trigger] any[i], (depth - 1) as nat);
            assert(holds(q, any[i]));
        }
    }
    if any.len() == 0 {
        assert(holds_within(q, clause, 1));
    } else if exists|i: int| 0 <= i < any.len() && holds(q, #[trigger] any[i]) {
        let i = choose|i: int| 0 <= i < any.len() && holds(q, #[trigger] any[i]);
        let depth = choose|depth: nat| #[trigger] holds_within(q, any[i], depth);
        assert(holds_within(q, any[i], ((depth + 1) - 1) as nat));
        assert(holds_within(q, clause, depth + 1));
    }
    if is_sent(clause) {
        let depth = choose|depth: nat| #[trigger] sent_within(clause, depth);
        assert forall|i: int| 0 <= i < any.len() implies is_sent(#[trigger] any[i]) by {
            assert(sent_within(any[i], (depth - 1) as nat));
        }
    }
    if forall|i: int| 0 <= i < any.len() ==> is_sent(#[trigger] any[i]) {
        let depth = lemma_sent_depth(any);
        assert(sent_within(clause, depth + 1));
    }
}

/// A clause that is no `bool` holds when it is a `term` or a `wildcard` one of
/// deploy's that the event meets.
pub proof fn lemma_leaf(q: Asked, clause: Json)
    requires
        filter_of(clause) is None,
        should_of(clause) is None,
    ensures
        holds(q, clause) <==> (leaf_of(clause) matches Some(leaf) && value_sent(leaf) && leaf_holds(
            q,
            leaf,
        )),
        is_sent(clause) <==> (leaf_of(clause) matches Some(leaf) && value_sent(leaf)),
{
    if let Some(leaf) = leaf_of(clause) {
        if value_sent(leaf) {
            assert(sent_within(clause, 0));
            if leaf_holds(q, leaf) {
                assert(holds_within(q, clause, 0));
            }
        }
    }
}

} // verus!
