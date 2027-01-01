//! What a stage that sets fields whose names come from the data means (`kvParse()`,
//! `parseJson()`, `parseCsv()`): what it says of the fields that the query names.
//!
//! The text of an event says which fields such a stage sets, and no module sets a column
//! for a name that it does not have. So the meaning of [`super::parsed`] is asked of the
//! names that stand in the query's text alone ([`query_name`]), and nothing is said of
//! any other field ([`on_named`]). It is a stage like the others, only weaker: it needs
//! nothing more of a flow, and no later stage can tell, under these conditions, which
//! a caller has to keep:
//!
//! - no later stage reads a whole row (a box that is sent the row, free text, a stage
//!   that takes every field apart): such a stage has to be a box that says nothing of
//!   what it is sent, or this one is;
//! - no later stage reads a field by a name that it makes at run time, or the elements
//!   of an array by the name of the array alone;
//! - the other fields of the events that the query gives back are not said.
//!
//! The lowering keeps the first condition today: where a stage or the result reads a
//! whole row, `file_columns` gives no columns and the parsing stage is a box
//! (`wide.rs`, which is not proved).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::{Event, Events};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Whether a character ends a word of a query: a space, or a mark that no name of a
/// field stands across unless it is in quotes.
pub open spec fn breaks_words(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '(' || c == ')' || c == ',' || c == '='
        || c == '|' || c == '!' || c == '<' || c == '>' || c == ';' || c == '"' || c == '\'' || c
        == '{' || c == '}'
}

/// The marks that may also stand between two names: `a-b` may be a field or a
/// difference, `a.b` a field, `a:b` a function.
pub open spec fn breaks_parts(c: char) -> bool {
    breaks_words(c) || c == '+' || c == '-' || c == '*' || c == '/' || c == '.' || c == ':' || c
        == '[' || c == ']'
}

/// The three ways a query's text is cut: into words, into the parts of words, and at
/// its quotes, which keeps a name with a space in it.
pub open spec fn breaks(way: int, c: char) -> bool {
    if way == 0 {
        breaks_words(c)
    } else if way == 1 {
        breaks_parts(c)
    } else {
        c == '"'
    }
}

/// Whether the text from `a` to `b` is a whole piece of one way of cutting.
pub open spec fn is_piece(s: Text, way: int, a: int, b: int) -> bool {
    &&& 0 <= a < b <= s.len()
    &&& a == 0 || breaks(way, s[a - 1])
    &&& b == s.len() || breaks(way, s[b])
    &&& forall|k: int| a <= k < b ==> !breaks(way, #[trigger] s[k])
}

/// Whether a text is a whole piece of one way of cutting.
pub open spec fn piece_of(s: Text, way: int, name: Text) -> bool {
    exists|a: int, b: int| #[trigger] is_piece(s, way, a, b) && name == s.subrange(a, b)
}

/// Whether a query names a field: its name is a piece of the query's text, cut in one
/// of the three ways, or it is one of LogScale's own (`@timestamp`, `#type`), which
/// stages read without naming them.
pub open spec fn query_name(query: Text, name: Text) -> bool {
    ||| name.len() > 0 && (name[0] == '@' || name[0] == '#')
    ||| piece_of(query, 0, name)
    ||| piece_of(query, 1, name)
    ||| piece_of(query, 2, name)
}

/// Whether a stage behind the one at `stage` in the query, a span, reads a field. Which stages
/// do is what the first pass of the lowering notes down (`wide.rs`), and is not proved.
pub uninterp spec fn read_later(query: Text, stage: ByteSpan, name: Text) -> bool;

/// The fields that the query names and that a stage behind the one at `stage` reads.
pub open spec fn read_behind(query: Text, stage: ByteSpan) -> spec_fn(Text) -> bool {
    |name: Text| query_name(query, name) && read_later(query, stage, name)
}

/// Whether some names hold every field that the query names and a later stage reads.
pub open spec fn lists_read(query: Text, stage: ByteSpan, all: Seq<Text>) -> bool {
    forall|name: Text| #[trigger] read_behind(query, stage)(name) ==> all.contains(name)
}

/// Whether two runs of events have the same in each of some fields.
pub open spec fn agree_on(a: Events, b: Events, named: spec_fn(Text) -> bool) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int, name: Text|
        0 <= i < a.len() && name.len() > 0 && #[trigger] named(name) ==> (#[trigger] a[i])(name)
            == b[i](name)
}

/// A stage as far as some fields go: it gives what has in them what the stage gives,
/// and anything in the others.
pub open spec fn on_named(stage: Stage, named: spec_fn(Text) -> bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|made: Events| #[trigger] stage(g, before, made) && agree_on(made, after, named)
}

} // verus!
