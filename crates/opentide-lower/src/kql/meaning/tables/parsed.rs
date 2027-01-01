//! `parse` and `parse-where`: Microsoft's page of `parse`, the profile
//! ("`capture` with one pattern over the whole text") and the measured cases.
//!
//! A pattern is its pieces in turn: a text stands as it is written, `*` and a
//! column for any text. As
//! measured, a match may begin anywhere ("`parse s with '10.' x`" of `10x5
//! 10.7` gives `7`) and must end at the end ("`'k=' x ' end'`" of `k=1 end
//! tail` gives none), but for a pattern with no column behind its last `*`:
//! "`x 'a' * 'b'`" of `1a2b3` gives `1`, whatever follows the `b`. Of several, the one that begins first, then whose
//! columns and `*`s are each as short as can be, the last column
//! taking what is left: a regular expression's first match with lazy groups. A column of a
//! type reads its text as that type; where it can't, there is no match, or
//! with `kind=relaxed` a null. With no match every column is null (a
//! `string` is ""), and `parse-where` drops the row.
//!
//! # Known differences
//!
//! - `kind=regex`: what Kusto captures of each row is the box of `parse` here.
//! - What Kusto refuses is given rows here: a pattern with no column, two columns or `*`s in
//!   a row, an empty text behind a column, and `parse-where` with `kind=relaxed`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{Does, Expr, Parse, Piece, Stage};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::values::{converted, written_text};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, type_of, value};
#[cfg(verus_keep_ghost)]
use super::on_row;
#[cfg(verus_keep_ghost)]
use super::rows::{Rows, boxed_each, refused_table, row_by_row, set_column, set_value, then};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::just;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

verus! {

/// Whether a match may end before its text does: no column is behind the last `*`.
pub(in crate::kql) open spec fn may_stop(parts: Seq<Piece>) -> bool
    decreases parts.len(),
{
    parts.len() > 0 && match parts.last() {
        Piece::Skip => true,
        Piece::Text(_) => may_stop(parts.drop_last()),
        _ => false,
    }
}

/// Whether what a match covers is all of a text, or its start where the match may stop.
pub(in crate::kql) open spec fn covers_all(stops: bool, of: Text, text: Text) -> bool {
    if stops {
        of.len() <= text.len() && of == text.take(of.len() as int)
    } else {
        of == text
    }
}

/// Whether a split of a text is one of a pattern: what comes before the
/// match, then the text each piece stands for, which together are the text,
/// or its start where the match may stop there.
pub(in crate::kql) open spec fn is_split(
    text: Text,
    parts: Seq<Piece>,
    pre: Text,
    of: Seq<Text>,
) -> bool {
    &&& of.len() == parts.len()
    &&& covers_all(may_stop(parts), pre + of.flatten(), text)
    &&& forall|i: int|
        0 <= i < parts.len() ==> match #[trigger] parts[i] {
            Piece::Text(t) => of[i] == t@,
            _ => true,
        }
}

/// Whether a split reads its columns as their types, where it must.
pub(in crate::kql) open spec fn reads(parts: Seq<Piece>, of: Seq<Text>, relaxed: bool) -> bool {
    relaxed || forall|i: int|
        0 <= i < parts.len() ==> match #[trigger] parts[i] {
            Piece::Column(_, ty, _) => ty == Type::Str || (written_text(ty, of[i]) matches Some(v)
                && !(v is Missing)),
            _ => true,
        }
}

/// Whether one split comes before another: it begins first, or the first
/// piece that differs is shorter.
pub(in crate::kql) open spec fn before(
    a_pre: Text,
    a: Seq<Text>,
    b_pre: Text,
    b: Seq<Text>,
) -> bool {
    a_pre.len() < b_pre.len() || (a_pre.len() == b_pre.len() && exists|i: int|
        0 <= i < a.len() && i < b.len() && (#[trigger] a[i]).len() < b[i].len() && forall|k: int|
            0 <= k < i ==> (#[trigger] a[k]).len() == b[k].len())
}

/// Whether a split is the match: one of the pattern that reads, and no other
/// comes before it.
pub(in crate::kql) open spec fn is_match(
    text: Text,
    parts: Seq<Piece>,
    relaxed: bool,
    pre: Text,
    of: Seq<Text>,
) -> bool {
    &&& is_split(text, parts, pre, of)
    &&& reads(parts, of, relaxed)
    &&& forall|p: Text, o: Seq<Text>|
        #![trigger is_split(text, parts, p, o)]
        is_split(text, parts, p, o) && reads(parts, o, relaxed) ==> !before(p, o, pre, of)
}

/// Whether a text has a match.
pub(in crate::kql) open spec fn has_match(text: Text, parts: Seq<Piece>, relaxed: bool) -> bool {
    exists|p: Text, o: Seq<Text>| #[trigger] is_match(text, parts, relaxed, p, o)
}

/// The value of a column of a match: its text as the type it is read as,
/// null where it does not read.
pub(in crate::kql) open spec fn read_piece(ty: Type, s: Text) -> Value {
    if ty == Type::Str {
        Value::Str(s)
    } else {
        match written_text(ty, s) {
            Some(v) => v,
            None => Value::Missing,
        }
    }
}

/// What a column takes of a text with no match: null, and a `string` is "".
pub(in crate::kql) open spec fn read_nothing(ty: Type) -> Value {
    if ty == Type::Str {
        Value::Str(Seq::empty())
    } else {
        Value::Missing
    }
}

/// Whether a row is another with the column of the `n`th piece set from a match, or to
/// nothing where there is none.
pub(in crate::kql) open spec fn sets_piece(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    of: Option<Seq<Text>>,
    n: nat,
    before: Record,
    out: Record,
) -> bool {
    parts[n - 1] matches Piece::Column(name, read, declared) && sets_read(
        q,
        t,
        read,
        declared,
        name@,
        match of {
            Some(of) => read_piece(read, of[n - 1]),
            None => read_nothing(read),
        },
        before,
        out,
    )
}

/// Whether a row is another with a column set to what was read, as the type that the column
/// is declared with.
pub(in crate::kql) open spec fn sets_read(
    q: Asked,
    t: Tabled,
    read: Type,
    declared: Type,
    name: Text,
    got: Value,
    before: Record,
    out: Record,
) -> bool {
    exists|v: Value| #[trigger]
        as_declared(q, read, declared, got, v) && out == set_value(t.stored, before, name, v)
}

/// A row with the first `n` columns of a pattern set from a match, or null
/// where there is none, each converted to the type it is declared with.
pub(in crate::kql) open spec fn with_pieces(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    row: Record,
    of: Option<Seq<Text>>,
    n: nat,
    out: Record,
) -> bool
    decreases n,
{
    if 0 < n <= parts.len() {
        let m = (n - 1) as nat;
        match parts[n - 1] {
            Piece::Column(..) => exists|before: Record|
                with_pieces(q, t, parts, row, of, m, before) && #[trigger] sets_piece(
                    q,
                    t,
                    parts,
                    of,
                    n,
                    before,
                    out,
                ),
            _ => with_pieces(q, t, parts, row, of, m, out),
        }
    } else {
        out == row
    }
}

/// Whether a column's value, read as one type, is `v` as the type it is
/// declared with.
pub(in crate::kql) open spec fn as_declared(
    q: Asked,
    read: Type,
    declared: Type,
    got: Value,
    v: Value,
) -> bool {
    if read == declared {
        v == got
    } else {
        converted(q, just(got), read, declared)(Ok(v))
    }
}

/// The columns a pattern gives, of the types they are declared with.
pub(in crate::kql) open spec fn piece_columns(
    columns: Seq<(Text, Type)>,
    parts: Seq<Piece>,
    n: nat,
) -> Seq<(Text, Type)>
    decreases n,
{
    if 0 < n <= parts.len() {
        let before = piece_columns(columns, parts, (n - 1) as nat);
        match parts[n - 1] {
            Piece::Column(name, _, declared) => set_column(before, name@, declared),
            _ => before,
        }
    } else {
        columns
    }
}

/// Whether `g` is what `parse` makes of a row whose text comes to `v`.
pub(in crate::kql) open spec fn parses(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    v: Fate<Value>,
    g: Fate<Seq<Record>>,
) -> bool {
    match v {
        Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
        // "A `string` is never null".
        Ok(v) => parses_text(
            q,
            t,
            p,
            row,
            match v {
                Value::Str(s) => s,
                _ => Seq::empty(),
            },
            g,
        ),
    }
}

/// The same of a text.
pub(in crate::kql) open spec fn parses_text(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    text: Text,
    g: Fate<Seq<Record>>,
) -> bool {
    let parts = p.parts@;
    if has_match(text, parts, p.relaxed) {
        exists|pre: Text, of: Seq<Text>, out: Record|
            #![trigger is_match(text, parts, p.relaxed, pre, of), with_pieces(q, t, parts, row, Some(of), parts.len(), out)]
            is_match(text, parts, p.relaxed, pre, of) && with_pieces(
                q,
                t,
                parts,
                row,
                Some(of),
                parts.len(),
                out,
            ) && g == Ok::<Seq<Record>, Stop>(seq![out])
    } else if p.only {
        g == Ok::<Seq<Record>, Stop>(Seq::empty())
    } else {
        exists|out: Record| #[trigger]
            with_pieces(q, t, parts, row, None, parts.len(), out) && g == Ok::<Seq<Record>, Stop>(
                seq![out],
            )
    }
}

/// Whether `g` is what `parse` makes of the row with this number: of its
/// text, the value as a `string`.
pub(in crate::kql) open spec fn parse_at(
    q: Asked,
    t: Tabled,
    p: Parse,
    e: Expr,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases e, 3nat,
{
    |i: int, g: Fate<Seq<Record>>|
        exists|v: Fate<Value>|
            converted(
                on_row(q, t, rows[i]),
                value(on_row(q, t, rows[i]), e),
                type_of(on_row(q, t, rows[i]), e),
                Type::Str,
            )(v) && #[trigger] parses(q, t, p, rows[i], v, g)
}

/// What `parse` makes of rows, row by row.
pub(in crate::kql) open spec fn parse_rows(q: Asked, t: Tabled, p: Parse, e: Expr) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases e, 4nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), parse_at(q, t, p, e, rows))
}

/// Whether the pieces of a pattern are all read.
pub(in crate::kql) open spec fn all_read(parts: Seq<Piece>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> !((#[trigger] parts[i]) is Unread)
}

/// "`parse`" and "`parse-where`": each row with the columns its text's match
/// gives; the text is the value as a `string`.
pub(in crate::kql) open spec fn parsed(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    match s.is {
        Does::Parse(p) => match p.of {
            Some(e) => {
                let columns = piece_columns(before.columns, p.parts@, p.parts@.len());
                if p.regex || !all_read(p.parts@) {
                    Tabled {
                        columns,
                        may: then(before.may, |rows: Seq<Record>| boxed_each(q, "parse"@, rows)),
                        ..before
                    }
                } else {
                    Tabled { columns, may: then(before.may, parse_rows(q, before, p, e)), ..before }
                }
            },
            // Kusto refuses `parse` without what it reads.
            None => refused_table(before),
        },
        _ => before,
    }
}

} // verus!
