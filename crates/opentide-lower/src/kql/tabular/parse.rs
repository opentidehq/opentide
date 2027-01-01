//! `parse` and `parse-kv`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::kql::captured::{
    Steps, are_steps, hidden, is_made_in_steps, is_parsed, is_simple, lemma_are_apart,
    lemma_column_told, lemma_no_steps, lemma_parsed, lemma_set_more, sets_taken, tells_column,
    walks_parse,
};
use crate::kql::convert;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::shapes::set_columns;
use crate::kql::parse::Written;
#[cfg(verus_keep_ghost)]
use crate::kql::parse::names_texts;
#[cfg(verus_keep_ghost)]
use crate::kql::patterned::{all_plain, lemma_again, lemma_few_names, named, tests_fit};
use crate::kql::scalar::Row;
use crate::kql::tree::{Expr, Parse, Piece};
use crate::kql::types::{Table, Type};
use crate::kql::{Kql, Why};
use crate::words::{BoxRows, Case, Depends, Dialect, OnFailure, Repeats, Span, Truth};
use opentide_core::ByteSpan;

/// The column that says of each row whether its text has a match.
#[verus_spec(r =>
    ensures
        r@ == hidden(),
)]
const fn mark() -> &'static str {
    "parse::fits"
}

/// Whether no name is there twice: of two captures of one name Kusto makes two columns, which
/// no row of a module has.
#[verus_spec(r =>
    ensures
        r == forall|a: int, b: int| 0 <= a < b < columns@.len() ==> (#[trigger] columns@[a]).0@ != (#[trigger] columns@[b]).0@,
)]
fn are_apart(columns: &[(String, Type)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] columns@[a]).0@ != (#[trigger] columns@[b]).0@,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < columns@.len(),
                forall|a: int| 0 <= a < j ==> (#[trigger] columns@[a]).0@ != columns@[i as int].0@,
            decreases i - j,
        ))]
        while j < i {
            if columns[j].0.as_str() == columns[i].0.as_str() {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Whether each is a text.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < columns@.len() ==> (#[trigger] columns@[i]).1 == Type::Str,
)]
fn are_texts(columns: &[(String, Type)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] columns@[j]).1 == Type::Str,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if !columns[i].1.is(Type::Str) {
            return false;
        }
        i += 1;
    }
    true
}

/// A column that is a text: what its group takes, `""` where nothing matches.
#[verus_spec(r =>
    ensures
        forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && parts.len() > 0 && all_plain(parts) && n > 0
            ==> tells_column(parts, n - 1, *text, r),
)]
fn taken(of: &Written, n: i64, text: &Term) -> Term {
    let once = text.again();
    proof! { lemma_again(once, *text); }
    let got = crate::kql::parse::group(of, n, once);
    let fits = Predicate::truth(Term::field(mark(), None));
    let none = Term::text("");
    proof_decl! { let ghost (was, says, other) = (got, fits, none); }
    let cases = vec![(fits, got)];
    proof! { assert(cases@ =~= seq![(says, was)]); }
    let r = Term::choose(cases, Some(none));
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::empty());
        assert forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && parts.len() > 0 && all_plain(parts) && n > 0
            implies tells_column(parts, n - 1, *text, r) by {
            lemma_column_told(r, says, was, other, parts, n - 1, *text);
        }
    }
    r
}

/// The columns, where each is a text.
#[verus_spec(r =>
    ensures
        forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && 0 < parts.len() < i64::MAX && all_plain(parts)
            && names_texts(of.columns@, parts) ==> sets_taken(r@, parts, *text, named(parts).len() as int),
)]
#[expect(
    clippy::implicit_saturating_add,
    reason = "vstd does not say what `saturating_add` gives"
)]
fn texts(of: &Written, text: &Term) -> Vec<(String, Term)> {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    let mut n: i64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.columns@.len(),
            0 <= n,
            n == i || n == i64::MAX && i >= i64::MAX,
            forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && 0 < parts.len() < i64::MAX && all_plain(parts)
                && names_texts(of.columns@, parts) ==> sets_taken(set@, parts, *text, i as int),
        decreases of.columns@.len() - i,
    ))]
    while i < of.columns.len() {
        if n < i64::MAX {
            n += 1;
        }
        proof_decl! { let ghost before = set@; }
        let made = taken(of, n, text);
        set.push((of.columns[i].0.clone(), made));
        proof! {
            assert(set@.drop_last() =~= before);
            assert forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && 0 < parts.len() < i64::MAX && all_plain(parts)
                && names_texts(of.columns@, parts) implies sets_taken(set@, parts, *text, i as int + 1) by {
                lemma_few_names(parts);
                lemma_set_more(before, set@, of.columns@, parts, *text, i as int);
            }
        }
        i += 1;
    }
    set
}

/// The test of a text.
#[verus_spec(r =>
    ensures
        forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && parts.len() > 0 && all_plain(parts)
            ==> tests_fit(parts, *text, r),
)]
fn tested(of: &Written, text: &Term) -> Predicate {
    let once = text.again();
    proof! { lemma_again(once, *text); }
    crate::kql::parse::matches(of, once)
}

/// A column of a typed `parse`, and what stands behind it.
struct Scanned {
    name: String,
    ty: Type,
    /// Whether its value is scanned where it stands, and not first cut out by the texts.
    in_place: bool,
    /// Whether what follows may be a part of its value, so that no match is certain.
    open: bool,
}

impl Scanned {
    /// The shape of a certain value and of all that reads, for the types whose text
    /// `parse` reads by a grammar of its own. Asked of Kusto on 2027-01-01.
    fn shapes(&self, relaxed: bool) -> Option<(&'static str, &'static str)> {
        const WHOLE: &str = r"^(?:[-+]?[0-9]+|0[xX][0-9a-fA-F]+)$";
        match self.ty {
            Type::Long => Some((r"^[-+]?[0-9]{1,18}$", WHOLE)),
            Type::Int => Some((r"^[-+]?[0-9]{1,9}$", WHOLE)),
            Type::Real => Some((
                r"^[-+]?([0-9]{1,15}|[0-9]{0,15}\.[0-9]{1,15})([eE]([-+][0-9]{1,2}|[0-9]{2}))?$",
                r"^(?:[-+]?(?:(?:[0-9]*\.)?[0-9]+(?:[eE][-+0-9][0-9]+)?|[Ii][Nn][Ff]|[Nn][Aa][Nn])|0[xX][0-9a-fA-F]+)$",
            )),
            Type::Bool => Some((
                r"^(?:[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?[0-9]{1,18})$",
                r"^(?:[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?[0-9]+|0[xX][0-9a-fA-F]+)$",
            )),
            // In braces it is read before some texts and not before others, and a
            // relaxed one with them was not read at all: a box.
            Type::Guid => Some((
                r"^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$",
                if relaxed { r"[0-9a-fA-F]{8}" } else { "^$" },
            )),
            Type::Str | Type::Time | Type::Span | Type::Dyn | Type::Unknown => None,
        }
    }
}

/// All that Kusto could read as a value of a type where it stands: deliberately more than
/// it reads (`0x` alone, `1e`, more digits than fit), so that a plain capture is Kusto's.
fn token(ty: Type) -> &'static str {
    match ty {
        Type::Int | Type::Long => r"[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)",
        Type::Real => {
            r"[-+]?(?:0[xX][0-9a-fA-F]*|(?:[0-9]*\.)?[0-9]+(?:[eE][-+]?[0-9]*)?|[Ii][Nn][Ff]|[Nn][Aa][Nn])"
        }
        Type::Bool => r"[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)",
        // A guid is the whole run, and gives none of it back.
        Type::Guid => r"\{?[-0-9A-Fa-f]{32,}\}?",
        Type::Str | Type::Time | Type::Span | Type::Dyn | Type::Unknown => "",
    }
}

/// The pattern of a `parse` with typed columns, which is not `kind=regex`, and what each
/// of its groups is. Asked of Kusto on 2027-01-01 (`tests/cases/kql.json`):
/// - a value is read past white space, but a guid is not; the white space behind it is
///   passed over only until the text that follows is there (`n= 5  ` is no `x:long " "`);
/// - before a text that starts with a letter, a digit or one of `+ - . { } _`, the
///   scanner may run on into that text and gives back in an order of its own: no match
///   is certain;
/// - `kind=relaxed` cuts a value out by the texts, past white space, and reads it; one
///   that a `*` follows it scans as the others do.
// unproved(pending #5243): as `typed_columns`
fn scanning(written: &Written, parts: &[Piece], relaxed: bool) -> (Written, Vec<Scanned>) {
    let mut text = String::from("(?s)^");
    let mut columns = Vec::new();
    let mut stops = false;
    for (n, part) in parts.iter().enumerate() {
        match part {
            Piece::Skip => {
                stops = true;
                text.push_str(".*?");
            }
            Piece::Text(of) => {
                if n == 0 {
                    text.push_str(".*?");
                }
                crate::kql::parse::escape(of, &mut text);
            }
            Piece::Column(name, ty, _) => {
                stops = false;
                let ty = *ty;
                let star = matches!(parts.get(n + 1), Some(Piece::Skip));
                // The texts that follow count as one.
                let next: String = parts[n + 1..]
                    .iter()
                    .skip(usize::from(star))
                    .map_while(|part| match part {
                        Piece::Text(next) => Some(next.as_str()),
                        _ => None,
                    })
                    .collect();
                let space = !star && next.starts_with(char::is_whitespace);
                let blank = space && next.trim_start().is_empty();
                let in_place = !matches!(ty, Type::Str | Type::Time) && (!relaxed || star);
                let value = next.starts_with(|c: char| c.is_alphanumeric() || "+-.{}_".contains(c));
                // Blank texts but one space were not asked.
                let open = ty != Type::Str && (blank && next != " " || !relaxed && value);
                if in_place {
                    // Before one space, only other white space is passed over.
                    // A guid at the end of the text has none behind it.
                    let behind = if ty == Type::Guid && !star && next.is_empty() {
                        ""
                    } else if next == " " && !star {
                        r"[^\S ]*?"
                    } else {
                        r"\s*?"
                    };
                    let before = if ty == Type::Guid { "" } else { r"\s*" };
                    // A relaxed value that is not there leaves the first match where it is.
                    let may = if relaxed { "?" } else { "" };
                    let token = token(ty);
                    text.push_str(&format!("{before}((?:{token}){may}){behind}"));
                } else if ty == Type::Time && !relaxed {
                    text.push_str(r"\s*([-0-9T:./ Z+]+?)");
                } else if let Some(group) = crate::kql::parse::group_behind(parts, n + 1) {
                    // Cut out by the texts, a value follows the conditions of a string.
                    text.push_str(group);
                } else {
                    text.push_str("(.*?)");
                }
                columns.push(Scanned {
                    name: name.clone(),
                    ty,
                    in_place,
                    open,
                });
            }
            Piece::Unread => {}
        }
    }
    if !stops {
        text.push('$');
    }
    let scanned = Written {
        text,
        case: written.case,
        columns: written.columns.clone(),
    };
    (scanned, columns)
}

/// What a match has to hold to be Kusto's; `None` where every match is.
// unproved(pending #5243): as `typed_columns`
fn certain(columns: &[Scanned], captures: &[Term]) -> Option<Predicate> {
    if columns.iter().any(|column| column.open) {
        return Some(Predicate::literal(Truth::False));
    }
    let plain: Vec<Predicate> = columns
        .iter()
        .zip(captures)
        .filter_map(|(column, got)| {
            if !column.in_place {
                return None;
            }
            let shape = column.shapes(false)?.0;
            Some(shaped(got.again(), shape))
        })
        .collect();
    (!plain.is_empty()).then(|| Predicate::all(plain))
}

/// Whether a text has a shape.
fn shaped(text: Term, shape: &str) -> Predicate {
    let op = Op::Regex(Choice::of(Case::Exact), Dialect::Kusto, "", Span::Part);
    Predicate::test(text, op, vec![Term::text(shape)], Truth::False)
}

/// Whether the row of a `parse` has a match.
fn marked() -> Predicate {
    Predicate::truth(Term::field(mark(), None))
}

/// What is not certain of a row: whether it has a match, or what one of its columns gets.
fn boxed(stage: &Parse, written: &Written, text: &Term, column: Option<&str>) -> Term {
    let name = if stage.only { "parse-where" } else { "parse" };
    let mut args = vec![
        Argument::Of(Term::text(&written.text)),
        Argument::Of(text.again()),
    ];
    args.extend(column.map(|column| Argument::Of(Term::text(column))));
    let mut of = Boxed::new(name, Why::Unsupported, args);
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    Term::boxed(of)
}

/// The rows with those columns: the test of a row, worked out once for all of them, the rows
/// that have a match where only those are wanted, and the columns in its place.
#[verus_spec(r =>
    ensures
        is_made_in_steps(table.plan.formal(), r.plan.formal(), only, fits, set@),
        known(r.columns@) == set_columns(known(table.columns@), known(columns@), columns@.len()),
        r.open == table.open,
        r.order == table.order,
        table.copies.keeps_none() ==> r.copies.keeps_none(),
        r.split == table.split,
)]
fn with_columns(
    table: Table,
    only: bool,
    fits: Predicate,
    set: Vec<(String, Term)>,
    columns: &[(String, Type)],
) -> Table {
    let one = vec![(mark().to_owned(), Term::bool(fits))];
    let gone = vec![mark().to_owned()];
    proof_decl! { let ghost (from, sets, ones, drop) = (table.plan.formal(), set@, one@, gone@); }
    let first = table.plan.map(one);
    proof_decl! { let ghost a = first.formal(); }
    let mid = if only {
        first.filter(Predicate::truth(Term::field(mark(), None)))
    } else {
        first
    };
    proof_decl! { let ghost b = mid.formal(); }
    let plan = mid.replace(set, gone);
    proof! {
        assert(are_steps(from, plan.formal(), only, fits, sets, Steps { first: a, one: ones, mid: b, drop }));
    }
    let mut table = Table { plan, ..table };
    let mut i = 0;
    proof_decl! { let ghost was = table; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            known(table.columns@) == set_columns(known(was.columns@), known(columns@), i as nat),
            table == (Table { columns: table.columns, copies: table.copies, ..was }),
            was.copies.keeps_none() ==> table.copies.keeps_none(),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        table.set(&columns[i].0, columns[i].1);
        i += 1;
    }
    table
}

#[verus_verify]
impl Kql<'_> {
    /// `parse`: one pattern over the whole text, whose groups are the columns.
    /// Where it does not match, or a value is not of its type, every column is
    /// empty.
    #[verus_spec(r =>
        ensures
            walks_parse(*old(self), table, *final(self), r, *of),
    )]
    pub(super) fn parsed(&mut self, table: Table, of: &Parse, at: ByteSpan) -> Table {
        proof_decl! { let ghost (k, from) = (*self, table); }
        let written = crate::kql::parse::pattern(&of.parts, of.regex, &of.flags);
        #[expect(
            clippy::collapsible_if,
            reason = "Verus has no `let` in a longer condition"
        )]
        if let (Some(column), Some(written)) = (&of.of, &written) {
            if are_apart(&written.columns) {
                return self.parsed_by(table, of, column, written);
            }
        }
        let r = self.unparsed(table, of, at);
        proof! {
            if of.of is Some && is_simple(*of) {
                assert(written->Some_0.is_of(of.parts@));
                lemma_are_apart(written->Some_0.columns@, of.parts@);
            }
            lemma_no_steps(k, from, *self, r, *of);
        }
        r
    }

    /// The same by a pattern that is written.
    #[verus_spec(r =>
        requires
            of.of == Some(*column),
            is_simple(*of) ==> written.is_of(of.parts@) && names_texts(written.columns@, of.parts@),
        ensures
            walks_parse(*old(self), table, *final(self), r, *of),
    )]
    fn parsed_by(&mut self, table: Table, of: &Parse, column: &Expr, written: &Written) -> Table {
        proof_decl! { let ghost (k, from) = (*self, table); }
        let mut row = Row::of(&table);
        proof_decl! { let ghost row0 = row; }
        let made = self.term(column, &mut row);
        proof_decl! { let ghost (row1, was) = (row, made); }
        let (term, ty) = made;
        let text = self.converted(term, ty, Type::Str);
        let (fits, set) = self.columns_of(written, &text, of);
        proof_decl! { let ghost (test, sets) = (fits, set@); }
        let r = with_columns(table, of.only, fits, set, &written.columns);
        proof! {
            lemma_parsed(k, from, row0, *self, row1, *of, *column, was, text, test, sets, written.columns@, r);
        }
        r
    }

    /// The test of a text, and the columns that it gives.
    #[verus_spec(r =>
        ensures
            forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && 0 < parts.len() < i64::MAX && all_plain(parts)
                && names_texts(of.columns@, parts) ==> tests_fit(parts, *text, r.0) && sets_taken(r.1@, parts, *text, named(parts).len() as int),
    )]
    fn columns_of(
        &self,
        of: &Written,
        text: &Term,
        stage: &Parse,
    ) -> (Predicate, Vec<(String, Term)>) {
        let fits = tested(of, text);
        if are_texts(&of.columns) {
            (fits, texts(of, text))
        } else {
            self.typed_columns(of, text, fits, stage)
        }
    }

    /// The columns where some are not a text, by a pattern of their own (`scanning`). A
    /// row is certain where its first match has only plain captures and nothing behind a
    /// value can belong to it; any other row that has a match is a box, never a guess.
    /// `kind=relaxed` takes the first match of the texts, where a value that `parse` does
    /// not read is null, but scans a value that a `*` follows.
    // unproved(pending #5243): what Kusto reads as a number or a time in a capture
    #[verus_verify(external_body)]
    fn typed_columns(
        &self,
        written: &Written,
        text: &Term,
        fits: Predicate,
        stage: &Parse,
    ) -> (Predicate, Vec<(String, Term)>) {
        if stage.regex {
            return self.regex_columns(written, text, fits);
        }
        let (scanned, columns) = scanning(written, &stage.parts, stage.relaxed);
        let captures: Vec<Term> = (1..)
            .zip(&columns)
            .map(|(n, _)| crate::kql::parse::group(&scanned, n, text.again()))
            .collect();
        let matched = tested(&scanned, text);
        let sure = certain(&columns, &captures);
        // A `choose`, so that a row that is certain either way asks nothing of the box.
        let fits = match &sure {
            Some(sure) => {
                let cases = vec![
                    (
                        Predicate::all(vec![matched.again(), sure.again()]),
                        Term::bool(Predicate::literal(Truth::True)),
                    ),
                    (matched, boxed(stage, &scanned, text, None)),
                ];
                let none = Term::bool(Predicate::literal(Truth::False));
                Predicate::truth(Term::choose(cases, Some(none)))
            }
            None => matched,
        };
        let mut whole = vec![fits];
        let mut set = Vec::new();
        for (column, got) in columns.iter().zip(captures) {
            let (name, ty) = (&column.name, column.ty);
            let row = || match &sure {
                Some(sure) => Predicate::all(vec![marked(), sure.again()]),
                None => marked(),
            };
            let mut cases = Vec::new();
            match (ty, column.shapes(stage.relaxed)) {
                (Type::Str, _) => cases.push((row(), got)),
                (_, Some((plain, read))) if stage.relaxed && !column.in_place => {
                    // A guid with white space before it is not read.
                    let token = if ty == Type::Guid {
                        got
                    } else {
                        let trimmed = r"(?s)^\s*(.*?)\s*$";
                        crate::kql::texts::captured_by(trimmed, Case::Exact, 1, got)
                    };
                    let known = Predicate::all(vec![row(), shaped(token.again(), plain)]);
                    let other = Predicate::all(vec![row(), shaped(token.again(), read)]);
                    cases.push((known, self.read_as(token, ty)));
                    cases.push((other, boxed(stage, &scanned, text, Some(name))));
                }
                (Type::Time, _) => {
                    let value = self.read_as(Term::call("trim", vec![got]), ty);
                    if !stage.relaxed {
                        whole.push(Predicate::present(value.again()));
                    }
                    cases.push((row(), value));
                }
                _ => cases.push((row(), self.read_as(got, ty))),
            }
            if sure.is_some() {
                // Only where the row is not certain: a value that does not read stays null.
                let other = match &sure {
                    Some(sure) => Predicate::all(vec![marked(), Predicate::not(sure.again())]),
                    None => marked(),
                };
                cases.push((other, boxed(stage, &scanned, text, Some(name))));
            }
            let none = (ty == Type::Str).then(|| Term::text(""));
            set.push((name.clone(), Term::choose(cases, none)));
        }
        let fits = if whole.len() == 1 {
            whole.remove(0)
        } else {
            Predicate::all(whole)
        };
        (fits, set)
    }

    /// The columns of `kind=regex`: where a value is not of its type, the row has no match.
    // unproved(pending #5243): as `typed_columns`
    #[verus_verify(external_body)]
    fn regex_columns(
        &self,
        written: &Written,
        text: &Term,
        fits: Predicate,
    ) -> (Predicate, Vec<(String, Term)>) {
        let mut whole = vec![fits];
        let mut set = Vec::new();
        for (n, (name, ty)) in (1..).zip(&written.columns) {
            if *ty == Type::Str {
                set.push((name.clone(), taken(written, n, text)));
                continue;
            }
            let got = crate::kql::parse::group(written, n, text.again());
            let value = self.read_as(Term::call("trim", vec![got]), *ty);
            whole.push(Predicate::present(value.again()));
            set.push((name.clone(), Term::choose(vec![(marked(), value)], None)));
        }
        (Predicate::all(whole), set)
    }

    /// A captured text as a column of a type.
    // unproved(pending #5243): as `typed_columns`
    #[verus_verify(external_body)]
    fn read_as(&self, got: Term, ty: Type) -> Term {
        convert::converted(self.s.followed(), got, Type::Str, ty)
    }

    /// The rows of a `parse` whose pattern nobody can write, or that has a name twice.
    // unproved(pending #5243): a box of a whole stage
    #[verus_verify(external_body)]
    fn unparsed(&mut self, table: Table, of: &Parse, at: ByteSpan) -> Table {
        let name = if of.only { "parse-where" } else { "parse" };
        let mut table = self.unlowered(name, at, table, BoxRows::Each);
        for part in &of.parts {
            if let Piece::Column(name, _, ty) = part {
                table.set(name, *ty);
            }
        }
        self.never_missing(table)
    }
}

#[cfg(test)]
mod tests {
    use super::{are_apart, are_texts};
    use crate::kql::types::Type;
    use crate::kql::{Dialect, lower};

    fn module(stage: &str) -> String {
        let query = format!("datatable(s:string)['a=1,b=2'] | {stage}");
        lower(&query, Dialect::Sentinel).unwrap().module.write()
    }

    #[test]
    fn columns_are_apart_by_name_and_texts_by_type() {
        let of = |all: &[(&str, Type)]| -> Vec<(String, Type)> {
            all.iter()
                .map(|(name, ty)| ((*name).to_owned(), *ty))
                .collect()
        };
        let (s, n) = (Type::Str, Type::Long);
        assert!(are_apart(&[]) && are_apart(&of(&[("a", s), ("A", s), ("b", s)])));
        assert!(!are_apart(&of(&[("a", s), ("b", s), ("a", n)])));
        assert!(are_texts(&[]) && are_texts(&of(&[("a", s), ("b", s)])));
        assert!(!are_texts(&of(&[("a", s), ("b", n)])));
    }

    /// A value that is not of its type empties every column of the row, but for a relaxed one.
    #[test]
    fn a_typed_column_is_a_part_of_the_test_unless_it_is_relaxed() {
        let strict = module("parse s with 'a=' a:long ',b=' b");
        let relaxed = module("parse kind=relaxed s with 'a=' a:long ',b=' b");
        let only = module("parse-where s with 'a=' a:long ',b=' b");
        // The test of a strict row reads the type's group, that of a relaxed one the texts alone.
        assert!(
            strict.contains("0[xX]") && !relaxed.contains("[xX][0-9a-fA-F]*"),
            "{strict}\n{relaxed}"
        );
        assert!(
            relaxed.contains(r"(?s)^.*?a\\=(.*?)\\,b\\=(.*?)$"),
            "{relaxed}"
        );
        assert!(!strict.contains("\"node\":\"filter\"") && only.contains("\"node\":\"filter\""));
    }

    /// What is not plain is a box, and one of the stage's name; `kind=regex` has none.
    #[test]
    fn a_value_that_is_not_plain_is_a_box_of_the_row() {
        for (stage, name) in [
            ("parse s with 'a=' a:long ',b=' b", "parse"),
            ("parse-where s with 'a=' a:guid ',b=' b", "parse-where"),
            ("parse kind=relaxed s with 'a=' a:real ',b=' b", "parse"),
        ] {
            let written = module(stage);
            assert!(
                written.contains(&format!("\"box\":\"{name}\"")),
                "{written}"
            );
        }
        for stage in [
            "parse s with 'a=' a ',b=' b",
            "parse kind=relaxed s with 'a=' a ',b=' b",
            "parse kind=regex s with 'a=' a:long ',b=' b",
        ] {
            let written = module(stage);
            assert!(!written.contains("\"box\":\"parse"), "{written}");
        }
    }

    /// What stands behind a value says what its group gives back and whether a match is certain.
    #[test]
    fn the_text_behind_a_value_shapes_its_group() {
        let spaced = module("parse s with 'a=' a:long ' ' b");
        assert!(spaced.contains(r"[^\\S ]*?"), "{spaced}");
        let guid = module("parse s with 'a=' a:guid ';' b");
        assert!(guid.contains(r"a\\=((?:"), "{guid}");
        let last = module("parse s with 'a=' a:guid");
        assert!(last.contains(r",}\\}?))$"), "{last}");
        // Where what follows may be a part of the value, no capture is tried for its shape.
        let tried = |stage: &str| module(stage).contains("[-+]?[0-9]{1,18}");
        assert!(tried("parse s with 'a=' a:long ';' b"));
        assert!(!tried("parse s with 'a=' a:long 'ms' b"));
        assert!(!tried("parse s with 'a=' a:long '5' b"));
    }

    #[test]
    fn a_name_that_is_there_twice_leaves_a_box_of_the_stage() {
        for (stage, name) in [
            ("parse s with 'a=' a ',b=' a", "parse"),
            ("parse-where s with 'a=' a ',b=' a", "parse-where"),
            ("parse s with 'a=' a:timespan", "parse"),
        ] {
            let written = module(stage);
            assert!(
                written.contains(&format!("\"box\":\"{name}\"")),
                "{written}"
            );
        }
    }
}
