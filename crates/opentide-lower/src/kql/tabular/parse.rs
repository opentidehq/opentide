//! `parse` and `parse-kv`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
use crate::kql::Kql;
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
use crate::words::BoxRows;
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
        let (fits, set) = self.columns_of(written, &text, of.relaxed);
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
        relaxed: bool,
    ) -> (Predicate, Vec<(String, Term)>) {
        let fits = tested(of, text);
        if are_texts(&of.columns) {
            (fits, texts(of, text))
        } else {
            self.typed_columns(of, text, fits, relaxed)
        }
    }

    /// The columns where some are not a text: each is its text as its type, empty where the
    /// text is none of that type; then no column is set, but where the pattern is relaxed.
    // unproved(pending #5243): what Kusto reads as a number or a time in a capture
    #[verus_verify(external_body)]
    fn typed_columns(
        &self,
        written: &Written,
        text: &Term,
        fits: Predicate,
        relaxed: bool,
    ) -> (Predicate, Vec<(String, Term)>) {
        let mut whole = vec![fits];
        let mut set = Vec::new();
        for (n, (name, ty)) in written.columns.iter().enumerate() {
            let group = i64::try_from(n + 1).unwrap_or(i64::MAX);
            if *ty == Type::Str {
                set.push((name.clone(), taken(written, group, text)));
                continue;
            }
            let of = crate::kql::parse::group(written, group, text.again());
            let value = convert::converted(
                self.s.followed(),
                Term::call("trim", vec![of]),
                Type::Str,
                *ty,
            );
            if !relaxed {
                whole.push(Predicate::present(value.again()));
            }
            let when = Predicate::truth(Term::field(mark(), None));
            set.push((name.clone(), Term::choose(vec![(when, value)], None)));
        }
        let fits = if whole.len() == 1 {
            whole.remove(0)
        } else {
            Predicate::all(whole)
        };
        (fits, set)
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
        // What the test of a row reads stands before the columns are set.
        let test = |of: &str| {
            of.split("\"set\":[[\"a\"")
                .next()
                .unwrap()
                .contains("\"trim\"")
        };
        assert!(test(&strict) && !test(&relaxed), "{strict}\n{relaxed}");
        assert!(!strict.contains("\"node\":\"filter\"") && only.contains("\"node\":\"filter\""));
        assert!(!strict.contains("\"box\":\"parse\""), "{strict}");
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
