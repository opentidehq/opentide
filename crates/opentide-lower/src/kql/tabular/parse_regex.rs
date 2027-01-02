//! `parse kind=regex`: the regular expression that Kusto makes of the stage.
//!
//! Kusto writes one expression and takes its first match, and its query plan prints both the
//! expression and the group of each column (`.show queryplan`, `regex_pattern` and
//! `matching_groups`). Asked of the emulator 1.0.9861 on 2027-01-01:
//! - the flags stand in front, as `(?Us)`;
//! - a text is put in as it is written, in no group of its own: `"a|z" x` is `a|z(.*)`;
//! - `*` is `.*?`, and a `string` column is `(.*)`, as long as can be unless the flag `U` is
//!   there; neither takes a line break without the flag `s`;
//! - a column of another type has white space on both sides, and a group of its type;
//! - the match may begin and end anywhere;
//! - a value of a column of another type that is not of its type (an `int` of ten nines), or
//!   whose group takes no part in the match, leaves the row without a match: Kusto looks for
//!   no other. A `string` column whose group takes no part is `""`, and the row stays.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use super::parse::{are_apart, marked, tested, with_columns};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_called, lemma_calls};
use crate::exabeam::glyphs::characters;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::captured::regex::{lemma_regex_walks, test_says, walks_regex};
#[cfg(verus_keep_ghost)]
use crate::kql::captured::{
    all_apart, lemma_are_apart, lemma_regex_parsed, walks_parse, written_regex,
};
#[cfg(verus_keep_ghost)]
use crate::kql::captured::{has_mark, hidden, lemma_mark_read};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::Asked;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::parsed::regex_covered;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::parsed::{
    regex_case, regex_count, regex_flags, regex_front, regex_group, regex_of, regex_other,
    regex_part, regex_parts, text_groups,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::parsed::{trimmed_back, trimmed_front};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::texts::text_of as meant;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::values::{as_written, asks, converted, mapped};
#[cfg(verus_keep_ghost)]
use crate::kql::own::constant_in;
#[cfg(verus_keep_ghost)]
use crate::kql::parse::names_texts;
use crate::kql::parse::{Written, group};
#[cfg(verus_keep_ghost)]
use crate::kql::patterned::{fate, lemma_again, truth};
#[cfg(verus_keep_ghost)]
use crate::kql::patterned::{lemma_last_piece, named};
#[cfg(verus_keep_ghost)]
use crate::kql::rows::lemma_call_is_no_constant;
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::texts::first_group;
use crate::kql::texts::groups;
#[cfg(verus_keep_ghost)]
use crate::kql::texts::groups_counted;
#[cfg(verus_keep_ghost)]
use crate::kql::texts::reads::{lemma_comes_through, lemma_text_worth, texts};
use crate::kql::tree::{Expr, Parse, Piece};
use crate::kql::types::{Table, Type};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, cases_say, each, each_says, says, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, may_be};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{lemma_choose_worth_any, lemma_wider_worth_any};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, called, chooses, chosen, comes, drawn, found, in_order, just, lemma_present_may,
    of_each, worth_any,
};
use crate::words::Case;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    call, function, some_list, some_missing, trimmed_end, trimmed_start,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means_as;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextSide;

/// The expression of some parts, and the number of each column's group; `None` for one that
/// Kusto refuses or that is not read.
#[verus_spec(r =>
    ensures
        regex_covered(parts@, flags@) && parts@.len() < 0x1_0000_0000 && (forall|i: int|
            0 <= i < parts@.len() ==> (#[trigger] parts@[i] matches Piece::Text(t) ==> groups_counted(
                t@,
            ) matches Some(many) && many < 0x8000_0000)) ==> r is Some,
        r matches Some(made) ==> {
            &&& made.0.text@ == regex_of(parts@, flags@)
            &&& made.0.case == regex_case(flags@)
            &&& names_texts(made.0.columns@, parts@)
            &&& regex_flags(flags@)
            &&& forall|i: int|
                0 <= i < parts@.len() ==> match #[trigger] parts@[i] {
                    Piece::Skip => true,
                    Piece::Text(t) => text_groups(t@) is Some,
                    Piece::Column(_, ty, _) => regex_group(ty) is Some,
                    Piece::Unread => false,
                }
            &&& made.1@.len() == made.0.columns@.len()
            &&& forall|i: int|
                0 <= i < parts@.len() && #[trigger] parts@[i] is Column ==> made.1@[named(
                    parts@.take(i),
                ).len() as int] == regex_count(parts@, i as nat) + 1
        },
)]
#[expect(
    clippy::too_many_lines,
    reason = "the two loops and their invariants stand together"
)]
#[expect(clippy::cast_possible_wrap, reason = "the count is bounded above it")]
fn pattern(parts: &[Piece], flags: &str) -> Option<(Written, Vec<i64>)> {
    // Kusto takes the flags of Rust's `regex`, and no `-`.
    let marks = characters(flags);
    let mut folds = false;
    let mut others = String::new();
    let mut any = false;
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(flags@.take(0) =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= marks@.len(),
            marks@ == flags@,
            folds == flags@.take(i as int).contains('i'),
            others@ == flags@.take(i as int).filter(regex_other()),
            any == (others@.len() > 0),
            forall|j: int| 0 <= j < i ==> "imsUuxR"@.contains(#[trigger] flags@[j]),
        decreases marks@.len() - i,
    ))]
    while i < marks.len() {
        let flag = marks[i];
        if !matches!(flag, 'i' | 'm' | 's' | 'U' | 'u' | 'x' | 'R') {
            proof! {
                reveal_strlit("imsUuxR");
                let all = "imsUuxR"@;
                assert(all =~= seq!['i', 'm', 's', 'U', 'u', 'x', 'R']);
                assert(!all.contains(flags@[i as int]));
            }
            return None;
        }
        proof! {
            reveal_strlit("imsUuxR");
            let all = "imsUuxR"@;
            assert(all[0] == 'i' && all[1] == 'm' && all[2] == 's' && all[3] == 'U' && all[4] == 'u'
                && all[5] == 'x' && all[6] == 'R');
            assert(all.contains(flag));
            let (had, now) = (flags@.take(i as int), flags@.take(i + 1));
            assert(now =~= had.push(flag));
            assert(now.drop_last() =~= had);
            reveal(Seq::filter);
            assert(now.contains('i') == (had.contains('i') || flag == 'i')) by {
                if had.contains('i') {
                    let k = choose|k: int| 0 <= k < had.len() && had[k] == 'i';
                    assert(now[k] == 'i');
                }
                if flag == 'i' {
                    assert(now[i as int] == 'i');
                }
                if now.contains('i') && flag != 'i' {
                    let k = choose|k: int| 0 <= k < now.len() && now[k] == 'i';
                    assert(had[k] == 'i');
                }
            }
        }
        if flag == 'i' {
            folds = true;
        } else {
            others.push(flag);
            any = true;
        }
        i += 1;
    }
    proof! { assert(flags@.take(i as int) =~= flags@); }
    let case = if folds { Case::Simple } else { Case::Exact };
    let mut text = String::new();
    if any {
        text.push_str("(?");
        text.push_str(others.as_str());
        text.push(')');
        proof! {
            reveal_strlit(")");
            assert(text@ =~= "(?"@ + others@ + ")"@);
        }
    }
    proof! {
        assert(text@ =~= regex_front(flags@));
        assert(text@ =~= regex_front(flags@) + regex_parts(parts@, 0));
        assert(parts@.take(0) =~= Seq::<Piece>::empty());
    }
    let mut columns: Vec<(String, Type)> = Vec::new();
    let mut numbers = Vec::new();
    let mut number: i64 = 0;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            text@ == regex_front(flags@) + regex_parts(parts@, n as nat),
            number == regex_count(parts@, n as nat),
            regex_covered(parts@, flags@) && parts@.len() < 0x1_0000_0000 && (forall|i: int|
                0 <= i < parts@.len() ==> (#[trigger] parts@[i] matches Piece::Text(t) ==> groups_counted(
                    t@,
                ) matches Some(many) && many < 0x8000_0000)) ==> number <= n * 0x8000_0000,
            names_texts(columns@, parts@.take(n as int)),
            numbers@.len() == columns@.len(),
            forall|i: int|
                0 <= i < n ==> match #[trigger] parts@[i] {
                    Piece::Skip => true,
                    Piece::Text(t) => text_groups(t@) is Some,
                    Piece::Column(_, ty, _) => regex_group(ty) is Some,
                    Piece::Unread => false,
                },
            forall|i: int|
                0 <= i < n && #[trigger] parts@[i] is Column ==> named(parts@.take(i)).len() < numbers@.len()
                    && numbers@[named(parts@.take(i)).len() as int] == regex_count(parts@, i as nat) + 1,
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof_decl! { let ghost (had, before) = (text@, numbers@); }
        proof! { lemma_last_piece(parts@, n as int); }
        match &parts[n] {
            Piece::Skip => {
                text.push_str(".*?");
            }
            Piece::Text(of) => {
                // Kusto counts the groups of each text alone. One that is no expression
                // alone (`"(" x ")"`) has none there, and moves the others: a box.
                let many = groups(of.as_str())?;
                if many > 0x7fff_ffff {
                    // No text has so many: the sum of two stays in an `i64`.
                    return None;
                }
                number = number.checked_add(many as i64)?;
                text.push_str(of.as_str());
            }
            Piece::Column(name, ty, _) => {
                number = number.checked_add(1)?;
                text.push_str(group_of(*ty)?);
                columns.push((name.clone(), *ty));
                numbers.push(number);
            }
            Piece::Unread => return None,
        }
        proof! {
            assert(regex_parts(parts@, (n + 1) as nat) == regex_parts(parts@, n as nat) + regex_part(parts@[n as int]));
            assert(text@ =~= regex_front(flags@) + regex_parts(parts@, (n + 1) as nat));
            assert forall|i: int|
                0 <= i < n + 1 && #[trigger] parts@[i] is Column implies named(parts@.take(i)).len() < numbers@.len()
                    && numbers@[named(parts@.take(i)).len() as int] == regex_count(parts@, i as nat) + 1 by {
                if i < n {
                    assert(numbers@[named(parts@.take(i)).len() as int] == before[named(parts@.take(i)).len() as int]);
                }
            }
        }
        n += 1;
    }
    proof! { assert(parts@.take(n as int) =~= parts@); }
    let written = Written {
        text,
        case,
        columns,
    };
    Some((written, numbers))
}

/// A column of a type, as Kusto writes it, but for groups within its own, which hold nothing
/// here.
#[verus_spec(r =>
    ensures
        r is Some == regex_group(ty) is Some,
        r matches Some(g) ==> g@ == regex_group(ty)->0,
)]
const fn group_of(ty: Type) -> Option<&'static str> {
    match ty {
        Type::Str => Some("(.*)"),
        Type::Int | Type::Long => Some(r"\s*([-+]?\d+)\s*"),
        Type::Real => Some(r"\s*([-+]?\d+(?:\.\d+)?)\s*"),
        Type::Bool => Some(r"\s*((?i)true|false)\s*"),
        Type::Time => Some(r"\s*(.*)\s*"),
        Type::Guid => Some(
            r"\s*([[:xdigit:]]{8}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{12}|[[:xdigit:]]{32}|[\[\{](?:[[:xdigit:]]{8}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{12}|[[:xdigit:]]{32})[\]\}])\s*",
        ),
        Type::Span | Type::Dyn | Type::Unknown => None,
    }
}

#[verus_verify]
impl Kql<'_> {
    /// `parse kind=regex`, and a `parse` with flags that is not, which Kusto refuses.
    #[verus_spec(r =>
        requires
            of.regex || of.flags@.len() > 0,
        ensures
            walks_parse(*old(self), table, *final(self), r, *of),
        decreases *of, 6nat,
    )]
    pub(super) fn parsed_by_regex(&mut self, table: Table, of: &Parse, at: ByteSpan) -> Table {
        proof_decl! { let ghost (k, from) = (*self, table); }
        let made = if of.regex {
            pattern(&of.parts, &of.flags)
        } else {
            None
        };
        #[expect(
            clippy::collapsible_if,
            reason = "Verus has no `let` in a longer condition"
        )]
        if let (Some(column), Some((written, numbers))) = (&of.of, &made) {
            if are_apart(&written.columns) {
                let r = self.parsed_by_pattern(table, of, column, written, numbers);
                proof! { lemma_regex_parsed(k, from, *self, r, *of); }
                return r;
            }
        }
        let r = self.unparsed(table, of, at);
        proof! {
            if of.of is Some && of.regex && written_regex(*of) && regex_covered(of.parts@, of.flags@)
                && all_apart(named(of.parts@)) {
                lemma_are_apart(made->Some_0.0.columns@, of.parts@);
            }
            lemma_regex_parsed(k, from, *self, r, *of);
        }
        r
    }

    /// The same by an expression that is written.
    #[verus_spec(r =>
        requires
            of.of == Some(*column),
            names_texts(written.columns@, of.parts@),
            written.text@ == regex_of(of.parts@, of.flags@),
            written.case == regex_case(of.flags@),
            numbers@.len() == written.columns@.len(),
            forall|i: int|
                0 <= i < of.parts@.len() && #[trigger] of.parts@[i] is Column ==> numbers@[named(
                    of.parts@.take(i),
                ).len() as int] == regex_count(of.parts@, i as nat) + 1,
        ensures
            walks_regex(*old(self), table, *final(self), r, *of),
        decreases *of, 5nat,
    )]
    fn parsed_by_pattern(
        &mut self,
        table: Table,
        of: &Parse,
        column: &Expr,
        written: &Written,
        numbers: &[i64],
    ) -> Table {
        proof_decl! { let ghost (k, from) = (*self, table); }
        let mut row = Row::of(&table);
        proof_decl! { let ghost row0 = row; }
        proof! { assert(super::less::is_part(of.of->0, of.of)); }
        let made = self.term(column, &mut row);
        proof_decl! { let ghost (row1, was) = (row, made); }
        let (term, ty) = made;
        let text = self.converted(term, ty, Type::Str);
        let (fits, set) = self.regex_columns(written, numbers, &text);
        proof_decl! { let ghost (test, sets) = (fits, set@); }
        let r = with_columns(table, of.only, fits, set, &written.columns);
        proof! {
            lemma_regex_walks(k, from, row0, *self, row1, *of, *column, was, text, test, sets, written.columns@, r);
        }
        r
    }

    /// The test of a text, and the columns that it gives: each term and each part of the
    /// test at its own place. That one value stands at both places is not said, nor what
    /// the test of the expression itself comes to.
    #[verus_spec(r =>
        requires
            numbers@.len() == written.columns@.len(),
        ensures
            r.1@.len() == written.columns@.len(),
            forall|c: int| 0 <= c < written.columns@.len() ==> {
                &&& (#[trigger] r.1@[c]).0@ == written.columns@[c].0@
                &&& numbers@[c] >= 0 ==> gives_column(
                    self.s.follows().says().rows,
                    written.text@,
                    written.case,
                    numbers@[c] as nat,
                    written.columns@[c].1,
                    *text,
                    r.1@[c].1,
                )
            },
            exists|whole: Seq<Predicate>| #[trigger] tells_test(
                self.s.follows().says().rows,
                written.text@,
                written.case,
                written.columns@,
                numbers@,
                *text,
                r.0,
                whole,
            ),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the loop and its proof stand in the function"
    )]
    fn regex_columns(
        &self,
        written: &Written,
        numbers: &[i64],
        text: &Term,
    ) -> (Predicate, Vec<(String, Term)>) {
        let mut whole = vec![tested(written, text)];
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= written.columns@.len(),
                numbers@.len() == written.columns@.len(),
                set@.len() == i,
                whole@.len() > 0,
                test_says(written.text@, written.case, *text, whole@[0]),
                whole@.len() == 1 + typed_before(written.columns@, i as int),
                forall|c: int| 0 <= c < i ==> {
                    &&& (#[trigger] set@[c]).0@ == written.columns@[c].0@
                    &&& numbers@[c] >= 0 ==> gives_column(
                        self.s.follows().says().rows,
                        written.text@,
                        written.case,
                        numbers@[c] as nat,
                        written.columns@[c].1,
                        *text,
                        set@[c].1,
                    )
                },
                forall|c: int|
                    0 <= c < i && (#[trigger] written.columns@[c]).1 != Type::Str && numbers@[c] >= 0
                        ==> {
                        &&& 0 <= typed_before(written.columns@, c) < typed_before(written.columns@, i as int)
                        &&& has_value(
                            self.s.follows().says().rows,
                            written.text@,
                            written.case,
                            numbers@[c] as nat,
                            written.columns@[c].1,
                            *text,
                            whole@[1 + typed_before(written.columns@, c)],
                        )
                    },
            decreases written.columns@.len() - i,
        ))]
        while i < written.columns.len() {
            let n = numbers[i];
            let ty = written.columns[i].1;
            let name = written.columns[i].0.clone();
            proof_decl! {
                let ghost (before, held) = (set@, whole@);
                let ghost rows = self.s.follows().says().rows;
            }
            proof! { lemma_typed_more(written.columns@, i as int); }
            if ty.is(Type::Str) {
                let once = text.again();
                proof! { lemma_again(once, *text); }
                proof_decl! { let ghost copy = once; }
                let got = group(written, n, once);
                proof! {
                    if n >= 0 {
                        assert forall|w: World, at: Scope, s: Comes|
                            texts(s) && #[trigger] worth_any(w, *text, at, s)
                                implies worth_any(w, got, at, first_group(s, written.text@, written.case, n as nat)) by {
                            assert(worth_any(w, copy, at, s));
                        }
                    }
                }
                let mark = marked();
                let none = Term::text("");
                proof_decl! { let ghost (was, says_mark, other) = (got, mark, none); }
                let cases = vec![(mark, got)];
                proof! { assert(cases@ =~= seq![(says_mark, was)]); }
                let chosen = Term::choose(cases, Some(none));
                proof! {
                    reveal_strlit("");
                    assert(""@ =~= Seq::<char>::empty());
                    if n >= 0 {
                        lemma_gives_text(rows, chosen, says_mark, was, other, written.text@, written.case, n as nat, *text);
                    }
                }
                set.push((name, chosen));
            } else {
                let once = text.again();
                proof! { lemma_again(once, *text); }
                proof_decl! { let ghost copy = once; }
                let got = group(written, n, once);
                proof_decl! { let ghost was = got; }
                let given = vec![got];
                proof_decl! { let ghost args = given@; }
                let trimmed = Term::call("trim", given);
                proof_decl! { let ghost cut = trimmed; }
                proof! {
                    assert(args =~= seq![was]);
                    lemma_made_trim(cut, args);
                    lemma_call_is_no_constant(cut, "trim"@, each(args));
                }
                let value = self.read_as(trimmed, ty);
                let twice = value.again();
                proof! { lemma_again(twice, value); }
                let there = Predicate::present(twice);
                proof_decl! { let ghost (made, says_there) = (value, there); }
                let mark = marked();
                proof_decl! { let ghost says_mark = mark; }
                let cases = vec![(mark, value)];
                proof! { assert(cases@ =~= seq![(says_mark, made)]); }
                let chosen = Term::choose(cases, None);
                whole.push(there);
                proof! {
                    if n >= 0 {
                        assert forall|q: Asked, w: World, at: Scope, f: Fate<Value>|
                            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, *text, at, fate(f))
                                && (f matches Ok(v) ==> v is Str) && texts(first_group(fate(f), written.text@, written.case, n as nat))
                                implies worth_any(w, made, at, read_of(q, f, written.text@, written.case, n as nat, ty)) by {
                            assert(texts(fate(f)));
                            assert(worth_any(w, copy, at, fate(f)));
                            lemma_value_read(w, cut, was, at, f, written.text@, written.case, n as nat);
                            let may = trimmed_may(first_group(fate(f), written.text@, written.case, n as nat));
                            assert(worth_any(w, cut, at, may));
                            assert(worth_any(w, made, at, as_written(converted(q, may, Type::Str, ty), Type::Str, ty, constant_in(cut))));
                            assert(constant_in(cut) is None);
                        }
                        lemma_gives_typed(rows, chosen, says_mark, made, written.text@, written.case, n as nat, ty, *text);
                        lemma_has_value(rows, says_there, made, written.text@, written.case, n as nat, ty, *text);
                    }
                }
                set.push((name, chosen));
            }
            proof! {
                assert(set@.drop_last() =~= before);
                assert forall|c: int| 0 <= c < i implies set@[c] == #[trigger] before[c] by {}
                assert forall|c: int| 0 <= c < i && (#[trigger] written.columns@[c]).1 != Type::Str && numbers@[c] >= 0
                    implies whole@[1 + typed_before(written.columns@, c)] == held[1 + typed_before(written.columns@, c)] by {}
            }
            i += 1;
        }
        proof_decl! { let ghost parts = whole@; }
        let fits = if whole.len() == 1 {
            whole.remove(0)
        } else {
            Predicate::all(whole)
        };
        let made = (fits, set);
        // The witness has to be given for the pair that goes out.
        proof! {
            assert(all_hold(made.0, parts));
            assert(tells_test(
                self.s.follows().says().rows,
                written.text@,
                written.case,
                written.columns@,
                numbers@,
                *text,
                made.0,
                parts,
            ));
        }
        made
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Whether the test of a row is all of `whole`, in which each column of another type has
/// the part that says that its value is there.
pub(in crate::kql) open spec fn tells_test(
    rows: RowsSay,
    pattern: Text,
    case: Case,
    columns: Seq<(String, Type)>,
    numbers: Seq<i64>,
    text: Term,
    r: Predicate,
    whole: Seq<Predicate>,
) -> bool {
    &&& all_hold(r, whole)
    &&& test_says(pattern, case, text, whole[0])
    &&& whole.len() == 1 + typed_before(columns, columns.len() as int)
    &&& forall|c: int|
        0 <= c < columns.len() && (#[trigger] columns[c]).1 != Type::Str && numbers[c] >= 0
            ==> has_value(
            rows,
            pattern,
            case,
            numbers[c] as nat,
            columns[c].1,
            text,
            whole[1 + typed_before(columns, c)],
        )
}

/// Whether a predicate is all of some, the only one by itself.
pub(in crate::kql) open spec fn all_hold(r: Predicate, whole: Seq<Predicate>) -> bool {
    if whole.len() == 1 {
        r == whole[0]
    } else {
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::All(ps) && each_says(whole, ps))
    }
}

/// How many of the first `n` columns are no `string`.
pub(in crate::kql) open spec fn typed_before(columns: Seq<(String, Type)>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        typed_before(columns, n - 1) + if columns[n - 1].1 != Type::Str {
            1int
        } else {
            0int
        }
    }
}

proof fn lemma_typed_more(columns: Seq<(String, Type)>, i: int)
    requires
        0 <= i,
    ensures
        typed_before(columns, i + 1) == typed_before(columns, i) + if columns[i].1 != Type::Str {
            1int
        } else {
            0int
        },
        0 <= typed_before(columns, i),
    decreases i,
{
    if i > 0 {
        lemma_typed_more(columns, i - 1);
    }
}

/// A text without the white space at its ends.
pub(in crate::kql) open spec fn trimmed_may(may: Comes) -> Comes {
    mapped(may, |v: Value| Value::Str(trimmed_back(trimmed_front(meant(v)))))
}

/// What a column of another type reads of a text: its group, trimmed and converted.
pub(in crate::kql) open spec fn read_of(
    q: Asked,
    f: Fate<Value>,
    pattern: Text,
    case: Case,
    n: nat,
    ty: Type,
) -> Comes {
    converted(q, trimmed_may(first_group(fate(f), pattern, case, n)), Type::Str, ty)
}

/// What a column of a row gives, where the row is marked with whether it has a match: a
/// `string` column its group or `""`; another its value or nothing.
pub(in crate::kql) open spec fn gives_column(
    rows: RowsSay,
    pattern: Text,
    case: Case,
    n: nat,
    ty: Type,
    text: Term,
    r: Term,
) -> bool {
    forall|q: Asked, w: World, at: Scope, f: Fate<Value>, fits: bool|
        q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, text, at, fate(f))
            && #[trigger] has_mark(at, fits) && (f matches Ok(v) ==> v is Str) && (ty != Type::Str
            ==> texts(first_group(fate(f), pattern, case, n))) ==> worth_any(
            w,
            r,
            at,
            if ty == Type::Str {
                if fits {
                    first_group(fate(f), pattern, case, n)
                } else {
                    just(Value::Str(Seq::empty()))
                }
            } else {
                if fits {
                    read_of(q, f, pattern, case, n, ty)
                } else {
                    just(Value::Missing)
                }
            },
        )
}

/// Whether a part of the test says that a column's value is there.
pub(in crate::kql) open spec fn has_value(
    rows: RowsSay,
    pattern: Text,
    case: Case,
    n: nat,
    ty: Type,
    text: Term,
    r: Predicate,
) -> bool {
    forall|q: Asked, w: World, at: Scope, f: Fate<Value>|
        q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, text, at, fate(f))
            && (f matches Ok(v) ==> v is Str) && texts(first_group(fate(f), pattern, case, n))
            ==> may_be(w, r, at, found(read_of(q, f, pattern, case, n, ty)))
}

proof fn lemma_has_value(
    rows: RowsSay,
    r: Predicate,
    value: Term,
    pattern: Text,
    case: Case,
    n: nat,
    ty: Type,
    text: Term,
)
    requires
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::Present(x, empty) && says_term(
                value.formal(),
                x,
            ) && empty == means_as::Choice::Set(false)),
        forall|q: Asked, w: World, at: Scope, f: Fate<Value>|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(
                w,
                text,
                at,
                fate(f),
            ) && (f matches Ok(v) ==> v is Str) && texts(first_group(fate(f), pattern, case, n))
                ==> worth_any(w, value, at, read_of(q, f, pattern, case, n, ty)),
    ensures
        has_value(rows, pattern, case, n, ty, text, r),
{
    assert forall|q: Asked, w: World, at: Scope, f: Fate<Value>|
        q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, text, at, fate(f))
            && (f matches Ok(v) ==> v is Str) && texts(
            first_group(fate(f), pattern, case, n),
        ) implies may_be(w, r, at, found(read_of(q, f, pattern, case, n, ty))) by {
        let may = read_of(q, f, pattern, case, n, ty);
        assert(worth_any(w, value, at, may));
        assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            found(may),
        ) by {
            let x = p->Present_0;
            assert(comes(w, x, at, may));
            lemma_present_may(w, x, at, may);
        }
    }
}

proof fn lemma_gives_text(
    rows: RowsSay,
    r: Term,
    mark: Predicate,
    got: Term,
    none: Term,
    pattern: Text,
    case: Case,
    n: nat,
    text: Term,
)
    requires
        forall|x: means_as::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means_as::Term::Choose(ps, o) && cases_say(
                seq![(mark, got)],
                ps,
            ) && (o matches Some(y) && says_term(none.formal(), *y))),
        forall|p: means_as::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means_as::Predicate::Truth(
                means_as::Term::Field(hidden(), None),
            ),
        forall|x: means_as::Term| #[trigger]
            says_term(none.formal(), x) ==> x == means_as::Term::Const(Value::Str(Seq::empty())),
        forall|w: World, at: Scope, s: Comes|
            texts(s) && #[trigger] worth_any(w, text, at, s) ==> worth_any(
                w,
                got,
                at,
                first_group(s, pattern, case, n),
            ),
    ensures
        gives_column(rows, pattern, case, n, Type::Str, text, r),
{
    assert forall|q: Asked, w: World, at: Scope, f: Fate<Value>, fits: bool|
        q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, text, at, fate(f))
            && #[trigger] has_mark(at, fits) && (f matches Ok(v) ==> v is Str) implies worth_any(
        w,
        r,
        at,
        if fits {
            first_group(fate(f), pattern, case, n)
        } else {
            just(Value::Str(Seq::empty()))
        },
    ) by {
        let t = if fits {
            Truth::True
        } else {
            Truth::False
        };
        let group = first_group(fate(f), pattern, case, n);
        let other = just(Value::Str(Seq::empty()));
        let out = if fits {
            group
        } else {
            other
        };
        assert(texts(fate(f)));
        assert(worth_any(w, got, at, group));
        lemma_mark_read(w, mark, at, fits);
        lemma_text_worth(w, none, at, Seq::empty());
        let may = seq![(truth(Ok(t)), group)];
        lemma_choose_worth_any(w, r, seq![(mark, got)], Some(none), at, may, Some(other));
        assert forall|g: Fate<Value>| #[trigger] chosen(may, Some(other))(g) implies out(g) by {
            reveal_with_fuel(chooses, 2);
            assert(may.drop_first().len() == 0);
        }
        lemma_wider_worth_any(w, r, at, chosen(may, Some(other)), out);
    }
}

proof fn lemma_gives_typed(
    rows: RowsSay,
    r: Term,
    mark: Predicate,
    value: Term,
    pattern: Text,
    case: Case,
    n: nat,
    ty: Type,
    text: Term,
)
    requires
        ty != Type::Str,
        forall|x: means_as::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means_as::Term::Choose(ps, o) && cases_say(
                seq![(mark, value)],
                ps,
            ) && o is None),
        forall|p: means_as::Predicate| #[trigger]
            says(mark.formal(), p) ==> p == means_as::Predicate::Truth(
                means_as::Term::Field(hidden(), None),
            ),
        forall|q: Asked, w: World, at: Scope, f: Fate<Value>|
            q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(
                w,
                text,
                at,
                fate(f),
            ) && (f matches Ok(v) ==> v is Str) && texts(first_group(fate(f), pattern, case, n))
                ==> worth_any(w, value, at, read_of(q, f, pattern, case, n, ty)),
    ensures
        gives_column(rows, pattern, case, n, ty, text, r),
{
    assert forall|q: Asked, w: World, at: Scope, f: Fate<Value>, fits: bool|
        q.rows == rows && #[trigger] asks(q, w, at) && #[trigger] worth_any(w, text, at, fate(f))
            && #[trigger] has_mark(at, fits) && (f matches Ok(v) ==> v is Str) && texts(
            first_group(fate(f), pattern, case, n),
        ) implies worth_any(
        w,
        r,
        at,
        if fits {
            read_of(q, f, pattern, case, n, ty)
        } else {
            just(Value::Missing)
        },
    ) by {
        let t = if fits {
            Truth::True
        } else {
            Truth::False
        };
        let read = read_of(q, f, pattern, case, n, ty);
        let other = just(Value::Missing);
        let out = if fits {
            read
        } else {
            other
        };
        assert(worth_any(w, value, at, read));
        lemma_mark_read(w, mark, at, fits);
        let may = seq![(truth(Ok(t)), read)];
        lemma_choose_worth_any(w, r, seq![(mark, value)], None, at, may, None);
        assert forall|g: Fate<Value>| #[trigger] chosen(may, None)(g) implies out(g) by {
            reveal_with_fuel(chooses, 2);
            assert(may.drop_first().len() == 0);
        }
        lemma_wider_worth_any(w, r, at, chosen(may, None), out);
    }
}

/// `trim` with nothing else said takes the white space of both ends.
proof fn lemma_made_trim(r: Term, args: Seq<Term>)
    requires
        r.formal() == call_json("trim"@, each(args)),
        forall|x: means_as::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means_as::Term::Call(g, xs, false) && terms_say(
                each(args),
                xs,
            )),
    ensures
        forall|x: means_as::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means_as::Term::Call(g, xs, lists) && g == (
            means_as::Function::Trim { chars: None, side: means_as::Choice::Set(TextSide::Both) })
                && !lists && terms_say(each(args), xs)),
{
    lemma_calls("trim"@, each(args));
    assert forall|x: means_as::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means_as::Term::Call(g, xs, lists) && g == (means_as::Function::Trim {
        chars: None,
        side: means_as::Choice::Set(TextSide::Both),
    }) && !lists && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "trim"@, each(args), x);
        reveal(form::function_form);
        reveal(form::trim_form);
        reveal_strlit("trim");
        reveal_strlit("chars");
        reveal_strlit("side");
        reveal_strlit("call");
        reveal_strlit("args");
    }
}

/// The trimmed group of a text is what `trim` gives of it.
proof fn lemma_value_read(
    w: World,
    r: Term,
    got: Term,
    at: Scope,
    f: Fate<Value>,
    pattern: Text,
    case: Case,
    n: nat,
)
    requires
        f matches Ok(v) ==> v is Str,
        texts(first_group(fate(f), pattern, case, n)),
        forall|x: means_as::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means_as::Term::Call(g, xs, lists) && g == (
            means_as::Function::Trim { chars: None, side: means_as::Choice::Set(TextSide::Both) })
                && !lists && terms_say(each(seq![got]), xs)),
        worth_any(w, got, at, first_group(fate(f), pattern, case, n)),
    ensures
        worth_any(w, r, at, trimmed_may(first_group(fate(f), pattern, case, n))),
{
    let func = means_as::Function::Trim {
        chars: None,
        side: means_as::Choice::Set(TextSide::Both),
    };
    let group = first_group(fate(f), pattern, case, n);
    let parts = seq![group];
    let more = trimmed_may(group);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, func, false))(out) implies more(out) by {
        let module = called(w.env, func, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]));
        super::super::texts::reads::lemma_single(fates);
        match fates[0] {
            Ok(v) => {
                assert(group(Ok(v)));
                lemma_trimmed(w.env, v);
            },
            Err(stop) => {},
        }
    }
    let args = seq![got];
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, r, func, args, at, parts, more);
}

proof fn lemma_trimmed(e: Env, v: Value)
    requires
        one(v) is Str,
    ensures
        called(
            e,
            means_as::Function::Trim { chars: None, side: means_as::Choice::Set(TextSide::Both) },
            false,
        )(seq![v]) == Ok::<Value, Stop>(Value::Str(trimmed_back(trimmed_front(meant(v))))),
{
    hide(function);
    let s = meant(v);
    let only = Value::Str(s);
    assert(one(v) == only);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![only]);
    assert(!some_missing(own)) by {
        assert(own[0] == only);
    }
    assert(!some_list(own, 0));
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        function(
            e,
            means_as::Function::Trim { chars: None, side: means_as::Choice::Set(TextSide::Both) },
            seq![only],
            inner,
        ) == Ok::<Value, Stop>(Value::Str(trimmed_back(trimmed_front(s)))) by {
        lemma_trim_function(e, s, inner);
    }
    reveal(call);
}

#[verifier::spinoff_prover]
proof fn lemma_trim_function(e: Env, s: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(
            e,
            means_as::Function::Trim { chars: None, side: means_as::Choice::Set(TextSide::Both) },
            seq![Value::Str(s)],
            inner,
        ) == Ok::<Value, Stop>(Value::Str(trimmed_back(trimmed_front(s)))),
{
    assert forall|of: spec_fn(char) -> bool|
        (forall|c: char| #[trigger] of(c) == unicode_space(c)) implies #[trigger] trimmed_end(
        trimmed_start(s, of),
        of,
    ) == trimmed_back(trimmed_front(s)) by {
        lemma_front(s, of);
        lemma_back(trimmed_front(s), of);
    }
    reveal(function);
    assert(as_text(seq![Value::Str(s)][0]) == Some(s));
}

proof fn lemma_front(s: Text, of: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] of(c) == unicode_space(c),
    ensures
        trimmed_start(s, of) == trimmed_front(s),
    decreases s.len(),
{
    if s.len() > 0 && of(s[0]) {
        lemma_front(s.skip(1), of);
    }
}

proof fn lemma_back(s: Text, of: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] of(c) == unicode_space(c),
    ensures
        trimmed_end(s, of) == trimmed_back(s),
    decreases s.len(),
{
    if s.len() > 0 && of(s.last()) {
        lemma_back(s.drop_last(), of);
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::{Written, pattern};
    use crate::kql::tree::Piece;
    use crate::kql::types::Type;
    use crate::kql::{Dialect, lower};
    use crate::words::Case;

    fn column(ty: Type) -> Piece {
        Piece::Column("x".to_owned(), ty, ty)
    }

    fn text(of: &str) -> Piece {
        Piece::Text(of.to_owned())
    }

    fn made(parts: &[Piece], flags: &str) -> Option<(String, Vec<i64>)> {
        pattern(parts, flags).map(|(of, numbers): (Written, _)| (of.text, numbers))
    }

    /// Each as the plan of Kusto has it, but for how a class is spelt.
    #[test]
    fn the_expression_is_kustos() {
        let s = || column(Type::Str);
        for (parts, flags, of, numbers) in [
            (vec![text("a"), s()], "", "a(.*)", vec![1]),
            (
                vec![text("a|b"), s(), Piece::Skip, text("c"), s()],
                "sU",
                "(?sU)a|b(.*).*?c(.*)",
                vec![1, 2],
            ),
            (
                vec![text("a="), column(Type::Long), Piece::Skip],
                "",
                r"a=\s*([-+]?\d+)\s*.*?",
                vec![1],
            ),
            (
                vec![
                    text("(a)(?:b)(?P<k>c)"),
                    s(),
                    text("(d)"),
                    column(Type::Real),
                    text("e"),
                    s(),
                ],
                "",
                r"(a)(?:b)(?P<k>c)(.*)(d)\s*([-+]?\d+(?:\.\d+)?)\s*e(.*)",
                vec![3, 5, 6],
            ),
            (
                vec![column(Type::Bool), text("b"), column(Type::Time)],
                "",
                r"\s*((?i)true|false)\s*b\s*(.*)\s*",
                vec![1, 2],
            ),
        ] {
            assert_eq!(made(&parts, flags), Some((of.to_owned(), numbers)));
        }
    }

    #[test]
    fn what_kusto_refuses_or_counts_otherwise_is_not_written() {
        let parts = [text("a"), column(Type::Str)];
        for flags in ["z", "I", "i-s", " "] {
            assert!(made(&parts, flags).is_none(), "{flags}");
        }
        for parts in [
            [text("("), column(Type::Str), text(")")],
            [text("a"), column(Type::Span), text("b")],
            [text("a"), column(Type::Str), Piece::Unread],
        ] {
            assert!(made(&parts, "").is_none());
        }
    }

    #[test]
    fn the_flag_i_is_the_letter_case_and_not_in_the_text() {
        let parts = [text("a"), column(Type::Str)];
        let of = |flags: &str| pattern(&parts, flags).map(|(of, _)| (of.case, of.text));
        assert!(matches!(of(""), Some((Case::Exact, text)) if text == "a(.*)"));
        assert!(matches!(of("i"), Some((Case::Simple, text)) if text == "a(.*)"));
        assert!(matches!(of("is"), Some((Case::Simple, text)) if text == "(?s)a(.*)"));
    }

    /// A value that is not of its type is no match of its row, and a name that is there twice
    /// is a box of the stage.
    #[test]
    fn a_typed_column_is_a_part_of_the_test() {
        let module = |stage: &str| {
            let query = format!("datatable(s:string)['a=1,b=2'] | {stage}");
            lower(&query, Dialect::Sentinel).unwrap().module.write()
        };
        let texts = module("parse kind=regex s with 'a=' a ',b=' b");
        let typed = module("parse kind=regex s with 'a=' a:long ',b=' b");
        assert!(!texts.contains("\"all\""), "{texts}");
        assert!(typed.contains("\"all\""), "{typed}");
        assert!(!typed.contains("\"box\":\"parse"), "{typed}");
        let twice = module("parse-where kind=regex s with 'a=' a ',b=' a");
        assert!(twice.contains("\"box\":\"parse-where\""), "{twice}");
    }
}
