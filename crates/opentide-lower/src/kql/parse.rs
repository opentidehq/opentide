//! `parse` and `parse-where`: their parts as one regular expression.
//!
//! Asked of Kusto on 2026-12-24: a text of the pattern is found anywhere when it
//! is first; what a column takes is the least that lets the rest match, and all
//! the rest when it is last; the whole text is covered unless no column is behind
//! the pattern's last `*`. Where a column has a type other than `string`, the
//! pattern is another, which `tabular::parse` writes.
//!
//! What is proved is the pattern of texts, `*`s and columns of a text: it is the one whose
//! first match is KQL's (`kql::patterned`).
//!
//! Verus: pending #5243

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lazy::{Bit, Must, bit_text, body, escaped, is_sign, sign_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::tables::parsed::{is_spaces, may_stop, texts_from};
#[cfg(verus_keep_ghost)]
use super::patterned::{
    all_bits, all_plain, bit_at, bit_of, fate, first_bits, fitting, is_closed, is_plain, is_sought,
    lemma_closed_text, lemma_escaped_more, lemma_group_taken, lemma_last_piece, lemma_one_more_bit,
    lemma_test_fits, must_of, named, pattern_of, taken_of, takes_group, tests_fit, truth,
};
use super::tree::Piece;
use super::types::Type;
use crate::exabeam::glyphs;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::may_be;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::worth_any;
use crate::words::{Case, Dialect, Span, Truth};

/// A pattern, with the column each of its groups gives.
#[verus_verify]
pub(super) struct Written {
    pub(super) text: String,
    pub(super) case: Case,
    pub(super) columns: Vec<(String, Type)>,
}

verus! {

impl Written {
    /// Whether it is the pattern of some pieces, and its columns are theirs.
    pub(super) open spec fn is_of(self, parts: Seq<Piece>) -> bool {
        &&& self.text@ == pattern_of(parts)
        &&& self.case == Case::Exact
        &&& names_texts(self.columns@, parts)
    }
}

/// Whether some columns are those that some pieces name, each a text.
pub(super) open spec fn names_texts(columns: Seq<(String, Type)>, parts: Seq<Piece>) -> bool {
    &&& columns.len() == named(parts).len()
    &&& forall|k: int|
        0 <= k < columns.len() ==> (#[trigger] columns[k]).0@ == named(parts)[k] && columns[k].1
            == Type::Str
}

} // verus!

/// The pattern of some parts; `None` for one nobody can write.
#[verus_spec(r =>
    ensures
        !raw && flags@.len() == 0 && all_plain(parts@) ==> (r matches Some(of) && of.is_of(parts@)),
        r matches Some(of) ==> of.is_of(parts@) ==> names_texts(of.columns@, parts@),
)]
pub(super) fn pattern(parts: &[Piece], raw: bool, flags: &str) -> Option<Written> {
    let flags = glyphs::characters(flags);
    if has(&flags, 'U') || has(&flags, 'm') {
        return None;
    }
    let mut columns: Vec<(String, Type)> = Vec::new();
    let mut text = String::new();
    text.push_str("(?s)^");
    // Kusto leaves what follows a text alone where no column is behind the last `*`.
    let mut stops = false;
    let mut n = 0;
    proof! { assert(text@ + Seq::<char>::empty() =~= text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            stops == may_stop(parts@.take(n as int)),
            !raw && all_plain(parts@) ==> text@ == "(?s)^"@ + body(first_bits(parts@, n as int), false) && names_texts(columns@, parts@.take(n as int)),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof_decl! { let ghost (was, had) = (text@, columns@); }
        let part = &parts[n];
        stops = match part {
            Piece::Skip => true,
            Piece::Text(_) => stops,
            _ => false,
        };
        if n == 0 && matches!(part, Piece::Text(_)) {
            text.push_str(".*?");
        }
        let spaced = if raw { None } else { group_at(parts, n) };
        if !piece(part, raw, spaced, &mut text) {
            return None;
        }
        if let Piece::Column(name, ty, _) = part {
            columns.push((name.clone(), *ty));
        }
        proof! {
            lemma_last_piece(parts@, n as int);
            if !raw && all_plain(parts@) {
                assert(is_plain(parts@[n as int]));
                lemma_one_more_bit(parts@, n as int);
                reveal_strlit(".*?");
                assert(".*?"@ =~= seq!['.', '*', '?']);
                assert(text@ =~= "(?s)^"@ + body(first_bits(parts@, n + 1), false));
            }
        }
        n += 1;
    }
    if !stops {
        text.push('$');
    }
    proof! {
        assert(parts@.take(n as int) =~= parts@);
        if !raw && all_plain(parts@) {
            if parts@.len() == 0 {
                assert(all_bits(parts@) =~= first_bits(parts@, 0));
            } else {
                assert(all_bits(parts@) =~= first_bits(parts@, n as int));
            }
            lemma_closed_text(all_bits(parts@));
            assert(is_closed(parts@) == !stops);
            assert(text@ =~= pattern_of(parts@));
        }
    }
    let case = if has(&flags, 'i') {
        Case::Simple
    } else {
        Case::Exact
    };
    Some(Written {
        text,
        case,
        columns,
    })
}

/// Whether a flag is given.
#[verus_spec(r =>
    ensures
        flags@.len() == 0 ==> !r,
)]
fn has(flags: &[char], one: char) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases flags@.len() - i,
    ))]
    while i < flags.len() {
        if flags[i] == one {
            return true;
        }
        i += 1;
    }
    false
}

/// The group of the piece at `n`, where it is a `string` column whose text has to be more
/// than anything.
#[verus_spec(r =>
    requires
        n < parts@.len(),
    ensures
        match r {
            Some(group) => parts@[n as int] is Column && group@ == bit_text(bit_at(parts@, n as int)),
            None => must_of(parts@, n as int) == Must::Any,
        },
)]
fn group_at(parts: &[Piece], n: usize) -> Option<&'static str> {
    let column = match &parts[n] {
        Piece::Column(_, ty, _) => ty.is(Type::Str),
        _ => false,
    };
    if !column {
        return None;
    }
    group_behind(parts, n + 1)
}

/// The group of a column before the texts that stand at `from`, as short as can be: before
/// texts of spaces one that ends in a character that is no space, before texts that begin
/// with a space one that has such a character, and before any other none of its own.
#[verus_spec(r =>
    ensures
        ({
            let behind = texts_from(parts@, from as int);
            match r {
                Some(group) => behind.len() > 0 && behind[0] == ' ' && group@ == bit_text(
                    Bit::Held(if is_spaces(behind) { Must::EndsSolid } else { Must::HasSolid }),
                ),
                None => !(behind.len() > 0 && behind[0] == ' '),
            }
        }),
)]
pub(super) fn group_behind(parts: &[Piece], from: usize) -> Option<&'static str> {
    proof! {
        reveal_strlit("(.*?[^ ])");
        assert("(.*?[^ ])"@ =~= seq!['(', '.', '*', '?', '[', '^', ' ', ']', ')']);
    }
    let mut i = from;
    let mut spaces = false;
    proof_decl! { let ghost mut done = Seq::<char>::empty(); }
    proof! { assert(done + texts_from(parts@, from as int) =~= texts_from(parts@, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            texts_from(parts@, from as int) == done + texts_from(parts@, i as int),
            forall|k: int| 0 <= k < done.len() ==> #[trigger] done[k] == ' ',
            spaces == (done.len() > 0),
        ensures
            !(i < parts@.len() && parts@[i as int] is Text),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        let all = match &parts[i] {
            Piece::Text(next) => glyphs::characters(next),
            _ => {
                break;
            }
        };
        let mut j = 0;
        proof! { assert(done + all@.take(0) =~= done); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < parts@.len(),
                j <= all@.len(),
                parts@[i as int] matches Piece::Text(next) && next@ == all@,
                texts_from(parts@, from as int) == done + texts_from(parts@, i as int),
                forall|k: int| 0 <= k < done.len() ==> #[trigger] done[k] == ' ',
                forall|k: int| 0 <= k < j ==> #[trigger] all@[k] == ' ',
                spaces == (done.len() + j > 0),
            decreases all@.len() - j,
        ))]
        while j < all.len() {
            if all[j] != ' ' {
                proof! {
                    reveal_strlit("( *[^ ].*?)");
                    assert("( *[^ ].*?)"@ =~= seq!['(', ' ', '*', '[', '^', ' ', ']', '.', '*', '?', ')']);
                    let behind = texts_from(parts@, from as int);
                    assert(behind =~= done + (all@ + texts_from(parts@, i + 1)));
                    assert(behind[done.len() + j] == all@[j as int]);
                    if done.len() > 0 {
                        assert(behind[0] == done[0]);
                    } else {
                        assert(behind[0] == all@[0]);
                    }
                    assert(!is_spaces(behind));
                    if spaces && done.len() == 0 {
                        assert(all@[0] == ' ');
                    }
                }
                return if spaces { Some("( *[^ ].*?)") } else { None };
            }
            spaces = true;
            j += 1;
        }
        proof! {
            assert(done + texts_from(parts@, i as int) =~= (done + all@) + texts_from(parts@, i + 1));
            done = done + all@;
        }
        i += 1;
    }
    proof! {
        assert(texts_from(parts@, i as int) =~= Seq::<char>::empty());
        assert(texts_from(parts@, from as int) =~= done);
    }
    if spaces { Some("(.*?[^ ])") } else { None }
}

/// One piece as it is written; `false` for one nobody can write. `spaced` is the group of a
/// column where it is one of its own.
#[verus_spec(r =>
    requires
        spaced is Some ==> of is Column,
    ensures
        !raw && is_plain(*of) ==> r && final(out)@ == old(out)@ + match spaced {
            Some(group) => group@,
            None => bit_text(bit_of(*of, Must::Any)),
        },
)]
fn piece(of: &Piece, raw: bool, spaced: Option<&str>, out: &mut String) -> bool {
    match of {
        Piece::Skip => {
            out.push_str(".*?");
            proof! {
                reveal_strlit(".*?");
                assert(".*?"@ =~= seq!['.', '*', '?']);
            }
            true
        }
        Piece::Text(piece) => {
            if !raw {
                escape(piece, out);
                return true;
            }
            // A group of its own would move the numbers of the others.
            if has_group(piece) {
                return false;
            }
            out.push_str("(?:");
            out.push_str(piece);
            out.push(')');
            true
        }
        Piece::Column(..) if spaced.is_some() => {
            if let Some(group) = spaced {
                out.push_str(group);
            }
            true
        }
        Piece::Column(_, ty, _) => match group_of(*ty) {
            Some(group) => {
                out.push_str(group);
                true
            }
            None => false,
        },
        Piece::Unread => false,
    }
}

/// Whether a regular expression may have a group that holds what it matches.
// unproved(library): std says what a text is without some others
#[verus_verify(external_body)]
fn has_group(of: &str) -> bool {
    of.replace("(?:", "").replace("\\(", "").contains('(')
}

/// The group of a column of a type.
#[verus_spec(r =>
    ensures
        ty == Type::Str ==> (r matches Some(group) && group@ == seq!['(', '.', '*', '?', ')']),
)]
fn group_of(ty: Type) -> Option<&'static str> {
    proof! {
        reveal_strlit("(.*?)");
        assert("(.*?)"@ =~= seq!['(', '.', '*', '?', ')']);
    }
    match ty {
        Type::Str => Some("(.*?)"),
        Type::Int | Type::Long => Some(r"\s*([-+]?[0-9]+)"),
        Type::Real => Some(r"\s*([-+]?[0-9]+(?:\.[0-9]+)?)"),
        Type::Bool => Some(r"\s*([Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[01])"),
        Type::Time => Some(r"\s*([-0-9T:./ Z+]+?)"),
        Type::Guid => Some(r"\s*([-0-9A-Fa-f]{32,36})"),
        Type::Span | Type::Dyn | Type::Unknown => None,
    }
}

/// A text as a pattern of itself. `<` and `>` stand as they are: `\<` is the start
/// of a word to some, so a module's pattern has none.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + escaped(of@),
)]
pub(super) fn escape(of: &str, out: &mut String) {
    let all = glyphs::characters(of);
    let mut i = 0;
    proof! { assert(out@ + escaped(Seq::empty()) =~= out@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            out@ == old(out)@ + escaped(all@.take(i as int)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let c = all[i];
        if is_punctuation(c) {
            out.push('\\');
        }
        out.push(c);
        proof! {
            lemma_escaped_more(all@.take(i as int), c);
            assert(all@.take(i + 1) =~= all@.take(i as int).push(c));
            assert(out@ =~= old(out)@ + escaped(all@.take(i as int)) + sign_of(c));
        }
        i += 1;
    }
    proof! { assert(all@.take(i as int) =~= all@); }
}

/// Whether a character means something else in a pattern, or may.
#[verus_spec(r =>
    ensures
        r == is_sign(c),
)]
const fn is_punctuation(c: char) -> bool {
    matches!(c, '!'..='/' | ':' | ';' | '=' | '?' | '@' | '['..='^' | '`' | '{'..='~')
}

/// Whether the pattern matches a text.
#[verus_spec(r =>
    ensures
        forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && parts.len() > 0 && all_plain(parts)
            ==> tests_fit(parts, text, r),
)]
pub(super) fn matches(of: &Written, text: Term) -> Predicate {
    proof_decl! { let ghost x = text; }
    let op = Op::Regex(Choice::of(of.case), Dialect::Kusto, "", Span::Part);
    let values = vec![Term::text(&of.text)];
    proof_decl! { let ghost given = values@; }
    let r = Predicate::test(text, op, values, Truth::False);
    proof! {
        reveal_strlit("");
        assert forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && parts.len() > 0 && all_plain(parts)
            implies tests_fit(parts, x, r) by {
            assert forall|relaxed: bool, w: World, at: Scope, f: Fate<Value>|
                #[trigger] worth_any(w, x, at, fate(f)) && (f matches Ok(v) ==> v is Str)
                    implies may_be(w, r, at, truth(#[trigger] fitting(parts, relaxed, f))) by {
                lemma_test_fits(w, r, x, op, given, at, f, parts, relaxed);
            }
        }
    }
    r
}

/// What one group takes, `""` where nothing matches.
#[verus_spec(r =>
    ensures
        forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && parts.len() > 0 && all_plain(parts) && n > 0
            ==> takes_group(parts, n - 1, text, r),
)]
pub(super) fn group(of: &Written, n: i64, text: Term) -> Term {
    proof_decl! { let ghost x = text; }
    let r = super::texts::captured_by(&of.text, of.case, n, text);
    proof! {
        assert forall|parts: Seq<Piece>| #[trigger] of.is_of(parts) && parts.len() > 0 && all_plain(parts) && n > 0
            implies takes_group(parts, n - 1, x, r) by {
            assert forall|w: World, at: Scope, f: Fate<Value>|
                #[trigger] worth_any(w, x, at, fate(f)) && (f matches Ok(v) ==> v is Str)
                    implies worth_any(w, r, at, fate(taken_of(parts, n - 1, f))) by {
                lemma_group_taken(w, r, at, f, parts, n as nat);
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::{Written, has_group, pattern};
    use crate::kql::tree::Piece;
    use crate::kql::types::Type;
    use crate::words::Case;

    fn column(name: &str, ty: Type) -> Piece {
        Piece::Column(name.to_owned(), ty, ty)
    }

    fn text(of: &str) -> Piece {
        Piece::Text(of.to_owned())
    }

    #[test]
    fn a_group_that_takes_nothing_is_no_group() {
        for (of, is) in [
            ("a", false),
            ("(a)", true),
            ("(?:a)", false),
            ("(?:(a))", true),
            (r"\(a", false),
            ("(?i)a", true),
            ("(?P<n>a)", true),
        ] {
            assert_eq!(has_group(of), is, "{of}");
        }
    }

    #[test]
    fn a_pattern_is_over_the_whole_text_and_skips_only_where_it_may() {
        let of = |parts: &[Piece]| pattern(parts, false, "").map(|of: Written| of.text);
        let a = || column("a", Type::Str);
        assert_eq!(
            of(&[text("x="), a()]).as_deref(),
            Some(r"(?s)^.*?x\=(.*?)$")
        );
        assert_eq!(
            of(&[Piece::Skip, text("."), a()]).as_deref(),
            Some(r"(?s)^.*?\.(.*?)$")
        );
        assert_eq!(
            of(&[a(), text(" "), Piece::Skip]).as_deref(),
            Some(r"(?s)^(.*?[^ ]) .*?")
        );
        // No column is behind the `*`, so what follows the last text is left alone.
        assert_eq!(
            of(&[a(), text("x"), Piece::Skip, text("y"), text("z")]).as_deref(),
            Some(r"(?s)^(.*?)x.*?yz")
        );
        assert_eq!(
            of(&[text("x"), Piece::Skip, a(), text("y")]).as_deref(),
            Some(r"(?s)^.*?x.*?(.*?)y$")
        );
        assert!(of(&[a(), Piece::Unread]).is_none());
        assert!(of(&[text("x"), column("a", Type::Span)]).is_none());
    }

    #[test]
    fn a_flag_that_no_module_has_leaves_a_box() {
        let parts = [text("x"), column("a", Type::Str)];
        let case = |flags: &str| pattern(&parts, true, flags).map(|of| of.case);
        assert!(matches!(case(""), Some(Case::Exact)));
        assert!(matches!(case("i"), Some(Case::Simple)));
        assert!(matches!(case("is"), Some(Case::Simple)));
        assert!(case("U").is_none() && case("im").is_none());
        // A group of the query's own would move the numbers of the columns'.
        assert!(pattern(&[text("(x)"), column("a", Type::Str)], true, "").is_none());
        assert!(pattern(&[text("(x)"), column("a", Type::Str)], false, "").is_some());
    }
}
