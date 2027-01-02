//! How a `GROK` pattern is read: one regular expression, with its library's names written
//! out, and the column and the type of each of its groups.
//!
//! Verus: proved in #5242
//!
//! [`read_grok`] is proved against [`grok_read`], which says the same of the pattern's text as
//! Elasticsearch's `Grok.toRegex` and `GrokPatternBank` do. The library is the part of theirs
//! that needs no other pattern (`GET _ingest/processor/grok`); a pattern that uses another is
//! not read, and the engine is asked.
use opentide_mir::spelled::{characters, part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::once::push_digits;

/// What a column of a `GROK` pattern is made a number of.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Number {
    /// `:int`: of 32 bits.
    Int,
    /// `:float`: of 32 bits.
    Real,
}

#[cfg(verus_keep_ghost)]
verus! {

/// A name that a `GROK` pattern sets.
pub ghost struct Named {
    /// The column.
    pub column: Text,
    /// The group of the regular expression that has its text.
    pub inner: Text,
    /// The number it is made, if the pattern says one.
    pub to: Option<Number>,
}

/// A `GROK` pattern as it is read so far.
pub ghost struct Reading {
    /// The regular expression.
    pub pattern: Text,
    /// What its groups set, in their order.
    pub groups: Seq<Named>,
    /// How many `[` are open.
    pub inside: nat,
}

/// The pattern that each name of the library stands for.
pub open spec fn library_text(name: Text) -> Option<Text> {
    if name == "DATA"@ {
        Some(".*?"@)
    } else if name == "GREEDYDATA"@ {
        Some(".*"@)
    } else if name == "NOTSPACE"@ {
        Some("\\S+"@)
    } else if name == "SPACE"@ {
        Some("\\s*"@)
    } else if name == "WORD"@ {
        Some("\\b\\w+\\b"@)
    } else if name == "INT"@ {
        Some("(?:[+-]?(?:[0-9]+))"@)
    } else if name == "NUMBER"@ || name == "BASE10NUM"@ {
        Some("(?<![0-9.+-])(?>[+-]?(?:(?:[0-9]+(?:\\.[0-9]+)?)|(?:\\.[0-9]+)))"@)
    } else if name == "POSINT"@ {
        Some("\\b(?:[1-9][0-9]*)\\b"@)
    } else if name == "NONNEGINT"@ {
        Some("\\b(?:[0-9]+)\\b"@)
    } else if name == "USERNAME"@ || name == "USER"@ {
        Some("[a-zA-Z0-9._-]+"@)
    } else {
        None
    }
}

/// What a letter after `\` stands for, outside of a class and in one. The classes of `GROK`'s
/// patterns have only ASCII, though their `\b` knows every letter. `None` for a letter that
/// is not read.
pub open spec fn escaped(letter: char, in_class: bool) -> Option<Text> {
    if letter == 'w' {
        Some(
            if in_class {
                "0-9A-Za-z_"@
            } else {
                "[0-9A-Za-z_]"@
            },
        )
    } else if letter == 'd' {
        Some(
            if in_class {
                "0-9"@
            } else {
                "[0-9]"@
            },
        )
    } else if letter == 's' {
        Some(
            if in_class {
                " \\t\\n\\x0b\\f\\r"@
            } else {
                "[ \\t\\n\\x0b\\f\\r]"@
            },
        )
    } else if letter == 'W' && !in_class {
        Some("[^0-9A-Za-z_]"@)
    } else if letter == 'D' && !in_class {
        Some("[^0-9]"@)
    } else if letter == 'S' && !in_class {
        Some("[^ \\t\\n\\x0b\\f\\r]"@)
    } else if (letter == 'b' || letter == 'B') && !in_class {
        Some(seq!['\\', letter])
    } else if !is_letter(letter) || letter == 't' || letter == 'n' || letter == 'r' || letter == 'f'
        || letter == 'x' {
        Some(seq!['\\', letter])
    } else {
        None
    }
}

/// Whether a character is a letter of ASCII.
pub open spec fn is_letter(c: char) -> bool {
    'a' <= c <= 'z' || 'A' <= c <= 'Z'
}

/// How many `[` are open after a character that no `\` is before.
pub open spec fn opened(c: char, inside: nat) -> nat {
    if c == '[' {
        inside + 1
    } else if c == ']' && inside > 0 {
        (inside - 1) as nat
    } else {
        inside
    }
}

/// A regular expression that names no pattern, with its classes written out.
pub open spec fn written_out(p: Text, out: Text, inside: nat) -> Option<Text>
    decreases p.len(),
{
    if p.len() == 0 {
        Some(out)
    } else if p[0] == '\\' {
        if p.len() < 2 {
            None
        } else {
            match escaped(p[1], inside > 0) {
                Some(text) => written_out(p.skip(2), out + text, inside),
                None => None,
            }
        }
    } else {
        written_out(p.skip(1), out.push(p[0]), opened(p[0], inside))
    }
}

/// The place of the first `c` in a text, or its length.
pub open spec fn first_of(p: Text, c: char) -> nat
    decreases p.len(),
{
    if p.len() == 0 || p[0] == c {
        0
    } else {
        1 + first_of(p.skip(1), c)
    }
}

/// What stands between `%{` and `}`: the pattern of the library, and the column and the type
/// after it, if it has them.
pub open spec fn reference(p: Text) -> Option<(Text, Option<Text>, Option<Number>)> {
    let a = first_of(p, ':') as int;
    match library_text(p.take(a)) {
        None => None,
        Some(text) => match written_out(text, Seq::empty(), 0) {
            None => None,
            Some(text) => if a == p.len() {
                Some((text, None, None))
            } else {
                let rest = p.skip(a + 1);
                let b = first_of(rest, ':') as int;
                let column = rest.take(b);
                if b == rest.len() {
                    Some((text, Some(column), None))
                } else if rest.skip(b + 1) == "int"@ {
                    Some((text, Some(column), Some(Number::Int)))
                } else if rest.skip(b + 1) == "float"@ {
                    Some((text, Some(column), Some(Number::Real)))
                } else {
                    None
                }
            },
        },
    }
}

/// The name of the group that has the text of a pattern's column: plain, as a column's may
/// have a dot.
pub open spec fn group_name(place: nat) -> Text {
    seq!['g'] + decimal(place + 1)
}

/// The characters of a column's name that are read: those that Elasticsearch takes in
/// `%{WORD:name}`, of ASCII. It reads `%{WORD:a b}` as plain text, and `:` in `(?<a:n:int>…)`
/// as it does in `%{…}`.
pub open spec fn names_with(c: char) -> bool {
    is_letter(c) || '0' <= c <= '9' || c == '_' || c == '-' || c == '.' || c == '@' || c == '['
        || c == ']'
}

/// Whether a column can be the next that a pattern sets: it has a name of characters that are
/// read, and no other group has it, of which Elasticsearch makes one list.
pub open spec fn is_new(groups: Seq<Named>, column: Text) -> bool {
    &&& column.len() > 0
    &&& forall|i: int| 0 <= i < column.len() ==> names_with(#[trigger] column[i])
    &&& forall|i: int| 0 <= i < groups.len() ==> (#[trigger] groups[i]).column != column
}

/// A pattern with one more group: its text, and what closes it.
pub open spec fn with_group(s: Reading, column: Text, to: Option<Number>, text: Text) -> Reading {
    let inner = group_name(s.groups.len());
    Reading {
        pattern: s.pattern + "(?<"@ + inner + ">"@ + text,
        groups: s.groups.push(Named { column, inner, to }),
        inside: s.inside,
    }
}

/// Whether a text has two characters first.
pub open spec fn begins(p: Text, a: char, b: char) -> bool {
    p.len() >= 2 && p[0] == a && p[1] == b
}

/// Whether a text begins with a group that has a name: `(?<name>`, and not `(?<=` or `(?<!`.
pub open spec fn begins_group(p: Text) -> bool {
    &&& p.len() >= 3 && p[0] == '(' && p[1] == '?' && p[2] == '<'
    &&& p.len() > 3 ==> p[3] != '=' && p[3] != '!'
}

/// Whether a text begins with a group whose name stands in `'`: `(?'name'`.
pub open spec fn begins_quoted(p: Text) -> bool {
    p.len() >= 3 && p[0] == '(' && p[1] == '?' && p[2] == '\''
}

/// The rest of a pattern, read after what is read of it. `None` where it has a name that
/// [`library_text`] does not, one column twice, a pattern of the library in a class, a group
/// whose name stands in `'`, or a letter after `\` that is not read, as `\k` of a group by its
/// name is.
pub open spec fn read_on(p: Text, s: Reading) -> Option<Reading>
    decreases p.len(),
{
    if p.len() == 0 {
        Some(s)
    } else if begins(p, '%', '{') {
        let body = p.skip(2);
        let end = first_of(body, '}') as int;
        if s.inside > 0 || end >= body.len() {
            None
        } else {
            match reference(body.take(end)) {
                None => None,
                Some((text, None, _)) => read_on(
                    body.skip(end + 1),
                    Reading { pattern: s.pattern + "(?:"@ + text + ")"@, ..s },
                ),
                Some((text, Some(column), to)) => if is_new(s.groups, column) {
                    read_on(body.skip(end + 1), with_group(s, column, to, text + ")"@))
                } else {
                    None
                },
            }
        }
    } else if s.inside == 0 && begins_group(p) {
        let body = p.skip(3);
        let end = first_of(body, '>') as int;
        if end >= body.len() || !is_new(s.groups, body.take(end)) {
            None
        } else {
            read_on(body.skip(end + 1), with_group(s, body.take(end), None, Seq::empty()))
        }
    } else if s.inside == 0 && begins_quoted(p) {
        None
    } else if p[0] == '\\' {
        if p.len() < 2 || begins(p.skip(1), '%', '{') {
            None
        } else {
            match escaped(p[1], s.inside > 0) {
                Some(text) => read_on(p.skip(2), Reading { pattern: s.pattern + text, ..s }),
                None => None,
            }
        }
    } else {
        read_on(
            p.skip(1),
            Reading {
                pattern: s.pattern.push(p[0]),
                groups: s.groups,
                inside: opened(p[0], s.inside),
            },
        )
    }
}

/// Nothing read yet.
pub open spec fn unread() -> Reading {
    Reading { pattern: Seq::empty(), groups: Seq::empty(), inside: 0 }
}

/// A `GROK` pattern as one regular expression and the columns of its groups.
pub open spec fn grok_read(pattern: Text) -> Option<Reading> {
    read_on(pattern, unread())
}

/// No two groups set one column.
pub open spec fn columns_apart(groups: Seq<Named>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < groups.len() ==> (#[trigger] groups[i]).column != (#[trigger] groups[j]).column
}

/// No group is called `named`, by which a `capture` gives all of them.
pub open spec fn none_named(groups: Seq<Named>) -> bool {
    forall|i: int| 0 <= i < groups.len() ==> (#[trigger] groups[i]).inner != "named"@
}

/// One more group keeps both.
proof fn lemma_one_more(s: Reading, column: Text, to: Option<Number>, text: Text)
    requires
        columns_apart(s.groups),
        none_named(s.groups),
        is_new(s.groups, column),
    ensures
        columns_apart(with_group(s, column, to, text).groups),
        none_named(with_group(s, column, to, text).groups),
{
    let inner = group_name(s.groups.len());
    reveal_strlit("named");
    assert(inner[0] == 'g');
    assert("named"@[0] == 'n');
}

/// What is read of a pattern keeps both.
proof fn lemma_read_on(p: Text, s: Reading)
    requires
        columns_apart(s.groups),
        none_named(s.groups),
        read_on(p, s) is Some,
    ensures
        columns_apart(read_on(p, s)->0.groups),
        none_named(read_on(p, s)->0.groups),
    decreases p.len(),
{
    if p.len() == 0 {
    } else if begins(p, '%', '{') {
        let body = p.skip(2);
        let end = first_of(body, '}') as int;
        if let Some((text, column, to)) = reference(body.take(end)) {
            match column {
                None => lemma_read_on(
                    body.skip(end + 1),
                    Reading { pattern: s.pattern + "(?:"@ + text + ")"@, ..s },
                ),
                Some(column) => {
                    lemma_one_more(s, column, to, text + ")"@);
                    lemma_read_on(body.skip(end + 1), with_group(s, column, to, text + ")"@));
                },
            }
        }
    } else if s.inside == 0 && begins_group(p) {
        let body = p.skip(3);
        let end = first_of(body, '>') as int;
        lemma_one_more(s, body.take(end), None, Seq::empty());
        lemma_read_on(body.skip(end + 1), with_group(s, body.take(end), None, Seq::empty()));
    } else if p[0] == '\\' {
        let text = escaped(p[1], s.inside > 0)->0;
        lemma_read_on(p.skip(2), Reading { pattern: s.pattern + text, ..s });
    } else {
        lemma_read_on(
            p.skip(1),
            Reading {
                pattern: s.pattern.push(p[0]),
                groups: s.groups,
                inside: opened(p[0], s.inside),
            },
        );
    }
}

/// The groups of a pattern that is read set a column each, and none is called `named`.
pub(super) proof fn lemma_groups_apart(pattern: Text)
    requires
        grok_read(pattern) is Some,
    ensures
        columns_apart(grok_read(pattern)->0.groups),
        none_named(grok_read(pattern)->0.groups),
{
    lemma_read_on(pattern, unread());
}

} // verus!

/// A name that a `GROK` pattern sets, the group that has it, and its type.
#[verus_verify]
pub struct Group {
    /// The column.
    pub column: String,
    /// The group's name in [`ReadGrok::pattern`].
    pub inner: String,
    /// What it is converted to.
    pub to: Option<Number>,
}

/// A `GROK` pattern with its library's written out.
#[verus_verify]
pub struct ReadGrok {
    /// The regular expression, whose groups have plain names.
    pub pattern: String,
    /// What each sets.
    pub groups: Vec<Group>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Group {
    /// What it says.
    pub open spec fn says(self) -> Named {
        Named { column: self.column@, inner: self.inner@, to: self.to }
    }
}

/// What some groups say.
pub open spec fn groups_say(groups: Seq<Group>) -> Seq<Named> {
    groups.map_values(|g: Group| g.says())
}

/// What is read so far, of what is written of it.
spec fn reading(pattern: Text, groups: Seq<Group>, inside: nat) -> Reading {
    Reading { pattern, groups: groups_say(groups), inside }
}

} // verus!

/// The pattern that a name of the library stands for.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> library_text(name@) == Some(text@),
        r is None ==> library_text(name@) is None,
)]
fn library(name: &str) -> Option<&'static str> {
    if name == "DATA" {
        Some(".*?")
    } else if name == "GREEDYDATA" {
        Some(".*")
    } else if name == "NOTSPACE" {
        Some("\\S+")
    } else if name == "SPACE" {
        Some("\\s*")
    } else if name == "WORD" {
        Some("\\b\\w+\\b")
    } else if name == "INT" {
        Some("(?:[+-]?(?:[0-9]+))")
    } else if name == "NUMBER" || name == "BASE10NUM" {
        Some("(?<![0-9.+-])(?>[+-]?(?:(?:[0-9]+(?:\\.[0-9]+)?)|(?:\\.[0-9]+)))")
    } else if name == "POSINT" {
        Some("\\b(?:[1-9][0-9]*)\\b")
    } else if name == "NONNEGINT" {
        Some("\\b(?:[0-9]+)\\b")
    } else if name == "USERNAME" || name == "USER" {
        Some("[a-zA-Z0-9._-]+")
    } else {
        None
    }
}

/// Writes what a letter after `\` stands for, and says whether it is read.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (escaped(letter, in_class) is Some),
        r ==> final(out)@ == old(out)@ + escaped(letter, in_class)->0,
)]
fn escape(out: &mut String, letter: char, in_class: bool) -> bool {
    let text = match (letter, in_class) {
        ('w', true) => Some("0-9A-Za-z_"),
        ('w', false) => Some("[0-9A-Za-z_]"),
        ('d', true) => Some("0-9"),
        ('d', false) => Some("[0-9]"),
        ('s', true) => Some(" \\t\\n\\x0b\\f\\r"),
        ('s', false) => Some("[ \\t\\n\\x0b\\f\\r]"),
        ('W', false) => Some("[^0-9A-Za-z_]"),
        ('D', false) => Some("[^0-9]"),
        ('S', false) => Some("[^ \\t\\n\\x0b\\f\\r]"),
        ('b' | 'B' | 'W' | 'D' | 'S', true) => return false,
        ('b' | 'B' | 't' | 'n' | 'r' | 'f' | 'x', _) => None,
        ('a'..='z' | 'A'..='Z', _) => return false,
        _ => None,
    };
    if let Some(text) = text {
        out.push_str(text);
    } else {
        out.push('\\');
        out.push(letter);
        proof! { assert(out@ =~= old(out)@ + seq!['\\', letter]); }
    }
    true
}

/// A regular expression that names no pattern, with its classes written out after what is
/// there.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (written_out(of@, old(out)@, 0) is Some),
        r ==> final(out)@ == written_out(of@, old(out)@, 0)->0,
)]
fn write_out(out: &mut String, of: &[char]) -> bool {
    let mut inside: usize = 0;
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            inside <= i,
            written_out(of@.skip(i as int), out@, inside as nat) == written_out(of@, old(out)@, 0),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let c = of[i];
        proof_decl! { let ghost rest = of@.skip(i as int); }
        if c == '\\' {
            if of.len() - i < 2 || !escape(out, of[i + 1], inside > 0) {
                return false;
            }
            proof! { assert(rest.skip(2) =~= of@.skip(i + 2)); }
            i += 2;
        } else {
            out.push(c);
            if c == '[' {
                inside += 1;
            } else if c == ']' && inside > 0 {
                inside -= 1;
            }
            proof! { assert(rest.skip(1) =~= of@.skip(i + 1)); }
            i += 1;
        }
    }
    true
}

/// The place of the first `c` from a place on, or the length.
#[verus_verify]
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        from <= r <= of@.len(),
        r - from == first_of(of@.skip(from as int), c),
        r < of@.len() ==> of@[r as int] == c,
)]
fn find(of: &[char], from: usize, c: char) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            from <= i <= of@.len(),
            i - from + first_of(of@.skip(i as int), c) == first_of(of@.skip(from as int), c),
        ensures
            from <= i <= of@.len(),
            i - from == first_of(of@.skip(from as int), c),
            i < of@.len() ==> of@[i as int] == c,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i] == c {
            break;
        }
        proof! { assert(of@.skip(i as int).skip(1) =~= of@.skip(i + 1)); }
        i += 1;
    }
    i
}

/// What stands between `%{` and `}`.
#[verus_verify]
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        match (r, reference(of@.subrange(from as int, to as int))) {
            (Some((text, column, number)), Some((t, c, n))) => text@ == t && number == n && match (column, c) {
                (Some(a), Some(b)) => a@ == b,
                (None, None) => true,
                _ => false,
            },
            (None, None) => true,
            _ => false,
        },
)]
fn refer(of: &[char], from: usize, to: usize) -> Option<(String, Option<String>, Option<Number>)> {
    let inner = characters(&part(of, from, to));
    let a = find(&inner, 0, ':');
    proof! {
        assert(inner@.skip(0) =~= inner@);
        assert(inner@.subrange(0, a as int) =~= inner@.take(a as int));
    }
    let text = characters(library(&part(&inner, 0, a))?);
    let mut out = String::new();
    proof! { assert(out@ =~= Seq::empty()); }
    if !write_out(&mut out, &text) {
        return None;
    }
    if a == inner.len() {
        return Some((out, None, None));
    }
    let b = find(&inner, a + 1, ':');
    proof_decl! { let ghost rest = inner@.skip(a + 1); }
    let column = part(&inner, a + 1, b);
    proof! { assert(column@ =~= rest.take(b - (a + 1))); }
    if b == inner.len() {
        return Some((out, Some(column), None));
    }
    let number = part(&inner, b + 1, inner.len());
    proof! { assert(number@ =~= rest.skip(b - (a + 1) + 1)); }
    proof! {
        reveal_strlit("int");
        reveal_strlit("float");
        assert("int"@ != "float"@) by { assert("int"@.len() != "float"@.len()); }
        assert(inner@ =~= of@.subrange(from as int, to as int));
    }
    if number.as_str() == "int" {
        Some((out, Some(column), Some(Number::Int)))
    } else if number.as_str() == "float" {
        Some((out, Some(column), Some(Number::Real)))
    } else {
        None
    }
}

/// Whether a column's name has only characters that are read.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < of@.len() ==> names_with(#[trigger] of@[i]),
)]
fn is_name(of: &str) -> bool {
    let all = characters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> names_with(#[trigger] of@[j]),
        decreases of@.len() - i,
    ))]
    while i < all.len() {
        let c = all[i];
        if !matches!(c, 'a'..='z' | 'A'..='Z' | '0'..='9' | '_' | '-' | '.' | '@' | '[' | ']') {
            proof! { assert(!names_with(of@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// Opens a group for a column. `false` where the column has no name that is read, or is set
/// already.
#[verus_verify]
#[verus_spec(r =>
    requires
        old(out).groups@.len() < usize::MAX,
    ensures
        r == is_new(groups_say(old(out).groups@), column@),
        r ==> reading(final(out).pattern@, final(out).groups@, 0) == with_group(
            reading(old(out).pattern@, old(out).groups@, 0),
            column@,
            to,
            Seq::empty(),
        ),
)]
fn open(out: &mut ReadGrok, column: String, to: Option<Number>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= out.groups@.len(),
            *out == *old(out),
            forall|j: int| 0 <= j < i ==> (#[trigger] groups_say(out.groups@)[j]).column != column@,
        decreases out.groups@.len() - i,
    ))]
    while i < out.groups.len() {
        if out.groups[i].column == column {
            proof! { assert(groups_say(out.groups@)[i as int].column == column@); }
            return false;
        }
        i += 1;
    }
    if column.is_empty() || !is_name(&column) {
        return false;
    }
    let mut inner = String::new();
    inner.push('g');
    push_digits(&mut inner, out.groups.len() + 1);
    proof! { assert(inner@ =~= group_name(groups_say(old(out).groups@).len())); }
    out.pattern.push_str("(?<");
    out.pattern.push_str(&inner);
    out.pattern.push('>');
    proof_decl! { let ghost group = Group { column, inner, to }; }
    out.groups.push(Group { column, inner, to });
    proof! {
        reveal_strlit(">");
        assert(groups_say(out.groups@) =~= groups_say(old(out).groups@).push(group.says()));
        assert(out.pattern@ =~= old(out).pattern@ + "(?<"@ + group.inner@ + ">"@ + Seq::empty());
    }
    true
}

/// A `GROK` pattern as one regular expression. `None` where it uses a pattern
/// that [`library`] does not have, one name twice, or a group by its name.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
#[verus_verify]
#[verus_spec(r =>
    ensures
        match r {
            Some(read) => grok_read(pattern@) matches Some(s) && s.pattern == read.pattern@
                && s.groups == groups_say(read.groups@),
            None => grok_read(pattern@) is None,
        },
)]
pub fn read_grok(pattern: &str) -> Option<ReadGrok> {
    let of = characters(pattern);
    let mut out = ReadGrok {
        pattern: String::new(),
        groups: Vec::new(),
    };
    let mut inside: usize = 0;
    let mut i = 0;
    proof! {
        assert(of@.skip(0) =~= of@);
        assert(reading(out.pattern@, out.groups@, 0) == unread()) by {
            assert(out.pattern@ =~= Seq::empty());
            assert(groups_say(out.groups@) =~= Seq::empty());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of@ == pattern@,
            i <= of@.len(),
            inside <= i,
            out.groups@.len() <= i,
            read_on(of@.skip(i as int), reading(out.pattern@, out.groups@, inside as nat)) == grok_read(pattern@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let c = of[i];
        let left = of.len() - i;
        proof_decl! {
            let ghost rest = of@.skip(i as int);
            let ghost before = reading(out.pattern@, out.groups@, inside as nat);
        }
        if c == '%' && left > 1 && of[i + 1] == '{' {
            proof! { assert(begins(rest, '%', '{')); }
            let end = find(&of, i + 2, '}');
            proof! {
                assert(rest.skip(2) =~= of@.skip(i + 2));
                assert(rest.skip(2).take(end - (i + 2)) =~= of@.subrange(i + 2, end as int));
            }
            if inside > 0 || end >= of.len() {
                return None;
            }
            let (text, column, to) = refer(&of, i + 2, end)?;
            if let Some(column) = column {
                if !open(&mut out, column, to) {
                    return None;
                }
            } else {
                out.pattern.push_str("(?:");
            }
            proof_decl! { let ghost opened = out.pattern@; }
            out.pattern.push_str(&text);
            out.pattern.push(')');
            proof! {
                reveal_strlit(")");
                assert(rest.skip(2).skip(end - (i + 2) + 1) =~= of@.skip(end + 1));
                assert(out.pattern@ =~= opened + (text@ + ")"@));
                assert(out.pattern@ =~= opened + text@ + ")"@);
                assert(opened + Seq::<char>::empty() =~= opened);
            }
            i = end + 1;
        } else if c == '('
            && inside == 0
            && left > 2
            && of[i + 1] == '?'
            && of[i + 2] == '<'
            && (left == 3 || (of[i + 3] != '=' && of[i + 3] != '!'))
        {
            proof! { assert(begins_group(rest) && !begins(rest, '%', '{')); }
            let end = find(&of, i + 3, '>');
            proof! {
                assert(rest.skip(3) =~= of@.skip(i + 3));
                assert(rest.skip(3).take(end - (i + 3)) =~= of@.subrange(i + 3, end as int));
            }
            if end >= of.len() || !open(&mut out, part(&of, i + 3, end), None) {
                return None;
            }
            proof! { assert(rest.skip(3).skip(end - (i + 3) + 1) =~= of@.skip(end + 1)); }
            i = end + 1;
        } else if c == '(' && inside == 0 && left > 2 && of[i + 1] == '?' && of[i + 2] == '\'' {
            proof! { assert(begins_quoted(rest) && !begins(rest, '%', '{') && !begins_group(rest)); }
            return None;
        } else if c == '\\' {
            if left < 2 || (left > 2 && of[i + 1] == '%' && of[i + 2] == '{') {
                proof! { assert(left > 2 ==> rest.skip(1)[0] == '%' && rest.skip(1)[1] == '{'); }
                return None;
            }
            proof! { assert(!begins(rest.skip(1), '%', '{') && !begins_quoted(rest)); }
            if !escape(&mut out.pattern, of[i + 1], inside > 0) {
                return None;
            }
            proof! { assert(rest.skip(2) =~= of@.skip(i + 2)); }
            i += 2;
        } else {
            proof! { assert(!(inside == 0 && begins_quoted(rest))); }
            out.pattern.push(c);
            if c == '[' {
                inside += 1;
            } else if c == ']' && inside > 0 {
                inside -= 1;
            }
            proof! { assert(rest.skip(1) =~= of@.skip(i + 1)); }
            i += 1;
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::{Number, read_grok};

    #[test]
    fn a_pattern_is_one_expression_with_plain_groups() {
        let it = read_grok("%{WORD:user.name}: (?<n>[0-9]+) %{INT:x:int}%{SPACE}$").unwrap();
        assert_eq!(
            it.pattern,
            "(?<g1>\\b[0-9A-Za-z_]+\\b): (?<g2>[0-9]+) (?<g3>(?:[+-]?(?:[0-9]+)))(?:[ \\t\\n\\x0b\\f\\r]*)$"
        );
        let columns: Vec<_> = it
            .groups
            .iter()
            .map(|g| (g.column.as_str(), g.to.is_some()))
            .collect();
        assert_eq!(columns, [("user.name", false), ("n", false), ("x", true)]);
        assert!(matches!(it.groups[2].to, Some(Number::Int)));
        assert!(read_grok("%{IP:a}").is_none(), "its text needs others");
        assert!(read_grok("%{WORD:a} %{WORD:a}").is_none(), "a list of both");
        assert_eq!(read_grok("(?<=a)b(?<!c)").unwrap().pattern, "(?<=a)b(?<!c)");
    }

    #[test]
    fn a_class_and_what_is_escaped_are_read_as_they_stand() {
        assert_eq!(
            read_grok(r"[\w.]\W(?<a>\d)\\").unwrap().pattern,
            r"[0-9A-Za-z_.][^0-9A-Za-z_](?<g1>[0-9])\\"
        );
        assert!(
            read_grok(r"a\%{WORD:n}").is_none(),
            "what stands after `\\` is a group there"
        );
        assert!(read_grok("[%{WORD:n}]").is_none(), "no group in a class");
        assert!(read_grok(r"(?<a>x)\k<a>").is_none());
        // What Elasticsearch reads otherwise than as a name, or as another one.
        for odd in [
            "(?<a:n>x)",
            "(?<a:n:int>x)",
            "(?'n'x)",
            "%{WORD:a b}",
            "%{WORD:a+b}",
            "%{WORD:a/b}",
            "(?<a b>x)",
        ] {
            assert!(read_grok(odd).is_none(), "{odd}");
        }
        for plain in ["%{WORD:@a.b-c_1}", "(?<[a][b]>x)", "[(?'n']", r"\(?'n'"] {
            assert!(read_grok(plain).is_some(), "{plain}");
        }
        assert!(read_grok("%{WORD:}").is_none() && read_grok("%{WORD:a:long}").is_none());
    }
}
