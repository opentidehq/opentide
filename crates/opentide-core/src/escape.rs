//! One escape table for the writers that put user text inside quotes (#2920).
//!
//! A language brings its [`Escapes`]: the character that starts an escape and
//! the named escapes, each a character and the one character written after the
//! escape character for it (KQL writes a line feed `\n`). Every character with
//! a named escape must be escaped wherever it appears, the escape character
//! among them, so the table is also the set of characters that must not be
//! left bare. [`write()`] escapes a text by the table. `read` is the table's
//! canonical decoder: strict, it refuses a bare character the table escapes
//! and an escape with no code. It is defined over the output alone, so a
//! reader can check it against a grammar.
//!
//! Proved with Verus (`cargo xtask verify`), for every table `well_formed`
//! holds of and every text: `read(t, write(t, s)) == s`, and no character the
//! table escapes is left bare in the output (`no_bare`).
//!
//! **What a language proves when it brings a table**, once, in its own module:
//! that the table is well formed, and that the language's real reader agrees
//! with `read` on text with nothing bare (opentide-kql's
//! `lemma_kql_read_agrees`: KQL's `kql_read` of such a body and a closing quote
//! is `read`'s value). Its writer's round trip then follows from this
//! module's theorems. A lenient runtime decoder (one that takes an unknown
//! escape, a bare tab, or `\uXXXX`) gets a spec of its own and is proved to
//! agree with `read` on `no_bare` text; it does not change `Escapes`.
//!
//! A writer whose escapes are more than one character after the escape
//! character (the CI annotations' `%0A`), computed from the character (YAML's
//! `\x1F`), or not escapes at all (Falco's quoting only when needed,
//! Datadog's spaced braces) is not a table of this shape.

use vstd::prelude::*;

/// A language's escapes: the character that starts one, and the named
/// escapes as `(character, code)`, the character written as `escape` then
/// `code`.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Escapes {
    /// The character every escape starts with (`\`).
    pub escape: char,
    /// The characters that are escaped, each with its code; a well-formed
    /// table has one entry per character and per code.
    pub named: &'static [(char, char)],
}

/// The code of `ch` in `table`: the first entry for it, `None` when it has
/// none.
#[verus_spec(r => ensures r == code_of(table.named@, ch))]
pub fn code(table: &Escapes, ch: char) -> Option<char> {
    let named = table.named;
    let mut at: usize = 0;
    proof! {
        assert(named@.skip(0) =~= named@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            named@ == table.named@,
            0 <= at <= named@.len(),
            code_of(named@, ch) == code_of(named@.skip(at as int), ch),
        decreases named@.len() - at,
    ))]
    while at < named.len() {
        let (entry, entry_code) = named[at];
        proof! {
            assert(named@.skip(at as int)[0] == named@[at as int]);
            assert(named@.skip(at as int).skip(1) =~= named@.skip(at as int + 1));
        }
        if entry == ch {
            return Some(entry_code);
        }
        at += 1;
    }
    proof! {
        assert(named@.skip(at as int) =~= Seq::<(char, char)>::empty());
    }
    None
}

/// `s` escaped by `t`, appended to `out`.
///
/// Proved: `out` gains exactly `written(t, s)`, which `read` gives back
/// as `s` and in which nothing is bare (`lemma_read_written`).
#[verus_spec(
    requires
        well_formed(*t),
    ensures
        final(out)@ == old(out)@ + written(*t, s@),
        read(*t, written(*t, s@)) == Some(s@),
        no_bare(*t, written(*t, s@)),
)]
pub fn write_into(t: &Escapes, s: &str, out: &mut String) {
    proof_decl! { let ghost start = out@; }
    proof_decl! { let ghost mut done: Seq<char> = Seq::empty(); }
    proof! {
        assert(start + written(*t, done) =~= start);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            done == iter.history(),
            out@ == start + written(*t, done),
    ))]
    for c in s.chars() {
        proof! {
            lemma_written_push(*t, done, c);
            assert(start + (written(*t, done) + escaped(*t, c)) =~= (start + written(*t, done))
                + escaped(*t, c));
            done = done.push(c);
        }
        match code(t, c) {
            Some(k) => {
                out.push(t.escape);
                out.push(k);
            }
            None => out.push(c),
        }
    }
    proof! {
        assert(done =~= s@);
        lemma_read_written(*t, s@);
    };
}

/// `s` escaped by `t`: each character with a code written as the escape
/// character and its code, every other character as it is.
///
/// Proved: `read(t, write(t, s)) == s`, and no character `t` escapes is left
/// bare, for every well-formed table and every text.
#[verus_spec(r =>
    requires
        well_formed(*t),
    ensures
        r@ == written(*t, s@),
        read(*t, r@) == Some(s@),
        no_bare(*t, r@),
)]
pub fn write(t: &Escapes, s: &str) -> String {
    let mut out = String::new();
    write_into(t, s, &mut out);
    proof! {
        assert(out@ =~= written(*t, s@));
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The code of `c`: its entry in `named` (the first, for a table that is not
/// well formed), `None` when it has none (it is written as it is).
pub open spec fn code_of(named: Seq<(char, char)>, c: char) -> Option<char>
    decreases named.len(),
{
    if named.len() == 0 {
        None
    } else if named[0].0 == c {
        Some(named[0].1)
    } else {
        code_of(named.skip(1), c)
    }
}

/// The character the code `k` stands for: the first entry with that code.
pub open spec fn named_by(named: Seq<(char, char)>, k: char) -> Option<char>
    decreases named.len(),
{
    if named.len() == 0 {
        None
    } else if named[0].1 == k {
        Some(named[0].0)
    } else {
        named_by(named.skip(1), k)
    }
}

/// A table that can be read back: the escape character has a code (so a
/// bare one never starts an escape), and no two entries share a character
/// or a code.
pub open spec fn well_formed(t: Escapes) -> bool {
    &&& code_of(t.named@, t.escape) is Some
    &&& forall|i: int, j: int|
        #![trigger t.named@[i], t.named@[j]]
        0 <= i < j < t.named@.len() ==> t.named@[i].0 != t.named@[j].0 && t.named@[i].1
            != t.named@[j].1
}

/// Whether `c` must be escaped wherever it appears: it has a code.
pub open spec fn must(t: Escapes, c: char) -> bool {
    code_of(t.named@, c) is Some
}

/// What the writer puts for `c`: the escape character and `c`'s code, or
/// `c` itself.
pub open spec fn escaped(t: Escapes, c: char) -> Seq<char> {
    match code_of(t.named@, c) {
        Some(k) => seq![t.escape, k],
        None => seq![c],
    }
}

/// What the writer puts for `s`: each character escaped.
pub open spec fn written(t: Escapes, s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        escaped(t, s[0]) + written(t, s.skip(1))
    }
}

/// The canonical (strict) decoder: an escape character and a code give the
/// character the code names, any other character is itself. `None` for an
/// escape character with no code after it, and for a character that must be
/// escaped standing bare.
pub open spec fn read(t: Escapes, r: Seq<char>) -> Option<Seq<char>>
    decreases r.len(),
{
    if r.len() == 0 {
        Some(Seq::empty())
    } else if r[0] == t.escape {
        if r.len() < 2 {
            None
        } else {
            match (named_by(t.named@, r[1]), read(t, r.skip(2))) {
                (Some(c), Some(rest)) => Some(seq![c] + rest),
                _ => None,
            }
        }
    } else if must(t, r[0]) {
        None
    } else {
        match read(t, r.skip(1)) {
            Some(rest) => Some(seq![r[0]] + rest),
            None => None,
        }
    }
}

/// No character the table escapes stands bare in `r`: read from the start,
/// each escape character is followed by a code, and every other character
/// is one that needs no escape.
pub open spec fn no_bare(t: Escapes, r: Seq<char>) -> bool
    decreases r.len(),
{
    if r.len() == 0 {
        true
    } else if r[0] == t.escape {
        r.len() >= 2 && named_by(t.named@, r[1]) is Some && no_bare(t, r.skip(2))
    } else {
        !must(t, r[0]) && no_bare(t, r.skip(1))
    }
}

/// `code_of` finds the entry at an index that has `c`, and nothing before it
/// does.
pub proof fn lemma_code_of_index(named: Seq<(char, char)>, c: char)
    ensures
        code_of(named, c) is Some ==> exists|i: int|
            0 <= i < named.len() && (#[trigger] named[i]).0 == c && code_of(named, c) == Some(
                named[i].1,
            ),
        code_of(named, c) is None ==> forall|i: int|
            0 <= i < named.len() ==> (#[trigger] named[i]).0 != c,
    decreases named.len(),
{
    if named.len() > 0 {
        lemma_code_of_index(named.skip(1), c);
        if named[0].0 != c {
            if code_of(named.skip(1), c) is Some {
                let i = choose|i: int|
                    0 <= i < named.skip(1).len() && (#[trigger] named.skip(1)[i]).0 == c && code_of(
                        named.skip(1),
                        c,
                    ) == Some(named.skip(1)[i].1);
                assert(named[i + 1] == named.skip(1)[i]);
            } else {
                assert forall|i: int| 0 <= i < named.len() implies (#[trigger] named[i]).0 != c by {
                    if i > 0 {
                        assert(named[i] == named.skip(1)[i - 1]);
                    }
                }
            }
        }
    }
}

/// In a table whose codes differ, the code at index `i` names the
/// character at index `i`.
proof fn lemma_named_by_index(named: Seq<(char, char)>, i: int)
    requires
        0 <= i < named.len(),
        forall|a: int, b: int|
            #![trigger named[a], named[b]]
            0 <= a < b < named.len() ==> named[a].1 != named[b].1,
    ensures
        named_by(named, named[i].1) == Some(named[i].0),
    decreases named.len(),
{
    if i > 0 {
        assert(named[0].1 != named[i].1);
        let rest = named.skip(1);
        assert(rest[i - 1] == named[i]);
        assert forall|a: int, b: int|
            #![trigger rest[a], rest[b]]
            0 <= a < b < rest.len() implies rest[a].1 != rest[b].1 by {
            assert(rest[a] == named[a + 1]);
            assert(rest[b] == named[b + 1]);
        }
        lemma_named_by_index(rest, i - 1);
    }
}

/// In a well-formed table, the code of `c` reads back as `c`.
pub proof fn lemma_code_reads_back(t: Escapes, c: char)
    requires
        well_formed(t),
        code_of(t.named@, c) is Some,
    ensures
        named_by(t.named@, code_of(t.named@, c)->Some_0) == Some(c),
{
    lemma_code_of_index(t.named@, c);
    let i = choose|i: int|
        0 <= i < t.named@.len() && (#[trigger] t.named@[i]).0 == c && code_of(t.named@, c) == Some(
            t.named@[i].1,
        );
    lemma_named_by_index(t.named@, i);
}

/// In a table whose characters differ, the entry at `i` is what `code_of`
/// finds for its character. A language uses it to state its table's codes
/// one entry at a time.
pub proof fn lemma_code_of_at(named: Seq<(char, char)>, i: int)
    requires
        0 <= i < named.len(),
        forall|a: int, b: int|
            #![trigger named[a], named[b]]
            0 <= a < b < named.len() ==> named[a].0 != named[b].0,
    ensures
        code_of(named, named[i].0) == Some(named[i].1),
    decreases named.len(),
{
    if i > 0 {
        assert(named[0].0 != named[i].0);
        let rest = named.skip(1);
        assert(rest[i - 1] == named[i]);
        assert forall|a: int, b: int|
            #![trigger rest[a], rest[b]]
            0 <= a < b < rest.len() implies rest[a].0 != rest[b].0 by {
            assert(rest[a] == named[a + 1]);
            assert(rest[b] == named[b + 1]);
        }
        lemma_code_of_at(rest, i - 1);
    }
}

/// `named_by` finds an entry with code `k` at an index: a language reads
/// its agreement off the table one entry at a time.
pub proof fn lemma_named_by_index_of(named: Seq<(char, char)>, k: char)
    ensures
        named_by(named, k) matches Some(c) ==> exists|i: int|
            0 <= i < named.len() && (#[trigger] named[i]).1 == k && named[i].0 == c,
    decreases named.len(),
{
    if named.len() > 0 && named[0].1 != k {
        lemma_named_by_index_of(named.skip(1), k);
        if named_by(named.skip(1), k) is Some {
            let i = choose|i: int|
                0 <= i < named.skip(1).len() && (#[trigger] named.skip(1)[i]).1 == k && named.skip(
                    1,
                )[i].0 == named_by(named.skip(1), k)->Some_0;
            assert(named[i + 1] == named.skip(1)[i]);
        }
    }
}

/// `code_of` of a character no entry has is `None`.
pub proof fn lemma_code_of_none(named: Seq<(char, char)>, c: char)
    requires
        forall|i: int| 0 <= i < named.len() ==> (#[trigger] named[i]).0 != c,
    ensures
        code_of(named, c) is None,
    decreases named.len(),
{
    if named.len() > 0 {
        let rest = named.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).0 != c by {
            assert(rest[i] == named[i + 1]);
        }
        lemma_code_of_none(rest, c);
    }
}

/// One character more: its escape follows what was written so far.
proof fn lemma_written_push(t: Escapes, s: Seq<char>, c: char)
    ensures
        written(t, s.push(c)) == written(t, s) + escaped(t, c),
    decreases s.len(),
{
    reveal_with_fuel(written, 2);
    if s.len() == 0 {
        assert(s.push(c).skip(1) =~= Seq::<char>::empty());
        assert(s.push(c)[0] == c);
        assert(escaped(t, c) + Seq::<char>::empty() =~= escaped(t, c));
    } else {
        assert(s.push(c).skip(1) =~= s.skip(1).push(c));
        lemma_written_push(t, s.skip(1), c);
        assert(s.push(c)[0] == s[0]);
        assert(escaped(t, s[0]) + (written(t, s.skip(1)) + escaped(t, c)) =~= (escaped(t, s[0])
            + written(t, s.skip(1))) + escaped(t, c));
    }
}

/// What the writer puts reads back as the text, and leaves nothing bare.
pub proof fn lemma_read_written(t: Escapes, s: Seq<char>)
    requires
        well_formed(t),
    ensures
        read(t, written(t, s)) == Some(s),
        no_bare(t, written(t, s)),
    decreases s.len(),
{
    reveal_with_fuel(written, 2);
    if s.len() > 0 {
        let c = s[0];
        let tail = s.skip(1);
        lemma_read_written(t, tail);
        let after = written(t, tail);
        let r = written(t, s);
        assert(r =~= escaped(t, c) + after);
        assert(seq![c] + tail =~= s);
        match code_of(t.named@, c) {
            Some(k) => {
                lemma_code_reads_back(t, c);
                assert(r[0] == t.escape);
                assert(r[1] == k);
                assert(r.skip(2) =~= after);
            },
            None => {
                // The escape character has a code, so `c` is not it.
                assert(c != t.escape);
                assert(r[0] == c);
                assert(r.skip(1) =~= after);
            },
        }
    } else {
        assert(written(t, s) =~= Seq::<char>::empty());
    }
}

/// What `read` returns is what the writer would write that text from: the
/// converse of `lemma_read_written`. A reader that accepts a text accepts only
/// what `write` produces, so two texts never read to the same value
/// (the writer is injective) and a text `read` refuses is no writer's output.
pub proof fn lemma_written_read(t: Escapes, r: Seq<char>)
    requires
        well_formed(t),
        read(t, r) is Some,
    ensures
        written(t, read(t, r)->Some_0) == r,
    decreases r.len(),
{
    reveal_with_fuel(written, 2);
    reveal_with_fuel(read, 2);
    if r.len() > 0 {
        if r[0] == t.escape {
            let rest = r.skip(2);
            lemma_written_read(t, rest);
            let c = named_by(t.named@, r[1])->Some_0;
            let tail = read(t, rest)->Some_0;
            lemma_named_by_index_of(t.named@, r[1]);
            let i = choose|i: int|
                0 <= i < t.named@.len() && (#[trigger] t.named@[i]).1 == r[1] && t.named@[i].0 == c;
            lemma_code_of_at(t.named@, i);
            assert(code_of(t.named@, c) == Some(r[1]));
            let s = seq![c] + tail;
            assert(s.skip(1) =~= tail);
            assert(s[0] == c);
            assert(r =~= seq![t.escape, r[1]] + rest);
        } else {
            let rest = r.skip(1);
            lemma_written_read(t, rest);
            lemma_code_of_none_of_not_must(t, r[0]);
            let tail = read(t, rest)->Some_0;
            let s = seq![r[0]] + tail;
            assert(s.skip(1) =~= tail);
            assert(s[0] == r[0]);
            assert(r =~= seq![r[0]] + rest);
        }
    }
}

/// A character the table does not escape has no code.
proof fn lemma_code_of_none_of_not_must(t: Escapes, c: char)
    requires
        !must(t, c),
    ensures
        code_of(t.named@, c) is None,
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    const KQL: Escapes = Escapes {
        escape: '\\',
        named: &[
            ('\\', '\\'),
            ('"', '"'),
            ('\n', 'n'),
            ('\r', 'r'),
            ('\t', 't'),
        ],
    };

    /// `read` as code, for the tests: the canonical decoder.
    fn read_back(t: &Escapes, r: &str) -> Option<String> {
        let mut out = String::new();
        let mut chars = r.chars();
        while let Some(c) = chars.next() {
            if c == t.escape {
                let k = chars.next()?;
                out.push(t.named.iter().find(|(_, code)| *code == k)?.0);
            } else if code(t, c).is_some() {
                return None;
            } else {
                out.push(c);
            }
        }
        Some(out)
    }

    #[test]
    fn a_table_escapes_its_characters_and_nothing_else() {
        assert_eq!(write(&KQL, ""), "");
        assert_eq!(write(&KQL, "plain é😀"), "plain é😀");
        assert_eq!(
            write(&KQL, "C:\\Temp\t\"x\"\r\n"),
            "C:\\\\Temp\\t\\\"x\\\"\\r\\n"
        );
        assert_eq!(code(&KQL, '\n'), Some('n'));
        assert_eq!(code(&KQL, '\t'), Some('t'));
        assert_eq!(code(&KQL, 'n'), None);
        let mut out = String::from("\"");
        write_into(&KQL, "a\"b", &mut out);
        assert_eq!(out, "\"a\\\"b");
    }

    #[test]
    fn every_text_reads_back() {
        let alphabet = ['a', '\\', '"', '\n', '\r', '\t', 'n', 't', 'é', '😀'];
        let mut texts = vec![String::new()];
        let mut last = texts.clone();
        for _ in 0..4 {
            last = last
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(last.iter().cloned());
        }
        for text in texts {
            let written = write(&KQL, &text);
            assert_eq!(read_back(&KQL, &written).as_deref(), Some(text.as_str()));
        }
        // A bare character the table escapes, or an escape with no code, is
        // no written text.
        assert_eq!(read_back(&KQL, "a\"b"), None);
        assert_eq!(read_back(&KQL, "a\\"), None);
        assert_eq!(read_back(&KQL, "\\x"), None);
    }
}
