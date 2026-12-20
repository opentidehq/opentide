//! The CI annotations' percent escapes (#2924): GitHub's workflow commands
//! (`@actions/core`: `%25`, `%0D`, `%0A`, and `%3A`, `%2C` in a property) and
//! Azure's logging commands (`azure-pipelines-task-lib`: `%AZP25`, `%0D`,
//! `%0A`, and `%3B`, `%5D` in a property).
//!
//! Their codes are more than one character after the `%`, so they are not
//! `opentide_core::escape`'s table (one character after the escape, #2920):
//! a [`Percent`] table maps a character to a code that starts with `%`, and
//! no code is a prefix of another, so a reader takes the one code that starts
//! where it is.
//!
//! Proved with Verus (`cargo xtask verify`), for each of the four tables and
//! every text: the output is each character's code or the character
//! (`written`); `read`, the table run backwards, gives the text back; and
//! every character of the output is a `%` or one the table does not escape
//! (`safe`), so a message holds no CR or LF and a property no `:` and `,`
//! (GitHub) or `;` and `]` (Azure) that could end it or start a command.

use vstd::prelude::*;
use vstd::string::StringExecFns;

/// A table of percent escapes: each character escaped, and its code.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Percent {
    /// The characters escaped, each with the code written for it; the first
    /// entry for a character is the one written.
    pub named: &'static [(char, &'static str)],
}

/// The code of `ch` in `table`, the first entry for it.
#[verus_spec(r =>
    ensures
        r is None == (code_of(table.named@, ch) is None),
        r matches Some(k) ==> code_of(table.named@, ch) == Some(k@),
)]
fn code(table: &Percent, ch: char) -> Option<&'static str> {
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
        assert(named@.skip(at as int) =~= Seq::<(char, &'static str)>::empty());
    }
    None
}

/// `text` escaped by `table`.
///
/// Proved: `written`, which `read` gives back as `text`, and `safe`.
#[verus_spec(r =>
    requires
        well_formed(*table),
    ensures
        r@ == written(*table, text@),
        read(*table, r@) == Some(text@),
        safe(*table, r@),
)]
pub fn write(table: &Percent, text: &str) -> String {
    let mut out = String::new();
    proof_decl! { let ghost mut done: Seq<char> = Seq::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            done == iter.history(),
            out@ == written(*table, done),
    ))]
    for c in text.chars() {
        proof! {
            lemma_written_push(*table, done, c);
            done = done.push(c);
        }
        match code(table, c) {
            Some(k) => out.append(k),
            None => out.push(c),
        }
    }
    proof! {
        assert(done =~= text@);
        lemma_read_written(*table, text@);
    }
    out
}

/// GitHub's message escapes: `%25`, `%0D`, `%0A`.
#[verus_verify]
const GITHUB_DATA: [(char, &str); 3] = [('%', "%25"), ('\r', "%0D"), ('\n', "%0A")];

/// GitHub's property escapes: the message's, and `%3A`, `%2C`.
#[verus_verify]
const GITHUB_PROPERTY: [(char, &str); 5] = [
    ('%', "%25"),
    ('\r', "%0D"),
    ('\n', "%0A"),
    (':', "%3A"),
    (',', "%2C"),
];

/// Azure's message escapes: `%AZP25`, `%0D`, `%0A`.
#[verus_verify]
const AZURE_DATA: [(char, &str); 3] = [('%', "%AZP25"), ('\r', "%0D"), ('\n', "%0A")];

/// Azure's property escapes: the message's, and `%3B`, `%5D`.
#[verus_verify]
const AZURE_PROPERTY: [(char, &str); 5] = [
    ('%', "%AZP25"),
    ('\r', "%0D"),
    ('\n', "%0A"),
    (';', "%3B"),
    (']', "%5D"),
];

/// GitHub's message table (`@actions/core`'s `escapeData`).
///
/// Proved well formed, and to escape `%`, CR and LF.
#[verus_spec(t => ensures well_formed(t), must(t, '%') && must(t, '\r') && must(t, '\n'))]
pub fn github_data() -> Percent {
    let t = Percent {
        named: &GITHUB_DATA,
    };
    proof! {
        reveal_strlit("%25");
        reveal_strlit("%0D");
        reveal_strlit("%0A");
        let n = t.named@;
        assert(n =~= seq![('%', "%25"), ('\r', "%0D"), ('\n', "%0A")]);
        assert forall|c: char| #[trigger] must(t, c) == (c == '%' || c == '\r' || c == '\n') by {
            lemma_must_upto5(t, c);
        }
        lemma_well_formed(t);
    }
    t
}

/// GitHub's property table (`escapeProperty`).
///
/// Proved well formed, and to escape `%`, CR, LF, `:` and `,`.
#[verus_spec(t =>
    ensures
        well_formed(t),
        must(t, '%') && must(t, '\r') && must(t, '\n') && must(t, ':') && must(t, ','),
)]
pub fn github_property() -> Percent {
    let t = Percent {
        named: &GITHUB_PROPERTY,
    };
    proof! {
        reveal_strlit("%25");
        reveal_strlit("%0D");
        reveal_strlit("%0A");
        reveal_strlit("%3A");
        reveal_strlit("%2C");
        let n = t.named@;
        assert(n =~= seq![
            ('%', "%25"),
            ('\r', "%0D"),
            ('\n', "%0A"),
            (':', "%3A"),
            (',', "%2C"),
        ]);
        assert forall|c: char| #[trigger]
            must(t, c) == (c == '%' || c == '\r' || c == '\n' || c == ':' || c == ',') by {
            lemma_must_upto5(t, c);
        }
        lemma_well_formed(t);
    }
    t
}

/// Azure's message table (`azure-pipelines-task-lib`'s data escapes).
///
/// Proved well formed, and to escape `%`, CR and LF.
#[verus_spec(t => ensures well_formed(t), must(t, '%') && must(t, '\r') && must(t, '\n'))]
pub fn azure_data() -> Percent {
    let t = Percent { named: &AZURE_DATA };
    proof! {
        reveal_strlit("%AZP25");
        reveal_strlit("%0D");
        reveal_strlit("%0A");
        let n = t.named@;
        assert(n =~= seq![('%', "%AZP25"), ('\r', "%0D"), ('\n', "%0A")]);
        assert forall|c: char| #[trigger] must(t, c) == (c == '%' || c == '\r' || c == '\n') by {
            lemma_must_upto5(t, c);
        }
        lemma_well_formed(t);
    }
    t
}

/// Azure's property table (the data escapes, and `;` and `]`).
///
/// Proved well formed, and to escape `%`, CR, LF, `;` and `]`.
#[verus_spec(t =>
    ensures
        well_formed(t),
        must(t, '%') && must(t, '\r') && must(t, '\n') && must(t, ';') && must(t, ']'),
)]
pub fn azure_property() -> Percent {
    let t = Percent {
        named: &AZURE_PROPERTY,
    };
    proof! {
        reveal_strlit("%AZP25");
        reveal_strlit("%0D");
        reveal_strlit("%0A");
        reveal_strlit("%3B");
        reveal_strlit("%5D");
        let n = t.named@;
        assert(n =~= seq![
            ('%', "%AZP25"),
            ('\r', "%0D"),
            ('\n', "%0A"),
            (';', "%3B"),
            (']', "%5D"),
        ]);
        assert forall|c: char| #[trigger]
            must(t, c) == (c == '%' || c == '\r' || c == '\n' || c == ';' || c == ']') by {
            lemma_must_upto5(t, c);
        }
        lemma_well_formed(t);
    }
    t
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The code of `c`: the first entry for it, `None` when it has none.
pub open spec fn code_of(named: Seq<(char, &'static str)>, c: char) -> Option<Seq<char>>
    decreases named.len(),
{
    if named.len() == 0 {
        None
    } else if named[0].0 == c {
        Some(named[0].1@)
    } else {
        code_of(named.skip(1), c)
    }
}

/// Whether `t` escapes `c`.
pub open spec fn must(t: Percent, c: char) -> bool {
    code_of(t.named@, c) is Some
}

/// Whether `a` is a prefix of `b`.
pub open spec fn prefix(a: Seq<char>, b: Seq<char>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) =~= a
}

/// The first entry whose code starts `r`: its character and the code's
/// length.
pub open spec fn match_at(named: Seq<(char, &'static str)>, r: Seq<char>) -> Option<(char, nat)>
    decreases named.len(),
{
    if named.len() == 0 {
        None
    } else if prefix(named[0].1@, r) {
        Some((named[0].0, named[0].1@.len()))
    } else {
        match_at(named.skip(1), r)
    }
}

/// A table that reads back: `%` is escaped; every code is a `%` and then
/// characters the table does not escape; no two entries share a character,
/// and no code is a prefix of another.
pub open spec fn well_formed(t: Percent) -> bool {
    let n = t.named@;
    &&& must(t, '%')
    &&& forall|i: int|
        #![trigger n[i]]
        0 <= i < n.len() ==> n[i].1@.len() >= 1 && n[i].1@[0] == '%' && forall|k: int|
            1 <= k < n[i].1@.len() ==> !must(t, #[trigger] n[i].1@[k])
    &&& forall|i: int, j: int|
        #![trigger n[i], n[j]]
        0 <= i < n.len() && 0 <= j < n.len() && i != j ==> n[i].0 != n[j].0 && !prefix(
            n[i].1@,
            n[j].1@,
        )
}

/// What the writer puts for `c`: its code, or `c`.
pub open spec fn escaped(t: Percent, c: char) -> Seq<char> {
    match code_of(t.named@, c) {
        Some(k) => k,
        None => seq![c],
    }
}

/// What the writer puts for `s`: each character escaped.
pub open spec fn written(t: Percent, s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        escaped(t, s[0]) + written(t, s.skip(1))
    }
}

/// The table run backwards: at a `%`, the code that starts there gives its
/// character; any other character is itself. `None` for a `%` no code
/// starts, and for a character the table escapes standing bare.
pub open spec fn read(t: Percent, r: Seq<char>) -> Option<Seq<char>>
    decreases r.len(),
{
    if r.len() == 0 {
        Some(Seq::empty())
    } else if r[0] == '%' {
        match match_at(t.named@, r) {
            Some((c, n)) => if n == 0 || n > r.len() {
                None
            } else {
                match read(t, r.skip(n as int)) {
                    Some(rest) => Some(seq![c] + rest),
                    None => None,
                }
            },
            None => None,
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

/// Every character of `r` is a `%` or one the table does not escape.
pub open spec fn safe(t: Percent, r: Seq<char>) -> bool {
    forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] == '%' || !must(t, r[i])
}

/// The issue's first Prove line, as a theorem (#2924): a character the table
/// escapes (not `%`, which starts every code) is nowhere in a `safe` text. A
/// message's table escapes CR and LF, a GitHub property's `:` and `,`, an
/// Azure property's `;` and `]`, so none is in what `write` returns.
pub proof fn lemma_safe_excludes(t: Percent, r: Seq<char>, c: char)
    requires
        safe(t, r),
        must(t, c),
        c != '%',
    ensures
        forall|i: int| 0 <= i < r.len() ==> r[i] != c,
{
    assert forall|i: int| 0 <= i < r.len() implies r[i] != c by {
        assert(r[i] == '%' || !must(t, r[i]));
    }
}

/// `code_of` finds an entry with `c` at an index, its first.
proof fn lemma_code_of_index(named: Seq<(char, &'static str)>, c: char)
    ensures
        code_of(named, c) matches Some(k) ==> exists|i: int|
            0 <= i < named.len() && (#[trigger] named[i]).0 == c && named[i].1@ == k,
    decreases named.len(),
{
    if named.len() > 0 && named[0].0 != c {
        lemma_code_of_index(named.skip(1), c);
        if code_of(named.skip(1), c) is Some {
            let i = choose|i: int|
                0 <= i < named.skip(1).len() && (#[trigger] named.skip(1)[i]).0 == c
                    && named.skip(1)[i].1@ == code_of(named.skip(1), c)->Some_0;
            assert(named[i + 1] == named.skip(1)[i]);
        }
    }
}

/// Two prefixes of one text: the shorter is a prefix of the longer.
proof fn lemma_prefixes(a: Seq<char>, b: Seq<char>, r: Seq<char>)
    requires
        prefix(a, r),
        prefix(b, r),
        a.len() <= b.len(),
    ensures
        prefix(a, b),
{
    assert(b.take(a.len() as int) =~= r.take(a.len() as int));
}

/// In a table whose codes are prefix-free, a code that starts `r` is the one
/// `match_at` finds.
proof fn lemma_match_at_index(named: Seq<(char, &'static str)>, r: Seq<char>, i: int)
    requires
        0 <= i < named.len(),
        prefix(named[i].1@, r),
        forall|a: int, b: int|
            #![trigger named[a], named[b]]
            0 <= a < named.len() && 0 <= b < named.len() && a != b ==> !prefix(
                named[a].1@,
                named[b].1@,
            ),
    ensures
        match_at(named, r) == Some((named[i].0, named[i].1@.len())),
    decreases named.len(),
{
    if i > 0 {
        if prefix(named[0].1@, r) {
            let (a, b) = (named[0].1@, named[i].1@);
            if a.len() <= b.len() {
                lemma_prefixes(a, b, r);
            } else {
                lemma_prefixes(b, a, r);
            }
            assert(false);
        }
        let rest = named.skip(1);
        assert(rest[i - 1] == named[i]);
        assert forall|a: int, b: int|
            #![trigger rest[a], rest[b]]
            0 <= a < rest.len() && 0 <= b < rest.len() && a != b implies !prefix(
                rest[a].1@,
                rest[b].1@,
            ) by {
            assert(rest[a] == named[a + 1]);
            assert(rest[b] == named[b + 1]);
        }
        lemma_match_at_index(rest, r, i - 1);
    }
}

/// What the writer puts reads back as the text, and is safe.
pub proof fn lemma_read_written(t: Percent, s: Seq<char>)
    requires
        well_formed(t),
    ensures
        read(t, written(t, s)) == Some(s),
        safe(t, written(t, s)),
    decreases s.len(),
{
    reveal_with_fuel(written, 2);
    if s.len() == 0 {
        assert(written(t, s) =~= Seq::<char>::empty());
    } else {
        let c = s[0];
        let tail = s.skip(1);
        lemma_read_written(t, tail);
        let after = written(t, tail);
        let r = written(t, s);
        let e = escaped(t, c);
        assert(r =~= e + after);
        assert(seq![c] + tail =~= s);
        let n = t.named@;
        match code_of(n, c) {
            Some(k) => {
                lemma_code_of_index(n, c);
                let i = choose|i: int| 0 <= i < n.len() && (#[trigger] n[i]).0 == c && n[i].1@ == k;
                assert(n[i] == n[i]);
                assert(k.len() >= 1 && k[0] == '%');
                assert(r.take(k.len() as int) =~= k);
                lemma_match_at_index(n, r, i);
                assert(r[0] == '%');
                assert(r.skip(k.len() as int) =~= after);
                assert forall|j: int| 0 <= j < r.len() implies #[trigger] r[j] == '%' || !must(
                    t,
                    r[j],
                ) by {
                    if j < k.len() {
                        assert(r[j] == k[j]);
                        if j >= 1 {
                            assert(!must(t, n[i].1@[j]));
                        }
                    } else {
                        assert(r[j] == after[j - k.len()]);
                    }
                }
            },
            None => {
                assert(c != '%');
                assert(r[0] == c);
                assert(r.skip(1) =~= after);
                assert forall|j: int| 0 <= j < r.len() implies #[trigger] r[j] == '%' || !must(
                    t,
                    r[j],
                ) by {
                    if j >= 1 {
                        assert(r[j] == after[j - 1]);
                    }
                }
            },
        }
    }
}

/// One character more: its escape follows what was written so far.
proof fn lemma_written_push(t: Percent, s: Seq<char>, c: char)
    ensures
        written(t, s.push(c)) == written(t, s) + escaped(t, c),
    decreases s.len(),
{
    reveal_with_fuel(written, 2);
    if s.len() == 0 {
        assert(s.push(c).skip(1) =~= Seq::<char>::empty());
        assert(escaped(t, c) + Seq::<char>::empty() =~= escaped(t, c));
    } else {
        assert(s.push(c).skip(1) =~= s.skip(1).push(c));
        lemma_written_push(t, s.skip(1), c);
        assert(escaped(t, s[0]) + (written(t, s.skip(1)) + escaped(t, c)) =~= (escaped(t, s[0])
            + written(t, s.skip(1))) + escaped(t, c));
    }
}

/// `must` written out: the characters of the table's entries.
proof fn lemma_must_of(t: Percent, c: char)
    ensures
        must(t, c) == exists|i: int| 0 <= i < t.named@.len() && (#[trigger] t.named@[i]).0 == c,
{
    let n = t.named@;
    if exists|i: int| 0 <= i < n.len() && (#[trigger] n[i]).0 == c {
        let i = choose|i: int| 0 <= i < n.len() && (#[trigger] n[i]).0 == c;
        lemma_code_of_some(n, c, i);
    } else {
        lemma_code_of_index(n, c);
    }
}

/// An entry with `c` at an index: `code_of` finds one.
proof fn lemma_code_of_some(named: Seq<(char, &'static str)>, c: char, i: int)
    requires
        0 <= i < named.len(),
        named[i].0 == c,
    ensures
        code_of(named, c) is Some,
    decreases named.len(),
{
    if named[0].0 != c {
        assert(named.skip(1)[i - 1] == named[i]);
        lemma_code_of_some(named.skip(1), c, i - 1);
    }
}

/// Two codes that differ at an index both have: neither is a prefix of the
/// other.
proof fn lemma_differ_at(a: Seq<char>, b: Seq<char>, k: int)
    requires
        0 <= k < a.len(),
        0 <= k < b.len(),
        a[k] != b[k],
    ensures
        !prefix(a, b),
        !prefix(b, a),
{
    if prefix(a, b) {
        assert(b.take(a.len() as int)[k] == b[k]);
    }
    if prefix(b, a) {
        assert(a.take(b.len() as int)[k] == a[k]);
    }
}

/// A table of codes of three characters or more, each `%` and then
/// characters it does not escape, any two differing at their second or
/// third character, with `%` and no character twice: well formed.
proof fn lemma_well_formed(t: Percent)
    requires
        must(t, '%'),
        forall|i: int|
            #![trigger t.named@[i]]
            0 <= i < t.named@.len() ==> t.named@[i].1@.len() >= 3 && t.named@[i].1@[0] == '%'
                && forall|k: int|
                1 <= k < t.named@[i].1@.len() ==> !must(t, #[trigger] t.named@[i].1@[k]),
        forall|i: int, j: int|
            #![trigger t.named@[i], t.named@[j]]
            0 <= i < t.named@.len() && 0 <= j < t.named@.len() && i != j ==> t.named@[i].0
                != t.named@[j].0 && (t.named@[i].1@[1] != t.named@[j].1@[1] || t.named@[i].1@[2]
                != t.named@[j].1@[2]),
    ensures
        well_formed(t),
{
    let n = t.named@;
    assert forall|i: int, j: int|
        #![trigger n[i], n[j]]
        0 <= i < n.len() && 0 <= j < n.len() && i != j implies n[i].0 != n[j].0 && !prefix(
            n[i].1@,
            n[j].1@,
        ) by {
        let k: int = if n[i].1@[1] != n[j].1@[1] {
            1
        } else {
            2
        };
        lemma_differ_at(n[i].1@, n[j].1@, k);
    }
}

/// `must` of a table of five entries or fewer, written out.
proof fn lemma_must_upto5(t: Percent, c: char)
    requires
        1 <= t.named@.len() <= 5,
    ensures
        must(t, c) == ((c == t.named@[0].0) || (t.named@.len() > 1 && c == t.named@[1].0) || (
        t.named@.len() > 2 && c == t.named@[2].0) || (t.named@.len() > 3 && c == t.named@[3].0)
            || (t.named@.len() > 4 && c == t.named@[4].0)),
{
    let n = t.named@;
    lemma_must_of(t, c);
    if c == n[0].0 {
        assert(n[0].0 == c);
    }
    if n.len() > 1 && c == n[1].0 {
        assert(n[1].0 == c);
    }
    if n.len() > 2 && c == n[2].0 {
        assert(n[2].0 == c);
    }
    if n.len() > 3 && c == n[3].0 {
        assert(n[3].0 == c);
    }
    if n.len() > 4 && c == n[4].0 {
        assert(n[4].0 == c);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The `replace` chains the four escapers were before they moved onto
    /// the tables (#2924): the tables write exactly what they wrote.
    fn chains(text: &str) -> [String; 4] {
        let github = text
            .replace('%', "%25")
            .replace('\r', "%0D")
            .replace('\n', "%0A");
        let azure = text
            .replace('%', "%AZP25")
            .replace('\r', "%0D")
            .replace('\n', "%0A");
        [
            github.clone(),
            github.replace(':', "%3A").replace(',', "%2C"),
            azure.clone(),
            azure.replace(';', "%3B").replace(']', "%5D"),
        ]
    }

    /// `read` as code, for the tests: at a `%` the one code that starts there.
    fn read_back(table: &Percent, text: &str) -> Option<String> {
        let mut out = String::new();
        let mut rest = text;
        while let Some(c) = rest.chars().next() {
            if c == '%' {
                let (ch, code) = table
                    .named
                    .iter()
                    .find(|(_, code)| rest.starts_with(code))?;
                out.push(*ch);
                rest = rest.get(code.len()..)?;
            } else if table.named.iter().any(|(ch, _)| *ch == c) {
                return None;
            } else {
                out.push(c);
                rest = rest.get(c.len_utf8()..)?;
            }
        }
        Some(out)
    }

    #[test]
    fn each_table_escapes_exactly_its_characters() {
        let text = "a%b\r\nc:d,e;f]g é😀";
        assert_eq!(write(&github_data(), text), "a%25b%0D%0Ac:d,e;f]g é😀");
        assert_eq!(
            write(&github_property(), text),
            "a%25b%0D%0Ac%3Ad%2Ce;f]g é😀"
        );
        assert_eq!(write(&azure_data(), text), "a%AZP25b%0D%0Ac:d,e;f]g é😀");
        assert_eq!(
            write(&azure_property(), text),
            "a%AZP25b%0D%0Ac:d,e%3Bf%5Dg é😀"
        );
        assert_eq!(write(&github_data(), ""), "");
    }

    /// Every text of up to four characters from the escaped ones and a few
    /// others: each table writes what its `replace` chain wrote, and its
    /// output reads back as the text.
    #[test]
    fn every_text_matches_the_old_escapes_and_reads_back() {
        let alphabet = [
            '%', '\r', '\n', ':', ',', ';', ']', 'a', '2', '5', 'A', 'Z', 'é',
        ];
        let mut texts = vec![String::new()];
        let mut last = texts.clone();
        for _ in 0..4 {
            last = last
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(last.iter().cloned());
        }
        let tables = [
            github_data(),
            github_property(),
            azure_data(),
            azure_property(),
        ];
        for text in texts {
            let old = chains(&text);
            for (table, expected) in tables.iter().zip(old.iter()) {
                let out = write(table, &text);
                assert_eq!(&out, expected, "{text:?}");
                assert_eq!(read_back(table, &out).as_deref(), Some(text.as_str()));
            }
        }
        // A bare `%`, or a character the table escapes, is no written text.
        assert_eq!(read_back(&github_data(), "%2"), None);
        assert_eq!(read_back(&github_property(), "a:b"), None);
    }
}
