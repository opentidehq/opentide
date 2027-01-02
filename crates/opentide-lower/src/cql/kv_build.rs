//! The texts of `kvParse()`'s two expressions: how a text writes a pair ([`Pairs`]),
//! and the expression that finds a key's value ([`Pairs::pattern`]). With the
//! defaults (`separatorPadding=unknown`, `onDuplicate=keepLast`, no `excludeEmpty`)
//! they are proved to be the texts that `flow::kv_text` and `flow::kv_holds` are
//! about.

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::flow::kv_found::a_key;
#[cfg(verus_keep_ghost)]
use super::flow::kv_holds;
#[cfg(verus_keep_ghost)]
use super::flow::kv_reads::{class_text, spelled};
#[cfg(verus_keep_ghost)]
use super::flow::kv_text as said;
#[cfg(verus_keep_ghost)]
use super::meaning::values::ascii_punctuation;

verus! {

/// A text as [`literal`] writes it.
pub(super) closed spec fn literal_of(t: Text) -> Text
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        (if ascii_punctuation(t[0]) && t[0] != '<' && t[0] != '>' {
            seq!['\\', t[0]]
        } else {
            seq![t[0]]
        }) + literal_of(t.skip(1))
    }
}

/// A key of a letter, a digit, `_` or `.` is written as the proofs have it.
proof fn lemma_escaped(t: Text)
    requires
        forall|i: int| 0 <= i < t.len() ==> super::stages::parsed::kv_key(#[trigger] t[i]),
    ensures
        literal_of(t) == said::escaped(t),
    decreases t.len(),
{
    if t.len() > 0 {
        assert(super::stages::parsed::kv_key(t[0]));
        let rest = t.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies super::stages::parsed::kv_key(
            #[trigger] rest[i],
        ) by {
            assert(rest[i] == t[i + 1]);
        }
        lemma_escaped(rest);
    }
}

} // verus!

/// A text as an expression that matches it and nothing else, also in a class.
/// `<` and `>` have no meaning of their own where a text stands here, and a
/// module reads no `\` before them.
#[verus_spec(r =>
    ensures
        r@ == literal_of(of@),
)]
pub(super) fn literal(of: &str) -> String {
    let mut out = String::new();
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ + literal_of(of@.skip(iter.index() as int)) =~= literal_of(of@),
    ))]
    for c in of.chars() {
        proof_decl! { let ghost (before, rest) = (out@, of@.skip(iter.index() as int)); }
        let mark = matches!(c, '!'..='/' | ':'..='@' | '['..='`' | '{'..='~');
        if mark && c != '<' && c != '>' {
            out.push('\\');
        }
        out.push(c);
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= of@.skip(iter.index() as int + 1));
            assert(out@ + literal_of(rest.skip(1)) =~= before + literal_of(rest));
        }
    }
    proof! { assert(out@ + literal_of(of@.skip(of@.len() as int)) =~= out@); }
    out
}

verus! {

// Each class of the expressions, character by character.
proof fn lemma_key_class()
    ensures
        class_text(true, said::key_ms()) =~= seq![
            '[',
            '^',
            '\\',
            's',
            ',',
            '=',
            '"',
            '\'',
            '\\',
            '\\',
            '(',
            ')',
            '\\',
            '[',
            '\\',
            ']',
            '{',
            '}',
            '<',
            '>',
            ';',
            '|',
            '&',
            ']',
        ],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_plain_class()
    ensures
        class_text(true, said::plain_ms()) =~= seq![
            '[',
            '^',
            '\\',
            's',
            ',',
            '=',
            '"',
            '\'',
            '\\',
            '\\',
            '(',
            ')',
            '\\',
            '[',
            '\\',
            ']',
            '{',
            '}',
            '<',
            '>',
            ';',
            '&',
            ']',
        ],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_space_class()
    ensures
        class_text(false, said::space_ms()) =~= seq!['[', '\\', 's', ',', ']'],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_word_class()
    ensures
        class_text(true, said::word_ms()) =~= seq![
            '[',
            '^',
            '\\',
            's',
            ',',
            '=',
            '"',
            '\'',
            '\\',
            '\\',
            ']',
        ],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_mark_class()
    ensures
        class_text(false, said::mark_ms()) =~= seq!['[', '.', ':', '!', '?', ']'],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_name_d_class()
    ensures
        class_text(true, said::name_ms('"')) =~= seq!['[', '^', '"', '\\', '\\', '=', ']'],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_name_s_class()
    ensures
        class_text(true, said::name_ms('\'')) =~= seq!['[', '^', '\'', '\\', '\\', '=', ']'],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_in_d_class()
    ensures
        class_text(true, said::in_ms('"')) =~= seq!['[', '^', '"', '\\', '\\', ']'],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_in_s_class()
    ensures
        class_text(true, said::in_ms('\'')) =~= seq!['[', '^', '\'', '\\', '\\', ']'],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_not_d_class()
    ensures
        class_text(true, said::not_ms('"')) =~= seq!['[', '^', '"', ']'],
{
    reveal_with_fuel(spelled, 20);
}

proof fn lemma_not_s_class()
    ensures
        class_text(true, said::not_ms('\'')) =~= seq!['[', '^', '\'', ']'],
{
    reveal_with_fuel(spelled, 20);
}

} // verus!

verus! {

// The pieces of the expressions, each put together.
proof fn lemma_keys(quoted: Text, bare: Text)
    requires
        quoted =~= seq![
            '(',
            '?',
            ':',
            '"',
            '[',
            '^',
            '"',
            '\\',
            '\\',
            '=',
            ']',
            '+',
            '"',
            '|',
            '\'',
            '[',
            '^',
            '\'',
            '\\',
            '\\',
            '=',
            ']',
            '+',
            '\'',
            '|',
        ],
        bare =~= seq![
            '[',
            '^',
            '\\',
            's',
            ',',
            '=',
            '"',
            '\'',
            '\\',
            '\\',
            '(',
            ')',
            '\\',
            '[',
            '\\',
            ']',
            '{',
            '}',
            '<',
            '>',
            ';',
            '|',
            '&',
            ']',
            '+',
            ')',
        ],
    ensures
        quoted + bare == said::keys_text(),
{
    lemma_name_d_class();
    lemma_name_s_class();
    lemma_key_class();
    assert(quoted + bare =~= said::keys_text());
}

proof fn lemma_raw(run: Text, more: Text, end: Text)
    requires
        run =~= seq![
            '[',
            '^',
            '\\',
            's',
            ',',
            '=',
            '"',
            '\'',
            '\\',
            '\\',
            '(',
            ')',
            '\\',
            '[',
            '\\',
            ']',
            '{',
            '}',
            '<',
            '>',
            ';',
            '&',
            ']',
            '+',
        ],
        more =~= seq![
            '(',
            '?',
            ':',
            '=',
            '[',
            '^',
            '\\',
            's',
            ',',
            '=',
            '"',
            '\'',
            '\\',
            '\\',
            '(',
            ')',
            '\\',
            '[',
            '\\',
            ']',
            '{',
            '}',
            '<',
            '>',
            ';',
            '&',
            ']',
            '+',
            ')',
            '*',
        ],
        end =~= seq!['(', '?', '<', '!', '[', '.', ':', '!', '?', ']', ')'],
    ensures
        run + more + end == said::raw_text(),
{
    lemma_plain_class();
    lemma_mark_class();
    assert(run + more + end =~= said::raw_text());
}

proof fn lemma_part(open: Text, quoted: Text, words: Text)
    requires
        open =~= seq!['(', '?', ':'],
        quoted =~= seq![
            '(',
            '?',
            ':',
            '"',
            '[',
            '^',
            '"',
            '\\',
            '\\',
            ']',
            '*',
            '"',
            '|',
            '\'',
            '[',
            '^',
            '\'',
            '\\',
            '\\',
            ']',
            '*',
            '\'',
            '|',
        ],
        words =~= seq![
            ')',
            '|',
            '[',
            '^',
            '\\',
            's',
            ',',
            '=',
            '"',
            '\'',
            '\\',
            '\\',
            ']',
            '+',
            ')',
        ],
    ensures
        open + said::keys_text() + open + said::sign_text() + quoted + said::raw_text() + seq![')']
            + words == said::part_text(),
{
    hide(said::keys_text);
    hide(said::raw_text);
    hide(said::sign_text);
    lemma_in_d_class();
    lemma_in_s_class();
    lemma_word_class();
    assert(open + said::keys_text() + open + said::sign_text() + quoted + said::raw_text() + seq![
        ')',
    ] + words =~= said::part_text());
}

proof fn lemma_text(front: Text, back: Text)
    requires
        front =~= seq!['(', '?', 's', ')', '^', '[', '\\', 's', ',', ']', '*', '(', '?', ':'],
        back =~= seq!['(', '?', ':', '[', '\\', 's', ',', ']', '+', '|', '$', ')', ')', '*', '$'],
    ensures
        front + said::part_text() + back == kv_holds::pattern(),
{
    lemma_space_class();
    assert(front + said::part_text() + back =~= kv_holds::pattern());
}

proof fn lemma_value(open: Text, double: Text, single: Text, bare: Text, end: Text)
    requires
        open =~= seq!['(', '?', ':'],
        double =~= seq!['(', '?', ':', '"', '(', '[', '^', '"', ']'],
        single =~= seq![')', '"', '|', '\'', '(', '[', '^', '\'', ']'],
        bare =~= seq![')', '\'', '|', '('],
        end =~= seq![')', ')', '(', '?', '=', '[', '\\', 's', ',', ']', '|', '$', ')'],
    ensures
        open + said::sign_text() + double + seq!['*'] + single + seq!['*'] + bare + said::raw_text()
            + end + seq![')'] == said::value_text(),
{
    hide(said::raw_text);
    hide(said::sign_text);
    lemma_not_d_class();
    lemma_not_s_class();
    lemma_space_class();
    assert(open + said::sign_text() + double + seq!['*'] + single + seq!['*'] + bare
        + said::raw_text() + end + seq![')'] =~= said::value_text());
}

/// The whole expression for a key.
proof fn lemma_pattern(
    name: Text,
    front: Text,
    apart: Text,
    open: Text,
    double: Text,
    single: Text,
    end: Text,
)
    requires
        front =~= seq!['(', '?', 's', ')', '^', '[', '\\', 's', ',', ']', '*', '(', '?', ':'],
        apart =~= seq!['[', '\\', 's', ',', ']', '+', ')'],
        open =~= seq!['(', '?', ':'],
        double =~= seq!['|', '"'],
        single =~= seq!['"', '|', '\''],
        end =~= seq!['\'', ')'],
    ensures
        front + said::part_text() + apart + seq!['*'] + said::behind_text() + open + said::escaped(
            name,
        ) + double + said::escaped(name) + single + said::escaped(name) + end + said::value_text()
            == said::pattern(name),
{
    hide(said::part_text);
    hide(said::behind_text);
    hide(said::value_text);
    hide(said::escaped);
    lemma_space_class();
    assert(front + said::part_text() + apart + seq!['*'] + said::behind_text() + open
        + said::escaped(name) + double + said::escaped(name) + single + said::escaped(name) + end
        + said::value_text() =~= said::pattern(name));
}

} // verus!

/// A key of `kvParse()` as a text writes it.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + said::keys_text(),
)]
fn keys(out: &mut String) {
    let quoted = r#"(?:"[^"\\=]+"|'[^'\\=]+'|"#;
    let bare = r#"[^\s,="'\\()\[\]{}<>;|&]+)"#;
    proof! {
        reveal_strlit(r#"(?:"[^"\\=]+"|'[^'\\=]+'|"#);
        reveal_strlit(r#"[^\s,="'\\()\[\]{}<>;|&]+)"#);
        lemma_keys(quoted@, bare@);
    }
    out.push_str(quoted);
    out.push_str(bare);
}

/// A value without quotes: the vendor's own queries have a `|` in one. An `=` in
/// it is of the value. A mark at its end may be the sentence's.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + said::raw_text(),
)]
fn plain(out: &mut String) {
    let run = r#"[^\s,="'\\()\[\]{}<>;&]+"#;
    let more = r#"(?:=[^\s,="'\\()\[\]{}<>;&]+)*"#;
    let end = "(?<![.:!?])";
    proof! {
        reveal_strlit(r#"[^\s,="'\\()\[\]{}<>;&]+"#);
        reveal_strlit(r#"(?:=[^\s,="'\\()\[\]{}<>;&]+)*"#);
        reveal_strlit("(?<![.:!?])");
        lemma_raw(run@, more@, end@);
    }
    out.push_str(run);
    out.push_str(more);
    out.push_str(end);
}

/// One part of a text: a pair, or a word.
#[verus_spec(r =>
    ensures
        sign@ == said::sign_text() && bare@.len() == 0 ==> r@ == said::part_text(),
)]
fn part_of(sign: &str, bare: &str) -> String {
    let open = "(?:";
    let quoted = r#"(?:"[^"\\]*"|'[^'\\]*'|"#;
    let words = r#")|[^\s,="'\\]+)"#;
    proof! {
        reveal_strlit("(?:");
        reveal_strlit(r#"(?:"[^"\\]*"|'[^'\\]*'|"#);
        reveal_strlit(r#")|[^\s,="'\\]+)"#);
    }
    let mut out = open.to_owned();
    keys(&mut out);
    out.push_str(open);
    out.push_str(sign);
    out.push_str(quoted);
    plain(&mut out);
    out.push(')');
    out.push_str(bare);
    out.push_str(words);
    proof! {
        if sign@ == said::sign_text() && bare@.len() == 0 {
            assert(bare@ =~= Seq::<char>::empty());
            lemma_part(open@, quoted@, words@);
        }
    }
    out
}

/// A text whose parts are all in the forms that leave no doubt.
#[verus_spec(r =>
    ensures
        part@ == said::part_text() ==> r@ == kv_holds::pattern(),
)]
fn text_of(part: &str) -> String {
    let front = r"(?s)^[\s,]*(?:";
    let back = r"(?:[\s,]+|$))*$";
    proof! {
        reveal_strlit(r"(?s)^[\s,]*(?:");
        reveal_strlit(r"(?:[\s,]+|$))*$");
    }
    let mut out = front.to_owned();
    out.push_str(part);
    out.push_str(back);
    proof! {
        if part@ == said::part_text() {
            lemma_text(front@, back@);
        }
    }
    out
}

/// What stands after a key.
#[verus_spec(r =>
    ensures
        sign@ == said::sign_text() && many@ == seq!['*'] && empty@.len() == 0 ==> r@
            == said::value_text(),
)]
fn value_of(sign: &str, many: &str, empty: &str) -> String {
    let open = "(?:";
    let double = r#"(?:"([^"]"#;
    let single = r#")"|'([^']"#;
    let bare = r")'|(";
    let end = r"))(?=[\s,]|$)";
    proof! {
        reveal_strlit("(?:");
        reveal_strlit(r#"(?:"([^"]"#);
        reveal_strlit(r#")"|'([^']"#);
        reveal_strlit(r")'|(");
        reveal_strlit(r"))(?=[\s,]|$)");
    }
    let mut out = open.to_owned();
    out.push_str(sign);
    out.push_str(double);
    out.push_str(many);
    out.push_str(single);
    out.push_str(many);
    out.push_str(bare);
    plain(&mut out);
    out.push_str(end);
    out.push_str(empty);
    out.push(')');
    proof! {
        if sign@ == said::sign_text() && many@ == seq!['*'] && empty@.len() == 0 {
            assert(empty@ =~= Seq::<char>::empty());
            lemma_value(open@, double@, single@, bare@, end@);
        }
    }
    out
}

/// How a text of `kvParse()` writes a pair.
#[verus_verify]
pub(super) struct Pairs {
    /// One part of a text: a pair, or a word.
    pub(super) part: String,
    /// A text whose parts are all in the forms that leave no doubt: words and
    /// pairs, apart by spaces or commas.
    pub(super) text: String,
    /// What must hold where a key starts.
    pub(super) start: &'static str,
    /// What stands after a key, in a group for each way a value is written.
    pub(super) value: String,
    pub(super) groups: u32,
    /// Whether `key = value` is a pair (`separatorPadding`).
    pub(super) spaced: bool,
}

verus! {

/// The pairs of `separatorPadding=unknown` without `excludeEmpty`.
pub(super) open spec fn defaults(p: Pairs) -> bool {
    &&& p.spaced
    &&& p.part@ == said::part_text()
    &&& p.text@ == kv_holds::pattern()
    &&& p.start@ == said::behind_text()
    &&& p.value@ == said::value_text()
    &&& p.groups == 3
}

} // verus!

#[verus_verify]
impl Pairs {
    /// `spaced` is whether `key = value` is a pair, or else a key with an
    /// empty value. With `no_empty` a pair with an empty value is none: the key
    /// is taken where it has a value, also behind or before that pair.
    #[verus_spec(r =>
        ensures
            spaced && !no_empty ==> defaults(r),
            r.groups == 3 || r.groups == 4,
    )]
    pub(super) fn new(spaced: bool, no_empty: bool) -> Self {
        let (start, sign, bare, empty) = if spaced {
            // What stands after ` = ` is a value.
            ("(?<! = )", "(?: = |=)", "", "")
        } else {
            ("", "=", "| =(?= [^\\s,=])", "| =(?= [^\\s,=])()")
        };
        let part = part_of(sign, bare);
        let text = text_of(&part);
        let (many, empty) = if no_empty { ("+", "") } else { ("*", empty) };
        let value = value_of(sign, many, empty);
        let groups = if empty.unicode_len() == 0 { 3 } else { 4 };
        proof! {
            reveal_strlit("(?<! = )");
            reveal_strlit("(?: = |=)");
            reveal_strlit("");
            reveal_strlit("*");
            if spaced && !no_empty {
                assert(sign@ =~= said::sign_text());
                assert(many@ =~= seq!['*']);
                assert(start@ =~= said::behind_text());
            }
        }
        Self {
            part,
            text,
            start,
            value,
            groups,
            spaced,
        }
    }

    /// The expression that finds a key's value: `first` of it, or else the last.
    #[verus_spec(r =>
        ensures
            defaults(*self) && !first && a_key(key@) ==> r@ == said::pattern(key@),
    )]
    pub(super) fn pattern(&self, key: &str, first: bool) -> String {
        // What stands before the key: as few parts as can be for the first of
        // it, and as many for the last. A key is taken where a part starts, so
        // never inside a value in quotes.
        let skip = if first { "*?" } else { "*" };
        proof_decl! { let ghost key_in = key; }
        let key = literal(key);
        let front = r"(?s)^[\s,]*(?:";
        let apart = r"[\s,]+)";
        let open = "(?:";
        let double = r#"|""#;
        let single = r#""|'"#;
        let end = "')";
        let mut out = front.to_owned();
        out.push_str(&self.part);
        out.push_str(apart);
        out.push_str(skip);
        out.push_str(self.start);
        out.push_str(open);
        out.push_str(&key);
        out.push_str(double);
        out.push_str(&key);
        out.push_str(single);
        out.push_str(&key);
        out.push_str(end);
        out.push_str(&self.value);
        proof! {
            if defaults(*self) && !first && a_key(key_in@) {
                lemma_escaped(key_in@);
                reveal_strlit("*");
                reveal_strlit(r"(?s)^[\s,]*(?:");
                reveal_strlit(r"[\s,]+)");
                reveal_strlit("(?:");
                reveal_strlit(r#"|""#);
                reveal_strlit(r#""|'"#);
                reveal_strlit("')");
                assert(skip@ =~= seq!['*']);
                lemma_pattern(key_in@, front@, apart@, open@, double@, single@, end@);
            }
        }
        out
    }
}
