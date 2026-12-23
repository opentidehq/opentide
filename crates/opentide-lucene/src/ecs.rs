//! ECS checks for an Elastic `query_string` that reads ECS indices (the
//! caller decides, with `opentide_ecs::indices_are_ecs`). Elastic Security
//! runs `query_string` with `lenient: false`, so a term the field's type
//! cannot parse, and a wildcard, regexp, or fuzzy term on a number, date, ip,
//! or boolean field, fail the search
//! (`crates/testdata/oracles/elasticsearch/lucene`).

use crate::check::Cx;
use crate::syntax::SyntaxKind as K;
use crate::tree::{Node, Tree, walk_with_ancestors};
use opentide_core::escape::Escapes;
#[cfg(verus_keep_ghost)]
use opentide_core::escape::{code_of, named_by, no_bare, read, well_formed};
use opentide_core::{Diagnostic, LineIndex};
use opentide_ecs::ValueType;
use std::cell::OnceCell;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The entries of [`lucene_escapes`].
#[verus_verify]
const LUCENE_NAMED: [(char, char); 19] = [
    ('\\', '\\'),
    ('+', '+'),
    ('-', '-'),
    ('!', '!'),
    ('(', '('),
    (')', ')'),
    (':', ':'),
    ('^', '^'),
    ('[', '['),
    (']', ']'),
    ('"', '"'),
    ('{', '{'),
    ('}', '}'),
    ('~', '~'),
    ('*', '*'),
    ('?', '?'),
    ('|', '|'),
    ('&', '&'),
    ('/', '/'),
];

/// Lucene's escape table (`opentide_core::escape`): a backslash, then the
/// special it escapes.
///
/// Proved: the table is `lucene_named` after `\`, and well formed. No
/// writer uses it yet; `lemma_lucene_value_agrees` holds `unescape` to it,
/// and a test writes with it and reads back.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the table unescape is proved against (#2927); no Lucene writer yet"
    )
)]
#[verus_spec(t => ensures t.escape == '\\', t.named@ == lucene_named(), well_formed(t))]
pub(crate) fn lucene_escapes() -> Escapes {
    let t = Escapes {
        escape: '\\',
        named: &LUCENE_NAMED,
    };
    proof! {
        assert(t.named@ =~= lucene_named());
        reveal_with_fuel(code_of, 2);
    }
    t
}

/// `raw`'s bytes (`bytes`) from `from` to `to`, for a `from` on a char
/// boundary and a `to` that is the end or an ASCII byte: `str::split_at`, at
/// char boundaries.
#[verus_spec(r =>
    requires
        bytes@ == raw.spec_bytes(),
        from <= to <= raw.spec_bytes().len(),
        vstd::utf8::is_char_boundary(raw.spec_bytes(), from as int),
        to < raw.spec_bytes().len() ==> raw.spec_bytes()[to as int] < 0x80u8,
    ensures
        r.spec_bytes() == raw.spec_bytes().subrange(from as int, to as int),
)]
fn plain_run<'a>(raw: &'a str, bytes: &[u8], from: usize, to: usize) -> &'a str {
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        vstd::utf8::valid_utf8_split(raw.spec_bytes(), from as int);
    }
    let tail = raw.split_at(from).1;
    if to == bytes.len() {
        proof! {
            assert(tail.spec_bytes() =~= raw.spec_bytes().subrange(from as int, to as int));
        }
        return tail;
    }
    proof! {
        let ghost b = raw.spec_bytes();
        assert(tail.spec_bytes()[(to - from) as int] == b[to as int]);
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(
            tail.spec_bytes(),
            (to - from) as int,
        );
    }
    let r = tail.split_at(to - from).0;
    proof! {
        assert(r.spec_bytes() =~= raw.spec_bytes().subrange(from as int, to as int));
    }
    r
}

/// A term with Lucene's backslash escapes removed: a backslash before any
/// character is that character, and a backslash at the end is dropped.
///
/// Proved (#2927): no panic, and the value's bytes are `lucene_value_from`
/// of the text's; on text with nothing bare under Lucene's table it is the
/// table's own reading (`lemma_lucene_value_agrees`). Text between escapes
/// is copied as the term's own bytes, one `push_str` per run.
#[verus_spec(r => ensures vstd::utf8::encode_utf8(r@) == lucene_value_from(raw.spec_bytes(), 0))]
fn unescape(raw: &str) -> String {
    let t = raw.as_bytes();
    let len = t.len();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(raw@);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(t@.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(vstd::utf8::is_char_boundary(t@, 0));
    }
    let mut out = String::with_capacity(len);
    let mut i: usize = 0;
    let mut run: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t@ == raw.spec_bytes(),
            len == t@.len(),
            vstd::utf8::valid_utf8(t@),
            run <= i <= len,
            vstd::utf8::is_char_boundary(t@, run as int),
            lucene_value_from(t@, 0) == vstd::utf8::encode_utf8(out@) + t@.subrange(
                run as int,
                i as int,
            ) + lucene_value_from(t@, i as int),
        decreases len - i,
    ))]
    while i < len {
        if t[i] == b'\\' {
            proof_decl! { let ghost before = out@; }
            let plain = plain_run(raw, t, run, i);
            out.push_str(plain);
            proof! {
                vstd::utf8::encode_utf8_concat(before, plain@);
                assert(out@ == before + plain@);
                assert(plain.spec_bytes() == t@.subrange(run as int, i as int));
                opentide_spec::lemma_ascii_char(t@, i as int);
            }
            // The byte after the backslash is itself: it starts the next
            // run, and the scan goes on after it.
            run = i + 1;
            if i + 1 < len {
                proof! {
                    assert(t@.subrange(i + 1, i + 2) =~= seq![t@[i + 1]]);
                    assert(lucene_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@)
                        + t@.subrange(i + 1, i + 2) + lucene_value_from(t@, i + 2));
                }
                i += 2;
            } else {
                proof! {
                    assert(t@.subrange(i + 1, i + 1) =~= Seq::<u8>::empty());
                    assert(lucene_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@)
                        + t@.subrange(i + 1, i + 1) + lucene_value_from(t@, i + 1));
                }
                i += 1;
            }
        } else {
            proof! {
                assert(vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i + 1)
                    =~= vstd::utf8::encode_utf8(out@) + t@.subrange(run as int, i as int)
                    + seq![t@[i as int]]);
                assert(lucene_value_from(t@, 0) =~= vstd::utf8::encode_utf8(out@) + t@.subrange(
                    run as int,
                    i + 1,
                ) + lucene_value_from(t@, i + 1));
            }
            i += 1;
        }
    }
    proof_decl! { let ghost before = out@; }
    let plain = plain_run(raw, t, run, len);
    out.push_str(plain);
    proof! {
        vstd::utf8::encode_utf8_concat(before, plain@);
        assert(out@ == before + plain@);
        assert(plain.spec_bytes() == t@.subrange(run as int, len as int));
        assert(lucene_value_from(t@, len as int) =~= Seq::<u8>::empty());
        assert(vstd::utf8::encode_utf8(out@) =~= vstd::utf8::encode_utf8(before) + t@.subrange(
            run as int,
            len as int,
        ) + Seq::<u8>::empty());
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The characters Lucene's query parser escapes with a backslash
/// (`QueryParserBase.escape`): `\ + - ! ( ) : ^ [ ] " { } ~ * ? | & /`.
pub(crate) open spec fn lucene_specials() -> Seq<char> {
    seq![
        '\\',
        '+',
        '-',
        '!',
        '(',
        ')',
        ':',
        '^',
        '[',
        ']',
        '"',
        '{',
        '}',
        '~',
        '*',
        '?',
        '|',
        '&',
        '/',
    ]
}

/// Lucene's named escapes: each special is its own code (`\*` is `*`).
pub(crate) open spec fn lucene_named() -> Seq<(char, char)> {
    lucene_specials().map_values(|c: char| (c, c))
}

/// The UTF-8 bytes of a term's text `t` read from byte `i` as Lucene reads
/// its escapes: a backslash and the byte after it are that byte, a
/// backslash at the end is nothing, and any other byte is itself. A
/// backslash before a character of several bytes keeps the character: its
/// lead byte is itself, and its other bytes are no backslash.
pub(crate) open spec fn lucene_value_from(t: Seq<u8>, i: int) -> Seq<u8>
    decreases t.len() - i,
{
    if i < 0 || i >= t.len() {
        Seq::empty()
    } else if t[i] == 92u8 {
        if i + 1 < t.len() {
            seq![t[i + 1]] + lucene_value_from(t, i + 2)
        } else {
            Seq::empty()
        }
    } else {
        seq![t[i]] + lucene_value_from(t, i + 1)
    }
}

/// Bytes from `a` to `b` with no backslash among them are themselves in the
/// value.
proof fn lemma_lucene_value_plain(t: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|k: int| a <= k < b ==> t[k] != 92u8,
    ensures
        lucene_value_from(t, a) == t.subrange(a, b) + lucene_value_from(t, b),
    decreases b - a,
{
    if a == b {
        assert(t.subrange(a, b) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + lucene_value_from(t, b) =~= lucene_value_from(t, b));
    } else {
        lemma_lucene_value_plain(t, a + 1, b);
        assert(seq![t[a]] + (t.subrange(a + 1, b) + lucene_value_from(t, b)) =~= t.subrange(a, b)
            + lucene_value_from(t, b));
    }
}

/// The UTF-8 bytes of a character that is no backslash hold no backslash.
proof fn lemma_no_backslash_byte(c: char)
    requires
        c != '\\',
    ensures
        forall|k: int|
            0 <= k < vstd::utf8::encode_scalar(c as u32).len()
                ==> #[trigger] vstd::utf8::encode_scalar(c as u32)[k] != 92u8,
{
    opentide_spec::lemma_encode_scalar(c);
    let e = vstd::utf8::encode_scalar(c as u32);
    assert forall|k: int| 0 <= k < e.len() implies #[trigger] e[k] != 92u8 by {
        if k >= 1 {
            assert(vstd::utf8::is_continuation_byte(e[k]));
        } else if (c as u32) >= 0x80 {
            assert(e[0] >= 0x80u8);
        }
    }
}

/// The code `k` names in Lucene's table is the character it names, and
/// ASCII.
proof fn lemma_lucene_named_by(k: char)
    ensures
        named_by(lucene_named(), k) matches Some(c) ==> c == k && (k as u32) < 0x80,
{
    let n = lucene_named();
    opentide_core::escape::lemma_named_by_index_of(n, k);
    if named_by(n, k) is Some {
        let i = choose|i: int|
            0 <= i < n.len() && (#[trigger] n[i]).1 == k && n[i].0 == named_by(n, k)->Some_0;
        assert(n[i] == (lucene_specials()[i], lucene_specials()[i]));
        let s = lucene_specials();
        assert(forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j] as u32) < 0x80) by {
            assert forall|j: int| 0 <= j < s.len() implies (#[trigger] s[j] as u32) < 0x80 by {
                assert(s[j] == '\\' || s[j] == '+' || s[j] == '-' || s[j] == '!' || s[j] == '('
                    || s[j] == ')' || s[j] == ':' || s[j] == '^' || s[j] == '[' || s[j] == ']'
                    || s[j] == '"' || s[j] == '{' || s[j] == '}' || s[j] == '~' || s[j] == '*'
                    || s[j] == '?' || s[j] == '|' || s[j] == '&' || s[j] == '/');
            }
        }
    }
}

/// Lucene's reading agrees with the table's canonical decoder
/// (`escape::read`): a text `b` with nothing bare under Lucene's table,
/// read by `escape::read` as `v`, is `v`'s bytes in the value of any text
/// that holds `b`'s bytes from byte `i`, whatever follows. The agreement a
/// language proves for its table (`opentide_core::escape`, as KQL's
/// `lemma_kql_read_agrees`).
pub(crate) proof fn lemma_lucene_value_agrees(
    t: Escapes,
    b: Seq<char>,
    v: Seq<char>,
    text: Seq<u8>,
    i: int,
)
    requires
        t.escape == '\\',
        t.named@ == lucene_named(),
        no_bare(t, b),
        read(t, b) == Some(v),
        0 <= i,
        i + vstd::utf8::encode_utf8(b).len() <= text.len(),
        text.subrange(i, i + vstd::utf8::encode_utf8(b).len()) == vstd::utf8::encode_utf8(b),
    ensures
        lucene_value_from(text, i) == vstd::utf8::encode_utf8(v) + lucene_value_from(
            text,
            i + vstd::utf8::encode_utf8(b).len(),
        ),
    decreases b.len(),
{
    let e = vstd::utf8::encode_utf8(b);
    if b.len() == 0 {
        assert(v =~= Seq::<char>::empty());
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + lucene_value_from(text, i) =~= lucene_value_from(text, i));
    } else if b[0] == '\\' {
        let k = b[1];
        let c = named_by(t.named@, k)->Some_0;
        let rest = b.skip(2);
        let w = read(t, rest)->Some_0;
        lemma_lucene_named_by(k);
        opentide_spec::lemma_encode_scalar('\\');
        opentide_spec::lemma_encode_scalar(k);
        assert(b =~= seq!['\\', k] + rest);
        vstd::utf8::encode_utf8_concat(seq!['\\', k], rest);
        assert(seq!['\\', k] =~= seq!['\\'].push(k));
        vstd::utf8::encode_utf8_push(seq!['\\'], k);
        assert(seq!['\\'] =~= Seq::<char>::empty().push('\\'));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), '\\');
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        let er = vstd::utf8::encode_utf8(rest);
        assert(e =~= seq![92u8, (k as u32) as u8] + er);
        assert(text[i] == e[0]);
        assert(text[i + 1] == e[1]);
        assert(text.subrange(i + 2, i + 2 + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies text.subrange(
                i + 2,
                i + 2 + er.len(),
            )[m] == er[m] by {
                assert(text[i + 2 + m] == text.subrange(i, i + e.len())[2 + m]);
            }
        }
        lemma_lucene_value_agrees(t, rest, w, text, i + 2);
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_scalar(c as u32) =~= seq![(c as u32) as u8]);
        assert(lucene_value_from(text, i) =~= vstd::utf8::encode_utf8(v) + lucene_value_from(
            text,
            i + e.len(),
        ));
    } else {
        let c = b[0];
        let rest = b.skip(1);
        let w = read(t, rest)->Some_0;
        let ec = vstd::utf8::encode_scalar(c as u32);
        let er = vstd::utf8::encode_utf8(rest);
        assert(b =~= seq![c] + rest);
        vstd::utf8::encode_utf8_concat(seq![c], rest);
        assert(seq![c] =~= Seq::<char>::empty().push(c));
        vstd::utf8::encode_utf8_push(Seq::<char>::empty(), c);
        assert(vstd::utf8::encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        assert(e =~= ec + er);
        lemma_no_backslash_byte(c);
        assert forall|m: int| i <= m < i + ec.len() implies text[m] != 92u8 by {
            assert(text[m] == text.subrange(i, i + e.len())[m - i]);
            assert(e[m - i] == ec[m - i]);
        }
        lemma_lucene_value_plain(text, i, i + ec.len());
        assert(text.subrange(i, i + ec.len()) =~= ec) by {
            assert forall|m: int| 0 <= m < ec.len() implies text.subrange(i, i + ec.len())[m]
                == ec[m] by {
                assert(text[i + m] == text.subrange(i, i + e.len())[m]);
            }
        }
        assert(text.subrange(i + ec.len(), i + ec.len() + er.len()) =~= er) by {
            assert forall|m: int| 0 <= m < er.len() implies text.subrange(
                i + ec.len(),
                i + ec.len() + er.len(),
            )[m] == er[m] by {
                assert(text[i + ec.len() + m] == text.subrange(i, i + e.len())[ec.len() + m]);
            }
        }
        lemma_lucene_value_agrees(t, rest, w, text, i + ec.len());
        assert(v =~= seq![c] + w);
        vstd::utf8::encode_utf8_concat(seq![c], w);
        assert(lucene_value_from(text, i) =~= vstd::utf8::encode_utf8(v) + lucene_value_from(
            text,
            i + e.len(),
        ));
    }
}

} // verus!

fn phrase_text(node: &Node, source: &str) -> String {
    let raw = node.text(source);
    unescape(raw.get(1..raw.len().saturating_sub(1)).unwrap_or(""))
}

/// The term-level queries a field applies to: the body itself, or every
/// clause of a `( ... )` group that does not name its own field.
/// Iterative: a group nests a thousand levels deep.
fn term_queries(node: &Node, out: &mut Vec<Node>) {
    let mut stack = vec![node.clone()];
    while let Some(node) = stack.pop() {
        match node.kind() {
            K::TermQuery | K::PhraseQuery | K::RangeQuery | K::RegexpQuery => out.push(node),
            K::FieldQuery => {}
            _ => stack.extend(node.children().into_iter().rev()),
        }
    }
}

/// Whether `ancestors` hold a clause that negates what is below it
/// (`NOT x`, `!x`, `-x`).
fn negated(ancestors: &[Node]) -> bool {
    ancestors.iter().any(|a| {
        a.kind() == K::ModifiedClause
            && a.first_child()
                .is_some_and(|m| matches!(m.kind(), K::Not | K::Prohibited))
    })
}

/// The values of a `field:` body that name the field's values outright: a
/// term or phrase, or a group of them joined by `OR`. `None` for a wildcard,
/// fuzzy term, regexp, range, `AND`, or negation, which select something
/// else.
fn exact_values(body: &Node, source: &str) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut stack = vec![body.clone()];
    while let Some(node) = stack.pop() {
        match node.kind() {
            K::TermQuery => {
                let term = node.term().filter(|t| t.kind() == K::Term)?;
                if node.children().iter().any(|c| c.kind() == K::Fuzzy) {
                    return None;
                }
                out.push(unescape(term.text(source)));
            }
            K::PhraseQuery => out.push(phrase_text(&node.phrase()?, source)),
            K::Group | K::BooleanQuery => {
                if node.children().iter().any(|c| {
                    matches!(
                        c.kind(),
                        K::And | K::ModifiedClause | K::Error | K::FieldQuery
                    )
                }) {
                    return None;
                }
                stack.extend(node.children().into_iter().filter(|c| c.kind() != K::Or));
            }
            _ => return None,
        }
    }
    (!out.is_empty()).then_some(out)
}

/// The `event.category` values every match of the query has to be: those of
/// an `event.category:value` clause joined to the rest by `AND` alone (at the
/// top, or in a group that is). `None` when there are none, or when one does
/// not name its values outright.
fn category_pins(root: &Node, source: &str) -> Option<Vec<String>> {
    let mut pins = Vec::new();
    let mut stack = vec![root.clone()];
    while let Some(node) = stack.pop() {
        match node.kind() {
            K::SourceFile | K::Group => stack.extend(node.children()),
            K::BooleanQuery => {
                let children = node.children();
                let clauses = children
                    .iter()
                    .filter(|c| !matches!(c.kind(), K::And | K::Or))
                    .count();
                // Only `AND` joins them: `a b` is `a OR b` by default.
                let ands = children.iter().filter(|c| c.kind() == K::And).count();
                if children.iter().any(|c| c.kind() == K::Or) || ands + 1 != clauses {
                    continue;
                }
                stack.extend(children);
            }
            K::FieldQuery => {
                let name = node
                    .field()
                    .and_then(|f| f.first_child())
                    .filter(|t| t.kind() == K::Term)
                    .map(|t| unescape(t.text(source)));
                if name.as_deref() == Some("event.category") {
                    pins.extend(exact_values(&node.query()?, source)?);
                }
            }
            _ => {}
        }
    }
    (!pins.is_empty()).then_some(pins)
}

/// `ecs_type_mismatch`, `ecs_unknown_field`, `ecs_unknown_value` and
/// `ecs_unexpected_event_type` for a query (Elastic dialect) whose indices
/// hold ECS documents. A query that does not parse gets none.
pub fn ecs_diagnostics(source: &str) -> Vec<Diagnostic> {
    let tree = Tree::parse(source);
    if tree.has_error() {
        return Vec::new();
    }
    let lines = LineIndex::new(source);
    let cx = Cx {
        source,
        lines: &lines,
    };
    let mut out = Vec::new();
    let root = tree.root();
    // The `event.category` values the query pins, read when an `event.type`
    // needs them.
    let pins = OnceCell::new();
    let mut values = opentide_ecs::ValueChecks::default();
    walk_with_ancestors(&root, |node, ancestors| {
        if node.kind() == K::FieldQuery {
            check_field_query(node, cx, &mut out);
            check_values(node, ancestors, cx, &pins, &root, &mut values, &mut out);
        }
    });
    out.extend(values.finish());
    out
}

/// `ecs_unknown_value` for the terms of a field with ECS allowed values, and
/// `ecs_unexpected_event_type` for an `event.type` the pinned categories do
/// not expect. `query_string` matches a keyword exactly, so case counts.
fn check_values(
    node: &Node,
    ancestors: &[Node],
    cx: Cx<'_>,
    pins: &OnceCell<Option<Vec<String>>>,
    root: &Node,
    values: &mut opentide_ecs::ValueChecks,
    out: &mut Vec<Diagnostic>,
) {
    let source = cx.source;
    let Some(name) = node
        .field()
        .and_then(|f| f.first_child())
        .filter(|t| t.kind() == K::Term)
        .map(|t| unescape(t.text(source)))
    else {
        return;
    };
    if opentide_ecs::field(&name).is_none_or(|f| f.allowed.is_empty()) {
        return;
    }
    let Some(body) = node.query() else {
        return;
    };
    let mut queries = Vec::new();
    term_queries(&body, &mut queries);
    for query in queries {
        // A wildcard, a fuzzy term, a regexp or a range is no literal.
        let (value, at) = match query.kind() {
            K::TermQuery => {
                let Some(term) = query.term().filter(|t| t.kind() == K::Term) else {
                    continue;
                };
                if query.children().iter().any(|c| c.kind() == K::Fuzzy) {
                    continue;
                }
                (unescape(term.text(source)), term)
            }
            K::PhraseQuery => {
                let Some(phrase) = query.phrase() else {
                    continue;
                };
                (phrase_text(&phrase, source), phrase)
            }
            _ => continue,
        };
        if values.check(&name, &value, false, || cx.range(at.span())) {
            // A near miss of an allowed value is no value to hint.
        } else if name == "event.type"
            && !negated(ancestors)
            && !query_negated(&query, node)
            && let Some(pinned) = pins.get_or_init(|| category_pins(root, source))
            && let Some(d) =
                opentide_ecs::unexpected_event_type_diagnostic(pinned, &value, false, || {
                    cx.range(at.span())
                })
        {
            out.push(d);
        }
    }
}

/// Whether a clause of the `field:( ... )` group `field_query`, between it
/// and `query`, negates `query`.
fn query_negated(query: &Node, field_query: &Node) -> bool {
    let mut node = query.parent();
    while let Some(n) = node {
        if n.range() == field_query.range() {
            return false;
        }
        if n.kind() == K::ModifiedClause
            && n.first_child()
                .is_some_and(|m| matches!(m.kind(), K::Not | K::Prohibited))
        {
            return true;
        }
        node = n.parent();
    }
    false
}

/// The bound of a one-sided range, `>=5` in `field:>=5`, which `query_string` reads from the
/// term's text; any other term is its own value. An operator alone is a term.
fn range_operand(term: &str) -> &str {
    [">=", "<=", ">", "<"]
        .iter()
        .find_map(|operator| {
            term.strip_prefix(operator)
                .filter(|bound| !bound.is_empty())
        })
        .unwrap_or(term)
}

fn check_field_query(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let Some(field) = node.field() else {
        return;
    };
    // `book.\*:` and `*:` name patterns, not fields.
    let Some(term) = field.first_child().filter(|t| t.kind() == K::Term) else {
        return;
    };
    let name = unescape(term.text(source));
    if name == "_exists_" {
        return;
    }
    if let Some(d) = opentide_ecs::unknown_field_diagnostic(&name, || cx.range(field.span())) {
        out.push(d);
        return;
    }
    let Some((value_type, type_name)) = opentide_ecs::field_type(&name) else {
        return;
    };
    if value_type == ValueType::String {
        return;
    }
    let Some(body) = node.query() else {
        return;
    };
    let mut queries = Vec::new();
    term_queries(&body, &mut queries);
    let mut mismatch = |what: String, at: &Node| {
        out.push(opentide_ecs::type_mismatch(
            &name,
            type_name,
            &what,
            cx.range(at.span()),
        ));
    };
    let value = |value: &str, at: &Node, mismatch: &mut dyn FnMut(String, &Node)| {
        if let Some(problem) = opentide_ecs::value_problem(value_type, value) {
            mismatch(
                format!("the value `{}`, which {problem},", value.trim()),
                at,
            );
        }
    };
    for query in queries {
        match query.kind() {
            K::TermQuery => {
                let Some(term) = query.term() else {
                    continue;
                };
                let fuzzy = query.children().iter().any(|c| c.kind() == K::Fuzzy);
                match term.kind() {
                    K::WildcardTerm => mismatch("a wildcard".into(), &term),
                    K::Term if fuzzy => mismatch("a fuzzy query".into(), &query),
                    K::Term => {
                        let text = unescape(term.text(source));
                        value(range_operand(&text), &term, &mut mismatch);
                    }
                    // `field:*` asks whether the field exists.
                    _ => {}
                }
            }
            K::PhraseQuery => {
                if let Some(phrase) = query.phrase() {
                    value(&phrase_text(&phrase, source), &phrase, &mut mismatch);
                }
            }
            K::RegexpQuery => mismatch("a regexp".into(), &query),
            K::RangeQuery if matches!(value_type, ValueType::Numeric | ValueType::Ip) => {
                for upper in [false, true] {
                    let Some(b) = query.bound(upper) else {
                        continue;
                    };
                    let v = if b.kind() == K::Phrase {
                        phrase_text(&b, source)
                    } else {
                        unescape(b.text(source))
                    };
                    if v != "*" {
                        value(&v, &b, &mut mismatch);
                    }
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::{Severity, codes};

    /// The character decoder `unescape` replaced (#2927).
    fn old_unescape(raw: &str) -> String {
        let mut out = String::with_capacity(raw.len());
        let mut chars = raw.chars();
        while let Some(c) = chars.next() {
            if c == '\\' {
                if let Some(next) = chars.next() {
                    out.push(next);
                }
            } else {
                out.push(c);
            }
        }
        out
    }

    /// Every text of up to five characters from an alphabet of backslashes,
    /// specials, a plain letter and characters of two and four bytes (a
    /// backslash before one keeps it) reads as it did.
    #[test]
    fn the_proved_unescape_reads_every_text_as_the_old_one() {
        let alphabet = ['\\', '*', '"', ':', 'a', ' ', 'é', '😀'];
        let mut texts = vec![String::new()];
        let mut level = texts.clone();
        for _ in 0..5 {
            level = level
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(level.iter().cloned());
        }
        assert_eq!(texts.len(), (0..=5).map(|n| 8_usize.pow(n)).sum::<usize>());
        for text in &texts {
            assert_eq!(unescape(text), old_unescape(text), "{text:?}");
        }
    }

    /// What Lucene's table writes reads back through `unescape`: every
    /// special escaped, every other character as it is
    /// (`lemma_lucene_value_agrees` with the kernel's round trip).
    #[test]
    fn a_text_written_with_the_table_reads_back() {
        let table = lucene_escapes();
        for text in [
            "",
            "C:\\Windows\\*",
            "a+b-c!(d):e^[f]\"g\"{h}~i*j?k|l&m/n",
            "é😀 \\",
        ] {
            let written = opentide_core::escape::write(&table, text);
            assert_eq!(unescape(&written), text, "{written:?}");
        }
        assert_eq!(
            opentide_core::escape::write(&table, "a*b"),
            "a\\*b",
            "a special is escaped"
        );
    }

    /// The `escapes` quick fix, applied as the editor does (the diagnostic's
    /// range replaced by its suggestion; one line of ASCII, so a column is a
    /// byte), reads back through `unescape` as the backslash the author
    /// wrote and the letter after it (#2926, `lemma_dropped_fix_reads_back`).
    #[test]
    fn the_escapes_fix_reads_back_as_the_literal_backslash() {
        for (source, meant) in [
            (r#"path:"C:\Windows""#, r"C:\Windows"),
            (r#"path:"C:\Windows\Temp""#, r"C:\Windows\Temp"),
            (r#"path:"\7z\Zip é""#, r"\7z\Zip é"),
            (r#"path:"a\\b\c""#, r"a\b\c"),
        ] {
            let mut fixed = source.to_owned();
            let mut applied = 0;
            while let Some(d) = crate::analyze(&fixed).diagnostics.into_iter().find(|d| {
                d.code == codes::LUCENE_ESCAPE
                    && d.suggestion.is_some()
                    && d.severity == Severity::Warning
            }) {
                let (start, end) = (
                    d.range.start.character as usize,
                    d.range.end.character as usize,
                );
                assert_eq!(d.range.start.line, 0);
                assert_eq!(end - start, 2, "`\\` and its letter: {source:?}");
                let suggestion = d.suggestion.expect("a fix");
                assert_eq!(suggestion.len(), 3, "two backslashes and the letter");
                fixed.replace_range(start..end, &suggestion);
                applied += 1;
                assert!(applied < 10, "{source:?} keeps being flagged");
            }
            assert!(applied > 0, "{source:?} is flagged");
            assert!(
                crate::analyze(&fixed)
                    .diagnostics
                    .iter()
                    .all(|d| d.code != codes::LUCENE_ESCAPE),
                "{fixed:?} still has an escape finding"
            );
            let body = |text: &str| {
                text.strip_prefix("path:\"")
                    .and_then(|t| t.strip_suffix('"'))
                    .expect("a quoted phrase")
                    .to_owned()
            };
            assert_ne!(
                unescape(&body(source)),
                meant,
                "Lucene drops a backslash of {source:?}"
            );
            assert_eq!(unescape(&body(&fixed)), meant, "{fixed:?}");
        }
    }

    fn mismatch(query: &str) -> bool {
        ecs_diagnostics(query)
            .iter()
            .any(|d| d.code == codes::ECS_TYPE_MISMATCH && d.severity == Severity::Error)
    }

    /// `field:>=5` is a range from 5; its bound is checked, not the operator.
    #[test]
    fn a_range_operator_is_no_part_of_the_value() {
        for query in [
            "event.duration:>=5",
            "event.duration:>5",
            "destination.port:(>=400 AND <=500)",
            "source.ip:>=10.0.0.0",
            "source.ip:<10.0.0.9",
        ] {
            assert!(ecs_diagnostics(query).is_empty(), "{query}");
        }
        assert!(mismatch("event.duration:>=abc"));
        assert!(mismatch("source.ip:<abc"));
        assert!(mismatch("destination.port:>="));
    }

    #[test]
    fn rejected_by_elasticsearch() {
        // crates/testdata/oracles/elasticsearch/lucene: ERR with `lenient: false`.
        for query in [
            "process.pid:12*",
            "process.pid:/12.*/",
            "process.pid:[a TO b]",
            "process.interactive:abc",
            "@timestamp:abc",
            "source.ip:abc",
            "process.pid:abc",
            "source.ip:10.*",
            "host.name:x AND source.port:(80 OR http)",
            "process.pid:12~",
        ] {
            assert!(mismatch(query), "{query}: {:?}", ecs_diagnostics(query));
        }
    }

    #[test]
    fn accepted_by_elasticsearch() {
        for query in [
            "process.pid:4624",
            "source.ip:10.0.0.0\\/8",
            "source.ip:\"10.0.0.0/8\"",
            "source.ip:[10.0.0.0 TO 10.255.255.255]",
            "source.port:[1024 TO *]",
            "source.ip:*",
            "@timestamp:[now-1d TO now]",
            "process.name:cmd* AND process.command_line:/.*-enc.*/",
            "process.interactive:true",
            "winlog.event_id:46*",
            "file.hash.\\*:x",
            "_exists_:process.pid",
        ] {
            assert!(
                ecs_diagnostics(query).is_empty(),
                "{query}: {:?}",
                ecs_diagnostics(query)
            );
        }
    }

    #[test]
    fn near_misses_warn() {
        let d = ecs_diagnostics("process.nmae:cmd.exe");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_FIELD);
        assert_eq!(d[0].suggestion.as_deref(), Some("process.name"));
    }

    fn values_of(query: &str) -> Vec<Diagnostic> {
        ecs_diagnostics(query)
            .into_iter()
            .filter(|d| {
                d.code == opentide_core::codes::ECS_UNKNOWN_VALUE
                    || d.code == opentide_core::codes::ECS_UNEXPECTED_EVENT_TYPE
            })
            .collect()
    }

    #[test]
    fn a_near_miss_of_an_allowed_value_warns() {
        let d = values_of("event.category:proces");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, opentide_core::codes::ECS_UNKNOWN_VALUE);
        assert_eq!(d[0].severity, opentide_core::Severity::Warning);
        assert_eq!(d[0].suggestion.as_deref(), Some("process"));
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (15, 21)
        );
        for query in [
            "event.category:\"proces\"",
            "event.category:Process",
            "event.outcome:(success OR faliure)",
            "NOT event.outcome:sucess",
            "-event.outcome:sucess",
            "host.name:a AND event.kind:alerts",
            "event.category:process AND (event.type:strat OR event.type:end)",
        ] {
            let d = values_of(query);
            assert_eq!(d.len(), 1, "{query}: {d:?}");
            assert_eq!(
                d[0].code,
                opentide_core::codes::ECS_UNKNOWN_VALUE,
                "{query}"
            );
        }
    }

    #[test]
    fn allowed_literals_and_other_forms_are_not_values() {
        for query in [
            "event.category:process AND event.outcome:(success OR failure)",
            // Custom values, wildcards, fuzzy terms, regexps, ranges, `exists`.
            "event.category:dns",
            "event.category:proc*",
            "event.category:proce?s",
            "event.category:proces~",
            "event.category:/proces/",
            "event.category:[proces TO proces]",
            "event.category:*",
            "_exists_:event.category",
            "process.name:proces",
            "event.nope:proces",
        ] {
            assert!(
                values_of(query).is_empty(),
                "{query}: {:?}",
                values_of(query)
            );
        }
    }

    #[test]
    fn a_declared_field_is_not_checked_for_values() {
        let _scope = opentide_core::datasets::scope_thread(Some(
            opentide_core::datasets::DeclaredDatasets::from_visibility(
                r#"
[[logsources]]
name = "logs-custom.*"
description = "Custom."
system = "elastic"

[logsources.columns]
"event.category" = { type = "keyword" }
"event.type" = { type = "keyword" }
"#,
            )
            .unwrap(),
        ));
        let query = "event.category:proces AND event.type:strat";
        opentide_ecs::with_declared_fields(&["logs-custom.*"], || {
            assert!(values_of(query).is_empty());
            assert!(values_of("event.category:process AND event.type:connection").is_empty());
        });
        assert_eq!(values_of(query).len(), 2);
    }

    #[test]
    fn an_event_type_the_pinned_category_does_not_expect_is_a_hint() {
        let d = values_of("event.category:process AND event.type:connection");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].code, opentide_core::codes::ECS_UNEXPECTED_EVENT_TYPE);
        assert_eq!(d[0].severity, opentide_core::Severity::Hint);
        assert_eq!(
            (d[0].range.start.character, d[0].range.end.character),
            (38, 48)
        );
        for query in [
            "event.type:connection AND event.category:process",
            "event.category:\"process\" AND event.type:\"connection\"",
            "event.category:(process OR file) AND event.type:connection",
            "event.category:process AND event.type:(start OR connection)",
            "event.category:process AND event.type:(+connection)",
            "(event.category:process) AND (event.type:start OR event.type:connection)",
            "(event.category:process AND host.name:a) AND event.type:connection",
            "event.category:process AND host.name:a AND (event.type:connection AND NOT host.id:b)",
            "event.category:process AND event.category:file AND event.type:connection",
        ] {
            let d = values_of(query);
            assert_eq!(d.len(), 1, "{query}: {d:?}");
            assert_eq!(
                d[0].code,
                opentide_core::codes::ECS_UNEXPECTED_EVENT_TYPE,
                "{query}"
            );
        }
    }

    #[test]
    fn an_event_type_is_not_hinted_without_a_certain_pin() {
        for query in [
            "event.category:process AND event.type:start",
            "event.category:(process OR network) AND event.type:connection",
            "event.category:network AND event.type:connection",
            // No pin: no category, an `OR`, space-joined clauses (`OR` by default),
            // a `NOT`, a pattern, a custom category.
            "event.type:connection",
            "event.category:process OR event.type:connection",
            "event.category:process event.type:connection",
            "event.category:process AND host.name:a event.type:connection",
            "NOT event.category:process AND event.type:connection",
            "event.category:(NOT process) AND event.type:connection",
            "event.category:(process AND NOT file) AND event.type:connection",
            "event.category:(process AND file) AND event.type:connection",
            "event.category:proc* AND event.type:connection",
            "event.category:(process OR proc*) AND event.type:connection",
            "event.category:dns AND event.type:connection",
            "event.category:process AND NOT event.type:connection",
            "event.category:process AND -event.type:connection",
            "event.category:process AND event.type:(NOT connection)",
            "event.category:process AND event.type:(-connection)",
            "event.category:process AND event.type:conn*",
            "event.category:process AND event.type:[a TO z]",
            // Not an ECS event type.
            "event.category:process AND event.type:process_started",
        ] {
            let found = values_of(query);
            assert!(
                found
                    .iter()
                    .all(|d| d.code != opentide_core::codes::ECS_UNEXPECTED_EVENT_TYPE),
                "{query}: {found:?}"
            );
        }
    }

    #[test]
    fn both_spellings_of_a_value_are_a_known_difference() {
        for query in [
            "event.outcome:(success OR Success)",
            "event.outcome:Success AND event.outcome:success",
        ] {
            assert!(values_of(query).is_empty(), "{query}");
        }
        assert_eq!(values_of("event.outcome:Success").len(), 1);
    }
}
