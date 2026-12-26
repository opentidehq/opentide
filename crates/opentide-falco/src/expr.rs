//! libsinsp's filter AST (`userspace/libsinsp/filter/ast.h`) and its string
//! escaping (`escaping.cpp`), as the analysis reads a condition off the tree
//! (`crate::lower`, #1612): the expressions with their spans, libsinsp's
//! `as_string`, its refusal, and the operators, modifiers and transformers
//! its parser knows.

use opentide_core::escape::{self, Escapes};
#[cfg(verus_keep_ghost)]
use opentide_core::escape::{
    code_of, lemma_code_of_at, lemma_code_of_none, lemma_named_by_index_of, lemma_read_written,
    named_by, no_bare, read, well_formed, written,
};
use std::fmt::Write as _;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_scalar, encode_utf8, encode_utf8_concat, encode_utf8_push};

/// Byte span `[start, end)` in the parsed text.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// libsinsp's filter AST (`filter/ast.h`), with spans.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    And(Vec<Expr>, Span),
    Or(Vec<Expr>, Span),
    Not(Box<Expr>, Span),
    /// A bare name: a macro.
    Identifier(String, Span),
    /// A constant: a quoted string (unescaped), a bare string, a number, or a
    /// list name after a list operator.
    Value(String, Span),
    /// `(a, b, "c d")`, values unescaped, each with its span.
    List(Vec<(String, Span)>, Span),
    /// A transformer's `( ... )` argument (`join(",", (a.b, "x"))`).
    TransformerList(Vec<Expr>, Span),
    Field {
        name: String,
        arg: Option<String>,
        span: Span,
        name_span: Span,
    },
    Transformer {
        name: String,
        values: Vec<Expr>,
        arg: Option<String>,
        span: Span,
    },
    Unary {
        left: Box<Expr>,
        op: String,
        op_span: Span,
        span: Span,
    },
    Binary {
        left: Box<Expr>,
        op: String,
        op_span: Span,
        right: Box<Expr>,
        span: Span,
    },
}

impl Expr {
    pub fn span(&self) -> Span {
        match self {
            Expr::And(_, s)
            | Expr::Or(_, s)
            | Expr::Not(_, s)
            | Expr::Identifier(_, s)
            | Expr::Value(_, s)
            | Expr::List(_, s)
            | Expr::TransformerList(_, s) => *s,
            Expr::Field { span, .. }
            | Expr::Transformer { span, .. }
            | Expr::Unary { span, .. }
            | Expr::Binary { span, .. } => *span,
        }
    }

    /// `self` with every span passed through `f`.
    #[must_use]
    pub fn map_spans(&self, f: &dyn Fn(Span) -> Span) -> Expr {
        let all = |c: &[Expr]| c.iter().map(|e| e.map_spans(f)).collect();
        match self {
            Expr::And(c, s) => Expr::And(all(c), f(*s)),
            Expr::Or(c, s) => Expr::Or(all(c), f(*s)),
            Expr::Not(c, s) => Expr::Not(Box::new(c.map_spans(f)), f(*s)),
            Expr::Identifier(n, s) => Expr::Identifier(n.clone(), f(*s)),
            Expr::Value(v, s) => Expr::Value(v.clone(), f(*s)),
            Expr::List(values, s) => Expr::List(
                values.iter().map(|(v, s)| (v.clone(), f(*s))).collect(),
                f(*s),
            ),
            Expr::TransformerList(c, s) => Expr::TransformerList(all(c), f(*s)),
            Expr::Field {
                name,
                arg,
                span,
                name_span,
            } => Expr::Field {
                name: name.clone(),
                arg: arg.clone(),
                span: f(*span),
                name_span: f(*name_span),
            },
            Expr::Transformer {
                name,
                values,
                arg,
                span,
            } => Expr::Transformer {
                name: name.clone(),
                values: all(values),
                arg: arg.clone(),
                span: f(*span),
            },
            Expr::Unary {
                left,
                op,
                op_span,
                span,
            } => Expr::Unary {
                left: Box::new(left.map_spans(f)),
                op: op.clone(),
                op_span: f(*op_span),
                span: f(*span),
            },
            Expr::Binary {
                left,
                op,
                op_span,
                right,
                span,
            } => Expr::Binary {
                left: Box::new(left.map_spans(f)),
                op: op.clone(),
                op_span: f(*op_span),
                right: Box::new(right.map_spans(f)),
                span: f(*span),
            },
        }
    }

    /// libsinsp's `ast::as_string`.
    pub fn as_string(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    fn write(&self, out: &mut String) {
        match self {
            Expr::And(children, _) | Expr::Or(children, _) => {
                let op = if matches!(self, Expr::And(..)) {
                    "and"
                } else {
                    "or"
                };
                out.push('(');
                for (i, c) in children.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(out, " {op} ");
                    }
                    c.write(out);
                }
                out.push(')');
            }
            Expr::Not(child, _) => {
                out.push_str("not ");
                child.write(out);
            }
            Expr::Identifier(name, _) => out.push_str(name),
            Expr::Value(v, _) => out.push_str(&escape_str(v)),
            Expr::List(values, _) => {
                out.push('(');
                for (i, (v, _)) in values.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&escape_str(v));
                }
                out.push(')');
            }
            Expr::TransformerList(children, _) => {
                out.push('(');
                for (i, c) in children.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    c.write(out);
                }
                out.push(')');
            }
            Expr::Field { name, arg, .. } => {
                out.push_str(name);
                write_arg(out, arg.as_deref());
            }
            Expr::Transformer {
                name, values, arg, ..
            } => {
                out.push_str(name);
                out.push('(');
                for (i, c) in values.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    c.write(out);
                }
                out.push(')');
                write_arg(out, arg.as_deref());
            }
            Expr::Unary { left, op, .. } => {
                left.write(out);
                out.push(' ');
                out.push_str(op);
            }
            Expr::Binary {
                left, op, right, ..
            } => {
                left.write(out);
                let _ = write!(out, " {op} ");
                right.write(out);
            }
        }
    }
}

fn write_arg(out: &mut String, arg: Option<&str>) {
    match arg {
        None => {}
        Some("") => out.push_str("[\"\"]"),
        Some(a) => {
            out.push('[');
            out.push_str(&escape_str(a));
            out.push(']');
        }
    }
}

// libsinsp's string escaping (`filter/escaping.cpp`), proved with Verus
// (#2640): `unescape_str` reads two hex digits after `\x` and nothing else
// (`u8::from_str_radix` also takes a sign), never reads past the end, and is
// the left-to-right reading `unescaped`; `escape_str` is `escape_spec`; and
// whenever `escape_str` quotes, `unescape_str` gives the text back
// (`lemma_round_trip`). A normal build erases the specs and proofs.
/// The value of hex digit `b`: `None` for any byte but `0`-`9`, `a`-`f` and
/// `A`-`F`.
#[verus_spec(r => ensures r == opentide_spec::hex_digit(b))]
fn hex_value(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// The entries of `falco_escapes`.
#[verus_verify]
const FALCO_NAMED: [(char, char); 7] = [
    ('\u{8}', 'b'),
    ('\u{c}', 'f'),
    ('\n', 'n'),
    ('\r', 'r'),
    ('\t', 't'),
    ('\\', '\\'),
    ('"', '"'),
];

/// Falco's escape table.
///
/// Proved: the table is `falco_named` after `\`, and well formed.
#[verus_spec(t => ensures t.escape == '\\', t.named@ == falco_named(), well_formed(t))]
pub fn falco_escapes() -> Escapes {
    let t = Escapes {
        escape: '\\',
        named: &FALCO_NAMED,
    };
    proof! {
        assert(t.named@ =~= falco_named());
        lemma_falco_code('\\');
    }
    t
}

/// libsinsp's `escape_str` (`filter/escaping.cpp`).
#[expect(
    clippy::while_let_loop,
    reason = "the loop carries its invariant, and the proof block sits in the else branch"
)]
#[verus_spec(r => ensures r@ == escape_spec(s@))]
pub fn escape_str(s: &str) -> String {
    let table = falco_escapes();
    let mut res = String::new();
    let mut escape = false;
    let mut it = s.chars();
    proof_decl! { let ghost all = s@; }
    proof_decl! { let ghost mut k: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            it.obeys_prophetic_iter_laws(),
            0 <= k <= all.len(),
            it.remaining() == all.subrange(k, all.len() as int),
            res@ == escaped_text(all.take(k)),
            escape == quoted(all.take(k)),
            table.escape == '\\',
            table.named@ == falco_named(),
        ensures
            res@ == escaped_text(all),
            escape == quoted(all),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(c) = it.next() else {
            proof! {
                assert(all.take(k) =~= all);
            }
            break;
        };
        proof! {
            assert(c == all[k]);
            assert(all.take(k + 1) =~= all.take(k).push(c));
            lemma_escaped_text_push(all.take(k), c);
            if needs_quotes(c) {
                assert(all.take(k + 1)[k] == c);
            }
            if quoted(all.take(k)) {
                let i = choose|i: int| 0 <= i < k && #[trigger] needs_quotes(all.take(k)[i]);
                assert(all.take(k + 1)[i] == all.take(k)[i]);
            }
            if quoted(all.take(k + 1)) && !needs_quotes(c) {
                let i = choose|i: int| 0 <= i < k + 1 && #[trigger] needs_quotes(all.take(k + 1)[i]);
                assert(i != k);
                assert(all.take(k)[i] == all.take(k + 1)[i]);
            }
        }
        proof! {
            lemma_falco_code(c);
        }
        let Some(two) = escape::code(&table, c) else {
            res.push(c);
            if c == ' ' || c == '=' || c == '\'' || c == '\0' {
                escape = true;
            }
            proof! {
                k = k + 1;
            }
            continue;
        };
        res.push('\\');
        res.push(two);
        proof! {
            k = k + 1;
        }
        escape = true;
    }
    if escape {
        let mut out = String::new();
        out.push('"');
        out.push_str(&res);
        out.push('"');
        out
    } else {
        res
    }
}

/// Why `unescape` refuses a quoted string.
#[verus_verify]
enum Refusal {
    /// `\"` in a `'`-quoted string, or `\'` in a `"`-quoted one: the quote.
    Quote(u8),
    /// `\x` without two bytes after it before the closing quote.
    Truncated,
    /// `\x` and two bytes, at this offset, that are not both hex digits.
    Hex(usize),
    /// An escape libsinsp does not know: the character after the backslash.
    Unsupported(u8),
}

/// libsinsp's `unescape_str` (`unescape_spec`), with the reason it refuses.
/// Every index is in bounds: no read past the end.
#[expect(
    clippy::too_many_lines,
    reason = "a proved function: its contract and loop invariants are most of its lines"
)]
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(v) => unescape_spec(quoted@) == Some(v@),
            Err(_) => unescape_spec(quoted@) is None,
        },
)]
fn unescape(quoted: &[u8]) -> Result<Vec<u8>, Refusal> {
    let mut res = Vec::new();
    if quoted.len() < 2 {
        return Ok(res);
    }
    let len = quoted.len() - 1;
    let delim = quoted[0];
    proof_decl! { let ghost body = quoted@.subrange(1, len as int); }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= len,
            len == quoted@.len() - 1,
            delim == quoted@[0],
            body == quoted@.subrange(1, len as int),
            unescaped(body, delim) == then(
                res@,
                unescaped(quoted@.subrange(i as int, len as int), delim),
            ),
        ensures
            unescaped(body, delim) == Some(res@),
        decreases len - i,
    ))]
    loop {
        proof_decl! { let ghost rest = quoted@.subrange(i as int, len as int); }
        if i >= len {
            proof! {
                assert(rest.len() == 0);
                assert(res@ + Seq::<u8>::empty() =~= res@);
            }
            break;
        }
        let c = quoted[i];
        if c != b'\\' {
            proof! {
                assert(rest.drop_first() =~= quoted@.subrange(i + 1, len as int));
                assert(res@.push(c) =~= res@ + seq![c]);
                match unescaped(rest.drop_first(), delim) {
                    Some(t) => assert(res@ + (seq![c] + t) =~= res@.push(c) + t),
                    None => {},
                }
            }
            res.push(c);
            i += 1;
            continue;
        }
        if len - i < 2 {
            // A backslash last: libsinsp drops it.
            proof! {
                assert(rest.len() == 1);
                assert(res@ + Seq::<u8>::empty() =~= res@);
            }
            break;
        }
        let kind = quoted[i + 1];
        if kind == b'x' {
            if len - i < 4 {
                return Err(Refusal::Truncated);
            }
            match (hex_value(quoted[i + 2]), hex_value(quoted[i + 3])) {
                (Some(high), Some(low)) => {
                    let value = high * 16 + low;
                    proof! {
                        assert(rest.subrange(4, rest.len() as int) =~= quoted@.subrange(i + 4, len as int));
                        match unescaped(rest.subrange(4, rest.len() as int), delim) {
                            Some(t) => assert(res@ + (seq![value] + t) =~= res@.push(value) + t),
                            None => {},
                        }
                    }
                    res.push(value);
                    i += 4;
                    continue;
                }
                _ => return Err(Refusal::Hex(i + 2)),
            }
        }
        let value = match kind {
            b'b' => 8,
            b'f' => 12,
            b'n' => b'\n',
            b'r' => b'\r',
            b't' => b'\t',
            b' ' | b'\\' => b'\\',
            b'/' => b'/',
            b'"' | b'\'' => {
                if delim != kind {
                    return Err(Refusal::Quote(kind));
                }
                kind
            }
            _ => return Err(Refusal::Unsupported(kind)),
        };
        proof! {
            assert(rest.subrange(2, rest.len() as int) =~= quoted@.subrange(i + 2, len as int));
            match unescaped(rest.subrange(2, rest.len() as int), delim) {
                Some(t) => assert(res@ + (seq![value] + t) =~= res@.push(value) + t),
                None => {},
            }
        }
        res.push(value);
        i += 2;
    }
    Ok(res)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// libsinsp's escapes (`filter/escaping.cpp`): a backslash and one
/// character for a backspace, a form feed, a line end, a tab, a backslash and
/// a `"`. The table `escape_str` writes by (#2921).
pub open spec fn falco_named() -> Seq<(char, char)> {
    seq![
        ('\u{8}', 'b'),
        ('\u{c}', 'f'),
        ('\n', 'n'),
        ('\r', 'r'),
        ('\t', 't'),
        ('\\', '\\'),
        ('"', '"'),
    ]
}

/// The code of `c`'s escape, as libsinsp writes it.
pub open spec fn falco_code(c: char) -> Option<char> {
    if c == '\u{8}' {
        Some('b')
    } else if c == '\u{c}' {
        Some('f')
    } else if c == '\n' {
        Some('n')
    } else if c == '\r' {
        Some('r')
    } else if c == '\t' {
        Some('t')
    } else if c == '\\' {
        Some('\\')
    } else if c == '"' {
        Some('"')
    } else {
        None
    }
}

/// The table's code of `c` is libsinsp's, and the table's characters and
/// codes differ.
proof fn lemma_falco_code(c: char)
    ensures
        code_of(falco_named(), c) == falco_code(c),
        forall|a: int, b: int|
            #![trigger falco_named()[a], falco_named()[b]]
            0 <= a < b < falco_named().len() ==> falco_named()[a].0 != falco_named()[b].0
                && falco_named()[a].1 != falco_named()[b].1,
{
    let n = falco_named();
    assert(n.len() == 7);
    if c == '\u{8}' {
        lemma_code_of_at(n, 0);
    } else if c == '\u{c}' {
        lemma_code_of_at(n, 1);
    } else if c == '\n' {
        lemma_code_of_at(n, 2);
    } else if c == '\r' {
        lemma_code_of_at(n, 3);
    } else if c == '\t' {
        lemma_code_of_at(n, 4);
    } else if c == '\\' {
        lemma_code_of_at(n, 5);
    } else if c == '"' {
        lemma_code_of_at(n, 6);
    } else {
        assert forall|i: int| 0 <= i < n.len() implies (#[trigger] n[i]).0 != c by {
            if i == 0 {
            } else if i == 1 {
            } else if i == 2 {
            } else if i == 3 {
            } else if i == 4 {
            } else if i == 5 {
            } else if i == 6 {
            }
        }
        lemma_code_of_none(n, c);
    }
}

/// What `escape_str` writes for `c`: a backslash and `c`'s code in
/// `falco_named` (the table's escape), or `c` itself. Stated over the
/// table's entries, as `kql_escape` and `yaml_escape` are; `falco_code`
/// names the same codes as libsinsp writes them (`lemma_falco_code`).
pub open spec fn escaped_char(c: char) -> Seq<char> {
    match code_of(falco_named(), c) {
        Some(k) => seq!['\\', k],
        None => seq![c],
    }
}

/// `escape_str`'s escaped text is the table's: what `escape::write` writes
/// for `s` under `falco_escapes`. So the kernel's theorems hold of it: the
/// table's canonical decoder reads it back as `s`, and nothing it escapes is
/// left bare.
pub proof fn lemma_falco_written(t: Escapes, s: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == falco_named(),
        well_formed(t),
    ensures
        escaped_text(s) == written(t, s),
        read(t, escaped_text(s)) == Some(s),
        no_bare(t, escaped_text(s)),
    decreases s.len(),
{
    reveal_with_fuel(written, 2);
    if s.len() > 0 {
        lemma_falco_code(s[0]);
        assert(s.drop_first() =~= s.skip(1));
        lemma_falco_written(t, s.drop_first());
    }
    lemma_read_written(t, s);
}

/// Whether `escape_str` quotes a string that holds `c`.
pub open spec fn needs_quotes(c: char) -> bool {
    c == '\u{8}' || c == '\u{c}' || c == '\n' || c == '\r' || c == '\t' || c == ' ' || c == '='
        || c == '\'' || c == '\0' || c == '\\' || c == '"'
}

/// `s` with each character escaped (`escaped_char`), in order.
pub open spec fn escaped_text(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        escaped_char(s[0]) + escaped_text(s.drop_first())
    }
}

/// Whether `escape_str` quotes `s`: some character of it needs quotes.
pub open spec fn quoted(s: Seq<char>) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] needs_quotes(s[i])
}

/// What `escape_str` writes for `s`: its escaped text, in `"` when quoted.
pub open spec fn escape_spec(s: Seq<char>) -> Seq<char> {
    if quoted(s) {
        seq!['"'] + escaped_text(s) + seq!['"']
    } else {
        escaped_text(s)
    }
}

/// Escaping is character by character: it distributes over concatenation.
proof fn lemma_escaped_text_concat(a: Seq<char>, b: Seq<char>)
    ensures
        escaped_text(a + b) == escaped_text(a) + escaped_text(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(escaped_text(a) =~= Seq::<char>::empty());
        assert(escaped_text(a) + escaped_text(b) =~= escaped_text(b));
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b)[0] == a[0]);
        lemma_escaped_text_concat(a.drop_first(), b);
        assert(escaped_char(a[0]) + (escaped_text(a.drop_first()) + escaped_text(b))
            =~= (escaped_char(a[0]) + escaped_text(a.drop_first())) + escaped_text(b));
    }
}

/// One more character escapes on its own.
proof fn lemma_escaped_text_push(a: Seq<char>, c: char)
    ensures
        escaped_text(a.push(c)) == escaped_text(a) + escaped_char(c),
{
    assert(a.push(c) =~= a + seq![c]);
    lemma_escaped_text_concat(a, seq![c]);
    assert(seq![c].drop_first() =~= Seq::<char>::empty());
    assert(escaped_text(seq![c]) =~= escaped_char(c) + escaped_text(Seq::<char>::empty()));
    assert(escaped_char(c) + Seq::<char>::empty() =~= escaped_char(c));
}

/// `v`, then what `rest` reads: a refusal stays a refusal.
pub open spec fn then(v: Seq<u8>, rest: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match rest {
        Some(r) => Some(v + r),
        None => None,
    }
}

/// The byte a one-character escape `\c` stands for in a string quoted with
/// `delim`: `\b`, `\f`, `\n`, `\r`, `\t`, `\/`, `\\`, `\ ` (a backslash: a
/// fallthrough libs keeps for old rules), and the string's own quote. `None`
/// for the other quote and any other character: libsinsp refuses it.
pub open spec fn simple_escape(c: u8, delim: u8) -> Option<u8> {
    if c == 0x62 {
        Some(8u8)
    } else if c == 0x66 {
        Some(12u8)
    } else if c == 0x6e {
        Some(10u8)
    } else if c == 0x72 {
        Some(13u8)
    } else if c == 0x74 {
        Some(9u8)
    } else if c == 0x20 || c == 0x5c {
        Some(0x5cu8)
    } else if c == 0x2f {
        Some(0x2fu8)
    } else if (c == 0x22 || c == 0x27) && c == delim {
        Some(c)
    } else {
        None
    }
}

/// libsinsp's reading of `b`, the text between a string's quotes `delim`,
/// from the left: a byte that is not a backslash is itself; `\x` takes the
/// next two bytes as hex digits; a backslash last is dropped. `None` where
/// libsinsp refuses.
pub open spec fn unescaped(b: Seq<u8>, delim: u8) -> Option<Seq<u8>>
    decreases b.len(),
{
    if b.len() == 0 {
        Some(Seq::empty())
    } else if b[0] != 0x5c {
        then(seq![b[0]], unescaped(b.drop_first(), delim))
    } else if b.len() == 1 {
        Some(Seq::empty())
    } else if b[1] == 0x78 {
        if b.len() < 4 {
            None
        } else {
            match opentide_spec::hex_pair(b[2], b[3]) {
                Some(v) => then(seq![v], unescaped(b.subrange(4, b.len() as int), delim)),
                None => None,
            }
        }
    } else {
        match simple_escape(b[1], delim) {
            Some(v) => then(seq![v], unescaped(b.subrange(2, b.len() as int), delim)),
            None => None,
        }
    }
}

/// What `unescape_str` reads from `q`, its delimiters included: the text
/// between its first and last byte, quoted with the first.
pub open spec fn unescape_spec(q: Seq<u8>) -> Option<Seq<u8>> {
    if q.len() < 2 {
        Some(Seq::empty())
    } else {
        unescaped(q.subrange(1, q.len() - 1), q[0])
    }
}

/// One character's UTF-8 is its scalar's encoding.
proof fn lemma_encode_one(c: char)
    ensures
        encode_utf8(seq![c]) == encode_scalar(c as u32),
{
    broadcast use encode_utf8_push;
    assert(seq![c] =~= Seq::<char>::empty().push(c));
    assert(encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
    assert(Seq::<u8>::empty() + encode_scalar(c as u32) =~= encode_scalar(c as u32));
}

/// An ASCII character's UTF-8 is its one byte.
proof fn lemma_encode_ascii(c: char)
    requires
        (c as u32) < 0x80,
    ensures
        encode_utf8(seq![c]) == seq![(c as u32) as u8],
{
    lemma_encode_one(c);
    let v = c as u32;
    assert(v & 0x7F == v) by (bit_vector)
        requires
            v < 0x80,
    ;
    assert(encode_scalar(v) =~= seq![v as u8]);
}

/// Every byte of a non-ASCII character's UTF-8 is at or above `0x80`: none
/// is a backslash.
proof fn lemma_high_bytes(c: char)
    requires
        c as u32 >= 0x80,
    ensures
        forall|j: int| 0 <= j < encode_scalar(c as u32).len() ==> #[trigger] encode_scalar(c as u32)[j] >= 0x80,
{
    let v = c as u32;
    assert(forall|x: u32| #[trigger] (0xC0u8 | ((x >> 6) & 0x1F) as u8) >= 0x80) by (bit_vector);
    assert(forall|x: u32| #[trigger] (0xE0u8 | ((x >> 12) & 0x0F) as u8) >= 0x80) by (bit_vector);
    assert(forall|x: u32| #[trigger] (0xF0u8 | ((x >> 18) & 0x7) as u8) >= 0x80) by (bit_vector);
    assert(forall|x: u32| #[trigger] (0x80u8 | (x & 0x3F) as u8) >= 0x80) by (bit_vector);
    assert(forall|x: u32| #[trigger] (0x80u8 | ((x >> 6) & 0x3F) as u8) >= 0x80) by (bit_vector);
    assert(forall|x: u32| #[trigger] (0x80u8 | ((x >> 12) & 0x3F) as u8) >= 0x80) by (bit_vector);
}

/// Bytes none of which is a backslash read as themselves.
proof fn lemma_plain_bytes(p: Seq<u8>, u: Seq<u8>, delim: u8)
    requires
        forall|j: int| 0 <= j < p.len() ==> #[trigger] p[j] != 0x5c,
    ensures
        unescaped(p + u, delim) == then(p, unescaped(u, delim)),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p + u =~= u);
        match unescaped(u, delim) {
            Some(t) => assert(p + t =~= t),
            None => {},
        }
    } else {
        assert((p + u)[0] == p[0]);
        assert((p + u).drop_first() =~= p.drop_first() + u);
        lemma_plain_bytes(p.drop_first(), u, delim);
        match unescaped(u, delim) {
            Some(t) => assert(seq![p[0]] + (p.drop_first() + t) =~= p + t),
            None => {},
        }
    }
}

/// libsinsp's reader agrees with the table's decoder on every code: the
/// character the code `k` names (`named_by`) is ASCII, and so is `k`, which
/// is no `x`; and libsinsp reads `\k` in a `"`-quoted string
/// (`simple_escape`) as that character's byte. The agreement a language
/// proves for its table (`opentide_core::escape`).
proof fn lemma_falco_named_agrees(k: char)
    ensures
        named_by(falco_named(), k) matches Some(c) ==> (k as u32) < 0x80 && (c as u32) < 0x80
            && k != 'x' && simple_escape((k as u32) as u8, 0x22) == Some((c as u32) as u8),
{
    let n = falco_named();
    lemma_named_by_index_of(n, k);
    if named_by(n, k) is Some {
        let i = choose|i: int|
            0 <= i < n.len() && (#[trigger] n[i]).1 == k && n[i].0 == named_by(n, k)->Some_0;
        if i == 0 {
            assert(n[0] == ('\u{8}', 'b'));
        } else if i == 1 {
            assert(n[1] == ('\u{c}', 'f'));
        } else if i == 2 {
            assert(n[2] == ('\n', 'n'));
        } else if i == 3 {
            assert(n[3] == ('\r', 'r'));
        } else if i == 4 {
            assert(n[4] == ('\t', 't'));
        } else if i == 5 {
            assert(n[5] == ('\\', '\\'));
        } else if i == 6 {
            assert(n[6] == ('"', '"'));
        }
    }
}

/// libsinsp reads a body with nothing bare under Falco's table as the
/// table's decoder reads it, as UTF-8 bytes, whatever follows: the
/// agreement on text, by `lemma_falco_named_agrees` for each escape.
pub proof fn lemma_falco_read_agrees(t: Escapes, b: Seq<char>, v: Seq<char>, u: Seq<u8>)
    requires
        t.escape == '\\',
        t.named@ == falco_named(),
        well_formed(t),
        no_bare(t, b),
        read(t, b) == Some(v),
    ensures
        unescaped(encode_utf8(b) + u, 0x22) == then(encode_utf8(v), unescaped(u, 0x22)),
    decreases b.len(),
{
    broadcast use encode_utf8_concat;

    if b.len() == 0 {
        assert(encode_utf8(b) + u =~= u);
        assert(v =~= Seq::<char>::empty());
        match unescaped(u, 0x22) {
            Some(r) => assert(encode_utf8(v) + r =~= r),
            None => {},
        }
    } else if b[0] == '\\' {
        let k = b[1];
        let c = named_by(t.named@, k)->Some_0;
        let rest = b.skip(2);
        let w = read(t, rest)->Some_0;
        lemma_falco_named_agrees(k);
        lemma_falco_read_agrees(t, rest, w, u);
        assert(b =~= seq!['\\'] + seq![k] + rest);
        lemma_encode_ascii('\\');
        lemma_encode_ascii(k);
        lemma_encode_ascii(c);
        assert(v =~= seq![c] + w);
        let e = encode_utf8(rest) + u;
        let bytes = encode_utf8(b) + u;
        assert(bytes =~= seq![0x5cu8, (k as u32) as u8] + e);
        assert(bytes.subrange(2, bytes.len() as int) =~= e);
        assert(bytes[0] == 0x5c && bytes[1] == (k as u32) as u8);
        match unescaped(u, 0x22) {
            Some(r) => assert(seq![(c as u32) as u8] + (encode_utf8(w) + r) =~= encode_utf8(v) + r),
            None => {},
        }
    } else {
        let c = b[0];
        let rest = b.skip(1);
        let w = read(t, rest)->Some_0;
        lemma_falco_read_agrees(t, rest, w, u);
        assert(b =~= seq![c] + rest);
        assert(v =~= seq![c] + w);
        lemma_encode_one(c);
        let v32 = c as u32;
        if v32 < 0x80 {
            lemma_encode_ascii(c);
        } else {
            lemma_high_bytes(c);
        }
        lemma_plain_bytes(encode_scalar(v32), encode_utf8(rest) + u, 0x22);
        assert(encode_utf8(b) + u =~= encode_scalar(v32) + (encode_utf8(rest) + u));
        match unescaped(u, 0x22) {
            Some(r) => assert(encode_scalar(v32) + (encode_utf8(w) + r) =~= encode_utf8(v) + r),
            None => {},
        }
    }
}

/// `unescape_str(escape_str(s)) == s`, as bytes, whenever `escape_str`
/// quotes `s`: the kernel's round trip (`lemma_falco_written`, the escaped
/// text read back by the table's decoder with nothing bare), carried to
/// libsinsp's reader by `lemma_falco_read_agrees`.
pub proof fn lemma_round_trip(t: Escapes, s: Seq<char>)
    requires
        t.escape == '\\',
        t.named@ == falco_named(),
        well_formed(t),
        quoted(s),
    ensures
        unescape_spec(encode_utf8(escape_spec(s))) == Some(encode_utf8(s)),
{
    broadcast use encode_utf8_concat;

    lemma_falco_written(t, s);
    let e = encode_utf8(escaped_text(s));
    lemma_encode_ascii('"');
    let q = encode_utf8(escape_spec(s));
    assert(q =~= seq![0x22u8] + e + seq![0x22u8]);
    assert(q.subrange(1, q.len() - 1) =~= e + Seq::<u8>::empty());
    lemma_falco_read_agrees(t, escaped_text(s), s, Seq::empty());
    assert(encode_utf8(s) + Seq::<u8>::empty() =~= encode_utf8(s));
}

} // verus!

/// libsinsp's `unescape_str`: *quoted* still carries its delimiters.
#[verus_spec(r =>
    ensures
        match r {
            Ok(v) => unescape_spec(quoted@) == Some(v@),
            Err(_) => unescape_spec(quoted@) is None,
        },
)]
pub fn unescape_str(quoted: &[u8]) -> Result<Vec<u8>, String> {
    match unescape(quoted) {
        Ok(text) => Ok(text),
        Err(refusal) => Err(refused(quoted, refusal)),
    }
}

/// libsinsp's message for a `refusal`. Claims nothing: no proof reads a message.
#[verus_verify(external_body)]
fn refused(quoted: &[u8], refusal: Refusal) -> String {
    match refusal {
        Refusal::Quote(b'"') => "invalid \\\" escape in '-quoted string".into(),
        Refusal::Quote(_) => "invalid \\' escape in \"-quoted string".into(),
        Refusal::Truncated => "truncated hex char escape sequence".into(),
        Refusal::Hex(at) => format!(
            "invalid hex char escape sequence: {}",
            String::from_utf8_lossy(quoted.get(at..at + 2).unwrap_or_default())
        ),
        Refusal::Unsupported(c) => {
            format!("unsupported string escape sequence: \\{}", c as char)
        }
    }
}

/// libsinsp's refusal of a text: its message and the cursor where it
/// stopped, as the tree records it (`cst::Refusal`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub offset: usize,
}

/// The operators libsinsp's parser recognises (`parser::supported_operators`).
pub const OPERATORS: &[&str] = &[
    "exists",
    "<=",
    "<",
    ">=",
    ">",
    "==",
    "=",
    "!=",
    "glob",
    "iglob",
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "regex",
    "intersects",
    "in",
    "pmatch",
];
/// The list operators (`supported_operators(true)`).
pub const LIST_OPERATORS: &[&str] = &["intersects", "in", "pmatch"];
/// String operator modifiers.
pub const MODIFIERS: &[&str] = &["oneof", "anyof", "allof"];
/// Field transformers (`supported_field_transformers(false)`).
pub const TRANSFORMERS: &[&str] = &[
    "tolower", "toupper", "b64", "basename", "len", "join", "concat", "getopt",
];
