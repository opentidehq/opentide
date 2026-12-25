//! libsinsp's condition grammar (`userspace/libsinsp/filter/parser.cpp`), as
//! the specification `cst.rs` is proved equal to: each rule is a reader, from
//! the token it starts at to where it ends (`None` when there is none there).
//!
//! It is read by a proof run alone. libsinsp has no tokens: it reads bytes, and
//! what stands between two words decides as much as the words (`and(`, `not
//! not`, `f[ x]`). So a rule reads the significant tokens and the bytes between
//! them. A rule goes on after another only where that one read a token, which
//! the guards `ahead` say to Verus, so that the rules terminate; every rule
//! reads one, so they refuse nothing.
//!
//! libsinsp also refuses a condition that nests 100 frames deep. That is a
//! limit, not a rule: the theorem says that such a refusal names it.

use crate::expr::unescape_spec;
use crate::syntax::SyntaxKind as K;
use opentide_parse::Tok;
use rowan::TextRange;
use vstd::prelude::*;
use vstd::utf8::encode_utf8;

verus! {

/// A condition: its significant tokens, and its bytes.
pub(crate) ghost struct Text {
    pub(crate) t: Seq<Tok>,
    pub(crate) b: Seq<u8>,
}

/// The kinds that are no token: the space between two, and the end's own.
pub(crate) open spec fn unread() -> ISet<u16> {
    ISet::new(|k: u16| k == K::Whitespace.code() || k == K::Eof.code())
}

// ---- Tokens
/// Where a range starts and ends. Trusted: a `TextRange` is opaque.
pub(crate) uninterp spec fn place(range: TextRange) -> (int, int);

/// Whether token `i` is a `kind`: past the last, none is.
pub(crate) open spec fn on(x: Text, i: int, kind: K) -> bool {
    0 <= i < x.t.len() && x.t[i].kind.0 == kind.code()
}

/// Whether token `i` is the word `text`.
pub(crate) open spec fn word(x: Text, i: int, text: Seq<char>) -> bool {
    on(x, i, K::Identifier) && x.t[i].text == text
}

/// Whether a rule from `i` to `end` read a token.
pub(crate) open spec fn ahead(x: Text, i: int, end: int) -> bool {
    0 <= i < end <= x.t.len()
}

/// How many tokens are left at `i`.
pub(crate) open spec fn left(x: Text, i: int) -> nat {
    if 0 <= i <= x.t.len() {
        (x.t.len() - i) as nat
    } else {
        0
    }
}

/// Where token `i` starts: past the last, the end of the text.
pub(crate) open spec fn start(x: Text, i: int) -> int {
    if 0 <= i < x.t.len() {
        place(x.t[i].range).0
    } else {
        x.b.len() as int
    }
}

/// Where token `i` ends: before the first, the start of the text.
pub(crate) open spec fn end(x: Text, i: int) -> int {
    if i < 0 {
        0
    } else if i < x.t.len() {
        place(x.t[i].range).1
    } else {
        x.b.len() as int
    }
}

/// Whether nothing is between token `i` and a `kind` after it.
pub(crate) open spec fn touched(x: Text, i: int, kind: K) -> bool {
    on(x, i + 1, kind) && start(x, i + 1) == end(x, i)
}

// ---- Bytes
/// What libsinsp skips between two words (`lex_blank`).
pub(crate) open spec fn blank(c: u8) -> bool {
    c == 0x20 || c == 0x09 || c == 0x08 || c == 0x0d || c == 0x0a
}

/// A POSIX space, which libsinsp's regular expressions skip.
pub(crate) open spec fn posix(c: u8) -> bool {
    c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0b || c == 0x0c || c == 0x0d
}

/// A vertical tab or a form feed: a POSIX space that is no blank, where
/// libsinsp stops.
pub(crate) open spec fn stop(c: u8) -> bool {
    c == 0x0b || c == 0x0c
}

/// Whether libsinsp stops between `from` and `to`.
#[verifier::opaque]
pub(crate) open spec fn stopped(b: Seq<u8>, from: int, to: int) -> bool {
    exists|k: int| from <= k < to && 0 <= k < b.len() && stop(#[trigger] b[k])
}

/// Whether libsinsp gets from the token before `i` to `i`, over blanks alone.
pub(crate) open spec fn clear(x: Text, i: int) -> bool {
    !stopped(x.b, end(x, i - 1), start(x, i))
}

/// The byte at `k`.
pub(crate) open spec fn byte(b: Seq<u8>, k: int) -> Option<u8> {
    if 0 <= k < b.len() {
        Some(b[k])
    } else {
        None
    }
}

/// Whether a blank follows token `i`.
#[verifier::opaque]
pub(crate) open spec fn blank_after(x: Text, i: int) -> bool {
    0 <= i < x.t.len() && (byte(x.b, end(x, i)) matches Some(c) && blank(c))
}

/// Past the POSIX spaces at `k`.
#[verifier::opaque]
pub(crate) open spec fn past_posix(b: Seq<u8>, k: int) -> int
    decreases b.len() - k,
{
    if 0 <= k < b.len() && posix(b[k]) {
        past_posix(b, k + 1)
    } else {
        k
    }
}

/// Past the backspaces at `k`: a bare string holds them, being no POSIX space.
#[verifier::opaque]
pub(crate) open spec fn past_backspaces(b: Seq<u8>, k: int) -> int
    decreases b.len() - k,
{
    if 0 <= k < b.len() && b[k] == 8 {
        past_backspaces(b, k + 1)
    } else {
        k
    }
}

/// Whether nothing but backspaces is between `from` and `to`.
#[verifier::opaque]
pub(crate) open spec fn glued(b: Seq<u8>, from: int, to: int) -> bool {
    from <= to && forall|k: int| from <= k < to ==> 0 <= k < b.len() && #[trigger] b[k] == 8
}

// ---- Conditions
/// The whole text is one condition. One that `tunes` a rule may start with the
/// `and` or the `or` that joins it to the tuned rule's.
#[verifier::opaque]
pub(crate) open spec fn accepts(x: Text, tunes: bool) -> bool {
    match if tunes && leads(x, 0) {
        tuning(x, 0)
    } else {
        or_expr(x, 0)
    } {
        Some(e) => e == x.t.len() && clear(x, e),
        None => false,
    }
}

/// Whether token `i` is the `and` or the `or` a tuning starts with.
#[verifier::opaque]
pub(crate) open spec fn leads(x: Text, i: int) -> bool {
    &&& word(x, i, "and"@) || word(x, i, "or"@)
    &&& byte(x.b, end(x, i)) matches Some(c) && (c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0d
        || c == 0x28)
}

/// A tuning: `parse_or` and `parse_and` after the tuned rule's condition.
pub(crate) open spec fn tuning(x: Text, i: int) -> Option<int> {
    if !word(x, i, "and"@) {
        ors(x, i)
    } else {
        match ands(x, i) {
            Some(e) => if ahead(x, i + 1, e) {
                ors(x, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `OrExpr: AndExpr ("or" OrExprTail)*`.
pub(crate) open spec fn or_expr(x: Text, i: int) -> Option<int>
    decreases left(x, i), 9nat,
{
    match and_expr(x, i) {
        Some(e) => if ahead(x, i, e) {
            ors(x, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("or" OrExprTail)*`.
pub(crate) open spec fn ors(x: Text, i: int) -> Option<int>
    decreases left(x, i), 1nat,
{
    if !word(x, i, "or"@) {
        Some(i)
    } else if !clear(x, i) {
        None
    } else {
        match or_tail(x, i) {
            Some(e) => if ahead(x, i + 1, e) {
                ors(x, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `OrExprTail: ' ' AndExpr | '(' Expr ')'`, after the `or` at `i`: `or(` takes
/// the parentheses alone, so no `and` may follow them.
pub(crate) open spec fn or_tail(x: Text, i: int) -> Option<int>
    decreases left(x, i), 0nat,
{
    if 0 <= i < x.t.len() && blank_after(x, i) {
        and_expr(x, i + 1)
    } else if touched(x, i, K::LParen) && 0 <= i {
        group(x, i + 1)
    } else {
        None
    }
}

/// `AndExpr: NotExpr ("and" AndExprTail)*`.
pub(crate) open spec fn and_expr(x: Text, i: int) -> Option<int>
    decreases left(x, i), 8nat,
{
    match not_expr(x, i) {
        Some(e) => if ahead(x, i, e) {
            ands(x, e)
        } else {
            None
        },
        None => None,
    }
}

/// `("and" AndExprTail)*`.
pub(crate) open spec fn ands(x: Text, i: int) -> Option<int>
    decreases left(x, i), 1nat,
{
    if !word(x, i, "and"@) {
        Some(i)
    } else if !clear(x, i) {
        None
    } else {
        match and_tail(x, i) {
            Some(e) => if ahead(x, i + 1, e) {
                ands(x, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `AndExprTail: ' ' NotExpr | '(' Expr ')'`, after the `and` at `i`.
pub(crate) open spec fn and_tail(x: Text, i: int) -> Option<int>
    decreases left(x, i), 0nat,
{
    if 0 <= i < x.t.len() && blank_after(x, i) {
        not_expr(x, i + 1)
    } else if touched(x, i, K::LParen) && 0 <= i {
        group(x, i + 1)
    } else {
        None
    }
}

/// `NotExpr: ("not" [[:space:]]+)* ("not(" Expr ')' | Check)`.
pub(crate) open spec fn not_expr(x: Text, i: int) -> Option<int>
    decreases left(x, i), 7nat,
{
    if !clear(x, i) {
        None
    } else if negates(x, i) {
        negated(x, i)
    } else {
        check(x, i)
    }
}

/// Whether token `i` is the keyword `not`: a POSIX space or a `(` follows it.
/// Without one it is a macro's name.
#[verifier::opaque]
pub(crate) open spec fn negates(x: Text, i: int) -> bool {
    word(x, i, "not"@) && ((byte(x.b, end(x, i)) matches Some(c) && posix(c)) || touched(
        x,
        i,
        K::LParen,
    ))
}

/// What the `not` at `i` negates, with it. Its spaces are POSIX ones, and
/// another `not` is one only right after them.
pub(crate) open spec fn negated(x: Text, i: int) -> Option<int>
    decreases left(x, i), 6nat,
{
    let after = past_posix(x.b, end(x, i));
    if !on(x, i, K::Identifier) || !negates(x, i) {
        None
    } else if touched(x, i, K::LParen) {
        group(x, i + 1)
    } else if negates(x, i + 1) && start(x, i + 1) == after {
        negated(x, i + 1)
    } else if stopped(x.b, after, start(x, i + 1)) {
        None
    } else {
        check(x, i + 1)
    }
}

/// `Check: Field Condition | FieldTransformer Condition | Identifier | '(' Expr ')'`.
pub(crate) open spec fn check(x: Text, i: int) -> Option<int>
    decreases left(x, i), 5nat,
{
    if on(x, i, K::LParen) {
        group(x, i)
    } else if on(x, i, K::Identifier) {
        Some(i + 1)
    } else {
        match tested(x, i) {
            Some(e) => condition(x, e),
            None => None,
        }
    }
}

/// `'(' Expr ')'`, at its `(`.
pub(crate) open spec fn group(x: Text, i: int) -> Option<int>
    decreases left(x, i), 4nat,
{
    if !on(x, i, K::LParen) {
        None
    } else {
        match or_expr(x, i + 1) {
            Some(e) => if on(x, e, K::RParen) && clear(x, e) {
                Some(e + 1)
            } else {
                None
            },
            None => None,
        }
    }
}

/// What a check tests: `Field | FieldTransformer`.
pub(crate) open spec fn tested(x: Text, i: int) -> Option<int> {
    if on(x, i, K::FieldName) {
        field(x, i)
    } else if on(x, i, K::TransformerName) && !val(x, i) {
        call(x, i)
    } else {
        None
    }
}

/// Whether token `i` is `val(`.
pub(crate) open spec fn val(x: Text, i: int) -> bool {
    on(x, i, K::TransformerName) && x.t[i].text == "val("@
}

// ---- What a field is compared with
/// `Condition: UnaryOperator | NumOperator (NumValue | FieldTransformerOrVal) |
/// StrOperator (StrValue | FieldTransformerOrVal | Modifier ListValue) |
/// ListOperator (ListValue | FieldTransformerOrVal)`.
#[verifier::opaque]
pub(crate) open spec fn condition(x: Text, i: int) -> Option<int> {
    if !clear(x, i) {
        None
    } else if on(x, i, K::Identifier) {
        if x.t[i].text == "exists"@ {
            Some(i + 1)
        } else if text_operator(x.t[i].text) {
            if blank_after(x, i) {
                text_value(x, i + 1)
            } else {
                None
            }
        } else if list_operator(x.t[i].text) {
            list(x, i + 1, true)
        } else {
            None
        }
    } else if touched(x, i, K::Eq) && symbol(x, i) {
        if orders(x, i) {
            number(x, i + 2)
        } else {
            text_value(x, i + 2)
        }
    } else if orders(x, i) {
        number(x, i + 1)
    } else if on(x, i, K::Eq) {
        text_value(x, i + 1)
    } else {
        None
    }
}

/// The string operators that are words.
#[verifier::opaque]
pub(crate) open spec fn text_operator(w: Seq<char>) -> bool {
    w == "contains"@ || w == "icontains"@ || w == "bcontains"@ || w == "startswith"@ || w
        == "bstartswith"@ || w == "endswith"@ || w == "glob"@ || w == "iglob"@ || w == "regex"@
}

/// The list operators.
#[verifier::opaque]
pub(crate) open spec fn list_operator(w: Seq<char>) -> bool {
    w == "in"@ || w == "intersects"@ || w == "pmatch"@
}

/// Whether token `i` is `<` or `>`.
pub(crate) open spec fn orders(x: Text, i: int) -> bool {
    on(x, i, K::Other) && (x.t[i].text == "<"@ || x.t[i].text == ">"@)
}

/// Whether token `i` is a symbol an `=` may touch: `==`, `!=`, `<=`, `>=`.
pub(crate) open spec fn symbol(x: Text, i: int) -> bool {
    on(x, i, K::Eq) || orders(x, i) || on(x, i, K::Other) && x.t[i].text == "!"@
}

/// `NumValue | FieldTransformerOrVal`.
#[verifier::opaque]
pub(crate) open spec fn number(x: Text, i: int) -> Option<int> {
    if !clear(x, i) {
        None
    } else if on(x, i, K::TransformerName) {
        call(x, i)
    } else if on(x, i, K::Number) {
        Some(i + 1)
    } else {
        None
    }
}

/// `StrValue | FieldTransformerOrVal | Modifier ListValue`.
#[verifier::opaque]
pub(crate) open spec fn text_value(x: Text, i: int) -> Option<int> {
    if modifies(x, i) {
        list(x, i + 1, false)
    } else if !clear(x, i) {
        None
    } else if on(x, i, K::TransformerName) {
        call(x, i)
    } else {
        string(x, i)
    }
}

/// `StrValue: QuotedStr | BareStr`.
#[verifier::opaque]
pub(crate) open spec fn string(x: Text, i: int) -> Option<int> {
    if on(x, i, K::QuotedString) {
        if escapes(x, i) {
            Some(i + 1)
        } else {
            None
        }
    } else {
        bare(x, i)
    }
}

/// Whether libsinsp reads every escape of the quoted string `i`.
#[verifier::opaque]
pub(crate) open spec fn escapes(x: Text, i: int) -> bool {
    unescape_spec(encode_utf8(x.t[i].text)) is Some
}

/// `BareStr: [^()"'[:space:]=,]+`: tokens that nothing, or backspaces, keep
/// apart. It would go on through a transformer's name that touches it, to a `(`
/// that nothing reads.
#[verifier::opaque]
pub(crate) open spec fn bare(x: Text, i: int) -> Option<int> {
    let e = run(x, i + 1, false);
    if !(0 <= i < x.t.len()) || ends_run(x, i, false) {
        None
    } else if on(x, e, K::TransformerName) && start(x, e) == past_backspaces(x.b, end(x, e - 1)) {
        None
    } else {
        Some(e)
    }
}

/// The end of the bare string that token `i - 1` is in.
#[verifier::opaque]
pub(crate) open spec fn run(x: Text, i: int, subscript: bool) -> int
    decreases left(x, i),
{
    if 0 <= i < x.t.len() && !ends_run(x, i, subscript) && glued(x.b, end(x, i - 1), start(x, i)) {
        run(x, i + 1, subscript)
    } else {
        i
    }
}

/// Whether token `i` is of no bare string: of a value, or of a `subscript`.
#[verifier::opaque]
pub(crate) open spec fn ends_run(x: Text, i: int, subscript: bool) -> bool {
    ||| on(x, i, K::QuotedString)
    ||| on(x, i, K::ErrorToken)
    ||| if subscript {
        on(x, i, K::LBracket) || on(x, i, K::RBracket)
    } else {
        on(x, i, K::LParen) || on(x, i, K::RParen) || on(x, i, K::Comma) || on(x, i, K::Eq) || on(
            x,
            i,
            K::TransformerName,
        )
    }
}

/// Whether token `i` is a string operator's modifier: with a blank on both
/// sides, and a list or a list's name after it that is no boolean keyword.
#[verifier::opaque]
pub(crate) open spec fn modifies(x: Text, i: int) -> bool {
    &&& word(x, i, "oneof"@) || word(x, i, "anyof"@) || word(x, i, "allof"@)
    &&& i + 1 < x.t.len()
    &&& blanks(x.b, end(x, i - 1), start(x, i))
    &&& blanks(x.b, end(x, i), start(x, i + 1))
    &&& on(x, i + 1, K::LParen) || names_list(x.t[i + 1].text)
}

/// Whether there are blanks, and nothing else, between `from` and `to`.
#[verifier::opaque]
pub(crate) open spec fn blanks(b: Seq<u8>, from: int, to: int) -> bool {
    from < to && forall|k: int| from <= k < to ==> 0 <= k < b.len() && blank(#[trigger] b[k])
}

/// Whether `text` starts as a list's name does, and not with `and`, `or` or
/// `not` and what is no letter or digit (`bool_keyword_follows`).
#[verifier::opaque]
pub(crate) open spec fn names_list(text: Seq<char>) -> bool {
    text.len() > 0 && letter(text[0]) && !keyword(text, "and"@) && !keyword(text, "or"@)
        && !keyword(text, "not"@)
}

pub(crate) open spec fn letter(c: char) -> bool {
    'a' <= c <= 'z' || 'A' <= c <= 'Z'
}

/// Whether `text` starts with `kw` and no letter or digit follows.
pub(crate) open spec fn keyword(text: Seq<char>, kw: Seq<char>) -> bool {
    kw.is_prefix_of(text) && !(text.len() > kw.len() && (letter(text[kw.len() as int]) || '0'
        <= text[kw.len() as int] <= '9'))
}

// ---- Lists
/// `ListValue: '(' (StrValue (',' StrValue)*)? ')' | Identifier`; where it may
/// be a transformer, that too.
#[verifier::opaque]
pub(crate) open spec fn list(x: Text, i: int, calls: bool) -> Option<int> {
    if !clear(x, i) {
        None
    } else if on(x, i, K::LParen) {
        value_list(x, i)
    } else if calls && on(x, i, K::TransformerName) {
        call(x, i)
    } else if on(x, i, K::Identifier) {
        Some(i + 1)
    } else {
        None
    }
}

/// `'(' (StrValue (',' StrValue)*)? ')'`, at its `(`. libsinsp catches the
/// failure of the first string, past it when its escapes are what failed: a `)`
/// that touches such a string closes an empty list.
#[verifier::opaque]
pub(crate) open spec fn value_list(x: Text, i: int) -> Option<int> {
    if !clear(x, i + 1) {
        None
    } else if on(x, i + 1, K::RParen) {
        Some(i + 2)
    } else if on(x, i + 1, K::QuotedString) && !escapes(x, i + 1) {
        if touched(x, i + 1, K::RParen) {
            Some(i + 3)
        } else {
            None
        }
    } else {
        match values(x, i + 1) {
            Some(e) => if on(x, e, K::RParen) {
                Some(e + 1)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `StrValue (',' StrValue)*`, and to the token after it.
pub(crate) open spec fn values(x: Text, i: int) -> Option<int>
    decreases left(x, i),
{
    if !clear(x, i) {
        None
    } else {
        match string(x, i) {
            Some(e) => if !clear(x, e) || !ahead(x, i, e) {
                None
            } else if on(x, e, K::Comma) {
                values(x, e + 1)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

// ---- Fields and transformers
/// `Field: FieldName ('[' FieldArg ']')?`, at its name.
#[verifier::opaque]
pub(crate) open spec fn field(x: Text, i: int) -> Option<int> {
    if touched(x, i, K::LBracket) {
        subscript(x, i + 1)
    } else {
        Some(i + 1)
    }
}

/// `'[' FieldArg ']'`, at its `[`, with nothing between the three. `FieldArg:
/// QuotedStr | FieldArgBareStr`, and `FieldArgBareStr: [^][\"'[:space:]]+`.
#[verifier::opaque]
pub(crate) open spec fn subscript(x: Text, i: int) -> Option<int> {
    let from = end(x, i);
    let e = run(x, i + 2, true);
    if touched(x, i, K::QuotedString) {
        if escapes(x, i + 1) && touched(x, i + 1, K::RBracket) {
            Some(i + 3)
        } else {
            None
        }
    } else if i + 1 < x.t.len() && !ends_run(x, i + 1, true) && (start(x, i + 1) == from || start(
        x,
        i + 1,
    ) == past_backspaces(x.b, from)) {
        if on(x, e, K::RBracket) && start(x, e) == past_backspaces(x.b, end(x, e - 1)) {
            Some(e + 1)
        } else {
            None
        }
    } else if from < past_backspaces(x.b, from) && on(x, i + 1, K::RBracket) && start(x, i + 1)
        == past_backspaces(x.b, from) {
        // Backspaces alone.
        Some(i + 2)
    } else {
        None
    }
}

/// `FieldTransformerOrVal: (FieldTransformerName FieldTransformerArg (','
/// FieldTransformerArg)* | "val(" Field) ')' ('[' FieldArg ']')?`, at its name,
/// which holds the `(`.
pub(crate) open spec fn call(x: Text, i: int) -> Option<int>
    decreases left(x, i), 1nat,
{
    if !on(x, i, K::TransformerName) {
        None
    } else {
        match if val(x, i) {
            val_argument(x, i + 1)
        } else {
            arguments(x, i + 1)
        } {
            Some(e) => if !on(x, e, K::RParen) {
                None
            } else if touched(x, e, K::LBracket) {
                subscript(x, e + 1)
            } else {
                Some(e + 1)
            },
            None => None,
        }
    }
}

/// `Field`, in a `val(`, and to the token after it.
pub(crate) open spec fn val_argument(x: Text, i: int) -> Option<int> {
    if !clear(x, i) || !on(x, i, K::FieldName) {
        None
    } else {
        match field(x, i) {
            Some(e) => if clear(x, e) {
                Some(e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `FieldTransformerArg (',' FieldTransformerArg)*`, and to the token after it.
pub(crate) open spec fn arguments(x: Text, i: int) -> Option<int>
    decreases left(x, i), 4nat,
{
    if !clear(x, i) {
        None
    } else {
        match argument(x, i) {
            Some(e) => if !clear(x, e) || !ahead(x, i, e) {
                None
            } else if on(x, e, K::Comma) {
                arguments(x, e + 1)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// `FieldTransformerArg: FieldTransformer | Field | QuotedStr | NumValue |
/// TransformerList`.
pub(crate) open spec fn argument(x: Text, i: int) -> Option<int>
    decreases left(x, i), 3nat,
{
    if on(x, i, K::LParen) {
        argument_list(x, i)
    } else {
        item(x, i)
    }
}

/// `TransformerListArg: FieldTransformer | Field | QuotedStr | NumValue`.
pub(crate) open spec fn item(x: Text, i: int) -> Option<int>
    decreases left(x, i), 2nat,
{
    if on(x, i, K::FieldName) {
        field(x, i)
    } else if on(x, i, K::Number) || on(x, i, K::QuotedString) && escapes(x, i) {
        Some(i + 1)
    } else if on(x, i, K::TransformerName) && !val(x, i) {
        call(x, i)
    } else {
        None
    }
}

/// `TransformerList: '(' (TransformerListArg (',' TransformerListArg)*)? ')'`, at its `(`.
pub(crate) open spec fn argument_list(x: Text, i: int) -> Option<int>
    decreases left(x, i), 0nat,
{
    if !on(x, i, K::LParen) || !clear(x, i + 1) {
        None
    } else if on(x, i + 1, K::RParen) {
        Some(i + 2)
    } else {
        match items(x, i + 1) {
            Some(e) => if on(x, e, K::RParen) {
                Some(e + 1)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `TransformerListArg (',' TransformerListArg)*`, and to the token after it.
pub(crate) open spec fn items(x: Text, i: int) -> Option<int>
    decreases left(x, i), 3nat,
{
    if !clear(x, i) {
        None
    } else {
        match item(x, i) {
            Some(e) => if !clear(x, e) || !ahead(x, i, e) {
                None
            } else if on(x, e, K::Comma) {
                items(x, e + 1)
            } else {
                Some(e)
            },
            None => None,
        }
    }
}

/// What libsinsp's formatter reads at the start of an output's `%` token
/// (`parse_field_or_transformer`): a field or a transformer, and no more.
pub(crate) open spec fn operand(x: Text) -> Option<int> {
    if start(x, 0) == 0 {
        tested(x, 0)
    } else {
        None
    }
}

} // verus!
