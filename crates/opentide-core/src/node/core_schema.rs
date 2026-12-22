use vstd::prelude::*;

/// The type the core schema gives a plain scalar.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Class {
    Null,
    Bool(bool),
    /// A core integer that fits 64 bits.
    Int(i64),
    /// A core integer past 64 bits.
    OutOfRange,
    Float,
    Str,
}

/// `b` is the four bytes `w0 w1 w2 w3`.
#[verus_spec(r => ensures r == (b@ == seq![w0, w1, w2, w3]))]
fn word4(b: &[u8], w0: u8, w1: u8, w2: u8, w3: u8) -> bool {
    let r = b.len() == 4 && b[0] == w0 && b[1] == w1 && b[2] == w2 && b[3] == w3;
    proof! {
        if r {
            assert(b@ =~= seq![w0, w1, w2, w3]);
        }
        if b@ == seq![w0, w1, w2, w3] {
            assert(b@[3] == w3);
        }
    }
    r
}

/// `b` is the five bytes `w0 w1 w2 w3 w4`.
#[verus_spec(r => ensures r == (b@ == seq![w0, w1, w2, w3, w4]))]
fn word5(b: &[u8], w0: u8, w1: u8, w2: u8, w3: u8, w4: u8) -> bool {
    let r = b.len() == 5 && b[0] == w0 && b[1] == w1 && b[2] == w2 && b[3] == w3 && b[4] == w4;
    proof! {
        if r {
            assert(b@ =~= seq![w0, w1, w2, w3, w4]);
        }
        if b@ == seq![w0, w1, w2, w3, w4] {
            assert(b@[4] == w4);
        }
    }
    r
}

/// `is_digit`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == is_digit(base, c))]
fn digit(base: u8, c: u8) -> bool {
    if base == 8 {
        b'0' <= c && c <= b'7'
    } else if base == 10 {
        b'0' <= c && c <= b'9'
    } else {
        (b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f') || (b'A' <= c && c <= b'F')
    }
}

/// `digit_value`.
#[verus_spec(r => requires is_digit(16, c), ensures r == digit_value(c))]
fn digit_of(c: u8) -> u8 {
    if c <= b'9' {
        c - b'0'
    } else if c >= b'a' {
        c - b'a' + 10
    } else {
        c - b'A' + 10
    }
}

/// What the digits of a core integer give.
#[verus_verify]
enum Digits {
    /// Not one digit of the base or more.
    Not,
    /// Digits whose value passes the limit.
    Over,
    /// Digits, and their value.
    Value(u64),
}

/// The digits of `base` that `b` holds from `from`, and their value up
/// to `limit`, in one pass.
#[verus_spec(r =>
    requires
        from <= b@.len(),
        base == 8 || base == 10 || base == 16,
        limit <= 0x8000_0000_0000_0000u64,
    ensures
        (r is Not) == !all_digits(base, b@.skip(from as int)),
        r is Over ==> value(base as int, b@.skip(from as int)) > limit,
        r matches Digits::Value(v) ==> v == value(base as int, b@.skip(from as int)) && v
            <= limit,
)]
fn digits(base: u8, b: &[u8], from: usize, limit: u64) -> Digits {
    let len = b.len();
    if from >= len {
        return Digits::Not;
    }
    let mut acc: u64 = 0;
    let mut over = false;
    let mut at = from;
    proof! {
        assert(b@.subrange(from as int, from as int) =~= Seq::<u8>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= len,
            len == b@.len(),
            acc <= limit,
            limit <= 0x8000_0000_0000_0000u64,
            base == 8 || base == 10 || base == 16,
            forall|k: int| from <= k < at ==> #[trigger] is_digit(base, b@[k]),
            !over ==> acc == value(base as int, b@.subrange(from as int, at as int)),
            over ==> value(base as int, b@.subrange(from as int, at as int)) > limit,
        decreases len - at,
    ))]
    while at < len {
        let byte = b[at];
        if !digit(base, byte) {
            proof! { assert(b@.skip(from as int)[at - from] == b@[at as int]); }
            return Digits::Not;
        }
        let unit = digit_of(byte);
        proof_decl! { let ghost before = value(base as int, b@.subrange(from as int, at as int)); }
        proof! {
            let s = b@.subrange(from as int, at + 1);
            assert(s.drop_last() =~= b@.subrange(from as int, at as int));
            assert(s.last() == byte);
            assert(value(base as int, s) == before * base + unit);
        }
        if over {
            proof! {
                assert(before * base + unit > limit) by (nonlinear_arith)
                    requires
                        before > limit,
                        limit >= 0,
                        base >= 1,
                        unit >= 0,
                ;
            };
        } else {
            let scale = u64::from(base);
            if acc > limit / scale {
                proof! {
                    assert(acc * scale > limit) by (nonlinear_arith)
                        requires
                            acc > limit / scale,
                            scale > 0,
                            limit >= 0,
                    ;
                }
                over = true;
            } else {
                proof! {
                    assert(acc * scale <= limit) by (nonlinear_arith)
                        requires
                            acc <= limit / scale,
                            scale > 0,
                            limit >= 0,
                    ;
                }
                let next = acc * scale + u64::from(unit);
                if next > limit {
                    over = true;
                } else {
                    acc = next;
                }
            }
        }
        at += 1;
    }
    proof! {
        assert(b@.subrange(from as int, len as int) =~= b@.skip(from as int));
        assert forall|k: int| 0 <= k < b@.skip(from as int).len() implies #[trigger] is_digit(
            base,
            b@.skip(from as int)[k],
        ) by {
            assert(b@.skip(from as int)[k] == b@[from + k]);
        }
    }
    if over {
        Digits::Over
    } else {
        Digits::Value(acc)
    }
}

/// `b`'s class if it is a core integer (`is_core_integer`).
#[expect(
    clippy::cast_possible_wrap,
    reason = "proved: `v` is at most `i64::MAX` where it is cast"
)]
#[verus_spec(r =>
    ensures
        r is None == !is_core_integer(b@),
        r matches Some(c) ==> c == int_class(b@),
)]
fn integer(b: &[u8]) -> Option<Class> {
    let n = b.len();
    let (base, from, negative) = if n >= 2 && b[0] == b'0' && b[1] == b'o' {
        (8u8, 2usize, false)
    } else if n >= 2 && b[0] == b'0' && b[1] == b'x' {
        (16, 2, false)
    } else if n >= 1 && b[0] == b'-' {
        (10, 1, true)
    } else if n >= 1 && b[0] == b'+' {
        (10, 1, false)
    } else {
        proof! {
            assert(b@.skip(0) =~= b@);
        }
        (10, 0, false)
    };
    let limit = if negative {
        0x8000_0000_0000_0000u64
    } else {
        0x7FFF_FFFF_FFFF_FFFFu64
    };
    match digits(base, b, from, limit) {
        Digits::Not => None,
        Digits::Over => Some(Class::OutOfRange),
        Digits::Value(v) => {
            if !negative {
                Some(Class::Int(v as i64))
            } else if v == limit {
                Some(Class::Int(i64::MIN))
            } else {
                Some(Class::Int(-(v as i64)))
            }
        }
    }
}

/// How many decimal digits `b` holds from `i` (`run`).
#[verus_spec(r =>
    requires
        i <= b@.len(),
    ensures
        r == run(b@, i as int),
        i + r <= b@.len(),
)]
fn run_from(b: &[u8], i: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= b@.len(),
            run(b@, i as int) == (j - i) + run(b@, j as int),
        decreases b.len() - j,
    ))]
    while j < b.len() {
        if !digit(10, b[j]) {
            return j - i;
        }
        j += 1;
    }
    j - i
}

/// Whether `b`, from `i`, is `([eE][-+]?[0-9]+)?` and nothing more
/// (`exponent_ends`).
#[verus_spec(r => requires i <= b@.len(), ensures r == exponent_ends(b@, i as int))]
fn exponent(b: &[u8], i: usize) -> bool {
    let n = b.len();
    if i == n {
        return true;
    }
    if b[i] != b'e' && b[i] != b'E' {
        return false;
    }
    let j = if i + 1 < n && (b[i + 1] == b'+' || b[i + 1] == b'-') {
        i + 2
    } else {
        i + 1
    };
    let digits = run_from(b, j);
    digits > 0 && j + digits == n
}

/// Whether `b` is a core float (`is_core_float`).
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus has no specification of `usize::from(bool)`"
)]
#[verus_spec(r => ensures r == is_core_float(b@))]
fn core_float(b: &[u8]) -> bool {
    let len = b.len();
    if len == 4
        && (word4(b, b'.', b'i', b'n', b'f')
            || word4(b, b'.', b'I', b'n', b'f')
            || word4(b, b'.', b'I', b'N', b'F')
            || word4(b, b'.', b'n', b'a', b'n')
            || word4(b, b'.', b'N', b'a', b'N')
            || word4(b, b'.', b'N', b'A', b'N'))
    {
        return true;
    }
    if len == 5 && (b[0] == b'+' || b[0] == b'-') {
        let tail = b.split_at(1).1;
        proof! {
            assert(tail@ =~= b@.skip(1));
        }
        if word4(tail, b'.', b'i', b'n', b'f')
            || word4(tail, b'.', b'I', b'n', b'f')
            || word4(tail, b'.', b'I', b'N', b'F')
        {
            return true;
        }
    }
    proof! {
        if is_sign(b@, 0) && is_inf(b@.skip(1)) {
            assert(b@.skip(1).len() == 4);
            assert(len == 5);
        }
        assert(!is_float_word(b@));
    }
    let sign: usize = if len > 0 && (b[0] == b'+' || b[0] == b'-') {
        1
    } else {
        0
    };
    let whole = run_from(b, sign);
    let point = sign + whole;
    if point < len && b[point] == b'.' {
        let fraction = run_from(b, point + 1);
        whole + fraction > 0 && exponent(b, point + 1 + fraction)
    } else {
        whole > 0 && exponent(b, point)
    }
}

/// The class of the plain scalar `b` (`class`).
#[verus_spec(r => ensures r == class(b@))]
fn classify(b: &[u8]) -> Class {
    let n = b.len();
    let null = n == 0
        || (n == 1 && b[0] == b'~')
        || (n == 4
            && (word4(b, b'n', b'u', b'l', b'l')
                || word4(b, b'N', b'u', b'l', b'l')
                || word4(b, b'N', b'U', b'L', b'L')));
    proof! {
        if n == 1 && b[0] == b'~' {
            assert(b@ =~= seq![b'~']);
        }
        if b@ == seq![b'~'] {
            assert(b@[0] == b'~');
        }
    }
    if null {
        return Class::Null;
    }
    if n == 4
        && (word4(b, b't', b'r', b'u', b'e')
            || word4(b, b'T', b'r', b'u', b'e')
            || word4(b, b'T', b'R', b'U', b'E'))
    {
        return Class::Bool(true);
    }
    if n == 5
        && (word5(b, b'f', b'a', b'l', b's', b'e')
            || word5(b, b'F', b'a', b'l', b's', b'e')
            || word5(b, b'F', b'A', b'L', b'S', b'E'))
    {
        return Class::Bool(false);
    }
    if let Some(class) = integer(b) {
        return class;
    }
    if core_float(b) {
        Class::Float
    } else {
        Class::Str
    }
}

/// The value of a core float, read by saphyr's `parse_core_schema_fp`
/// (Rust's `f64` parser, and the named infinities and NaN). Trusted: it
/// reads every text of the core schema's float grammar.
#[verus_verify(external_body)]
#[verus_spec(r => ensures is_core_float(b@) ==> r is Some)]
pub(crate) fn float_of(b: &[u8]) -> Option<f64> {
    core::str::from_utf8(b)
        .ok()
        .and_then(saphyr::parse_core_schema_fp)
}

/// A plain scalar's value under the core schema.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Resolved {
    Null,
    Bool(bool),
    Int(i64),
    /// A core integer past 64 bits.
    OutOfRange,
    Float(f64),
    /// The text itself.
    Str,
}

/// The plain scalar `b`'s value under the core schema.
///
/// Proved: the type taken is exactly the core schema's (`class`): null,
/// boolean and integer values are the ones the text writes, an integer
/// past 64 bits is refused rather than rounded, and only a core float is
/// a float.
#[verus_spec(r =>
    ensures
        match class(b@) {
            Class::Null => r == Resolved::Null,
            Class::Bool(flag) => r == Resolved::Bool(flag),
            Class::Int(integer) => r == Resolved::Int(integer),
            Class::OutOfRange => r == Resolved::OutOfRange,
            Class::Float => r is Float,
            Class::Str => r == Resolved::Str,
        },
)]
pub(crate) fn resolve(b: &[u8]) -> Resolved {
    match classify(b) {
        Class::Null => Resolved::Null,
        Class::Bool(flag) => Resolved::Bool(flag),
        Class::Int(integer) => Resolved::Int(integer),
        Class::OutOfRange => Resolved::OutOfRange,
        Class::Float => match float_of(b) {
            Some(float) => Resolved::Float(float),
            None => Resolved::Str,
        },
        Class::Str => Resolved::Str,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A digit of `base` (8, 10 or 16; hex digits in either case).
pub(crate) open spec fn is_digit(base: u8, c: u8) -> bool {
    if base == 8 {
        0x30 <= c <= 0x37
    } else if base == 10 {
        0x30 <= c <= 0x39
    } else {
        (0x30 <= c <= 0x39) || (0x61 <= c <= 0x66) || (0x41 <= c <= 0x46)
    }
}

/// One digit of `base` or more, and nothing else.
pub(crate) open spec fn all_digits(base: u8, b: Seq<u8>) -> bool {
    b.len() > 0 && forall|i: int| 0 <= i < b.len() ==> #[trigger] is_digit(base, b[i])
}

/// `null | Null | NULL | ~`, or no text at all.
pub(crate) open spec fn is_null(b: Seq<u8>) -> bool {
    b.len() == 0 || b == seq![b'~'] || b == seq![b'n', b'u', b'l', b'l'] || b == seq![
        b'N',
        b'u',
        b'l',
        b'l',
    ] || b == seq![b'N', b'U', b'L', b'L']
}

/// `true | True | TRUE`.
pub(crate) open spec fn is_true(b: Seq<u8>) -> bool {
    b == seq![b't', b'r', b'u', b'e'] || b == seq![b'T', b'r', b'u', b'e'] || b == seq![
        b'T',
        b'R',
        b'U',
        b'E',
    ]
}

/// `false | False | FALSE`.
pub(crate) open spec fn is_false(b: Seq<u8>) -> bool {
    b == seq![b'f', b'a', b'l', b's', b'e'] || b == seq![b'F', b'a', b'l', b's', b'e'] || b == seq![
        b'F',
        b'A',
        b'L',
        b'S',
        b'E',
    ]
}

/// The core schema's integer grammar: `0o[0-7]+`, `0x[0-9a-fA-F]+`, or
/// `[-+]?[0-9]+`. Text that starts `0o` or `0x` is only ever the octal or
/// hexadecimal form.
pub(crate) open spec fn is_core_integer(b: Seq<u8>) -> bool {
    if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x6F {
        all_digits(8, b.skip(2))
    } else if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x78 {
        all_digits(16, b.skip(2))
    } else if b.len() >= 1 && (b[0] == 0x2D || b[0] == 0x2B) {
        all_digits(10, b.skip(1))
    } else {
        all_digits(10, b)
    }
}

/// The value of a digit of base 8, 10 or 16.
pub(crate) open spec fn digit_value(c: u8) -> int {
    if 0x30 <= c <= 0x39 {
        c - 0x30
    } else if 0x61 <= c <= 0x66 {
        c - 0x61 + 10
    } else {
        c - 0x41 + 10
    }
}

/// The number the digits `b` write in `base`, most significant first.
pub(crate) open spec fn value(base: int, b: Seq<u8>) -> int
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else {
        value(base, b.drop_last()) * base + digit_value(b.last())
    }
}

/// The integer a core integer writes.
pub(crate) open spec fn integer_value(b: Seq<u8>) -> int {
    if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x6F {
        value(8, b.skip(2))
    } else if b.len() >= 2 && b[0] == 0x30 && b[1] == 0x78 {
        value(16, b.skip(2))
    } else if b.len() >= 1 && b[0] == 0x2D {
        -value(10, b.skip(1))
    } else if b.len() >= 1 && b[0] == 0x2B {
        value(10, b.skip(1))
    } else {
        value(10, b)
    }
}

/// How many decimal digits start at `i`.
pub(crate) open spec fn run(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && is_digit(10, b[i]) {
        1 + run(b, i + 1)
    } else {
        0
    }
}

/// Whether `b` is `+` or `-` at `i`.
pub(crate) open spec fn is_sign(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && (b[i] == 0x2B || b[i] == 0x2D)
}

/// From `i`, `([eE][-+]?[0-9]+)?` and the end of the text.
pub(crate) open spec fn exponent_ends(b: Seq<u8>, i: int) -> bool {
    i == b.len() || (0 <= i < b.len() && (b[i] == 0x65 || b[i] == 0x45) && {
        let j = if is_sign(b, i + 1) {
            i + 2
        } else {
            i + 1
        };
        run(b, j) > 0 && j + run(b, j) == b.len()
    })
}

/// `[-+]?(\.[0-9]+|[0-9]+(\.[0-9]*)?)([eE][-+]?[0-9]+)?`, each run of
/// digits read whole.
pub(crate) open spec fn is_float_number(b: Seq<u8>) -> bool {
    let s = if is_sign(b, 0) {
        1int
    } else {
        0int
    };
    let a = run(b, s);
    let p = s + a;
    if p < b.len() && b[p] == 0x2E {
        let f = run(b, p + 1);
        a + f > 0 && exponent_ends(b, p + 1 + f)
    } else {
        a > 0 && exponent_ends(b, p)
    }
}

/// `.inf | .Inf | .INF`.
pub(crate) open spec fn is_inf(b: Seq<u8>) -> bool {
    b == seq![b'.', b'i', b'n', b'f'] || b == seq![b'.', b'I', b'n', b'f'] || b == seq![
        b'.',
        b'I',
        b'N',
        b'F',
    ]
}

/// `[-+]?\.(inf|Inf|INF)` or `\.(nan|NaN|NAN)`.
pub(crate) open spec fn is_float_word(b: Seq<u8>) -> bool {
    is_inf(b) || (is_sign(b, 0) && is_inf(b.skip(1))) || b == seq![b'.', b'n', b'a', b'n'] || b
        == seq![b'.', b'N', b'a', b'N'] || b == seq![b'.', b'N', b'A', b'N']
}

/// The core schema's float grammar.
pub(crate) open spec fn is_core_float(b: Seq<u8>) -> bool {
    is_float_word(b) || is_float_number(b)
}

/// The core integer `b`'s class.
pub(crate) open spec fn int_class(b: Seq<u8>) -> Class {
    let v = integer_value(b);
    if i64::MIN <= v <= i64::MAX {
        Class::Int(v as i64)
    } else {
        Class::OutOfRange
    }
}

/// The core schema's resolution of a plain scalar (10.3.2): null, then
/// boolean, integer and float, and a string otherwise.
pub(crate) open spec fn class(b: Seq<u8>) -> Class {
    if is_null(b) {
        Class::Null
    } else if is_true(b) {
        Class::Bool(true)
    } else if is_false(b) {
        Class::Bool(false)
    } else if is_core_integer(b) {
        int_class(b)
    } else if is_core_float(b) {
        Class::Float
    } else {
        Class::Str
    }
}

/// `0x-A` and `0o+7`, which Rust's `from_str_radix` reads after the
/// prefix, are not core integers, nor core floats: the loader keeps them
/// as strings.
pub(crate) proof fn lemma_signed_radix_is_text()
    ensures
        class(seq![b'0', b'x', b'-', b'A']) == Class::Str,
        class(seq![b'0', b'o', b'+', b'7']) == Class::Str,
{
    let hex = seq![b'0', b'x', b'-', b'A'];
    let oct = seq![b'0', b'o', b'+', b'7'];
    assert(hex[0] == b'0' && hex[1] == b'x' && hex.skip(2)[0] == b'-');
    assert(!is_digit(16, hex.skip(2)[0]));
    assert(!all_digits(16, hex.skip(2)));
    assert(oct[0] == b'0' && oct[1] == b'o' && oct.skip(2)[0] == b'+');
    assert(!is_digit(8, oct.skip(2)[0]));
    assert(!all_digits(8, oct.skip(2)));
    assert(!is_inf(hex.skip(1)) && !is_inf(oct.skip(1)));
    assert(run(hex, 0) == 1 + run(hex, 1));
    assert(run(oct, 0) == 1 + run(oct, 1));
}

} // verus!
