//! What the digits of a hexadecimal number add to, and that [`mixed`](super::mixed)'s
//! `sorting_number` is worth the number `sort` reads.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::expression::asks;
#[cfg(verus_keep_ghost)]
use super::expression::finds::one_found;
#[cfg(verus_keep_ghost)]
use super::expression::texted::{lemma_read, reads_as};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{hex_digit, hex_length, hex_value, is_hex, sort_number};
#[cfg(verus_keep_ghost)]
use super::mixed::{HEX, HUGE, LONG_HEX};
#[cfg(verus_keep_ghost)]
use super::mixed_said::{
    lemma_chosen, lemma_find_char, lemma_one_text_found, part_value, sortable,
};
#[cfg(verus_keep_ghost)]
use super::mixed_said::{lemma_equal_text, lemma_list_called};
#[cfg(verus_keep_ghost)]
use super::patterned::walk;
#[cfg(verus_keep_ghost)]
use super::patterned_finds::{lemma_caught, lemma_finds, matches_of};
#[cfg(verus_keep_ghost)]
use super::stages::NUMBER;
#[cfg(verus_keep_ghost)]
use super::text_kinds_read::{lemma_number, lemma_start};
#[cfg(verus_keep_ghost)]
use super::text_patterns::{
    lemma_hex_leads, lemma_hex_walks, lemma_hex_written, lemma_number_leads, lemma_number_walks,
    lemma_number_written,
};
#[cfg(verus_keep_ghost)]
use super::text_shapes::{decimal_start, hex_pat, in_double, number_pat, rest};
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, in_case, lemma_call_worth, lemma_calls, lemma_has_text, lemma_option, made_call,
    per_text,
};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Value as _};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, put_in, terms_say};
#[cfg(verus_keep_ghost)]
use crate::made::{cases_say, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use crate::words::Kind;
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::sum;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::between;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, operands, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::term as term_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::operand;
#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::fresh;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_const;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, ascii_lower, find, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit;
use vstd::prelude::*;

verus! {

/// The digits of the hexadecimal number that a text starts with.
pub(in crate::spl) open spec fn hex_digits_of(t: Text) -> Text {
    let body = unsigned(rest(t));
    body.skip(2).take(hex_length(body.skip(2)) as int)
}

/// The functions without options that are called here.
pub(in crate::spl) open spec fn plain_function(name: Text) -> Option<means::Function> {
    if name == "reverse"@ {
        Some(means::Function::Reverse)
    } else if name == "index_of"@ {
        Some(means::Function::IndexOf)
    } else if name == "coalesce"@ {
        Some(means::Function::Coalesce { empty: means::Choice::Set(false) })
    } else if name == "multiply"@ {
        Some(means::Function::Multiply)
    } else if name == "list_sum"@ {
        Some(means::Function::ListSum)
    } else if name == "add"@ {
        Some(means::Function::Add)
    } else {
        None
    }
}

// ---- The places of the digits
/// The digits, each at the place of its value.
pub(in crate::spl) open spec fn digit_table() -> Text {
    "0123456789abcdef"@
}

/// What the digit at a place of a text is worth: none is 0.
pub(in crate::spl) open spec fn digit_at(s: Text, i: int) -> int {
    match find(digit_table(), between(s, TextUnit::Char, i, i + 1), 0) {
        Some(k) => k as int,
        None => 0,
    }
}

pub(in crate::spl) open spec fn pow16(i: nat) -> int
    decreases i,
{
    if i == 0 {
        1
    } else {
        16 * pow16((i - 1) as nat)
    }
}

/// What a digit adds to the number.
pub(in crate::spl) open spec fn place_value(s: Text, i: int) -> int {
    digit_at(s, i) * pow16(i as nat)
}

/// A term that is worth what the digit at a place of `digits` adds.
pub(in crate::spl) open spec fn place_worth(term: Term, digits: Term, i: int) -> bool {
    forall|w: World, at: Scope, s: Text| #[trigger]
        worth(w, digits, at, Value::Str(s)) ==> worth(w, term, at, Value::Int(place_value(s, i)))
}

/// What the first `n` places add.
pub(in crate::spl) open spec fn places_sum(s: Text, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        places_sum(s, (n - 1) as nat) + place_value(s, n - 1)
    }
}

/// The digits of a text from its last, in lower case.
pub(in crate::spl) open spec fn turned_digits(d: Text) -> Text {
    d.map_values(|c: char| ascii_lower(c)).reverse()
}

/// A character of `between` one place wide is the character there.
proof fn lemma_one_between(s: Text, i: int, stop: int)
    ensures
        opentide_semantics::function::length(s, TextUnit::Char) == s.len(),
        between(s, TextUnit::Char, i, i + 1) =~= if 0 <= i < s.len() {
            seq![s[i]]
        } else {
            Seq::empty()
        },
    decreases s.len(),
{
    reveal_with_fuel(opentide_semantics::function::length, 2);
    reveal_with_fuel(between, 2);
    if s.len() > 0 {
        let less = s.drop_last();
        lemma_one_between(less, i, stop);
        assert(s.last() == s[s.len() - 1]);
        if 0 <= i < less.len() {
            assert(less[i] == s[i]);
        }
    }
}

/// A hexadecimal digit stands in the table at its value.
proof fn lemma_in_table(c: char)
    requires
        hex_digit(c) is Some,
    ensures
        find(digit_table(), seq![ascii_lower(c)], 0) == Some(hex_digit(c)->0),
        hex_digit(c)->0 < 16,
{
    reveal_strlit("0123456789abcdef");
    let t = digit_table();
    assert(t =~= seq![
        '0',
        '1',
        '2',
        '3',
        '4',
        '5',
        '6',
        '7',
        '8',
        '9',
        'a',
        'b',
        'c',
        'd',
        'e',
        'f',
    ]);
    let n = hex_digit(c)->0;
    let l = ascii_lower(c);
    assert(t[n as int] == l);
    lemma_find_char(t, l, 0);
    assert forall|i: int| 0 <= i < 16 && #[trigger] t[i] == l implies i == n by {}
}

/// The digit at a place of the turned text.
proof fn lemma_digit_at(d: Text, i: int)
    requires
        0 <= i,
        forall|k: int| 0 <= k < d.len() ==> hex_digit(#[trigger] d[k]) is Some,
    ensures
        digit_at(turned_digits(d), i) == if i < d.len() {
            hex_digit(d[d.len() - 1 - i])->0 as int
        } else {
            0int
        },
        0 <= digit_at(turned_digits(d), i) < 16,
{
    let s = turned_digits(d);
    lemma_one_between(s, i, i + 1);
    if i < d.len() {
        let c = d[d.len() - 1 - i];
        assert(s[i] == ascii_lower(c));
        assert(between(s, TextUnit::Char, i, i + 1) =~= seq![ascii_lower(c)]);
        lemma_in_table(c);
    } else {
        reveal_strlit("0123456789abcdef");
        let empty = between(s, TextUnit::Char, i, i + 1);
        assert(digit_table().skip(0).take(0) =~= empty);
        assert(find(digit_table(), empty, 0) == Some(0nat));
    }
}

/// The first digit is the last of the text, and those above it are those of what stands before.
proof fn lemma_places_split(d: Text, n: nat)
    requires
        d.len() > 0,
        forall|k: int| 0 <= k < d.len() ==> hex_digit(#[trigger] d[k]) is Some,
        n > 0,
    ensures
        places_sum(turned_digits(d), n) == hex_digit(d.last())->0 + 16 * places_sum(
            turned_digits(d.drop_last()),
            (n - 1) as nat,
        ),
    decreases n,
{
    let s = turned_digits(d);
    let less = d.drop_last();
    assert forall|k: int| 0 <= k < less.len() implies hex_digit(#[trigger] less[k]) is Some by {
        assert(less[k] == d[k]);
    }
    let u = turned_digits(less);
    if n == 1 {
        lemma_digit_at(d, 0);
        assert(pow16(0) == 1);
        assert(places_sum(s, 0) == 0);
        assert(places_sum(u, 0) == 0);
        assert(digit_at(s, 0) * 1 == digit_at(s, 0));
    } else {
        lemma_places_split(d, (n - 1) as nat);
        let i = n - 1;
        lemma_digit_at(d, i);
        lemma_digit_at(less, i - 1);
        if i < d.len() {
            assert(less[less.len() - 1 - (i - 1)] == d[d.len() - 1 - i]);
        }
        assert(digit_at(s, i) == digit_at(u, i - 1));
        let (a, p) = (digit_at(u, i - 1), pow16((i - 1) as nat));
        assert(pow16(i as nat) == 16 * p);
        assert(a * (16 * p) == 16 * (a * p)) by (nonlinear_arith);
        assert(places_sum(u, (n - 1) as nat) == places_sum(u, (n - 2) as nat) + a * p);
    }
}

/// Where the number is below 16^n, its first `n` places are all of it.
proof fn lemma_places_all(d: Text, n: nat)
    requires
        forall|k: int| 0 <= k < d.len() ==> hex_digit(#[trigger] d[k]) is Some,
        hex_value(d) < pow16(n),
    ensures
        places_sum(turned_digits(d), n) == hex_value(d),
    decreases d.len(),
{
    if d.len() == 0 {
        lemma_places_none(d, n);
    } else if n == 0 {
        assert(places_sum(turned_digits(d), 0) == 0);
    } else {
        let less = d.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies hex_digit(#[trigger] less[k]) is Some by {
            assert(less[k] == d[k]);
        }
        assert(hex_digit(d[d.len() - 1]) is Some);
        let x = hex_digit(d.last())->0;
        assert(hex_value(d) == 16 * hex_value(less) + x);
        assert(pow16(n) == 16 * pow16((n - 1) as nat));
        lemma_places_all(less, (n - 1) as nat);
        lemma_places_split(d, n);
    }
}

proof fn lemma_places_none(d: Text, n: nat)
    requires
        d.len() == 0,
    ensures
        places_sum(turned_digits(d), n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_places_none(d, (n - 1) as nat);
        lemma_digit_at(d, n - 1);
        assert(digit_at(turned_digits(d), n - 1) == 0);
    }
}

/// What `hex_length` counts are hexadecimal digits.
proof fn lemma_counted(t: Text)
    ensures
        hex_length(t) <= t.len(),
        forall|k: int| 0 <= k < hex_length(t) ==> hex_digit(#[trigger] t[k]) is Some,
    decreases t.len(),
{
    if t.len() > 0 && hex_digit(t[0]) is Some {
        let less = t.skip(1);
        lemma_counted(less);
        assert forall|k: int| 0 <= k < hex_length(t) implies hex_digit(#[trigger] t[k]) is Some by {
            if k > 0 {
                assert(t[k] == less[k - 1]);
            }
        }
    }
}

// ---- The number
/// What `sorting_number` is worth.
pub(in crate::spl) open spec fn sorting_worth(v: Value) -> Value {
    match v {
        Value::Str(t) => if is_hex(unsigned(rest(t))) {
            (sort_number(t)->0).0
        } else {
            match decimal_start(t) {
                Some(x) => as_kind(Value::Str(x), Kind::Real, None),
                None => Value::Missing,
            }
        },
        _ => Value::Missing,
    }
}

/// The key of the number that `sort` reads, missing where it reads none.
pub(in crate::spl) open spec fn number_key(t: Text) -> Key {
    match sort_number(t) {
        Some((x, _)) => key(x),
        None => Key::Missing,
    }
}

/// So it has that key.
pub(in crate::spl) proof fn lemma_sorting_keyed(t: Text)
    requires
        in_double(t),
    ensures
        key(sorting_worth(Value::Str(t))) == number_key(t),
{
    if !is_hex(unsigned(rest(t))) {
        lemma_start(t);
        if let Some(x) = decimal_start(t) {
            let read = opentide_semantics::text::read_number(x)->0;
            assert(opentide_semantics::text::read_number(x) is Some);
            assert((sort_number(t)->0).0 == read);
            lemma_real_keeps(x);
        }
    }
}

/// A number that a text writes, below 2^53 in size, has its key as a `real`.
pub(in crate::spl) proof fn lemma_real_keeps(x: Text)
    requires
        opentide_semantics::text::read_number(x) matches Some(v) && key(v) matches Key::Number(n)
            && -0x20_0000_0000_0000 * two_to(1074) < n < 0x20_0000_0000_0000 * two_to(1074),
    ensures
        key(as_kind(Value::Str(x), Kind::Real, None)) == key(
            opentide_semantics::text::read_number(x)->0,
        ),
{
    let read = opentide_semantics::text::read_number(x)->0;
    crate::called::lemma_one_again(Value::Str(x));
    match read {
        Value::Int(n) => {
            let unit = two_to(1074) as int;
            crate::told::doubles::lemma_two_to_above(1074);
            assert(-0x20_0000_0000_0000 < n < 0x20_0000_0000_0000) by (nonlinear_arith)
                requires
                    -0x20_0000_0000_0000 * unit < n * unit < 0x20_0000_0000_0000 * unit,
                    unit > 0,
            ;
            assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
            crate::cql::flow::folds_sum::lemma_nearest_whole(n);
            assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
        },
        _ => {},
    }
}

// ---- What the patterns hold
/// A group of `NUMBER` is the number that the text starts with.
pub(in crate::spl) proof fn lemma_number_part(t: Text)
    ensures
        part_value(NUMBER@, 1, Value::Str(t)) == match decimal_start(t) {
            Some(x) => Value::Str(x),
            None => Value::Missing,
        },
{
    lemma_number_written();
    lemma_finds(number_pat(), t, Asks::First);
    lemma_number_leads(t);
    if decimal_start(t) is Some {
        lemma_number_walks(t);
        lemma_caught(number_pat(), t);
        let end = walk(number_pat(), 0, t, fresh(0, 1))->0;
        let ms = matches_of(number_pat(), Asks::First, t)->0;
        assert(end.groups[0] is Some);
        let first = 0int;
        assert(ms[0].groups[first + 1] == ms[0].groups[1]);
    }
}

/// `HEX` is found in a hexadecimal number, and its groups are the sign and the digits.
proof fn lemma_hex_parts(t: Text)
    ensures
        opentide_semantics::text::regex_matches(
            crate::words::Dialect::Pcre,
            HEX@,
            Seq::empty(),
            crate::words::Case::Exact,
            Asks::Part,
            t,
        ) matches Some(ms) && (ms.len() > 0 <==> is_hex(unsigned(rest(t)))),
        is_hex(unsigned(rest(t))) ==> {
            let body = unsigned(rest(t));
            let d = body.skip(2).take(hex_length(body.skip(2)) as int);
            &&& part_value(HEX@, 2, Value::Str(t)) == Value::Str(d)
            &&& part_value(HEX@, 1, Value::Str(t)) matches Value::Str(sign) && (sign == "-"@
                <==> rest(t)[0] == '-')
            &&& forall|k: int| 0 <= k < d.len() ==> hex_digit(#[trigger] d[k]) is Some
        },
{
    lemma_hex_written();
    lemma_finds(hex_pat(), t, Asks::Part);
    lemma_hex_leads(t);
    if is_hex(unsigned(rest(t))) {
        let (r, body) = (rest(t), unsigned(rest(t)));
        lemma_hex_walks(t);
        lemma_caught(hex_pat(), t);
        let end = walk(hex_pat(), 0, t, fresh(0, 2))->0;
        let ms = matches_of(hex_pat(), Asks::First, t)->0;
        assert(end.groups[0] is Some);
        assert(end.groups[1] is Some);
        let (first, second) = (0int, 1int);
        assert(ms[0].groups[first + 1] == ms[0].groups[1]);
        assert(ms[0].groups[second + 1] == ms[0].groups[2]);
        reveal_strlit("-");
        let sign = if body == r {
            Seq::empty()
        } else {
            seq![r[0]]
        };
        if r[0] == '-' {
            assert(body != r) by {
                assert(body.len() + 1 == r.len());
            }
            assert(sign =~= "-"@);
        } else if sign == "-"@ {
            assert(sign[0] == '-');
        }
        let after = body.skip(2);
        lemma_counted(after);
        let d = after.take(hex_length(after) as int);
        assert forall|k: int| 0 <= k < d.len() implies hex_digit(#[trigger] d[k]) is Some by {
            assert(d[k] == after[k]);
        }
    }
}

/// The places that are added are all of a number that a double holds.
proof fn lemma_hex_sum(t: Text)
    requires
        in_double(t),
        is_hex(unsigned(rest(t))),
    ensures
        ({
            let body = unsigned(rest(t));
            let d = body.skip(2).take(hex_length(body.skip(2)) as int);
            places_sum(turned_digits(d), 14) == hex_value(d) && hex_value(d) < 0x20_0000_0000_0000
        }),
{
    let body = unsigned(rest(t));
    let d = body.skip(2).take(hex_length(body.skip(2)) as int);
    lemma_hex_parts(t);
    assert(pow16(14) == 0x100_0000_0000_0000) by (compute);
    lemma_places_all(d, 14);
}

// ---- The terms
/// `sorting_number` is worth that number, from what its terms are.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_sorting(
    of: Term,
    copies: Seq<Term>,
    tests: Seq<Predicate>,
    values: Seq<Term>,
    cases: Seq<(Predicate, Term)>,
    started: Term,
    other: Term,
    r: Term,
)
    requires
        copies.len() == 3,
        tests.len() == 3,
        values.len() == 3,
        forall|i: int| 0 <= i < 3 ==> (#[trigger] copies[i]).formal() == of.formal(),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, copies[0], at, v) ==> true_when(w, tests[0], at, one_found(v, HUGE@)),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, copies[1], at, v) ==> true_when(w, tests[1], at, one_found(v, LONG_HEX@)),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, copies[2], at, v) ==> true_when(w, tests[2], at, one_found(v, HEX@)),
        forall|w: World, at: Scope, t: Text| #[trigger]
            worth(w, of, at, Value::Str(t)) && in_double(t) && is_hex(unsigned(rest(t))) ==> worth(
                w,
                values[2],
                at,
                (sort_number(t)->0).0,
            ),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) && (v is Str || v is Missing) ==> worth(
                w,
                started,
                at,
                part_value(NUMBER@, 1, v),
            ),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, started, at, v) ==> worth(w, other, at, as_kind(v, Kind::Real, None)),
        cases == seq![(tests[0], values[0]), (tests[1], values[1]), (tests[2], values[2])],
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && (o matches Some(y) && says_term(other.formal(), *y))),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) && sortable(v) ==> worth(w, r, at, sorting_worth(v)),
{
    assert forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of, at, v) && sortable(v) implies worth(w, r, at, sorting_worth(v)) by {
        assert(worth(w, copies[0], at, v));
        assert(worth(w, copies[1], at, v));
        assert(worth(w, copies[2], at, v));
        assert(v is Str || v is Missing);
        let huge = one_found(v, HUGE@);
        let long = one_found(v, LONG_HEX@);
        let hex = one_found(v, HEX@);
        match v {
            Value::Str(t) => {
                lemma_one_text_found(t, HUGE@);
                lemma_one_text_found(t, LONG_HEX@);
                lemma_one_text_found(t, HEX@);
                lemma_hex_parts(t);
                assert(!huge && !long);
                assert(hex == is_hex(unsigned(rest(t))));
                if !hex {
                    lemma_number_part(t);
                }
            },
            _ => {
                assert(!huge && !long && !hex);
                assert(part_value(NUMBER@, 1, v) is Missing);
            },
        }
        let holds = seq![huge, long, hex];
        assert forall|i: int| 0 <= i < 3 implies true_when(
            w,
            (#[trigger] cases[i]).0,
            at,
            holds[i],
        ) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        if !hex {
            assert(worth(w, started, at, part_value(NUMBER@, 1, v)));
            assert(worth(w, other, at, as_kind(part_value(NUMBER@, 1, v), Kind::Real, None)));
        }
        lemma_chosen(
            w,
            at,
            r,
            cases,
            Some(other),
            if hex {
                2
            } else {
                3
            },
            holds,
            sorting_worth(v),
        );
    }
}

// ---- The calls
/// A call without options is read as its function.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_plain_read(j: formal::Json, name: Text, args: formal::Json)
    requires
        j == call_json(name, args),
        plain_function(name) is Some,
    ensures
        forall|x: means::Term| #[trigger]
            says_term(j, x) ==> (x matches means::Term::Call(g, xs, false) && g == plain_function(
                name,
            )->0 && terms_say(args, xs)),
{
    letters!["call" "args" "lists" "field" "const" "empty" "reverse" "index_of" "coalesce"
        "multiply" "list_sum" "lower" "upper" "length" "substring" "concat" "trim" "replace"
        "capture" "split" "join" "truncate" "cast" "add" "subtract" "divide" "modulo" "abs" "floor"
        "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "bin" "date_diff" "date_part"
        "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
        "list_distinct" "list_sort" "list_concat" "list_zip"];
    lemma_calls(name, args);
    let f = plain_function(name)->0;
    assert(reads_as(j, f)) by {
        reveal(form::function_form);
        reveal(form::coalesce_form);
    }
    lemma_read(j, name, args, false, f);
}

/// `substring` by characters.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_substring_read(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("substring"@, each(args)),
        put_in(first.formal(), "unit"@, TextUnit::Char.formal(), r.formal()),
    ensures
        made_call(r, means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) }, args),
{
    letters!["call" "args" "lists" "field" "const" "unit" "row" "lower" "upper" "length"
        "substring"];
    let a = each(args);
    lemma_calls("substring"@, a);
    lemma_option(first.formal(), "substring"@, a, "unit"@, TextUnit::Char.formal(), r.formal());
    let f = means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) };
    TextUnit::Char.lemma_reads();
    assert(reads_as(r.formal(), f)) by {
        reveal(form::function_form);
        reveal(form::substring_form);
    }
    lemma_read(r.formal(), "substring"@, a, false, f);
}

/// What `substring` of a text at a place gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_char_worth(
    w: World,
    at: Scope,
    r: Term,
    args: Seq<Term>,
    s: Text,
    place: int,
)
    requires
        0 <= place < 64,
        made_call(r, means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) }, args),
        args.len() == 3,
        worth(w, args[0], at, Value::Str(s)),
        worth(w, args[1], at, Value::Int(place)),
        worth(w, args[2], at, Value::Int(1)),
    ensures
        worth(w, r, at, Value::Str(between(s, TextUnit::Char, place, place + 1))),
{
    let f = means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) };
    let values = seq![Value::Str(s), Value::Int(place), Value::Int(1)];
    let out = Value::Str(between(s, TextUnit::Char, place, place + 1));
    assert(comes_out(w.env, f, values, out)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(out) by {
            lemma_substring_called(w.env, s, place, inner);
        }
    }
    assert forall|i: int| 0 <= i < args.len() implies worth(
        w,
        #[trigger] args[i],
        at,
        values[i],
    ) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    lemma_call_worth(w, r, f, args, at, values, out);
}

#[verifier::spinoff_prover]
proof fn lemma_substring_called(
    e: Env,
    s: Text,
    place: int,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        0 <= place < 64,
    ensures
        call(
            e,
            means::Function::Substring { unit: means::Choice::Set(TextUnit::Char) },
            seq![Value::Str(s), Value::Int(place), Value::Int(1)],
            false,
            inner,
        ) == Ok::<Value, Stop>(Value::Str(between(s, TextUnit::Char, place, place + 1))),
{
    reveal(call);
    reveal(function);
    let values = seq![Value::Str(s), Value::Int(place), Value::Int(1)];
    let own = values.map_values(|v: Value| one(v));
    assert(own =~= values);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    lemma_has_text(Value::Str(s));
}

/// What `index_of` a text in the table, `coalesce` with 0 and `multiply` by the weight give.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_place(
    w: World,
    at: Scope,
    table: Term,
    places: Seq<Term>,
    found: Term,
    counted: Seq<Term>,
    counts: Term,
    weighed: Seq<Term>,
    r: Term,
    s: Text,
    place: int,
    weight: int,
)
    requires
        0 <= place < 14,
        weight == pow16(place as nat),
        forall|x: means::Term| #[trigger]
            says_term(table.formal(), x) ==> x == means::Term::Const(Value::Str(digit_table())),
        places.len() == 2,
        places[0] == table,
        worth(w, places[1], at, Value::Str(between(s, TextUnit::Char, place, place + 1))),
        made_call(found, means::Function::IndexOf, places),
        counted.len() == 2,
        counted[0] == found,
        worth(w, counted[1], at, Value::Int(0)),
        made_call(counts, means::Function::Coalesce { empty: means::Choice::Set(false) }, counted),
        weighed.len() == 2,
        weighed[0] == counts,
        worth(w, weighed[1], at, Value::Int(weight)),
        made_call(r, means::Function::Multiply, weighed),
    ensures
        worth(w, r, at, Value::Int(place_value(s, place))),
{
    let character = between(s, TextUnit::Char, place, place + 1);
    let table_value = Value::Str(digit_table());
    lemma_constant_text(w, at, table, digit_table());
    let hit = find(digit_table(), character, 0);
    let index = match hit {
        Some(k) => Value::Int(k as int),
        None => Value::Missing,
    };
    lemma_one_between(s, place, place + 1);
    reveal_strlit("0123456789abcdef");
    assert(hit matches Some(k) ==> k <= 16) by {
        lemma_find_within(digit_table(), character, 0);
    }
    let values = seq![table_value, Value::Str(character)];
    assert(comes_out(w.env, means::Function::IndexOf, values, index)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::IndexOf, values, false, inner) == Ok::<Value, Stop>(
                index,
            ) by {
            reveal(call);
            reveal(function);
            lemma_has_text(Value::Str(character));
        }
    }
    assert forall|i: int| 0 <= i < places.len() implies worth(
        w,
        #[trigger] places[i],
        at,
        values[i],
    ) by {
        assert(i == 0 || i == 1);
    }
    lemma_call_worth(w, found, means::Function::IndexOf, places, at, values, index);
    let d = digit_at(s, place);
    assert(0 <= d <= 16);
    let pair = seq![index, Value::Int(0)];
    let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
    assert(comes_out(w.env, coalesce, pair, Value::Int(d))) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, coalesce, pair, false, inner) == Ok::<Value, Stop>(Value::Int(d)) by {
            lemma_coalesced(w.env, index, d, inner);
        }
    }
    assert forall|i: int| 0 <= i < counted.len() implies worth(
        w,
        #[trigger] counted[i],
        at,
        pair[i],
    ) by {
        assert(i == 0 || i == 1);
    }
    lemma_call_worth(w, counts, coalesce, counted, at, pair, Value::Int(d));
    assert(pow16(place as nat) <= pow16(13) && pow16(place as nat) > 0) by {
        lemma_pow16_grows(place as nat, 13);
    }
    assert(pow16(13) == 0x10_0000_0000_0000) by (compute);
    let made = d * weight;
    assert(0 <= made <= 0x100_0000_0000_0000) by (nonlinear_arith)
        requires
            0 <= d <= 16,
            0 < weight <= 0x10_0000_0000_0000,
            made == d * weight,
    ;
    let two = seq![Value::Int(d), Value::Int(weight)];
    assert(comes_out(w.env, means::Function::Multiply, two, Value::Int(made))) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Multiply, two, false, inner) == Ok::<Value, Stop>(
                Value::Int(made),
            ) by {
            lemma_times(w.env, d, weight, inner);
        }
    }
    assert forall|i: int| 0 <= i < weighed.len() implies worth(
        w,
        #[trigger] weighed[i],
        at,
        two[i],
    ) by {
        assert(i == 0 || i == 1);
    }
    lemma_call_worth(w, r, means::Function::Multiply, weighed, at, two, Value::Int(made));
}

proof fn lemma_find_within(s: Text, v: Text, from: nat)
    requires
        from <= s.len(),
    ensures
        find(s, v, from) matches Some(k) ==> k <= s.len(),
    decreases s.len() + 1 - from,
{
    if from < s.len() {
        lemma_find_within(s, v, from + 1);
    } else {
        assert(find(s, v, from + 1) is None);
    }
}

proof fn lemma_coalesced(e: Env, x: Value, d: int, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        x == Value::Int(d) || x is Missing && d == 0,
    ensures
        call(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![x, Value::Int(0)],
            false,
            inner,
        ) == Ok::<Value, Stop>(Value::Int(d)),
{
    reveal(call);
    reveal(function);
    reveal_with_fuel(Seq::filter, 3);
    let values = seq![x, Value::Int(0)];
    assert(values.drop_last() =~= seq![x]);
    assert(seq![x].drop_last() =~= Seq::<Value>::empty());
}

#[verifier::spinoff_prover]
proof fn lemma_times(e: Env, a: int, b: int, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        -0x100_0000_0000_0000 <= a * b <= 0x100_0000_0000_0000,
    ensures
        call(e, means::Function::Multiply, seq![Value::Int(a), Value::Int(b)], false, inner)
            == Ok::<Value, Stop>(Value::Int(a * b)),
{
    reveal(call);
    reveal(function);
    let values = seq![Value::Int(a), Value::Int(b)];
    let own = values.map_values(|v: Value| one(v));
    assert(own =~= values);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
}

/// A text the query writes is worth it.
pub(in crate::spl) proof fn lemma_constant_text(w: World, at: Scope, term: Term, s: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> x == means::Term::Const(Value::Str(s)),
    ensures
        worth(w, term, at, Value::Str(s)),
{
    assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Str(s),
    ) by {
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term_of(
            w,
            x,
            here,
        ) matches Ok(u) && u == Value::Str(s)) by {
            lemma_const(w, Value::Str(s), here);
        }
    }
}

// ---- The sums
pub(in crate::spl) proof fn lemma_pow16_grows(i: nat, j: nat)
    requires
        i <= j,
    ensures
        0 < pow16(i) <= pow16(j),
    decreases j,
{
    if i < j {
        lemma_pow16_grows(i, (j - 1) as nat);
    } else if j > 0 {
        lemma_pow16_grows((i - 1) as nat, (j - 1) as nat);
    }
}

/// The weights fit in 64 bits.
pub(in crate::spl) proof fn lemma_weights(place: nat)
    requires
        place < 14,
    ensures
        0 < pow16(place) <= 0x10_0000_0000_0000,
{
    lemma_pow16_grows(place, 13);
    assert(pow16(13) == 0x10_0000_0000_0000) by (compute);
}

/// The list of the places, and its sum.
#[verifier::spinoff_prover]
proof fn lemma_summed(
    w: World,
    at: Scope,
    s: Text,
    given: Seq<Term>,
    all: Term,
    summed: Seq<Term>,
    r: Term,
)
    requires
        given.len() == 14,
        forall|i: int|
            0 <= i < 14 ==> worth(w, #[trigger] given[i], at, Value::Int(place_value(s, i))),
        made_call(all, means::Function::List, given),
        summed == seq![all],
        made_call(r, means::Function::ListSum, summed),
        0 <= places_sum(s, 14) < 0x20_0000_0000_0000,
    ensures
        worth(w, r, at, Value::Int(places_sum(s, 14))),
{
    let values = Seq::new(14, |i: int| Value::Int(place_value(s, i)));
    assert(comes_out(w.env, means::Function::List, values, Value::List(values))) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::List, values, false, inner) == Ok::<Value, Stop>(
                Value::List(values),
            ) by {
            lemma_list_called(w.env, values, inner);
        }
    }
    lemma_call_worth(w, all, means::Function::List, given, at, values, Value::List(values));
    let out = Value::Int(places_sum(s, 14));
    let lists = seq![Value::List(values)];
    assert(comes_out(w.env, means::Function::ListSum, lists, out)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::ListSum, lists, false, inner) == Ok::<Value, Stop>(
                out,
            ) by {
            lemma_list_sum(w.env, s, values, inner);
        }
    }
    assert forall|i: int| 0 <= i < summed.len() implies worth(
        w,
        #[trigger] summed[i],
        at,
        lists[i],
    ) by {
        assert(i == 0);
    }
    lemma_call_worth(w, r, means::Function::ListSum, summed, at, lists, out);
}

proof fn lemma_list_sum(
    e: Env,
    s: Text,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        values == Seq::new(14, |i: int| Value::Int(place_value(s, i))),
        0 <= places_sum(s, 14) < 0x20_0000_0000_0000,
    ensures
        call(e, means::Function::ListSum, seq![Value::List(values)], false, inner) == Ok::<
            Value,
            Stop,
        >(Value::Int(places_sum(s, 14))),
{
    reveal(call);
    reveal(function);
    assert(listed(Value::List(values)) == values);
    lemma_added(s, values, 14);
    assert(values.take(14) =~= values);
}

/// The sum of the first `n` of them.
proof fn lemma_added(s: Text, values: Seq<Value>, n: nat)
    requires
        values == Seq::new(14, |i: int| Value::Int(place_value(s, i))),
        n <= 14,
    ensures
        operands(values.take(n as int)) == Some(values.take(n as int)),
        sum(values.take(n as int)) == (places_sum(s, n), 1int),
    decreases n,
{
    let some = values.take(n as int);
    if n == 0 {
        assert(some =~= Seq::<Value>::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_added(s, values, m);
        assert(some.drop_last() =~= values.take(m as int));
        assert(some.last() == Value::Int(place_value(s, m as int)));
        assert(operand(some.last()) == Some(some.last()));
        assert(some.drop_last().push(some.last()) =~= some);
    }
}

/// `hex_number` is worth the number.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_hex_value(
    of: Term,
    held: Term,
    lowered: Term,
    turn: Seq<Term>,
    digits: Term,
    given: Seq<Term>,
    all: Term,
    summed: Seq<Term>,
    r: Term,
)
    requires
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) && (v is Str || v is Missing) ==> worth(
                w,
                held,
                at,
                part_value(HEX@, 2, v),
            ),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, held, at, v) ==> worth(
                w,
                lowered,
                at,
                per_text(v, |s: Text| Value::Str(in_case(s, false))),
            ),
        turn == seq![lowered],
        made_call(digits, means::Function::Reverse, turn),
        given.len() == 14,
        forall|i: int| 0 <= i < 14 ==> place_worth(#[trigger] given[i], digits, i),
        made_call(all, means::Function::List, given),
        summed == seq![all],
        made_call(r, means::Function::ListSum, summed),
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger]
            worth(w, of, at, Value::Str(t)) && in_double(t) && is_hex(unsigned(rest(t))) ==> worth(
                w,
                r,
                at,
                Value::Int(hex_value(hex_digits_of(t)) as int),
            ),
{
    assert forall|w: World, at: Scope, t: Text| #[trigger]
        worth(w, of, at, Value::Str(t)) && in_double(t) && is_hex(unsigned(rest(t))) implies worth(
        w,
        r,
        at,
        Value::Int(hex_value(hex_digits_of(t)) as int),
    ) by {
        let d = hex_digits_of(t);
        lemma_hex_parts(t);
        lemma_hex_sum(t);
        assert(worth(w, held, at, Value::Str(d)));
        lemma_has_text(Value::Str(d));
        let low = d.map_values(|c: char| ascii_lower(c));
        assert(in_case(d, false) =~= low);
        assert(worth(w, lowered, at, Value::Str(low)));
        let s = turned_digits(d);
        let values = seq![Value::Str(low)];
        assert(comes_out(w.env, means::Function::Reverse, values, Value::Str(s))) by {
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, means::Function::Reverse, values, false, inner) == Ok::<Value, Stop>(
                    Value::Str(s),
                ) by {
                lemma_reversed(w.env, low, inner);
            }
        }
        assert forall|i: int| 0 <= i < turn.len() implies worth(
            w,
            #[trigger] turn[i],
            at,
            values[i],
        ) by {
            assert(i == 0);
        }
        lemma_call_worth(w, digits, means::Function::Reverse, turn, at, values, Value::Str(s));
        assert forall|i: int| 0 <= i < 14 implies worth(
            w,
            #[trigger] given[i],
            at,
            Value::Int(place_value(s, i)),
        ) by {
            assert(place_worth(given[i], digits, i));
        }
        lemma_summed(w, at, s, given, all, summed, r);
    }
}

proof fn lemma_reversed(e: Env, s: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Reverse, seq![Value::Str(s)], false, inner) == Ok::<Value, Stop>(
            Value::Str(s.reverse()),
        ),
{
    reveal(call);
    reveal(function);
    let values = seq![Value::Str(s)];
    let own = values.map_values(|v: Value| one(v));
    assert(own =~= values);
    assert(!some_missing(own));
    assert(!some_list(own, 0));
    lemma_has_text(Value::Str(s));
}

/// `signed_hex` is worth the number with its sign.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_signed(
    of: Term,
    size: Term,
    held: Term,
    dash: Term,
    before: Predicate,
    test: Predicate,
    both: Seq<Term>,
    turned: Term,
    cases: Seq<(Predicate, Term)>,
    r: Term,
)
    requires
        forall|w: World, at: Scope, t: Text| #[trigger]
            worth(w, of, at, Value::Str(t)) && in_double(t) && is_hex(unsigned(rest(t))) ==> worth(
                w,
                size,
                at,
                Value::Int(hex_value(hex_digits_of(t)) as int),
            ),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) && (v is Str || v is Missing) ==> worth(
                w,
                held,
                at,
                part_value(HEX@, 1, v),
            ),
        forall|x: means::Term| #[trigger]
            says_term(dash.formal(), x) ==> x == means::Term::Const(Value::Str("-"@)),
        asks(before.formal(), held.formal(), Op::Eq(None), dash.formal()),
        put_in(before.formal(), "case"@, Case::Exact.formal(), test.formal()),
        both.len() == 2,
        forall|w: World, at: Scope| #[trigger] worth(w, both[0], at, Value::Int(-1)),
        both[1].formal() == size.formal(),
        made_call(turned, means::Function::Multiply, both),
        cases == seq![(test, turned)],
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && (o matches Some(y) && says_term(size.formal(), *y))),
    ensures
        forall|w: World, at: Scope, t: Text| #[trigger]
            worth(w, of, at, Value::Str(t)) && in_double(t) && is_hex(unsigned(rest(t))) ==> worth(
                w,
                r,
                at,
                (sort_number(t)->0).0,
            ),
{
    assert forall|w: World, at: Scope, t: Text| #[trigger]
        worth(w, of, at, Value::Str(t)) && in_double(t) && is_hex(unsigned(rest(t))) implies worth(
        w,
        r,
        at,
        (sort_number(t)->0).0,
    ) by {
        let n = hex_value(hex_digits_of(t)) as int;
        lemma_hex_parts(t);
        lemma_hex_sum(t);
        assert(worth(w, size, at, Value::Int(n)));
        let sign = part_value(HEX@, 1, Value::Str(t));
        assert(worth(w, held, at, sign));
        lemma_constant_text(w, at, dash, "-"@);
        let minus = rest(t)[0] == '-';
        assert(true_when(w, test, at, minus)) by {
            lemma_equal_text(w, at, before, test, held, dash, sign->Str_0, "-"@);
        }
        let values = seq![Value::Int(-1), Value::Int(n)];
        assert(comes_out(w.env, means::Function::Multiply, values, Value::Int(-n))) by {
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, means::Function::Multiply, values, false, inner) == Ok::<Value, Stop>(
                    Value::Int(-n),
                ) by {
                assert((-1) * n == -n);
                lemma_times(w.env, -1, n, inner);
            }
        }
        assert(worth(w, both[1], at, Value::Int(n)));
        assert forall|i: int| 0 <= i < both.len() implies worth(
            w,
            #[trigger] both[i],
            at,
            values[i],
        ) by {
            assert(i == 0 || i == 1);
        }
        lemma_call_worth(w, turned, means::Function::Multiply, both, at, values, Value::Int(-n));
        let out = (sort_number(t)->0).0;
        assert(out == Value::Int(
            if minus {
                -n
            } else {
                n
            },
        ));
        assert forall|i: int| 0 <= i < cases.len() implies true_when(
            w,
            (#[trigger] cases[i]).0,
            at,
            seq![minus][i],
        ) by {
            assert(i == 0);
        }
        lemma_chosen(
            w,
            at,
            r,
            cases,
            Some(size),
            if minus {
                0
            } else {
                1
            },
            seq![minus],
            out,
        );
    }
}

} // verus!
