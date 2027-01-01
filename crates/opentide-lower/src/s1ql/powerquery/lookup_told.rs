//! What the tests and the order of a `lookup` mean.
//!
//! - [`code_key`]: when the predicate that `key_test` makes is true, for every value and cell.
//! - [`lemma_code_key`]: it is `meaning::combine::key_matches` wherever [`differs`] does not hold.
//! - [`lemma_empty_lists_differ`], [`lemma_escape_differs`], [`lemma_printless_differs`]: cases in
//!   which [`differs`] holds and the two do give different answers.
//! - [`lemma_prefix_worth`]: the key of the order by the longest prefix.
//!
//! Only ghost code: a normal build has none of it.

use opentide_s1ql::hunt::How;
use opentide_semantics::address::{ip_text, place, read_network, short_number};
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
use opentide_semantics::form;
use opentide_semantics::function::{call, function, in_base};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_pred, nth_term};
use opentide_semantics::test::{compare, compared_with, folded, lemma_compared_alone, stands_for};
use opentide_semantics::text::{
    decimal, digits_value, find, fold, glob, joined, leading, pieces, split,
};
use opentide_semantics::value::{Text, Value, key, listed, one};
use opentide_semantics::words::{Case, Wildcards};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::calls::{casting, comes, lemma_cast_made, lemma_core};
use super::super::meaning::case_of;
use super::flows::{Hunting, carries, hunted};
use super::lookup_read_told::*;
use super::meaning::combine::{
    has_pattern, key_matches, like, prefix_length, printed, read_as_texts,
};
use super::meaning::{Hunted, second};
use super::meaning::{cell, on};
use crate::called::{lemma_arguments_give, lemma_call_gives};
use crate::form::{Op, Predicate, Term, Unknown, Value as _};
use crate::made::{
    Reads as _, call_json, case_says, compares, dressed, lemma_absent, lemma_dressed,
    lemma_dressed_term, lemma_test, lemma_usual, op_says, open_json, opens, put_in, says,
    says_function, says_term, terms_say,
};
use crate::told::fields::{lemma_open_option, lemma_param_gives};
use crate::told::plans::{Ground, Names, ground};
use crate::told::{
    alike, gives, lemma_each, lemma_open_tells, lemma_test_holds, meets, plain, tells, true_when,
    usual, worth,
};
use crate::words::{As, Elements};

/// The names of functions and members, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What the tests are
/// A test with an operator and a case, which may read both sides as texts.
pub open spec fn probe(op: means::Op, case: Case, texts: bool) -> means::Test {
    means::Test {
        convert: if texts {
            Some(means::Choice::Set(opentide_semantics::words::As::Str))
        } else {
            None
        },
        ..plain(op, case)
    }
}

/// When a test of one value, whole, that a missing value meets a missing one, is true.
pub open spec fn truth(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: Case,
    texts: bool,
    x: Value,
    y: Value,
) -> bool {
    if one(x) is Missing && one(y) is Missing {
        true
    } else {
        compare(e, own, probe(op, case, texts), x, y) is True
    }
}

/// When the predicate of a `=:cidr` key is true: one of the addresses is in one of the networks.
pub open spec fn some_in(e: Env, own: Map<Text, Text>, address: Value, network: Value) -> bool {
    exists|i: int, j: int|
        0 <= i < listed(one(address)).len() && 0 <= j < stands_for(network).len()
            && #[trigger] compare(
            e,
            own,
            plain(means::Op::Cidr, Case::Exact),
            listed(one(address))[i],
            stands_for(network)[j],
        ) is True
}

/// When the predicate that `key_test` makes of a key is true, where the key's value is `event` and
/// the row of the table has `table` in the key's column.
pub open spec fn code_key(
    s: Hunted,
    how: How,
    text: bool,
    case: Case,
    event: Value,
    table: Value,
) -> bool {
    let (a, b) = (one(event), one(table));
    let loose = read_as_texts(s, text);
    match how {
        How::Exact => {
            let (x, y) = if loose {
                (printed(s, a), printed(s, b))
            } else {
                (a, b)
            };
            truth(s.env, s.own, means::Op::Eq, Case::Exact, false, y, x)
        },
        How::Anycase => truth(s.env, s.own, means::Op::Eq, case, loose, b, a),
        How::Wildcard => truth(
            s.env,
            s.own,
            means::Op::Glob(means::Choice::Set(Wildcards::Sql)),
            if second(s, "wildcard-key-case"@) {
                Case::Ascii
            } else {
                Case::Exact
            },
            loose,
            a,
            b,
        ),
        How::Cidr => some_in(s.env, s.own, a, b),
    }
}

// ---- Where that is not what the meaning says
/// A pattern that has a `\` before a `\`, a `%` or a `_`, which the definition's glob reads as an
/// escape and the page says nothing of.
pub open spec fn has_escape(pattern: Text) -> bool {
    exists|i: int|
        0 <= i < pattern.len() - 1 && #[trigger] pattern[i] == '\\' && (pattern[i + 1] == '\\'
            || pattern[i + 1] == '%' || pattern[i + 1] == '_')
}

/// Neither prints as a text, and they are not both missing.
pub open spec fn printless(s: Hunted, a: Value, b: Value) -> bool {
    &&& !(a is Missing && b is Missing)
    &&& printed(s, a) is Missing
    &&& printed(s, b) is Missing
}

/// An empty list on both sides.
pub open spec fn empties(a: Value, b: Value) -> bool {
    a == Value::List(Seq::empty()) && b == Value::List(Seq::empty())
}

/// Where the code's test and the meaning's may not give the same.
pub open spec fn differs(s: Hunted, how: How, text: bool, event: Value, table: Value) -> bool {
    let (a, b) = (one(event), one(table));
    let loose = read_as_texts(s, text);
    match how {
        How::Exact => !loose && empties(a, b),
        How::Anycase => if loose {
            printless(s, a, b)
        } else {
            empties(a, b)
        },
        How::Wildcard => {
            let y = if loose {
                printed(s, b)
            } else {
                b
            };
            (loose && printless(s, a, b)) || (y matches Value::Str(p) && has_escape(p))
        },
        How::Cidr => a is List || b is List,
    }
}

/// A value prints as its text, or as nothing where it has none.
pub proof fn lemma_printed(s: Hunted, v: Value)
    ensures
        printed(s, v) == match opentide_semantics::json::as_text(one(v)) {
            Some(t) => Value::Str(t),
            None => Value::Missing,
        },
        printed(s, one(v)) == printed(s, v),
{
    opentide_semantics::value::lemma_one_is_settled(v);
    lemma_cast_text(s.env, v);
    lemma_cast_text(s.env, one(v));
}

/// What the cast to a text gives.
pub(super) proof fn lemma_cast_text(e: Env, v: Value)
    ensures
        super::super::meaning::core(e, casting(opentide_semantics::words::Kind::Str), seq![v])
            == match opentide_semantics::json::as_text(one(v)) {
            Some(t) => Value::Str(t),
            None => Value::Missing,
        },
{
    let f = casting(opentide_semantics::words::Kind::Str);
    let args = seq![v];
    let ones = args.map_values(|v: Value| one(v));
    assert(ones =~= seq![one(v)]);
    opentide_semantics::value::lemma_one_is_settled(v);
    reveal(call);
    reveal(function);
    if one(v) is Missing {
        assert(opentide_semantics::function::some_missing(ones)) by {
            assert(ones[0] is Missing);
        }
    } else {
        assert(!opentide_semantics::function::some_missing(ones));
        if one(v) is List {
            assert(opentide_semantics::function::some_list(ones, 0)) by {
                assert(ones[0] is List);
            }
        } else {
            assert(!opentide_semantics::function::some_list(ones, 0));
        }
    }
}

/// A glob of the definition is the page's pattern, where nothing in it reads as an escape.
pub proof fn lemma_like_glob(pattern: Text, text: Text, case: Case)
    requires
        case is Exact || case is Ascii,
        !has_escape(pattern),
    ensures
        glob(fold(case, text), pieces(pattern, Wildcards::Sql, case)) == like(
            fold(case, pattern),
            fold(case, text),
        ),
    decreases pattern.len() + text.len(),
{
    let (p, t) = (fold(case, pattern), fold(case, text));
    let made = pieces(pattern, Wildcards::Sql, case);
    assert(p.len() == pattern.len() && t.len() == text.len());
    if pattern.len() == 0 {
        assert(made =~= Seq::empty());
    } else {
        let rest = pattern.skip(1);
        let c = pattern[0];
        assert(!(c == '\\' && pattern.len() > 1 && (pattern[1] == '\\' || pattern[1] == '%'
            || pattern[1] == '_')));
        assert(!has_escape(rest)) by {
            if has_escape(rest) {
                let i = choose|i: int|
                    0 <= i < rest.len() - 1 && #[trigger] rest[i] == '\\' && (rest[i + 1] == '\\'
                        || rest[i + 1] == '%' || rest[i + 1] == '_');
                assert(pattern[i + 1] == rest[i] && pattern[i + 2] == rest[i + 1]);
            }
        }
        assert(p.skip(1) =~= fold(case, rest));
        assert(text.len() > 0 ==> t.skip(1) =~= fold(case, text.skip(1)));
        assert(p[0] == fold(case, seq![c])[0]);
        assert(fold(case, seq![c]) =~= seq![p[0]]);
        assert((p[0] == '%') == (c == '%'));
        assert((p[0] == '_') == (c == '_'));
        lemma_like_glob(rest, text, case);
        assert(made.skip(1) =~= pieces(rest, Wildcards::Sql, case));
        if c == '%' {
            assert(made[0] is Run);
            if text.len() > 0 {
                lemma_like_glob(pattern, text.skip(1), case);
            }
        } else {
            if text.len() > 0 {
                lemma_like_glob(rest, text.skip(1), case);
            }
            if c != '_' {
                assert(made[0] == opentide_semantics::text::Piece::Is(seq![p[0]]));
                if t.len() > 0 {
                    assert(t.take(1) =~= seq![t[0]]);
                    assert(opentide_semantics::text::starts(t, seq![p[0]]) == (t[0] == p[0])) by {
                        if t.take(1) == seq![p[0]] {
                            assert(t.take(1)[0] == p[0]);
                        }
                    }
                }
            }
        }
    }
}

/// `compare` of two values for equality, where neither is read as something else.
pub(super) proof fn lemma_equals(e: Env, own: Map<Text, Text>, case: Case, x: Value, y: Value)
    ensures
        ({
            let (a, b) = (one(x), one(y));
            compare(e, own, probe(means::Op::Eq, case, false), x, y) is True == (!(a is Missing)
                && !(b is Missing) && a != Value::List(Seq::empty()) && b != Value::List(
                Seq::empty(),
            ) && key(folded(case, a)) == key(folded(case, b)))
        }),
{
    opentide_semantics::value::lemma_one_is_settled(x);
    opentide_semantics::value::lemma_one_is_settled(y);
}

/// What has the key of nothing, or of the empty list, is that.
pub(super) proof fn lemma_keys_apart(case: Case, a: Value, b: Value)
    requires
        a == one(a),
        b == one(b),
        key(folded(case, a)) == key(folded(case, b)),
    ensures
        a is Missing == b is Missing,
        (a == Value::List(Seq::empty())) == (b == Value::List(Seq::empty())),
{
    let empty = Value::List(Seq::empty());
    assert forall|v: Value| v == one(v) implies {
        &&& #[trigger] key(folded(case, v)) is Missing == v is Missing
        &&& (key(folded(case, v)) == key(empty)) == (v == empty)
    } by {
        opentide_semantics::value::lemma_one_is_settled(v);
        lemma_not_single(v);
        if let Value::List(items) = v {
            if items.len() == 0 {
                assert(items =~= Seq::empty());
            } else {
                assert(key(v)->List_0.len() == items.len());
                assert(key(empty)->List_0.len() == 0);
            }
        }
    }
    if a == empty {
        assert(folded(case, a) == empty);
    }
    if b == empty {
        assert(folded(case, b) == empty);
    }
}

/// A value is never read as a list of one.
pub(super) proof fn lemma_not_single(v: Value)
    ensures
        one(v) matches Value::List(items) ==> items.len() != 1,
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_not_single(items[0]);
        }
    }
}

/// The code's test is the meaning's, wherever [`differs`] does not hold.
#[verifier::spinoff_prover]
pub proof fn lemma_code_key(
    s: Hunted,
    how: How,
    text: bool,
    case: Case,
    event: Value,
    table: Value,
)
    requires
        !differs(s, how, text, event, table),
    ensures
        code_key(s, how, text, case, event, table) == key_matches(s, how, text, case, event, table),
{
    let (a, b) = (one(event), one(table));
    let loose = read_as_texts(s, text);
    let empty = Value::List(Seq::empty());
    opentide_semantics::value::lemma_one_is_settled(event);
    opentide_semantics::value::lemma_one_is_settled(table);
    lemma_printed(s, a);
    lemma_printed(s, b);
    let (x, y) = if loose {
        (printed(s, a), printed(s, b))
    } else {
        (a, b)
    };
    assert(one(x) == x && one(y) == y);
    match how {
        How::Exact => {
            lemma_equals(s.env, s.own, Case::Exact, y, x);
            assert(folded(Case::Exact, x) == x && folded(Case::Exact, y) == y) by {
                if let Value::Str(t) = x {
                    assert(fold(Case::Exact, t) == t);
                }
                if let Value::Str(t) = y {
                    assert(fold(Case::Exact, t) == t);
                }
            }
            if key(x) == key(y) {
                lemma_keys_apart(Case::Exact, x, y);
            }
        },
        How::Anycase => {
            if key(folded(case, x)) == key(folded(case, y)) {
                lemma_keys_apart(case, x, y);
            }
            if !loose {
                lemma_equals(s.env, s.own, case, b, a);
            }
        },
        How::Wildcard => {
            let wild = if second(s, "wildcard-key-case"@) {
                Case::Ascii
            } else {
                Case::Exact
            };
            assert(folded(Case::Exact, x) == x && folded(Case::Exact, y) == y) by {
                if let Value::Str(t) = x {
                    assert(fold(Case::Exact, t) == t);
                }
                if let Value::Str(t) = y {
                    assert(fold(Case::Exact, t) == t);
                }
            }
            if let (Value::Str(t), Value::Str(p)) = (x, y) {
                lemma_like_glob(p, t, wild);
                assert(fold(Case::Exact, t) == t && fold(Case::Exact, p) == p);
            }
            reveal(opentide_semantics::test::on_texts);
        },
        How::Cidr => {
            assert(listed(a) =~= seq![a]);
            lemma_compared_alone(b);
            assert(stands_for(b) =~= seq![b]);
            let test = plain(means::Op::Cidr, Case::Exact);
            if compare(s.env, s.own, test, a, b) is True {
                assert(compare(s.env, s.own, test, listed(a)[0], stands_for(b)[0]) is True);
            }
        },
    }
}

// ---- Cases in which the two do differ
/// Two empty lists: the page's "a null matching a null" matches them, and no comparison of the
/// definition is decided.
pub proof fn lemma_empty_lists_differ(s: Hunted, case: Case)
    requires
        !second(s, "lookup-key-type"@),
    ensures
        ({
            let empty = Value::List(Seq::empty());
            &&& key_matches(s, How::Exact, false, case, empty, empty)
            &&& !code_key(s, How::Exact, false, case, empty, empty)
            &&& key_matches(s, How::Anycase, false, case, empty, empty)
            &&& !code_key(s, How::Anycase, false, case, empty, empty)
        }),
{
    let empty = Value::List(Seq::empty());
    assert(one(empty) == empty);
    assert(folded(case, empty) == empty);
    lemma_equals(s.env, s.own, Case::Exact, empty, empty);
    lemma_equals(s.env, s.own, case, empty, empty);
}

/// A table's `C:\%`: the page's pattern is had by every text that starts with `C:\`, and the
/// definition's glob only by `C:%`.
pub proof fn lemma_escape_differs(s: Hunted)
    requires
        !second(s, "lookup-key-type"@),
        !second(s, "wildcard-key-case"@),
    ensures
        ({
            let (pattern, text) = (seq!['C', ':', '\\', '%'], seq!['C', ':', '\\', 'x']);
            &&& key_matches(s, How::Wildcard, true, Case::Exact, Value::Str(text), Value::Str(
                pattern,
            ))
            &&& !code_key(s, How::Wildcard, true, Case::Exact, Value::Str(text), Value::Str(
                pattern,
            ))
        }),
{
    let (pattern, text) = (seq!['C', ':', '\\', '%'], seq!['C', ':', '\\', 'x']);
    reveal_with_fuel(like, 7);
    assert(pattern.skip(1) =~= seq![':', '\\', '%']);
    assert(pattern.skip(1).skip(1) =~= seq!['\\', '%']);
    assert(pattern.skip(1).skip(1).skip(1) =~= seq!['%']);
    assert(text.skip(1) =~= seq![':', '\\', 'x']);
    assert(text.skip(1).skip(1) =~= seq!['\\', 'x']);
    assert(text.skip(1).skip(1).skip(1) =~= seq!['x']);
    assert(seq!['x'].skip(1) =~= Seq::<char>::empty());
    assert(seq!['%'].skip(1) =~= Seq::<char>::empty());
    assert(like(seq!['%'], Seq::empty()));
    assert(like(seq!['%'], seq!['x']));
    assert(like(pattern, text));
    reveal(opentide_semantics::test::on_texts);
    reveal_with_fuel(pieces, 5);
    reveal_with_fuel(glob, 5);
    let made = pieces(pattern, Wildcards::Sql, Case::Exact);
    assert(pattern.skip(2) =~= seq!['\\', '%']);
    assert(seq!['\\', '%'].skip(2) =~= Seq::<char>::empty());
    assert(fold(Case::Exact, seq!['%']) == seq!['%']);
    assert(made =~= seq![
        opentide_semantics::text::Piece::Is(seq!['C']),
        opentide_semantics::text::Piece::Is(seq![':']),
        opentide_semantics::text::Piece::Is(seq!['%']),
    ]) by {
        assert(pattern.skip(1)[0] == ':' && pattern.skip(2)[0] == '\\');
        assert(fold(Case::Exact, seq!['C']) == seq!['C']);
        assert(fold(Case::Exact, seq![':']) == seq![':']);
    }
    assert(made.skip(1) =~= seq![
        opentide_semantics::text::Piece::Is(seq![':']),
        opentide_semantics::text::Piece::Is(seq!['%']),
    ]);
    assert(made.skip(1).skip(1) =~= seq![opentide_semantics::text::Piece::Is(seq!['%'])]);
    assert(text.skip(1).skip(1).take(1)[0] == '\\');
    assert(!opentide_semantics::text::starts(text.skip(1).skip(1), seq!['%']));
    assert(!glob(text.skip(1).skip(1), made.skip(1).skip(1)));
}

/// Two lists of several print as nothing both, so the meaning matches them whatever they hold,
/// and the code's converted test does not.
pub proof fn lemma_printless_differs(s: Hunted, case: Case, x: Value, y: Value)
    requires
        second(s, "lookup-key-type"@),
        x matches Value::List(items) && items.len() > 1,
        y matches Value::List(items) && items.len() > 1,
    ensures
        key_matches(s, How::Anycase, false, case, x, y),
        !code_key(s, How::Anycase, false, case, x, y),
{
    assert(one(x) == x && one(y) == y);
    lemma_printed(s, x);
    lemma_printed(s, y);
    assert(folded(case, Value::Missing) == Value::Missing);
}

// ---- The reading of a test
/// What a test of one value is true of.
pub proof fn lemma_one_value_tells(
    w: World,
    p: means::Test,
    at: Scope,
    x: Value,
    y: Value,
    holds: bool,
)
    requires
        p.values.len() == 1,
        gives(w, p.test, at, x),
        gives(w, p.values[0], at, y),
        holds == (opentide_semantics::test::test(w.env, w.module.tokenizers, p, x, seq![y])
            is True),
    ensures
        tells(w, means::Predicate::Test(p), at, holds),
{
    reveal(tells);
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Test(p),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Test(p), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(1, f);
        assert(alike(here.part(1).part(0), at));
        assert(f(0) is Ok);
        if let Ok(of) = opentide_semantics::env::each(1, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(of =~= seq![y]);
        }
    }
}

/// What a test of one value, whole, that a missing value meets a missing one, comes to.
pub proof fn lemma_whole_value(e: Env, own: Map<Text, Text>, p: means::Test, x: Value, y: Value)
    requires
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.elements == means::Choice::Set(opentide_semantics::words::Elements::Whole),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(opentide_semantics::truth::Truth::False),
        p.both_missing == means::Choice::Set(opentide_semantics::truth::Truth::True),
    ensures
        opentide_semantics::test::test(e, own, p, x, seq![y]) is True == if one(x) is Missing
            && one(y) is Missing {
            true
        } else {
            compare(e, own, p, x, y) is True
        },
{
    let how = opentide_semantics::words::Elements::Whole;
    let against = compared_with(seq![y], how);
    assert(against =~= seq![one(y)]);
    opentide_semantics::value::lemma_one_is_settled(x);
    opentide_semantics::value::lemma_one_is_settled(y);
    let t = one(x);
    let c = compare(e, own, p, x, y);
    assert(compare(e, own, p, t, one(y)) == c);
    let each = against.map_values(|v: Value| compare(e, own, p, t, v));
    assert(each =~= seq![c]);
    reveal(opentide_semantics::test::test);
    reveal(opentide_semantics::truth::any);
    assert(seq![c][0] == c);
    assert(seq![c].contains(c));
    assert((exists|i: int| 0 <= i < against.len() && (#[trigger] against[i]) is Missing) == one(
        y,
    ) is Missing) by {
        if one(y) is Missing {
            assert(against[0] is Missing);
        }
    }
}

// ---- The order by the longest prefix
/// Whether a cell is one that an address can be in: an address, or a text that writes a network.
pub open spec fn is_range(v: Value) -> bool {
    match v {
        Value::Ip(..) => true,
        Value::Str(text) => read_network(text) is Some,
        _ => false,
    }
}

/// A text without a character has its place at its end.
pub(super) proof fn lemma_place(s: Text, c: char)
    ensures
        place(s, c) <= s.len(),
        forall|i: int| 0 <= i < place(s, c) ==> #[trigger] s[i] != c,
        place(s, c) < s.len() ==> s[place(s, c) as int] == c,
    decreases s.len(),
{
    if s.len() > 0 && s[0] != c {
        lemma_place(s.skip(1), c);
        assert forall|i: int| 0 <= i < place(s, c) implies #[trigger] s[i] != c by {
            if i > 0 {
                assert(s[i] == s.skip(1)[i - 1]);
            }
        }
    }
}

/// Where a text of one character is found.
pub(super) proof fn lemma_find(s: Text, c: char, from: nat, at: nat)
    requires
        from <= at <= s.len(),
        forall|i: int| from <= i < at ==> #[trigger] s[i] != c,
        at < s.len() ==> s[at as int] == c,
    ensures
        find(s, seq![c], from) == if at < s.len() {
            Some(at)
        } else {
            None
        },
    decreases s.len() - from,
{
    let rest = s.skip(from as int);
    if from < s.len() {
        assert(rest.take(1) =~= seq![s[from as int]]);
        if from < at {
            assert(rest.take(1)[0] != seq![c][0]);
            lemma_find(s, c, from + 1, at);
        }
    } else {
        assert(find(s, seq![c], from + 1) is None);
    }
}

/// A network's text parts at its `/` into the address and the prefix; one without it is one part.
pub(super) proof fn lemma_split(s: Text)
    ensures
        ({
            let at = place(s, '/');
            &&& at >= s.len() ==> split(s, seq!['/']) == seq![s]
            &&& at < s.len() && place(s.skip(at as int + 1), '/') >= s.len() - at - 1 ==> split(
                s,
                seq!['/'],
            ) == seq![s.take(at as int), s.skip(at as int + 1)]
        }),
{
    let at = place(s, '/');
    lemma_place(s, '/');
    lemma_find(s, '/', 0, at);
    if at < s.len() {
        let rest = s.skip(at as int + 1);
        let next = place(rest, '/');
        lemma_place(rest, '/');
        if next >= s.len() - at - 1 {
            lemma_find(rest, '/', 0, next);
            assert(split(rest, seq!['/']) == seq![rest]);
            assert(split(s, seq!['/']) =~= seq![s.take(at as int), rest]);
        }
    }
}

/// Digits that a short number is are read as that number.
pub(super) proof fn lemma_short(s: Text)
    requires
        short_number(s, 3) == Some(s.len() as nat),
        digits_value(s) <= 128,
    ensures
        opentide_semantics::text::read_number(s) == Some(Value::Int(digits_value(s) as int)),
        place(s, '/') >= s.len(),
{
    lemma_leading_digits(s);
    assert(unsigned_is(s)) by {
        assert('0' <= s[0] <= '9');
    }
    assert(s.skip(s.len() as int) =~= Seq::<char>::empty());
    lemma_place(s, '/');
    if place(s, '/') < s.len() {
        assert(s[place(s, '/') as int] == '/');
    }
}

pub(super) closed spec fn unsigned_is(s: Text) -> bool {
    opentide_semantics::text::unsigned(s) == s
}

/// As many characters as lead a text are digits.
pub(super) proof fn lemma_leading_digits(s: Text)
    ensures
        forall|i: int| 0 <= i < leading(s) && i < s.len() ==> '0' <= #[trigger] s[i] <= '9',
        leading(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        lemma_leading_digits(s.skip(1));
        assert forall|i: int| 0 <= i < leading(s) && i < s.len() implies '0' <= #[trigger] s[i]
            <= '9' by {
            if i > 0 {
                assert(s[i] == s.skip(1)[i - 1]);
            }
        }
    }
}

/// Whether a text has no `/`.
pub(super) closed spec fn unslashed(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != '/'
}

pub(super) proof fn lemma_joined_unslashed(parts: Seq<Text>, by: Text)
    requires
        unslashed(by),
        forall|i: int| 0 <= i < parts.len() ==> unslashed(#[trigger] parts[i]),
    ensures
        unslashed(joined(parts, by)),
    decreases parts.len(),
{
    if parts.len() > 1 {
        let rest = parts.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies unslashed(#[trigger] rest[i]) by {
            assert(rest[i] == parts[i]);
        }
        lemma_joined_unslashed(rest, by);
        let (a, b) = (joined(rest, by), parts.last());
        assert(unslashed(b)) by {
            assert(b == parts[parts.len() - 1]);
        }
        let all = a + by + b;
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] != '/' by {
            if i < a.len() {
                assert(all[i] == a[i]);
            } else if i < a.len() + by.len() {
                assert(all[i] == by[i - a.len()]);
            } else {
                assert(all[i] == b[i - a.len() - by.len()]);
            }
        }
    }
}

pub(super) proof fn lemma_base_unslashed(n: nat, base: nat)
    requires
        2 <= base <= 16,
    ensures
        unslashed(in_base(n, base)),
    decreases n,
{
    if n >= base {
        vstd::arithmetic::div_mod::lemma_div_decreases(n as int, base as int);
        lemma_base_unslashed(n / base, base);
        assert(opentide_semantics::json::hex((n % base) as int) != '/');
    } else {
        assert(opentide_semantics::json::hex(n as int) != '/');
    }
}

/// An address is written without a `/`.
pub(super) proof fn lemma_ip_unslashed(six: bool, n: nat)
    ensures
        place(ip_text(six, n), '/') >= ip_text(six, n).len(),
{
    let text = ip_text(six, n);
    let colon = seq![':'];
    let colons = |groups: Seq<nat>| opentide_semantics::address::colon_text(groups);
    assert forall|groups: Seq<nat>| unslashed(#[trigger] colons(groups)) by {
        let parts = groups.map_values(|n: nat| in_base(n, 16));
        assert forall|i: int| 0 <= i < parts.len() implies unslashed(#[trigger] parts[i]) by {
            lemma_base_unslashed(groups[i], 16);
        }
        lemma_joined_unslashed(parts, colon);
    }
    if six {
        let groups = opentide_semantics::address::last_parts(n as int, 0x1_0000, 8);
        let at = opentide_semantics::address::longest_run(groups, 7);
        let many = opentide_semantics::address::zero_run(groups, at);
        if many < 2 {
            assert(unslashed(colons(groups)));
        } else {
            let (a, b) = (
                colons(groups.take(at as int)),
                colons(groups.skip((at + many) as int)),
            );
            let all = a + seq![':', ':'] + b;
            assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] != '/' by {
                if i < a.len() {
                    assert(all[i] == a[i]);
                } else if i < a.len() + 2 {
                    assert(all[i] == ':');
                } else {
                    assert(all[i] == b[i - a.len() - 2]);
                }
            }
        }
    } else {
        let numbers = opentide_semantics::address::last_parts(n as int, 256, 4);
        let parts = numbers.map_values(|part: nat| decimal(part));
        assert forall|i: int| 0 <= i < parts.len() implies unslashed(#[trigger] parts[i]) by {
            lemma_decimal(numbers[i]);
        }
        lemma_joined_unslashed(parts, seq!['.']);
    }
    lemma_place(text, '/');
    if place(text, '/') < text.len() {
        assert(text[place(text, '/') as int] == '/');
    }
}

/// What the terms of the order by the longest prefix give, one after the other: the parts of the
/// range, the one after its `/`, that as a number, and 128 where there is none.
pub open spec fn parts_of(range: Value) -> Value {
    match opentide_semantics::json::as_text(range) {
        Some(text) => Value::List(split(text, seq!['/']).map_values(|s: Text| Value::Str(s))),
        None => Value::Missing,
    }
}

/// What the second of the parts comes to as a number.
pub open spec fn number_of(range: Value) -> Value {
    opentide_semantics::number::cast(
        opentide_semantics::function::get(parts_of(range), Value::Int(1)),
        opentide_semantics::words::Kind::Int,
        None,
        opentide_semantics::words::Fraction::Cut,
    )
}

/// The second part of a text that parts into one only is nothing, and so is its number.
pub(super) proof fn lemma_one_part(range: Value, text: Text)
    requires
        opentide_semantics::json::as_text(range) == Some(text),
        split(text, seq!['/']) == seq![text],
    ensures
        number_of(range) is Missing,
{
    let parts = parts_of(range);
    assert(listed(parts).len() == 1);
    lemma_second(parts);
    assert(opentide_semantics::function::get(parts, Value::Int(1)) is Missing);
}

/// `get` of the place 1 of a list.
pub(super) proof fn lemma_second(parts: Value)
    requires
        parts is List,
    ensures
        opentide_semantics::function::get(parts, Value::Int(1)) == if listed(parts).len() > 1 {
            listed(parts)[1]
        } else {
            Value::Missing
        },
{
    assert(one(Value::Int(1)) == Value::Int(1));
    assert(opentide_semantics::number::number(Value::Int(1)) == Some(Value::Int(1)));
    assert(opentide_semantics::number::fraction(Value::Int(1)) == (1int, 1int));
    assert(opentide_semantics::text::fits(1));
    assert(opentide_semantics::number::whole(Value::Int(1)) == Some(1int));
}

/// The prefix of a range is what those give.
pub proof fn lemma_prefix_steps(range: Value)
    requires
        is_range(range),
    ensures
        number_of(range) is Missing ==> prefix_length(range) == 128,
        !(number_of(range) is Missing) ==> number_of(range) == Value::Int(prefix_length(range)),
{
    assert(one(range) == range);
    match range {
        Value::Ip(six, n) => {
            lemma_ip_unslashed(six, n);
            lemma_split(ip_text(six, n));
            lemma_one_part(range, ip_text(six, n));
        },
        Value::Str(text) => {
            if place(text, '/') >= text.len() {
                lemma_split(text);
                lemma_one_part(range, text);
            } else {
                lemma_prefix_written(text);
            }
        },
        _ => {},
    }
}

/// The same of a network that writes its prefix.
pub(super) proof fn lemma_prefix_written(text: Text)
    requires
        read_network(text) is Some,
        place(text, '/') < text.len(),
    ensures
        number_of(Value::Str(text)) == Value::Int(prefix_length(Value::Str(text))),
{
    let range = Value::Str(text);
    let at = place(text, '/');
    let prefix = text.skip(at as int + 1);
    assert(one(range) == range);
    assert(short_number(prefix, 3) == Some(prefix.len() as nat));
    lemma_short(prefix);
    lemma_split(text);
    assert(split(text, seq!['/']) == seq![text.take(at as int), prefix]);
    let parts = parts_of(range);
    assert(listed(parts).len() == 2);
    assert(listed(parts)[1] == Value::Str(prefix));
    lemma_second(parts);
    lemma_int_of(digits_value(prefix) as int, Value::Str(prefix));
}

/// A text that reads as a small whole number is cast to it.
pub(super) proof fn lemma_int_of(n: int, v: Value)
    requires
        0 <= n <= 128,
        v matches Value::Str(s) && opentide_semantics::text::read_number(s) == Some(Value::Int(n)),
    ensures
        opentide_semantics::number::cast(
            v,
            opentide_semantics::words::Kind::Int,
            None,
            opentide_semantics::words::Fraction::Cut,
        ) == Value::Int(n),
{
    assert(one(v) == v);
    assert(opentide_semantics::number::number(v) == Some(Value::Int(n)));
    assert(opentide_semantics::number::fraction(Value::Int(n)) == (n, 1int));
    assert(opentide_semantics::number::down(n, 1) == n);
    assert(opentide_semantics::number::towards_zero(n, 1) == n);
    assert(opentide_semantics::text::fits(n));
}

} // verus!
