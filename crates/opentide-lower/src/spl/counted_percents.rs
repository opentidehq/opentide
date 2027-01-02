//! The words `perc95` and `p95`: the function and how many percent.
//!
//! What is proved: a word of `perc` or `p` and a whole number from 1 to 99, written without a zero
//! in front, is the meaning's percentile of that many percent ([`percents_of`]). Any other share,
//! as that of `perc99.9`, is none here.
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::real_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fold, is_number, leading, read_number, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Function, function, share};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::written_number;
use super::time::characters;

verus! {

/// Whether a character is a digit.
spec fn is_digit(c: char) -> bool {
    '0' <= c <= '9'
}

/// The whole number from 1 to 99 that one or two digits write.
pub(in crate::spl) open spec fn small(t: Text) -> Option<int> {
    if t.len() == 1 && '1' <= t[0] <= '9' {
        Some(t[0] as int - 48)
    } else if t.len() == 2 && '1' <= t[0] <= '9' && '0' <= t[1] <= '9' {
        Some(10 * (t[0] as int - 48) + (t[1] as int - 48))
    } else {
        None
    }
}

/// How many percent a word asks for.
pub(in crate::spl) open spec fn percents(w: Text) -> Option<int> {
    if w.len() > 4 && w[0] == 'p' && w[1] == 'e' && w[2] == 'r' && w[3] == 'c' {
        small(w.skip(4))
    } else if w.len() > 1 && w[0] == 'p' {
        small(w.skip(1))
    } else {
        None
    }
}

/// The digits write that number.
#[verifier::spinoff_prover]
proof fn lemma_small_number(t: Text)
    requires
        small(t) is Some,
    ensures
        written_number(t) == Some(Value::Int(small(t)->0)),
        0 < small(t)->0 < 100,
{
    reveal_with_fuel(leading, 4);
    reveal_with_fuel(digits_value, 4);
    assert(unsigned(t) == t);
    assert(leading(t) == t.len());
    assert(t.skip(t.len() as int) =~= Seq::empty());
    assert(is_number(t));
    assert(digits_value(t) == small(t)->0);
    assert(read_number(t) == Some(Value::Int(small(t)->0)));
}

/// Such a word is a percentile.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_percents(w: Text)
    requires
        percents(w) is Some,
    ensures
        function(w) == Some(Function::Percentile(real_value(percents(w)->0, 1))),
        0 < percents(w)->0 < 100,
        w != "count"@ && w != "c"@ && w.len() > 0,
        forall|i: int| 0 <= i < w.len() ==> w[i] != '*',
{
    let long = w.len() > 4 && w[0] == 'p' && w[1] == 'e' && w[2] == 'r' && w[3] == 'c';
    let t = w.skip(
        if long {
            4
        } else {
            1
        },
    );
    lemma_small_number(t);
    assert(is_digit(t.last()) && t.last() == w.last());
    assert(fold(Case::Ascii, w) =~= w) by {
        assert forall|i: int| 0 <= i < w.len() implies fold(Case::Ascii, w)[i]
            == #[trigger] w[i] by {
            if long && i >= 4 {
                assert(w[i] == t[i - 4]);
            } else if !long && i >= 1 {
                assert(w[i] == t[i - 1]);
            }
        }
    }
    assert forall|i: int| 0 <= i < w.len() implies w[i] != '*' by {
        if long && i >= 4 {
            assert(w[i] == t[i - 4]);
        } else if !long && i >= 1 {
            assert(w[i] == t[i - 1]);
        }
    }
    lemma_no_name(w);
    reveal_strlit("exactperc");
    reveal_strlit("perc");
    reveal_strlit("p");
    assert("perc"@ =~= seq!['p', 'e', 'r', 'c']);
    assert("p"@ =~= seq!['p']);
    if long {
        assert(w.take(4) =~= "perc"@);
    } else {
        assert(w.take(1) =~= "p"@);
        if w.len() >= 4 {
            assert(w.len() <= 3);
        }
    }
}

/// A word that ends with a digit is no function's name.
#[verifier::spinoff_prover]
proof fn lemma_no_name(w: Text)
    requires
        w.len() > 0,
        is_digit(w.last()),
    ensures
        w != "count"@ && w != "c"@ && w != "dc"@ && w != "distinct_count"@ && w != "estdc"@,
        w != "sum"@ && w != "avg"@ && w != "mean"@ && w != "sumsq"@ && w != "min"@ && w != "max"@,
        w != "range"@ && w != "stdev"@ && w != "stdevp"@ && w != "var"@ && w != "varp"@,
        w != "median"@ && w != "values"@ && w != "list"@ && w != "first"@ && w != "last"@,
        w != "earliest"@ && w != "latest"@ && w != "earliest_time"@ && w != "latest_time"@,
{
    macro_rules! ends {
        ($($name:literal)*) => { verus_proof_expr! {{ $(
            reveal_strlit($name);
            assert(!is_digit($name@.last()));
        )* }} };
    }
    ends!["count" "c" "dc" "distinct_count" "estdc" "sum" "avg" "mean" "sumsq" "min" "max" "range" "stdev" "stdevp" "var" "varp" "median" "values" "list" "first" "last" "earliest" "latest" "earliest_time" "latest_time"];
}

} // verus!

/// The number from 1 to 99 that what is left of a word writes.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        match small(of@.skip(from as int)) {
            Some(n) => r matches Some(k) && k == n,
            None => r is None,
        },
)]
fn small_from(of: &[char], from: usize) -> Option<u8> {
    let many = of.len() - from;
    if many != 1 && many != 2 {
        return None;
    }
    let first = digit(of[from])?;
    if first == 0 {
        return None;
    }
    if many == 1 {
        return Some(first);
    }
    let second = digit(of[from + 1])?;
    Some(10 * first + second)
}

/// The number that a digit is.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => '0' <= c <= '9' && n == c as int - 48,
            None => !('0' <= c <= '9'),
        },
)]
const fn digit(c: char) -> Option<u8> {
    Some(match c {
        '0' => 0,
        '1' => 1,
        '2' => 2,
        '3' => 3,
        '4' => 4,
        '5' => 5,
        '6' => 6,
        '7' => 7,
        '8' => 8,
        '9' => 9,
        _ => return None,
    })
}

/// How many percent a word asks for.
#[verus_spec(r =>
    ensures
        match percents(name@) {
            Some(n) => r matches Some(k) && k == n,
            None => r is None,
        },
        r matches Some(n) ==> 0 < n < 100 && function(name@) == Some(Function::Percentile(real_value(n as int, 1))),
)]
pub(super) fn percents_of(name: &str) -> Option<u8> {
    let of = characters(name);
    proof! {
        if percents(name@) is Some {
            lemma_percents(name@);
        }
    }
    let many = of.len();
    if many > 4 && of[0] == 'p' && of[1] == 'e' && of[2] == 'r' && of[3] == 'c' {
        small_from(&of, 4)
    } else if many > 1 && of[0] == 'p' {
        small_from(&of, 1)
    } else {
        None
    }
}
