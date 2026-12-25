//! Arithmetic, against the processor's own and by hand.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{
    Bits, Operation, Value, absolute, arithmetic, bin, bits, ceil, divide, floor, list_sum, modulo,
    power, round, same_key,
};
use opentide_semantics::words::{Half, Quotient, Whole};

const SECOND: i64 = 1_000_000_000;

/// Numbers that look random and are the same in each run.
struct Numbers(u64);

impl Numbers {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// A double of any size, or one near another.
    fn double(&mut self, near: f64) -> f64 {
        let bits = self.next();
        let made = f64::from_bits(match bits % 8 {
            0 => near.to_bits() ^ (bits >> 60),
            1 => bits & 0x801f_ffff_ffff_ffff,
            2 => (bits % 2000).cast_signed().unsigned_abs(),
            3 => (near.to_bits() & 0xfff0_0000_0000_0000) | (bits >> 12),
            _ => bits,
        });
        if made.is_finite() { made } else { 0.5 }
    }
}

fn real(of: f64) -> Value {
    Value::Real(of.to_bits())
}

fn same(a: &Value, b: f64) -> bool {
    match a {
        Value::Missing => !b.is_finite(),
        _ => b.is_finite() && same_key(a, &real(b)),
    }
}

fn as_the_processor(seed: u64) {
    let mut numbers = Numbers(seed);
    let mut last = 1.0;
    for _ in 0..1000 {
        let a = numbers.double(last);
        let b = numbers.double(a);
        last = b;
        let (x, y) = (real(a), real(b));
        assert!(
            same(&arithmetic(Operation::Add, &x, &y), a + b),
            "{a:e} + {b:e}"
        );
        assert!(
            same(&arithmetic(Operation::Subtract, &x, &y), a - b),
            "{a:e} - {b:e}"
        );
        assert!(
            same(&arithmetic(Operation::Multiply, &x, &y), a * b),
            "{a:e} * {b:e}"
        );
        assert!(
            same(&divide(&x, &y, Quotient::Real), a / b),
            "{a:e} / {b:e}"
        );
    }
}

#[test]
fn doubles_give_what_the_processor_gives() {
    std::thread::scope(|all| {
        for seed in [1, 0x1234_5678_9abc_def1, 77, 0xffff_0000_ffff] {
            all.spawn(move || as_the_processor(seed));
        }
    });
}

#[test]
#[expect(
    clippy::cast_precision_loss,
    reason = "the nearest double is what is asked for"
)]
fn a_whole_number_as_a_double_is_what_the_processor_gives() {
    let mut numbers = Numbers(77);
    for i in 0..4000 {
        let n = numbers.next().cast_signed() >> (i % 60);
        let sum = arithmetic(Operation::Add, &Value::Int(n), &real(0.0));
        assert!(same(&sum, n as f64), "{n}");
    }
}

fn whole(of: &Value) -> Option<(char, i64)> {
    match of {
        Value::Int(n) => Some(('i', *n)),
        Value::Time(n) => Some(('t', *n)),
        Value::Duration(n) => Some(('d', *n)),
        _ => None,
    }
}

#[test]
fn whole_numbers_that_do_not_fit_are_missing() {
    let of = |op, a, b| whole(&arithmetic(op, &Value::Int(a), &Value::Int(b)));
    assert_eq!(of(Operation::Add, i64::MAX, 1), None);
    assert_eq!(of(Operation::Add, i64::MAX, -1), Some(('i', i64::MAX - 1)));
    assert_eq!(of(Operation::Subtract, i64::MIN, 1), None);
    assert_eq!(of(Operation::Multiply, i64::MIN, -1), None);
    assert_eq!(of(Operation::Multiply, i64::MIN, 1), Some(('i', i64::MIN)));
}

#[test]
fn times_and_durations_give_their_own_kinds() {
    let (at, long) = (|n| Value::Time(n * SECOND), |n| Value::Duration(n * SECOND));
    let (add, less, by) = (Operation::Add, Operation::Subtract, Operation::Multiply);
    let is = |op, a, b| whole(&arithmetic(op, &a, &b));
    assert_eq!(is(less, at(5), at(2)), Some(('d', 3 * SECOND)));
    assert_eq!(is(add, at(5), at(2)), None);
    assert_eq!(is(add, at(5), long(2)), Some(('t', 7 * SECOND)));
    assert_eq!(is(add, long(2), at(5)), Some(('t', 7 * SECOND)));
    assert_eq!(is(less, long(2), at(5)), None);
    assert_eq!(is(less, long(2), long(5)), Some(('d', -3 * SECOND)));
    assert_eq!(is(by, long(2), Value::Int(3)), Some(('d', 6 * SECOND)));
    assert_eq!(is(by, real(0.5), long(3)), Some(('d', 1_500_000_000)));
    assert_eq!(is(by, Value::Duration(-1), real(0.5)), Some(('d', 0)));
    assert_eq!(is(by, Value::Duration(-3), real(0.5)), Some(('d', -2)));
    assert_eq!(is(by, long(2), long(2)), None);
    assert_eq!(is(add, long(2), Value::Int(1)), None);
}

#[test]
fn a_quotient_is_rounded_as_asked() {
    let is = |a, b, how| whole(&divide(&Value::Int(a), &Value::Int(b), how));
    assert_eq!(is(-7, 2, Quotient::Floor), Some(('i', -4)));
    assert_eq!(is(-7, 2, Quotient::Truncate), Some(('i', -3)));
    assert_eq!(is(7, -2, Quotient::Floor), Some(('i', -4)));
    assert_eq!(is(-8, 2, Quotient::Floor), Some(('i', -4)));
    assert_eq!(is(1, 0, Quotient::Floor), None);
    assert_eq!(is(i64::MIN, 1, Quotient::Floor), Some(('i', i64::MIN)));
    assert_eq!(is(i64::MIN, -1, Quotient::Truncate), None);
    assert!(same(
        &divide(&Value::Int(1), &Value::Int(3), Quotient::Real),
        1.0 / 3.0
    ));
    let text = Value::Str("7".to_owned());
    assert!(same(&divide(&text, &Value::Int(2), Quotient::Real), 3.5));
    let long = |n| Value::Duration(n);
    assert_eq!(
        whole(&divide(&long(7), &Value::Int(2), Quotient::Real)),
        Some(('d', 4))
    );
    assert_eq!(
        whole(&divide(&long(7), &long(2), Quotient::Floor)),
        Some(('i', 3))
    );
    assert!(same(&divide(&long(7), &long(2), Quotient::Real), 3.5));
    assert_eq!(
        whole(&divide(&Value::Int(7), &long(2), Quotient::Floor)),
        None
    );
}

#[test]
fn a_remainder_is_what_the_processor_gives() {
    let mut numbers = Numbers(0xdead_beef);
    let mut last = 1.0;
    for _ in 0..1500 {
        let a = numbers.double(last);
        let b = numbers.double(a);
        last = b;
        if b == 0.0 {
            continue;
        }
        // The processor's remainder is exact, and the one towards zero.
        let left = modulo(&real(a), &real(b), Whole::Truncate);
        assert!(same(&left, a % b), "{a:e} % {b:e}");
    }
    let is = |a, b, how| whole(&modulo(&Value::Int(a), &Value::Int(b), how));
    assert_eq!(is(-7, 2, Whole::Floor), Some(('i', 1)));
    assert_eq!(is(-7, 2, Whole::Truncate), Some(('i', -1)));
    assert_eq!(is(7, -2, Whole::Floor), Some(('i', -1)));
    assert_eq!(is(i64::MIN, -1, Whole::Floor), Some(('i', 0)));
    assert_eq!(is(1, 0, Whole::Floor), None);
}

#[test]
fn a_number_is_rounded_from_its_exact_value() {
    let is = |v, digits, to, half| same(&round(&real(v), half, digits), to);
    assert!(is(1.115, 2, 1.11, Half::Away));
    assert!(is(2.5, 0, 3.0, Half::Away));
    assert!(is(2.5, 0, 2.0, Half::Even));
    assert!(is(3.5, 0, 4.0, Half::Even));
    assert!(is(-2.5, 0, -3.0, Half::Away));
    assert!(is(-2.5, 0, -2.0, Half::Up));
    assert!(is(0.125, 2, 0.12, Half::Even));
    assert!(is(0.1, i64::MAX, 0.1, Half::Even));
    assert!(is(5e-324, 1073, 5e-324, Half::Even));
    assert!(is(5e-324, 323, 0.0, Half::Even));
    assert!(is(1250.0, -2, 1200.0, Half::Even));
    assert!(is(1.0e300, i64::MIN, 0.0, Half::Up));
    assert!(matches!(round(&real(1.0e300), Half::Up, 0), Value::Missing));
    // The processor prints a double rounded from its exact value, half to even.
    let mut numbers = Numbers(99);
    for i in 0..300 {
        let v = numbers.double(1.0);
        let digits = i % 20 + 1;
        let printed: f64 = format!("{v:.*}", usize::try_from(digits).unwrap())
            .parse()
            .unwrap();
        assert!(is(v, digits, printed, Half::Even), "{v:e} to {digits}");
    }
}

#[test]
fn whole_numbers_around_a_value() {
    assert_eq!(whole(&floor(&real(-1.5))), Some(('i', -2)));
    assert_eq!(whole(&ceil(&real(-1.5))), Some(('i', -1)));
    assert_eq!(whole(&ceil(&Value::Str("1.5".to_owned()))), Some(('i', 2)));
    assert_eq!(whole(&floor(&real(1e19))), None);
    assert_eq!(whole(&absolute(&Value::Int(i64::MIN))), None);
    assert_eq!(whole(&absolute(&Value::Duration(-5))), Some(('d', 5)));
    assert!(same(&absolute(&real(-0.5)), 0.5));
    let raised = |a, b| power(&Value::Int(a), &Value::Int(b)).map(|v| whole(&v));
    assert_eq!(raised(2, 62), Some(Some(('i', 1 << 62))));
    assert_eq!(raised(2, 63), Some(None));
    assert_eq!(raised(-2, 63), Some(Some(('i', i64::MIN))));
    assert_eq!(raised(-1, i64::MAX), Some(Some(('i', -1))));
    assert_eq!(raised(0, 0), Some(Some(('i', 1))));
    assert_eq!(raised(2, -1), None);
}

#[test]
fn a_bin_starts_at_its_origin() {
    let is = |v, w, o| whole(&bin(&Value::Int(v), &Value::Int(w), &Value::Int(o)));
    assert_eq!(is(-1, 5, 0), Some(('i', -5)));
    assert_eq!(is(12, 5, 3), Some(('i', 8)));
    assert_eq!(is(12, 0, 3), None);
    assert_eq!(is(i64::MIN, 3, 0), None);
    let (at, long) = (|n| Value::Time(n), |n| Value::Duration(n));
    assert_eq!(whole(&bin(&at(65), &long(60), &at(0))), Some(('t', 60)));
    assert_eq!(whole(&bin(&at(65), &long(60), &long(0))), None);
    assert!(same(&bin(&real(0.7), &real(0.25), &Value::Int(0)), 0.5));
    assert!(same(&bin(&real(-0.1), &real(0.25), &Value::Int(0)), -0.25));
    assert!(same(&bin(&real(1e300), &real(1e300), &real(0.0)), 1e300));
}

#[test]
fn bits_are_of_whole_numbers() {
    let is = |op, a: &Value, b| whole(&bits(op, a, &Value::Int(b)));
    assert_eq!(is(Bits::And, &real(6.0), 3), Some(('i', 2)));
    assert_eq!(is(Bits::Or, &Value::Str("6".to_owned()), 3), Some(('i', 7)));
    assert_eq!(is(Bits::Xor, &Value::Int(-1), 1), Some(('i', -2)));
    assert_eq!(is(Bits::And, &real(6.5), 3), None);
}

#[test]
fn a_sum_does_not_depend_on_its_order() {
    let of = |all: &[f64]| list_sum(&all.iter().map(|v| real(*v)).collect());
    assert!(same(&of(&[0.1, 0.2, 0.3]), 0.6));
    assert!(same(&of(&[1e16, 1.0, -1e16]), 1.0));
    assert!(same(&of(&[1e308, 1e308, -1e308]), 1e308));
    assert!(matches!(of(&[1e308, 1e308]), Value::Missing));
    let mut numbers = Numbers(4242);
    for _ in 0..200 {
        let mut all: Vec<f64> = (0..12).map(|_| numbers.double(1.0) / 16.0).collect();
        let one = of(&all);
        all.reverse();
        all.swap(2, 9);
        assert!(same_key(&one, &of(&all)));
    }
    let mixed = |all: Vec<Value>| whole(&list_sum(&all));
    assert_eq!(
        mixed(vec![Value::Int(i64::MAX), Value::Int(1), Value::Int(-1)]),
        Some(('i', i64::MAX))
    );
    assert_eq!(
        mixed(vec![Value::Duration(2), Value::Duration(3)]),
        Some(('d', 5))
    );
    assert_eq!(mixed(vec![Value::Time(2)]), None);
    assert_eq!(mixed(vec![Value::Int(2), Value::Duration(3)]), None);
    assert_eq!(
        mixed(vec![Value::Str("2".to_owned()), Value::Int(3)]),
        Some(('i', 5))
    );
    assert_eq!(mixed(vec![]), None);
}

/// A sum is rounded once, whether 128 bits hold it or not.
#[test]
#[expect(
    clippy::cast_precision_loss,
    reason = "the cast rounds as the sum is to"
)]
fn a_sum_of_doubles_is_rounded_once() {
    let mut numbers = Numbers(5);
    for _ in 0..200 {
        // Whole multiples of 2^-20: the exact sum fits 128 bits.
        let units: Vec<i64> = (0..50)
            .map(|_| numbers.next().cast_signed() >> 11)
            .collect();
        let all: Vec<Value> = units
            .iter()
            .map(|n| real(*n as f64 / 1_048_576.0))
            .collect();
        let exact: i128 = units.iter().map(|n| i128::from(*n)).sum();
        let is = exact as f64 / 1_048_576.0;
        assert!(same(&list_sum(&all), is), "{is:e}");
        // Two that cancel and are far from the others change nothing.
        let mut far = all;
        far.push(real(1e300));
        far.push(real(-1e300));
        assert!(same(&list_sum(&far), is), "{is:e} with far ones");
    }
}
