//! Roots, logarithms and angles: the double nearest to the exact value.
//!
//! Verus: out of scope (rule 1): tests.

use opentide_mir::{Environment, Function, Value, call, same_key, to_json};

/// Numbers that look random and are the same in each run.
struct Numbers(u64);

impl Numbers {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
}

/// What a function gives for its arguments.
fn made(f: &Function, args: Vec<Value>) -> Value {
    let nothing = Environment {
        references: Vec::new(),
        boxes: Vec::new(),
        open: Vec::new(),
        pick: None,
        exact: false,
        budget: None,
    };
    call(&nothing, f, &args, false, None).unwrap_or_else(|_| panic!("no answer"))
}

fn real(of: f64) -> Value {
    Value::Real(of.to_bits())
}

fn root(of: Value) -> Value {
    made(&Function::Sqrt, vec![of])
}

/// The processor's own root is the nearest double too, as IEEE 754 asks.
#[test]
fn a_root_is_the_processors() {
    let mut numbers = Numbers(0x9e37_79b9_7f4a_7c15);
    let mut last = 1.0_f64;
    let edges = [0.0, 5e-324, 2.225_073_858_507_201e-308, 1.0, 2.0, f64::MAX];
    let random = (0..600).map(|_| {
        let bits = numbers.next();
        let of = f64::from_bits(match bits % 4 {
            // A few units beside a square, where a root is near a double or half way.
            0 => (last * last).to_bits().wrapping_add(bits >> 62),
            1 => bits & 0x001f_ffff_ffff_ffff,
            _ => bits & 0x7fff_ffff_ffff_ffff,
        });
        last = f64::from_bits(0x3ff0_0000_0000_0000 | (bits >> 12));
        of
    });
    for of in edges.into_iter().chain(random).filter(|of| of.is_finite()) {
        let got = root(real(of));
        assert!(
            same_key(&got, &real(of.sqrt())),
            "the root of {of:e}: {}",
            to_json(&got)
        );
    }
}

/// An `int` counts with its exact value, which no double may hold.
#[test]
fn a_root_of_a_whole_number_reads_all_its_digits() {
    for (of, want) in [
        (9, 3.0),
        (0, 0.0),
        (3_037_000_499 * 3_037_000_499, 3_037_000_499.0),
        // Rounded to a double first, this is 2^53, and its root another one.
        (i64::MAX, 3_037_000_499.976_05),
        // Rounded to a double first, each has the root below.
        (6_861_527_739_745_644_172, 2_619_451_801.378_609_7),
        (5_083_125_577_338_929_826, 2_254_578_802.645_613_7),
    ] {
        let got = root(Value::Int(of));
        assert!(
            same_key(&got, &real(want)),
            "the root of {of}: {}",
            to_json(&got)
        );
    }
}

#[test]
fn a_root_below_zero_is_missing() {
    for of in [Value::Int(-1), real(-5e-324), Value::Missing] {
        assert!(matches!(root(of), Value::Missing));
    }
    assert!(same_key(&root(real(-0.0)), &real(0.0)));
}
