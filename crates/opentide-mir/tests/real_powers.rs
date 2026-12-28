//! `exp`, `log` and `pow`: the double nearest to the exact value.
//!
//! Each expected value was worked out apart from this crate, with decimals of
//! 150 digits or with exact fractions.
//!
//! Verus: out of scope (rule 1): tests.

#![expect(
    clippy::too_many_lines,
    clippy::large_stack_arrays,
    reason = "each test is one table"
)]

use opentide_mir::{Ended, Environment, Function, Lacks, Value, call, same_key, to_json};

/// What a function gives for its arguments.
fn answer(f: &Function, args: &Vec<Value>) -> Result<Value, Ended> {
    let nothing = Environment {
        references: Vec::new(),
        boxes: Vec::new(),
        open: Vec::new(),
        pick: None,
        exact: false,
        budget: None,
    };
    call(&nothing, f, args, false, None)
}

fn real(of: f64) -> Value {
    Value::Real(of.to_bits())
}

/// A name, a function, its arguments, and the bits of the answer; `None` when
/// the answer is missing.
type Row = (&'static str, Function, Vec<Value>, Option<u64>);

/// Runs every row and then names all that are wrong.
fn check(rows: &[Row]) {
    let mut wrong = Vec::new();
    for (name, f, args, bits) in rows {
        let want = bits.map_or(Value::Missing, Value::Real);
        match answer(f, args) {
            Ok(got) if same_key(&got, &want) => {}
            Ok(got) => wrong.push(format!(
                "{name}: got {}, not {}",
                to_json(&got),
                to_json(&want)
            )),
            Err(_) => wrong.push(format!("{name}: no answer, not {}", to_json(&want))),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The ends of what `exp` can give: the greatest double, the least one, and 0.
#[test]
fn exp_at_the_edges() {
    check(&[
        (
            "zero",
            Function::Exp,
            vec![real(0.0)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "minus zero",
            Function::Exp,
            vec![real(-0.0)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "one",
            Function::Exp,
            vec![real(1.0)],
            Some(0x4005_bf0a_8b14_5769),
        ),
        (
            "minus one",
            Function::Exp,
            vec![real(-1.0)],
            Some(0x3fd7_8b56_362c_ef38),
        ),
        (
            "least double",
            Function::Exp,
            vec![real(f64::from_bits(1))],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "2^-53",
            Function::Exp,
            vec![real(2f64.powi(-53))],
            Some(0x3ff0_0000_0000_0001),
        ),
        (
            "-2^-53",
            Function::Exp,
            vec![real(-2f64.powi(-53))],
            Some(0x3fef_ffff_ffff_ffff),
        ),
        (
            "2^-54",
            Function::Exp,
            vec![real(2f64.powi(-54))],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "-2^-54",
            Function::Exp,
            vec![real(-2f64.powi(-54))],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "greatest finite",
            Function::Exp,
            vec![real(709.782_712_893_384)],
            Some(0x7fef_ffff_ffff_ff2a),
        ),
        (
            "next is too great",
            Function::Exp,
            vec![real(709.782_712_893_384_f64.next_up())],
            None,
        ),
        ("710", Function::Exp, vec![real(710.0)], None),
        (
            "below the far mark",
            Function::Exp,
            vec![real(1099.9)],
            None,
        ),
        ("at the far mark", Function::Exp, vec![real(1100.0)], None),
        ("1e300", Function::Exp, vec![real(1.0e+300)], None),
        (
            "greatest int",
            Function::Exp,
            vec![Value::Int(i64::MAX)],
            None,
        ),
        ("greatest double", Function::Exp, vec![real(f64::MAX)], None),
        (
            "last above 0",
            Function::Exp,
            vec![real(-745.133_219_101_941_1)],
            Some(0x0000_0000_0000_0001),
        ),
        (
            "first at 0",
            Function::Exp,
            vec![real(-745.133_219_101_941_2)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "-1099",
            Function::Exp,
            vec![real(-1099.0)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "-1100",
            Function::Exp,
            vec![real(-1100.0)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "-1e300",
            Function::Exp,
            vec![real(-1.0e+300)],
            Some(0x0000_0000_0000_0000),
        ),
    ]);
}

/// A whole number goes in with its exact value.
#[test]
fn exp_of_whole_numbers() {
    check(&[
        (
            "0",
            Function::Exp,
            vec![Value::Int(0)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "1",
            Function::Exp,
            vec![Value::Int(1)],
            Some(0x4005_bf0a_8b14_5769),
        ),
        (
            "-1",
            Function::Exp,
            vec![Value::Int(-1)],
            Some(0x3fd7_8b56_362c_ef38),
        ),
        (
            "2",
            Function::Exp,
            vec![Value::Int(2)],
            Some(0x401d_8e64_b8d4_ddae),
        ),
        (
            "709",
            Function::Exp,
            vec![Value::Int(709)],
            Some(0x7fdd_422d_2be5_dc9b),
        ),
        ("710", Function::Exp, vec![Value::Int(710)], None),
        (
            "-745",
            Function::Exp,
            vec![Value::Int(-745)],
            Some(0x0000_0000_0000_0001),
        ),
        (
            "-746",
            Function::Exp,
            vec![Value::Int(-746)],
            Some(0x0000_0000_0000_0000),
        ),
        ("1100", Function::Exp, vec![Value::Int(1_100)], None),
        (
            "-1100",
            Function::Exp,
            vec![Value::Int(-1_100)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "least int",
            Function::Exp,
            vec![Value::Int(i64::MIN)],
            Some(0x0000_0000_0000_0000),
        ),
    ]);
}

/// The logarithm to the base e, close to 1 and at the ends of the doubles.
#[test]
fn ln_at_the_edges() {
    check(&[
        (
            "one",
            Function::Log { base: None },
            vec![real(1.0)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "whole one",
            Function::Log { base: None },
            vec![Value::Int(1)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "half",
            Function::Log { base: None },
            vec![real(0.5)],
            Some(0xbfe6_2e42_fefa_39ef),
        ),
        (
            "just above 1",
            Function::Log { base: None },
            vec![real(1.0 + f64::EPSILON)],
            Some(0x3caf_ffff_ffff_ffff),
        ),
        (
            "two steps below 1",
            Function::Log { base: None },
            vec![real(1.0 - f64::EPSILON)],
            Some(0xbcb0_0000_0000_0001),
        ),
        (
            "just below 1",
            Function::Log { base: None },
            vec![real(1.0_f64.next_down())],
            Some(0xbca0_0000_0000_0000),
        ),
        (
            "two",
            Function::Log { base: None },
            vec![real(2.0)],
            Some(0x3fe6_2e42_fefa_39ef),
        ),
        (
            "whole two",
            Function::Log { base: None },
            vec![Value::Int(2)],
            Some(0x3fe6_2e42_fefa_39ef),
        ),
        (
            "ten",
            Function::Log { base: None },
            vec![real(10.0)],
            Some(0x4002_6bb1_bbb5_5516),
        ),
        (
            "least double",
            Function::Log { base: None },
            vec![real(f64::from_bits(1))],
            Some(0xc087_4385_446d_71c3),
        ),
        (
            "greatest double",
            Function::Log { base: None },
            vec![real(f64::MAX)],
            Some(0x4086_2e42_fefa_39ef),
        ),
        (
            "greatest int",
            Function::Log { base: None },
            vec![Value::Int(i64::MAX)],
            Some(0x4045_d589_f2fe_5107),
        ),
        (
            "2^53 + 1",
            Function::Log { base: None },
            vec![Value::Int(9_007_199_254_740_993)],
            Some(0x4042_5e4f_7b27_37fa),
        ),
    ]);
}

/// There is no logarithm of 0 or of less.
#[test]
fn ln_of_nothing_above_0_is_missing() {
    check(&[
        ("zero", Function::Log { base: None }, vec![real(0.0)], None),
        (
            "minus zero",
            Function::Log { base: None },
            vec![real(-0.0)],
            None,
        ),
        (
            "whole zero",
            Function::Log { base: None },
            vec![Value::Int(0)],
            None,
        ),
        (
            "minus one",
            Function::Log { base: None },
            vec![real(-1.0)],
            None,
        ),
        (
            "just below 0",
            Function::Log { base: None },
            vec![real(-f64::from_bits(1))],
            None,
        ),
        (
            "least int",
            Function::Log { base: None },
            vec![Value::Int(i64::MIN)],
            None,
        ),
    ]);
}

/// Answers that are exact.
#[test]
fn log_to_a_base_that_comes_out_even() {
    check(&[
        (
            "1000 to 10",
            Function::Log {
                base: Some(real(10.0)),
            },
            vec![real(1000.0)],
            Some(0x4008_0000_0000_0000),
        ),
        (
            "whole 1000 to 10",
            Function::Log {
                base: Some(Value::Int(10)),
            },
            vec![Value::Int(1_000)],
            Some(0x4008_0000_0000_0000),
        ),
        (
            "243 to 3",
            Function::Log {
                base: Some(Value::Int(3)),
            },
            vec![Value::Int(243)],
            Some(0x4014_0000_0000_0000),
        ),
        (
            "8 to a half",
            Function::Log {
                base: Some(real(0.5)),
            },
            vec![real(8.0)],
            Some(0xc008_0000_0000_0000),
        ),
        (
            "an eighth to 2",
            Function::Log {
                base: Some(real(2.0)),
            },
            vec![real(0.125)],
            Some(0xc008_0000_0000_0000),
        ),
        (
            "an eighth to a half",
            Function::Log {
                base: Some(real(0.5)),
            },
            vec![real(0.125)],
            Some(0x4008_0000_0000_0000),
        ),
        (
            "base itself",
            Function::Log {
                base: Some(real(7.5)),
            },
            vec![real(7.5)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "8 to 4",
            Function::Log {
                base: Some(Value::Int(4)),
            },
            vec![Value::Int(8)],
            Some(0x3ff8_0000_0000_0000),
        ),
        (
            "one to 10",
            Function::Log {
                base: Some(real(10.0)),
            },
            vec![real(1.0)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "one to a half",
            Function::Log {
                base: Some(real(0.5)),
            },
            vec![Value::Int(1)],
            Some(0x0000_0000_0000_0000),
        ),
    ]);
}

/// Each mix of a number and a base above and below 1.
#[test]
fn log_to_a_base_that_is_rounded() {
    check(&[
        (
            "above, above",
            Function::Log {
                base: Some(real(3.0)),
            },
            vec![real(7.0)],
            Some(0x3ffc_5703_af7e_48a6),
        ),
        (
            "below, above",
            Function::Log {
                base: Some(real(3.0)),
            },
            vec![real(0.3)],
            Some(0xbff1_88d1_df2a_6f83),
        ),
        (
            "above, below",
            Function::Log {
                base: Some(real(0.3)),
            },
            vec![real(7.0)],
            Some(0xbff9_dc1f_786c_49e1),
        ),
        (
            "below, below",
            Function::Log {
                base: Some(real(0.7)),
            },
            vec![real(0.3)],
            Some(0x400b_011e_718b_c8ac),
        ),
        (
            "whole numbers",
            Function::Log {
                base: Some(Value::Int(3)),
            },
            vec![Value::Int(7)],
            Some(0x3ffc_5703_af7e_48a6),
        ),
        (
            "greatest int to 10",
            Function::Log {
                base: Some(Value::Int(10)),
            },
            vec![Value::Int(i64::MAX)],
            Some(0x4032_f703_035c_fc17),
        ),
        (
            "least double to 2^53+1",
            Function::Log {
                base: Some(Value::Int(9_007_199_254_740_993)),
            },
            vec![real(f64::from_bits(1))],
            Some(0xc034_439f_656f_1827),
        ),
    ]);
}

/// A base next to 1 makes the answer very great.
#[test]
fn log_to_a_base_beside_1() {
    check(&[
        (
            "2, base above",
            Function::Log {
                base: Some(real(1.0 + f64::EPSILON)),
            },
            vec![real(2.0)],
            Some(0x4326_2e42_fefa_39f0),
        ),
        (
            "2, base below",
            Function::Log {
                base: Some(real(1.0_f64.next_down())),
            },
            vec![real(2.0)],
            Some(0xc336_2e42_fefa_39ef),
        ),
        (
            "greatest, base above",
            Function::Log {
                base: Some(real(1.0 + f64::EPSILON)),
            },
            vec![real(f64::MAX)],
            Some(0x43c6_2e42_fefa_39f0),
        ),
        (
            "greatest, base below",
            Function::Log {
                base: Some(real(1.0_f64.next_down())),
            },
            vec![real(f64::MAX)],
            Some(0xc3d6_2e42_fefa_39ef),
        ),
        (
            "least, base above",
            Function::Log {
                base: Some(real(1.0 + f64::EPSILON)),
            },
            vec![real(f64::from_bits(1))],
            Some(0xc3c7_4385_446d_71c4),
        ),
        (
            "least, base below",
            Function::Log {
                base: Some(real(1.0_f64.next_down())),
            },
            vec![real(f64::from_bits(1))],
            Some(0x43d7_4385_446d_71c3),
        ),
        (
            "both beside 1",
            Function::Log {
                base: Some(real(1.0_f64.next_down())),
            },
            vec![real(1.0 + f64::EPSILON)],
            Some(0xbfff_ffff_ffff_ffff),
        ),
        (
            "both above 1",
            Function::Log {
                base: Some(real(1.0 + f64::EPSILON)),
            },
            vec![real(1.0 + 2.0 * f64::EPSILON)],
            Some(0x3fff_ffff_ffff_ffff),
        ),
        (
            "one, base beside",
            Function::Log {
                base: Some(real(1.0 + f64::EPSILON)),
            },
            vec![real(1.0)],
            Some(0x0000_0000_0000_0000),
        ),
    ]);
}

/// There is no logarithm of 0 or of less, to any base.
#[test]
fn log_to_a_base_of_nothing_above_0_is_missing() {
    check(&[
        (
            "zero",
            Function::Log {
                base: Some(real(10.0)),
            },
            vec![real(0.0)],
            None,
        ),
        (
            "minus zero",
            Function::Log {
                base: Some(real(0.5)),
            },
            vec![real(-0.0)],
            None,
        ),
        (
            "whole zero",
            Function::Log {
                base: Some(Value::Int(2)),
            },
            vec![Value::Int(0)],
            None,
        ),
        (
            "minus one",
            Function::Log {
                base: Some(Value::Int(10)),
            },
            vec![Value::Int(-1)],
            None,
        ),
        (
            "just below 0",
            Function::Log {
                base: Some(real(0.5)),
            },
            vec![real(-f64::from_bits(1))],
            None,
        ),
    ]);
}

/// 0, 1 and the exponent 0.
#[test]
fn pow_of_0_and_1() {
    check(&[
        (
            "0^0",
            Function::Pow,
            vec![real(0.0), real(0.0)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "-0^0",
            Function::Pow,
            vec![real(-0.0), Value::Int(0)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "0^2.5",
            Function::Pow,
            vec![real(0.0), real(2.5)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "-0^3",
            Function::Pow,
            vec![real(-0.0), real(3.0)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "0^whole 2",
            Function::Pow,
            vec![real(0.0), Value::Int(2)],
            Some(0x0000_0000_0000_0000),
        ),
        ("0^-1", Function::Pow, vec![real(0.0), Value::Int(-1)], None),
        (
            "whole 0^-0.5",
            Function::Pow,
            vec![Value::Int(0), real(-0.5)],
            None,
        ),
        (
            "1^2.5",
            Function::Pow,
            vec![real(1.0), real(2.5)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "1^1e300",
            Function::Pow,
            vec![real(1.0), real(1.0e+300)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "1^-1e300",
            Function::Pow,
            vec![Value::Int(1), real(-1.0e+300)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "7^0",
            Function::Pow,
            vec![real(7.0), Value::Int(0)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "-7^0",
            Function::Pow,
            vec![real(-7.0), real(0.0)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "greatest^-0",
            Function::Pow,
            vec![real(f64::MAX), real(-0.0)],
            Some(0x3ff0_0000_0000_0000),
        ),
    ]);
}

/// Answers that a double holds, or that lie half way between two. Half way goes to
/// the even one. The roots here are exact, so their answers are worked out as fractions.
#[test]
fn pow_that_is_exact_or_half_way() {
    check(&[
        (
            "3^34",
            Function::Pow,
            vec![real(3.0), Value::Int(34)],
            Some(0x434d_9fe7_7988_1944),
        ),
        (
            "9^17",
            Function::Pow,
            vec![real(9.0), real(17.0)],
            Some(0x434d_9fe7_7988_1944),
        ),
        (
            "81^8.5",
            Function::Pow,
            vec![real(81.0), real(8.5)],
            Some(0x434d_9fe7_7988_1944),
        ),
        (
            "3^-0 + 34",
            Function::Pow,
            vec![Value::Int(3), real(34.0)],
            Some(0x434d_9fe7_7988_1944),
        ),
        (
            "5^23",
            Function::Pow,
            vec![real(5.0), Value::Int(23)],
            Some(0x4345_2d02_c7e1_4af6),
        ),
        (
            "25^11.5",
            Function::Pow,
            vec![real(25.0), real(11.5)],
            Some(0x4345_2d02_c7e1_4af6),
        ),
        (
            "625^5.75",
            Function::Pow,
            vec![real(625.0), real(5.75)],
            Some(0x4345_2d02_c7e1_4af6),
        ),
        (
            "2^-1075",
            Function::Pow,
            vec![real(2.0), Value::Int(-1_075)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "4^-537.5",
            Function::Pow,
            vec![real(4.0), real(-537.5)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "2^-1074",
            Function::Pow,
            vec![real(2.0), Value::Int(-1_074)],
            Some(0x0000_0000_0000_0001),
        ),
        (
            "half^1074",
            Function::Pow,
            vec![real(0.5), Value::Int(1_074)],
            Some(0x0000_0000_0000_0001),
        ),
        (
            "(3 * 2^-215)^5",
            Function::Pow,
            vec![real(3.0 * 2f64.powi(-215)), Value::Int(5)],
            Some(0x0000_0000_0000_007a),
        ),
        (
            "(9 * 2^-430)^2.5",
            Function::Pow,
            vec![real(9.0 * 2f64.powi(-430)), real(2.5)],
            Some(0x0000_0000_0000_007a),
        ),
        (
            "2^1023",
            Function::Pow,
            vec![real(2.0), Value::Int(1_023)],
            Some(0x7fe0_0000_0000_0000),
        ),
        (
            "2^1024",
            Function::Pow,
            vec![real(2.0), Value::Int(1_024)],
            None,
        ),
        (
            "2^-1",
            Function::Pow,
            vec![Value::Int(2), Value::Int(-1)],
            Some(0x3fe0_0000_0000_0000),
        ),
        (
            "2^-1 real",
            Function::Pow,
            vec![real(2.0), real(-1.0)],
            Some(0x3fe0_0000_0000_0000),
        ),
        (
            "4^0.5",
            Function::Pow,
            vec![real(4.0), real(0.5)],
            Some(0x4000_0000_0000_0000),
        ),
        (
            "16^0.25",
            Function::Pow,
            vec![Value::Int(16), real(0.25)],
            Some(0x4000_0000_0000_0000),
        ),
        (
            "2.25^0.5",
            Function::Pow,
            vec![real(2.25), real(0.5)],
            Some(0x3ff8_0000_0000_0000),
        ),
        (
            "0.25^-0.5",
            Function::Pow,
            vec![real(0.25), real(-0.5)],
            Some(0x4000_0000_0000_0000),
        ),
        (
            "least^-1",
            Function::Pow,
            vec![real(f64::from_bits(1)), Value::Int(-1)],
            None,
        ),
        (
            "greatest^-1",
            Function::Pow,
            vec![real(f64::MAX), Value::Int(-1)],
            Some(0x0004_0000_0000_0000),
        ),
    ]);
}

/// Roots that do not come out even, and powers too long to write out.
#[test]
fn pow_that_is_rounded() {
    check(&[
        (
            "2^0.5",
            Function::Pow,
            vec![real(2.0), real(0.5)],
            Some(0x3ff6_a09e_667f_3bcd),
        ),
        (
            "0.5^0.5",
            Function::Pow,
            vec![real(0.5), real(0.5)],
            Some(0x3fe6_a09e_667f_3bcd),
        ),
        (
            "2^-0.5",
            Function::Pow,
            vec![Value::Int(2), real(-0.5)],
            Some(0x3fe6_a09e_667f_3bcd),
        ),
        (
            "4^0.25",
            Function::Pow,
            vec![real(4.0), real(0.25)],
            Some(0x3ff6_a09e_667f_3bcd),
        ),
        (
            "10^0.1",
            Function::Pow,
            vec![real(10.0), real(0.1)],
            Some(0x3ff4_248e_f8fc_2604),
        ),
        (
            "1.1^100",
            Function::Pow,
            vec![real(1.1), Value::Int(100)],
            Some(0x40ca_ea4e_6126_bb95),
        ),
        (
            "0.9^-37",
            Function::Pow,
            vec![real(0.9), Value::Int(-37)],
            Some(0x4048_a904_f409_272b),
        ),
        (
            "(2^53+1)^1.5",
            Function::Pow,
            vec![Value::Int(9_007_199_254_740_993), real(1.5)],
            Some(0x44e6_a09e_667f_3bce),
        ),
        (
            "greatest int^0.5",
            Function::Pow,
            vec![Value::Int(i64::MAX), real(0.5)],
            Some(0x41e6_a09e_667f_3bcd),
        ),
        (
            "greatest int^-2",
            Function::Pow,
            vec![Value::Int(i64::MAX), Value::Int(-2)],
            Some(0x3810_0000_0000_0000),
        ),
        (
            "1.0001^5000",
            Function::Pow,
            vec![real(1.0001), Value::Int(5_000)],
            Some(0x3ffa_60fe_569c_a9d3),
        ),
        (
            "1.0001^-5000",
            Function::Pow,
            vec![real(1.0001), real(-5000.0)],
            Some(0x3fe3_68d2_c8b6_30f4),
        ),
        (
            "0.999^2301",
            Function::Pow,
            vec![real(0.999), Value::Int(2_301)],
            Some(0x3fb9_9c71_989e_efa0),
        ),
        (
            "2^2301",
            Function::Pow,
            vec![real(2.0), Value::Int(2_301)],
            None,
        ),
        (
            "2^-2301",
            Function::Pow,
            vec![real(2.0), Value::Int(-2_301)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "e^710",
            Function::Pow,
            vec![real(std::f64::consts::E), real(710.0)],
            None,
        ),
        (
            "10^308.3",
            Function::Pow,
            vec![real(10.0), real(308.3)],
            None,
        ),
        (
            "10^-323.5",
            Function::Pow,
            vec![real(10.0), real(-323.5)],
            Some(0x0000_0000_0000_0001),
        ),
    ]);
}

/// A number below 0 takes whole exponents only. A result of 0 has no sign.
#[test]
fn pow_of_a_number_below_0() {
    check(&[
        (
            "(-2)^2",
            Function::Pow,
            vec![real(-2.0), real(2.0)],
            Some(0x4010_0000_0000_0000),
        ),
        (
            "(-2)^3",
            Function::Pow,
            vec![Value::Int(-2), real(3.0)],
            Some(0xc020_0000_0000_0000),
        ),
        (
            "(-2)^-3",
            Function::Pow,
            vec![Value::Int(-2), Value::Int(-3)],
            Some(0xbfc0_0000_0000_0000),
        ),
        (
            "(-2.5)^3",
            Function::Pow,
            vec![real(-2.5), Value::Int(3)],
            Some(0xc02f_4000_0000_0000),
        ),
        ("(-2)^0.5", Function::Pow, vec![real(-2.0), real(0.5)], None),
        (
            "(-8)^third",
            Function::Pow,
            vec![real(-8.0), real(0.333_333_333_333_333_3)],
            None,
        ),
        (
            "(-1)^-2.5",
            Function::Pow,
            vec![Value::Int(-1), real(-2.5)],
            None,
        ),
        (
            "(-3)^34",
            Function::Pow,
            vec![real(-3.0), Value::Int(34)],
            Some(0x434d_9fe7_7988_1944),
        ),
        (
            "(-5)^23",
            Function::Pow,
            vec![real(-5.0), Value::Int(23)],
            Some(0xc345_2d02_c7e1_4af6),
        ),
        (
            "(-2)^-1073",
            Function::Pow,
            vec![real(-2.0), Value::Int(-1_073)],
            Some(0x8000_0000_0000_0002),
        ),
        (
            "(-2)^-1074",
            Function::Pow,
            vec![real(-2.0), Value::Int(-1_074)],
            Some(0x0000_0000_0000_0001),
        ),
        (
            "(-2)^-1075",
            Function::Pow,
            vec![real(-2.0), Value::Int(-1_075)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "(-2)^1025",
            Function::Pow,
            vec![real(-2.0), Value::Int(1_025)],
            None,
        ),
        (
            "(-1)^1e300",
            Function::Pow,
            vec![real(-1.0), real(1.0e+300)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "(-2)^1e300",
            Function::Pow,
            vec![real(-2.0), real(1.0e+300)],
            None,
        ),
        (
            "(-0.5)^1e300",
            Function::Pow,
            vec![real(-0.5), real(1.0e+300)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "(-1)^(2^53-1)",
            Function::Pow,
            vec![real(-1.0), Value::Int(9_007_199_254_740_991)],
            Some(0xbff0_0000_0000_0000),
        ),
        (
            "(-1.5)^-7",
            Function::Pow,
            vec![real(-1.5), Value::Int(-7)],
            Some(0xbfad_f756_80fe_b65f),
        ),
        (
            "(-1.0001)^5001",
            Function::Pow,
            vec![real(-1.0001), Value::Int(5_001)],
            Some(0xbffa_61ab_3707_bcfd),
        ),
        (
            "(-1.0001)^-5001",
            Function::Pow,
            vec![real(-1.0001), real(-5001.0)],
            Some(0xbfe3_6853_9849_6f62),
        ),
    ]);
}

/// Far past the greatest double, and far nearer to 0 than the least.
#[test]
fn pow_far_out() {
    check(&[
        (
            "just above 1, great",
            Function::Pow,
            vec![real(1.0 + f64::EPSILON), real(1.0e+300)],
            None,
        ),
        (
            "just above 1, great below 0",
            Function::Pow,
            vec![real(1.0 + f64::EPSILON), real(-1.0e+300)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "just below 1, great",
            Function::Pow,
            vec![real(1.0_f64.next_down()), real(1.0e+300)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "just below 1, great below 0",
            Function::Pow,
            vec![real(1.0_f64.next_down()), real(-1.0e+300)],
            None,
        ),
        (
            "greatest^greatest",
            Function::Pow,
            vec![real(f64::MAX), real(f64::MAX)],
            None,
        ),
        (
            "least^greatest",
            Function::Pow,
            vec![real(f64::from_bits(1)), real(f64::MAX)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "2^greatest int",
            Function::Pow,
            vec![real(2.0), Value::Int(i64::MAX)],
            None,
        ),
        (
            "2^least int",
            Function::Pow,
            vec![real(2.0), Value::Int(i64::MIN)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "2^least double",
            Function::Pow,
            vec![real(2.0), real(f64::from_bits(1))],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "greatest^-least",
            Function::Pow,
            vec![real(f64::MAX), real(-f64::from_bits(1))],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "just above 1, 2^52",
            Function::Pow,
            vec![real(1.0 + f64::EPSILON), real(2f64.powi(52))],
            Some(0x4005_bf0a_8b14_5769),
        ),
    ]);
}

/// Answers so near to half way between two doubles that the first try, with 72 bits,
/// cannot tell which is nearer. They were found by search.
#[test]
fn answers_that_take_a_second_try() {
    check(&[
        (
            "exp 1",
            Function::Exp,
            vec![real(0.937_500_000_523_676_5)],
            Some(0x4004_6dc0_4f7c_45d7),
        ),
        (
            "exp 2",
            Function::Exp,
            vec![real(0.937_500_002_220_265_2)],
            Some(0x4004_6dc0_5011_21f4),
        ),
        (
            "exp 3",
            Function::Exp,
            vec![real(0.937_500_002_446_929_9)],
            Some(0x4004_6dc0_5025_0534),
        ),
        (
            "pow 1",
            Function::Pow,
            vec![real(2.0), real(1.312_500_000_219_108)],
            Some(0x4003_dea6_4c1f_2a21),
        ),
        (
            "pow 2",
            Function::Pow,
            vec![real(2.0), real(1.312_500_002_309_380_7)],
            Some(0x4003_dea6_4c9a_cf81),
        ),
        // Beside 1 these take a third.
        (
            "log to a base 1",
            Function::Log {
                base: Some(Value::Real(0x3ff0_0000_0000_0004)),
            },
            vec![Value::Real(0x3fef_ffff_ffff_fffe)],
            Some(0xbfd0_0000_0000_0003),
        ),
        (
            "pow 3",
            Function::Pow,
            vec![
                Value::Real(0x3fef_ffff_ffff_fffd),
                Value::Real(0xbfd5_5555_5555_5554),
            ],
            Some(0x3ff0_0000_0000_0000),
        ),
    ]);
}

/// Numbers drawn at random, with their answers worked out apart from this crate.
#[test]
fn a_random_sweep() {
    check(&[
        (
            "exp 0, seed 1031",
            Function::Exp,
            vec![Value::Real(0xc077_d71d_1380_9df4)],
            Some(0x1d89_d81e_0c86_9241),
        ),
        (
            "exp 1, seed 1031",
            Function::Exp,
            vec![Value::Real(0xbfef_ffff_ffff_fcb1)],
            Some(0x3fd7_8b56_362c_f1a7),
        ),
        (
            "exp 2, seed 7",
            Function::Exp,
            vec![Value::Real(0xbfe8_b0ce_9718_a894)],
            Some(0x3fdd_9602_017c_9d6d),
        ),
        (
            "exp 3, seed 90210",
            Function::Exp,
            vec![Value::Real(0xbff0_0000_0000_0159)],
            Some(0x3fd7_8b56_362c_ed3c),
        ),
        (
            "exp 4, seed 1031",
            Function::Exp,
            vec![Value::Real(0xc07c_e59d_a784_1863)],
            Some(0x163f_4f2e_f354_ec92),
        ),
        (
            "exp 5, seed 7",
            Function::Exp,
            vec![Value::Int(708)],
            Some(0x7fc5_86f6_bf26_0cf1),
        ),
        (
            "exp 6, seed 90210",
            Function::Exp,
            vec![Value::Int(688)],
            Some(0x7df7_d249_40f5_e537),
        ),
        (
            "exp 7, seed 7",
            Function::Exp,
            vec![Value::Real(0x4080_ec89_77ab_0e0d)],
            Some(0x70c3_ebb8_56b7_8f2c),
        ),
        (
            "exp 8, seed 7",
            Function::Exp,
            vec![Value::Real(0x3ff0_0000_0095_8000)],
            Some(0x4005_bf0a_8bdf_8874),
        ),
        (
            "exp 9, seed 7",
            Function::Exp,
            vec![Value::Int(-260)],
            Some(0x287d_d7a4_6b8d_85d6),
        ),
        (
            "exp 10, seed 1031",
            Function::Exp,
            vec![Value::Real(0xbff2_b549_e917_923f)],
            Some(0x3fd3_e0d1_0cf0_c84c),
        ),
        (
            "exp 11, seed 90210",
            Function::Exp,
            vec![Value::Real(0x3fef_ffff_ffff_fcb8)],
            Some(0x4005_bf0a_8b14_552e),
        ),
        (
            "exp 12, seed 7",
            Function::Exp,
            vec![Value::Int(-29)],
            Some(0x3d51_e642_baeb_84a0),
        ),
        (
            "exp 13, seed 7",
            Function::Exp,
            vec![Value::Int(-724)],
            Some(0x0000_0000_2ce7_91f3),
        ),
        (
            "exp 14, seed 90210",
            Function::Exp,
            vec![Value::Real(0x18e9_8fb2_78e2_6291)],
            Some(0x3ff0_0000_0000_0000),
        ),
        (
            "exp 15, seed 7",
            Function::Exp,
            vec![Value::Int(-1_395_172_776_525_478_679)],
            Some(0x0000_0000_0000_0000),
        ),
        (
            "ln 0, seed 1031",
            Function::Log { base: None },
            vec![Value::Real(0x3ff0_4600_0000_0000)],
            Some(0x3f91_5a26_3de8_8b93),
        ),
        (
            "ln 1, seed 7",
            Function::Log { base: None },
            vec![Value::Real(0x3fef_ffff_f420_0000)],
            Some(0xbe57_c000_0468_2001),
        ),
        (
            "ln 2, seed 7",
            Function::Log { base: None },
            vec![Value::Int(3_856_957_380_441_106_267)],
            Some(0x4045_65f0_c5d7_13db),
        ),
        (
            "ln 3, seed 90210",
            Function::Log { base: None },
            vec![Value::Real(0x4ba8_ce75_26f3_aefb)],
            Some(0x4060_41d3_42f0_0b16),
        ),
        (
            "ln 4, seed 7",
            Function::Log { base: None },
            vec![Value::Real(0x400f_75b9_0809_f942)],
            Some(0x3ff5_e888_6df7_345d),
        ),
        (
            "ln 5, seed 1031",
            Function::Log { base: None },
            vec![Value::Int(1_523_369_475_147_144_591)],
            Some(0x4044_ef08_cefc_85ee),
        ),
        (
            "ln 6, seed 7",
            Function::Log { base: None },
            vec![Value::Int(996)],
            Some(0x401b_9d6f_ebcc_b3c0),
        ),
        (
            "ln 7, seed 7",
            Function::Log { base: None },
            vec![Value::Int(29)],
            Some(0x400a_f038_cbcd_fe1f),
        ),
        (
            "ln 8, seed 90210",
            Function::Log { base: None },
            vec![Value::Int(969_909_730_259_442_864)],
            Some(0x4044_b53e_d020_74b3),
        ),
        (
            "ln 9, seed 90210",
            Function::Log { base: None },
            vec![Value::Real(0x6967_dcd0_acd9_8d9d)],
            Some(0x407c_bf4d_0403_8bc2),
        ),
        (
            "ln 10, seed 90210",
            Function::Log { base: None },
            vec![Value::Int(688)],
            Some(0x401a_2299_8a87_9300),
        ),
        (
            "ln 11, seed 1031",
            Function::Log { base: None },
            vec![Value::Int(2_381_642_745_823_789_717)],
            Some(0x4045_283b_b553_5ff5),
        ),
        (
            "ln 12, seed 7",
            Function::Log { base: None },
            vec![Value::Real(0x3fff_9e01_fd65_e87b)],
            Some(0x3fe5_cbad_bd63_cf92),
        ),
        (
            "ln 13, seed 90210",
            Function::Log { base: None },
            vec![Value::Int(6_507_987_460_735_650_480)],
            Some(0x4045_a8e7_67d1_2908),
        ),
        (
            "log 0, seed 90210",
            Function::Log {
                base: Some(Value::Real(0x3ff0_0000_000e_f800)),
            },
            vec![Value::Real(0x3fef_ffff_da20_0000)],
            Some(0xc074_3dfe_fa61_26cd),
        ),
        (
            "log 1, seed 7",
            Function::Log {
                base: Some(Value::Int(408)),
            },
            vec![Value::Real(0x5e82_b0f3_211c_70d0)],
            Some(0x404c_34ab_25b9_f70f),
        ),
        (
            "log 2, seed 7",
            Function::Log {
                base: Some(Value::Int(4_870_949_841_310_951_467)),
            },
            vec![Value::Real(0x3ff1_61ab_23a8_15d5)],
            Some(0x3f5f_88b3_628e_a2bd),
        ),
        (
            "log 3, seed 1031",
            Function::Log {
                base: Some(Value::Int(139)),
            },
            vec![Value::Int(39)],
            Some(0x3fe7_c216_2109_4bff),
        ),
        (
            "log 4, seed 1031",
            Function::Log {
                base: Some(Value::Real(0x32b5_3201_9745_586e)),
            },
            vec![Value::Real(0x3fef_ffff_ffdd_c000)],
            Some(0x3d7d_e41b_6447_2b74),
        ),
        (
            "log 5, seed 7",
            Function::Log {
                base: Some(Value::Int(3_160_257_826_042_585_430)),
            },
            vec![Value::Real(0x1272_712d_15fc_899f)],
            Some(0xc027_af80_e13d_518b),
        ),
        (
            "log 6, seed 7",
            Function::Log {
                base: Some(Value::Real(0x3ff0_29a0_0000_0000)),
            },
            vec![Value::Real(0x134f_069b_f2a7_4de5)],
            Some(0xc0e7_e6c4_7f2c_038a),
        ),
        (
            "log 7, seed 90210",
            Function::Log {
                base: Some(Value::Real(0x13cd_6a1e_dc94_0eaf)),
            },
            vec![Value::Real(0x6967_dcd0_acd9_8d9d)],
            Some(0xbfee_126b_7e99_3a82),
        ),
        (
            "log 8, seed 7",
            Function::Log {
                base: Some(Value::Real(0x407a_4a0d_6596_4784)),
            },
            vec![Value::Real(0x3ff0_0000_0000_0b20)],
            Some(0x3d3d_762f_aff9_724d),
        ),
        (
            "log 9, seed 90210",
            Function::Log {
                base: Some(Value::Real(0x19eb_80ca_c9a7_41f0)),
            },
            vec![Value::Int(6_626_448_931_677_764_947)],
            Some(0xbfba_50e4_e6d1_c08b),
        ),
        (
            "log 10, seed 7",
            Function::Log {
                base: Some(Value::Int(177)),
            },
            vec![Value::Real(0x400f_75b9_0809_f942)],
            Some(0x3fd0_ee22_8f3d_a1b4),
        ),
        (
            "log 11, seed 7",
            Function::Log {
                base: Some(Value::Real(0x5252_2f7f_ccb5_73da)),
            },
            vec![Value::Real(0x3ff0_0000_0000_01af)],
            Some(0x3cc0_e8bd_d17a_1aee),
        ),
        (
            "log 12, seed 7",
            Function::Log {
                base: Some(Value::Real(0x3fc6_ac41_99a6_f100)),
            },
            vec![Value::Real(0x0227_8aba_f037_afc7)],
            Some(0x4078_bd5e_966a_9e5e),
        ),
        (
            "log 13, seed 1031",
            Function::Log {
                base: Some(Value::Int(320_209_809_150_431_688)),
            },
            vec![Value::Real(0x3ff2_4129_6234_33a5)],
            Some(0x3f6a_caa7_d8e9_d0af),
        ),
        (
            "pow 0, seed 7",
            Function::Pow,
            vec![Value::Real(0x3fef_ffff_c2f0_0000), Value::Int(39)],
            Some(0x3fef_fff6_b291_5145),
        ),
        (
            "pow 1, seed 90210",
            Function::Pow,
            vec![
                Value::Real(0x3ffd_2472_7342_34eb),
                Value::Real(0x3ffa_af2b_89db_723f),
            ],
            Some(0x4005_bf0a_8b14_576a),
        ),
        (
            "pow 2, seed 1031",
            Function::Pow,
            vec![
                Value::Real(0x3fef_ffff_f780_0000),
                Value::Real(0x418e_1e1e_1a1e_1e1f),
            ],
            Some(0x3fd7_8b56_362c_ef37),
        ),
        (
            "pow 3, seed 7",
            Function::Pow,
            vec![Value::Real(0x3fef_ffff_fffe_a480), Value::Int(29)],
            Some(0x3fef_ffff_ffd8_a280),
        ),
        (
            "pow 4, seed 90210",
            Function::Pow,
            vec![
                Value::Int(969_909_730_259_442_864),
                Value::Real(0xbfef_ffff_fab8_0000),
            ],
            Some(0x3c33_04df_c7d7_fb22),
        ),
        (
            "pow 5, seed 90210",
            Function::Pow,
            vec![
                Value::Int(8_108_331_685_641_436_326),
                Value::Real(0x3f97_84d7_9a0f_0b56),
            ],
            Some(0x4005_bf0a_8b14_5769),
        ),
        (
            "pow 6, seed 1031",
            Function::Pow,
            vec![
                Value::Real(0x3fc2_0156_54cd_c788),
                Value::Real(0x3fe0_50ad_0a76_7fb9),
            ],
            Some(0x3fd7_8b56_362c_ef37),
        ),
        (
            "pow 7, seed 7",
            Function::Pow,
            vec![
                Value::Real(0x4072_c3fc_63ba_649b),
                Value::Real(0xbff0_0000_18c0_0000),
            ],
            Some(0x3f6b_48b3_f2fc_57b5),
        ),
        (
            "pow 8, seed 1031",
            Function::Pow,
            vec![
                Value::Real(0x4075_ee76_7f99_5f68),
                Value::Real(0x3fc5_d751_e42c_3f88),
            ],
            Some(0x4005_bf0a_8b14_5769),
        ),
        (
            "pow 9, seed 90210",
            Function::Pow,
            vec![
                Value::Real(0x3ff0_00c9_8000_0000),
                Value::Real(0x40b4_5459_e1ba_d2bb),
            ],
            Some(0x4005_bf0a_8b14_5769),
        ),
        (
            "pow 10, seed 7",
            Function::Pow,
            vec![
                Value::Real(0x4080_ec89_77ab_0e0d),
                Value::Real(0x4008_7c7d_4a64_d518),
            ],
            Some(0x41ab_c2cd_b6cf_f6db),
        ),
        (
            "pow 11, seed 90210",
            Function::Pow,
            vec![
                Value::Real(0x3fad_bea6_3ca9_0680),
                Value::Real(0xc008_0000_0000_0000),
            ],
            Some(0x40b3_ec1d_ae73_ffa2),
        ),
        (
            "pow 12, seed 7",
            Function::Pow,
            vec![Value::Real(0x3ff1_61ab_23a8_15d5), Value::Int(29)],
            Some(0x4026_15b5_e3ed_5017),
        ),
        (
            "pow 13, seed 7",
            Function::Pow,
            vec![
                Value::Real(0x400f_75b9_0809_f942),
                Value::Real(0x3fe7_5ebf_294a_910e),
            ],
            Some(0x4005_bf0a_8b14_5769),
        ),
        (
            "pow 14, seed 7",
            Function::Pow,
            vec![Value::Real(0x1272_712d_15fc_899f), Value::Int(-21)],
            None,
        ),
        (
            "pow 15, seed 1031",
            Function::Pow,
            vec![Value::Real(0x8798_a106_db84_2404), Value::Int(33)],
            Some(0x0000_0000_0000_0000),
        ),
    ]);
}

/// No number has a logarithm to a base of 0, 1 or less. A checked module has
/// no such base, so the call gives no answer at all.
#[test]
fn log_to_a_base_that_is_none_gives_no_answer() {
    let bases = [
        ("zero", Value::Int(0)),
        ("real zero", real(0.0)),
        ("minus zero", real(-0.0)),
        ("one", Value::Int(1)),
        ("real one", real(1.0)),
        ("minus one", Value::Int(-1)),
        ("minus two", real(-2.0)),
    ];
    for (name, base) in bases {
        let f = Function::Log { base: Some(base) };
        for x in [real(8.0), real(1.0), real(0.5)] {
            assert!(
                matches!(answer(&f, &vec![x]), Err(Ended::Lacks(Lacks::Budget))),
                "{name}"
            );
        }
    }
}

/// An argument that is missing, or a base that is, gives a missing answer.
#[test]
fn a_missing_argument_gives_missing() {
    let none = || Value::Missing;
    let two = || Value::Int(2);
    check(&[
        ("exp", Function::Exp, vec![none()], None),
        ("ln", Function::Log { base: None }, vec![none()], None),
        (
            "log of",
            Function::Log { base: Some(two()) },
            vec![none()],
            None,
        ),
        (
            "log base",
            Function::Log { base: Some(none()) },
            vec![two()],
            None,
        ),
        ("pow of", Function::Pow, vec![none(), two()], None),
        ("pow by", Function::Pow, vec![two(), none()], None),
    ]);
}
