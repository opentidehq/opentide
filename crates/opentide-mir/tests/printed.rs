//! Verus: out of scope (rule 1): tests.

use opentide_mir::{Layout, Value, format_number};
use opentide_semantics::words::Negative;

const PLAIN: Layout<'static> = Layout {
    base: 10,
    width: None,
    decimals: None,
    upper: false,
    separator: None,
    negative: Negative::Sign,
};

fn printed(v: &Value, how: &Layout<'_>) -> String {
    match format_number(v, how) {
        Value::Str(s) => s,
        _ => String::from("missing"),
    }
}

fn real(v: f64) -> Value {
    Value::Real(v.to_bits())
}

#[test]
fn a_base_and_its_complements() {
    let hex = Layout { base: 16, ..PLAIN };
    assert_eq!(printed(&Value::Int(255), &hex), "ff");
    assert_eq!(printed(&Value::Int(-255), &hex), "-ff");
    let wide = Layout {
        width: Some(6),
        upper: true,
        ..hex
    };
    assert_eq!(printed(&Value::Int(-255), &wide), "-0000FF");
    let of = |negative| Layout { negative, ..hex };
    assert_eq!(
        printed(&Value::Int(-1), &of(Negative::Complement32)),
        "ffffffff"
    );
    assert_eq!(
        printed(&Value::Int(i64::MIN), &of(Negative::Complement64)),
        "8000000000000000"
    );
    // -0.5 is cut to 0, which has no sign.
    assert_eq!(printed(&real(-0.5), &of(Negative::Complement64)), "0");
    let two = Layout { base: 2, ..PLAIN };
    assert_eq!(
        printed(&real(2f64.powi(100)), &two),
        format!("1{}", "0".repeat(100))
    );
}

#[test]
fn decimals_round_to_even() {
    let of = |many| Layout {
        decimals: Some(many),
        ..PLAIN
    };
    assert_eq!(printed(&real(2.5), &of(0)), "2");
    assert_eq!(printed(&real(3.5), &of(0)), "4");
    assert_eq!(printed(&real(-0.125), &of(2)), "-0.12");
    assert_eq!(printed(&Value::Int(7), &of(3)), "7.000");
    assert_eq!(printed(&real(0.05), &of(1)), "0.1");
    // More digits than any double has.
    let (least, many) = (5e-324, 1100);
    let all = printed(&real(least), &of(many));
    assert_eq!(all, format!("{least:.1100}"));
    // The same digits as the standard library, which is exact too.
    let mut bits: u64 = 0x9e37_79b9_7f4a_7c15;
    for i in 0..300u32 {
        bits = bits.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        let v = f64::from_bits(bits);
        if v.is_finite() {
            let many = i % 20;
            assert_eq!(
                printed(&real(v), &of(u64::from(many))),
                format!("{v:.*}", many as usize)
            );
        }
    }
}

#[test]
fn thousands_and_width() {
    let by = Layout {
        separator: Some(","),
        ..PLAIN
    };
    assert_eq!(printed(&Value::Int(-1_234_567), &by), "-1,234,567");
    assert_eq!(printed(&Value::Int(123), &by), "123");
    assert_eq!(printed(&real(1234.5), &by), "1,234.5");
    let wide = Layout {
        width: Some(5),
        ..PLAIN
    };
    assert_eq!(printed(&real(-1.5), &wide), "-00001.5");
    assert_eq!(printed(&Value::Str(String::from("12")), &wide), "00012");
    assert_eq!(printed(&Value::Bool(true), &wide), "missing");
}

#[test]
fn a_real_is_written_in_all_its_digits() {
    let of = |v| printed(&real(v), &PLAIN);
    assert_eq!(of(1.0), "1");
    assert_eq!(of(-0.0), "0");
    assert_eq!(of(100.0), "100");
    assert_eq!(of(12.5), "12.5");
    assert_eq!(of(0.5), "0.5");
    assert_eq!(of(-1.5e-7), "-0.00000015");
    assert_eq!(of(1e21), format!("1{}", "0".repeat(21)));
    assert_eq!(of(1.25e30), format!("125{}", "0".repeat(28)));
    // The standard library writes no exponent either.
    for v in [f64::MAX, f64::MIN_POSITIVE, 5e-324, 1.0 / 3.0, 123_456.789] {
        assert_eq!(of(v), format!("{v}"));
        assert_eq!(of(-v), format!("-{v}"));
    }
    let wide = Layout {
        width: Some(25),
        ..PLAIN
    };
    assert_eq!(
        printed(&real(1e21), &wide),
        format!("0001{}", "0".repeat(21))
    );
}
