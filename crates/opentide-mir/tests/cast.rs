//! Casts, by hand and against another way to compute them.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{Fraction, Type, Value, as_text, cast};

const SECOND: i64 = 1_000_000_000;

fn to(of: &Value, kind: Type, unit: Option<i64>, how: Fraction) -> String {
    let made = cast(of, kind, unit, how);
    let sort = match &made {
        Value::Missing => return "missing".to_owned(),
        Value::Bool(_) => "bool",
        Value::Int(_) => "int",
        Value::Real(_) => "real",
        Value::Str(_) => "string",
        Value::Time(_) => "time",
        Value::Duration(_) => "duration",
        Value::Ip { .. } => "ip",
        Value::List(all) => return format!("list of {}", all.len()),
        Value::Map(_) => "map",
    };
    format!("{sort} {}", as_text(&made).unwrap_or_default())
}

fn real(of: f64) -> Value {
    Value::Real(of.to_bits())
}

fn text(of: &str) -> Value {
    Value::Str(of.to_owned())
}

#[test]
fn numbers_from_other_values() {
    let int = |of: &Value, how| to(of, Type::Int, None, how);
    assert_eq!(int(&real(-1.5), Fraction::Cut), "int -1");
    assert_eq!(int(&real(-1.5), Fraction::Floor), "int -2");
    assert_eq!(int(&real(-1.5), Fraction::Round), "int -2");
    assert_eq!(int(&real(-1.5), Fraction::Missing), "missing");
    assert_eq!(int(&real(-2.0), Fraction::Missing), "int -2");
    assert_eq!(int(&real(1e19), Fraction::Cut), "missing");
    assert_eq!(int(&text("12"), Fraction::Cut), "int 12");
    assert_eq!(int(&text(" 12"), Fraction::Cut), "missing");
    assert_eq!(int(&Value::Bool(true), Fraction::Cut), "int 1");
    assert_eq!(
        int(&Value::List(vec![Value::Int(3)]), Fraction::Cut),
        "int 3"
    );
    assert_eq!(int(&Value::List(vec![]), Fraction::Cut), "missing");
    let as_real = |of: &Value| to(of, Type::Real, None, Fraction::Cut);
    assert_eq!(as_real(&Value::Int(3)), "real 3");
    assert_eq!(as_real(&text("0.1")), "real 0.1");
    assert_eq!(as_real(&Value::Bool(false)), "real 0");
}

#[test]
fn a_text_past_the_greatest_double_writes_no_number() {
    let long = "9".repeat(400);
    for s in ["1e999", "-1e999", "1.8e308", long.as_str()] {
        for kind in [Type::Real, Type::Int] {
            let made = to(&text(s), kind, None, Fraction::Cut);
            assert_eq!(made, "missing", "{s}");
        }
    }
    let as_real = |s: &str| to(&text(s), Type::Real, None, Fraction::Cut);
    assert!(as_real("1.7976931348623157e308").starts_with("real 1.79"));
    assert_eq!(as_real("1e-999"), "real 0");
    assert!(as_real(&"9".repeat(308)).starts_with("real 1"));
}

#[test]
fn times_and_durations_in_units() {
    let late = Value::Time(1_766_570_000 * SECOND + 1);
    let (int, how) = (Type::Int, Fraction::Cut);
    assert_eq!(to(&late, int, Some(SECOND), how), "int 1766570000");
    assert_eq!(to(&late, int, Some(1), how), "int 1766570000000000001");
    assert_eq!(to(&late, int, Some(SECOND), Fraction::Missing), "missing");
    assert_eq!(to(&late, int, None, how), "missing");
    let short = Value::Duration(-1_500_000_000);
    assert_eq!(to(&short, Type::Real, Some(SECOND), how), "real -1.5");
    assert_eq!(to(&short, int, Some(SECOND), Fraction::Floor), "int -2");
    assert_eq!(
        to(&Value::Int(90), Type::Duration, Some(SECOND), how),
        "duration 1m30s"
    );
    assert_eq!(
        to(&Value::Int(i64::MAX), Type::Duration, Some(2), how),
        "missing"
    );
    assert_eq!(
        to(&text("1m30s"), Type::Duration, None, how),
        "duration 1m30s"
    );
    assert_eq!(
        to(&text("90"), Type::Duration, Some(SECOND), how),
        "duration 1m30s"
    );
    assert_eq!(to(&short, Type::Time, Some(SECOND), how), "missing");
    assert_eq!(
        to(&text("2026-01-01T00:00:00Z"), Type::Time, None, how),
        "time 2026-01-01T00:00:00Z"
    );
}

#[test]
fn a_real_becomes_a_time_through_its_shortest_form() {
    let made = |of: f64, unit| match cast(&real(of), Type::Time, Some(unit), Fraction::Cut) {
        Value::Time(n) => Some(n),
        _ => None,
    };
    // The double is 1766570000.1234567165…
    assert_eq!(
        made(1_766_570_000.123_456_7, SECOND),
        Some(1_766_570_000_123_456_700)
    );
    assert_eq!(made(-0.1, SECOND), Some(-100_000_000));
    assert_eq!(made(0.5, 1), Some(0));
    assert_eq!(made(1.5, 1), Some(2));
    assert_eq!(made(1e18, 1), Some(1_000_000_000_000_000_000));
    assert_eq!(made(1e10, SECOND), None);
    assert_eq!(made(1e300, 1), None);
    assert_eq!(made(-0.0, SECOND), Some(0));
    for n in 0..2000_i32 {
        let whole = n * 7919 + 13;
        assert_eq!(
            made(f64::from(whole) / 1000.0, SECOND),
            Some(i64::from(whole) * 1_000_000)
        );
    }
}

#[test]
fn other_types() {
    let how = Fraction::Cut;
    assert_eq!(to(&Value::Missing, Type::List, None, how), "missing");
    assert_eq!(to(&Value::Int(1), Type::List, None, how), "list of 1");
    assert_eq!(to(&text("TRUE"), Type::Bool, None, how), "bool true");
    assert_eq!(to(&text("10.0.0.1"), Type::Ip, None, how), "ip 10.0.0.1");
    assert_eq!(to(&Value::Int(5), Type::Str, None, how), "string 5");
    assert_eq!(to(&Value::Int(5), Type::Map, None, how), "missing");
}
