//! Values as text, by kind.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{Value, as_text, network, time};

fn text(of: &Value) -> String {
    as_text(of).unwrap_or_else(|| "none".to_owned())
}

fn real(of: f64) -> String {
    text(&Value::Real(of.to_bits()))
}

#[test]
fn a_real_is_its_shortest_form() {
    let cases = [
        (1.5, "1.5"),
        (2.0, "2"),
        (-0.25, "-0.25"),
        (1e16, "10000000000000000"),
        (1e20, "100000000000000000000"),
        (1e21, "1e+21"),
        (0.00001, "0.00001"),
        (1e-7, "1e-7"),
        (0.0, "0"),
        (-0.0, "0"),
    ];
    for (of, is) in cases {
        assert_eq!(real(of), is);
    }
}

#[test]
fn a_time_reads_back_and_has_no_zeros_at_its_end() {
    for is in [
        "2026-01-01T12:00:00Z",
        "2024-02-29T23:59:59.5Z",
        "1969-12-31T23:59:59.999999999Z",
        "1900-03-01T00:00:00.00000001Z",
        "2000-02-29T01:02:03Z",
    ] {
        let at = time(is).unwrap_or(0);
        assert_eq!(text(&Value::Time(at)), is);
    }
    assert_eq!(
        text(&Value::Time(i64::MIN)),
        "1677-09-21T00:12:43.145224192Z"
    );
    assert_eq!(
        text(&Value::Time(i64::MAX)),
        "2262-04-11T23:47:16.854775807Z"
    );
}

#[test]
fn a_duration_is_its_units() {
    for (n, is) in [
        (0, "0s"),
        (5_400_000_000_000, "1h30m"),
        (-1_500_000_000, "-1s500ms"),
        (604_800_000_000_000, "7d"),
        (1_001, "1us1ns"),
        (i64::MIN, "-106751d23h47m16s854ms775us808ns"),
    ] {
        assert_eq!(text(&Value::Duration(n)), is);
    }
}

#[test]
fn an_address_is_in_its_canonical_form() {
    for (written, is) in [
        ("10.0.0.1", "10.0.0.1"),
        ("255.255.255.255", "255.255.255.255"),
        ("::", "::"),
        ("::1", "::1"),
        ("1::", "1::"),
        ("2001:DB8:0:0:1:0:0:1", "2001:db8::1:0:0:1"),
        ("2001:db8:0:1:1:1:1:1", "2001:db8:0:1:1:1:1:1"),
        ("1:0:0:2:0:0:0:3", "1:0:0:2::3"),
        ("::ffff:10.0.0.1", "::ffff:a00:1"),
    ] {
        let read = network(written).map(|n| Value::Ip(n.six, n.number));
        assert_eq!(read.as_ref().map(text).as_deref(), Some(is), "{written}");
    }
}

#[test]
fn a_map_is_its_json_and_a_list_of_several_has_no_text() {
    let list = || {
        Value::List(vec![
            Value::Missing,
            Value::Bool(true),
            Value::Real(1.0_f64.to_bits()),
            Value::Duration(1_000_000_000),
        ])
    };
    let map = Value::Map(vec![
        ("a\"b".to_owned(), list()),
        ("c".to_owned(), Value::Map(Vec::new())),
    ]);
    assert_eq!(text(&map), r#"{"a\"b":[null,true,1.0,"1s"],"c":{}}"#);
    assert_eq!(text(&list()), "none");
    assert_eq!(text(&Value::Missing), "none");
    assert_eq!(text(&Value::List(vec![Value::Int(-7)])), "-7");
    assert_eq!(text(&Value::Bool(false)), "false");
    assert_eq!(text(&Value::Str("as it is".to_owned())), "as it is");
}
