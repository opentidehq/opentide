//! What a module is written as: the proof says that it reads back as itself,
//! and these hold what the proof takes as given, the digits of a double, to
//! the standard library's reader and to RFC 8785's layout.

#![expect(
    clippy::unwrap_used,
    reason = "a module that does not read fails the test"
)]

use std::fs;
use std::path::Path;

use opentide_mir::read;
use proptest::prelude::*;
use serde_json::Value;

/// The text that a module with one constant is written as, cut to it.
fn written(constant: &str) -> String {
    let start = r#"{"mir":"1.0","language":"none","profile":"test","plans":{"main":{"node":"filter","input":{"node":"source","name":"events"},"where":{"test":{"field":"a"},"op":"eq","values":[{"const":"#;
    let end = r#"}],"missing":false}}},"alert":null}"#;
    let out = read(&format!("{start}{constant}{end}")).unwrap_or_else(|all| panic!("{all:?}"));
    let out = out.write();
    out.strip_prefix(start)
        .unwrap()
        .strip_suffix(end)
        .unwrap()
        .to_owned()
}

#[test]
fn numbers_are_laid_out_as_rfc_8785_says_and_keep_their_type() {
    for (text, expected) in [
        ("1", "1"),
        ("-0", "0"),
        ("-9223372036854775808", "-9223372036854775808"),
        ("9007199254740993", "9007199254740993"),
        ("1.0", "1.0"),
        ("0.0", "0.0"),
        ("-0.0", "-0.0"),
        ("0.1", "0.1"),
        ("-1.50", "-1.5"),
        ("1e21", "1e+21"),
        ("1e20", "100000000000000000000.0"),
        ("123456789012345680000.0", "123456789012345680000.0"),
        ("1e-6", "0.000001"),
        ("1.5e-7", "1.5e-7"),
        ("5e-324", "5e-324"),
        ("1.7976931348623157e308", "1.7976931348623157e+308"),
        ("0.30000000000000004", "0.30000000000000004"),
    ] {
        assert_eq!(written(text), expected, "{text}");
    }
}

#[test]
fn strings_are_escaped_as_rfc_8785_says() {
    assert_eq!(
        written(r#""\u0000\u0008\t\n\f\r\u001f \"\\\/\u007f\u00e9\ud83d\ude00""#),
        "\"\\u0000\\b\\t\\n\\f\\r\\u001f \\\"\\\\/\u{7f}\u{e9}\u{1f600}\""
    );
}

#[test]
fn every_valid_module_is_written_as_it_was() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-mir/valid");
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let fixture: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        let once = read(&fixture["module"].to_string())
            .unwrap_or_else(|all| panic!("{all:?}"))
            .write();
        let back: Value = serde_json::from_str(&once).unwrap();
        assert_eq!(back, fixture["module"], "{}", path.display());
        let twice = read(&once).unwrap_or_else(|all| panic!("{all:?}")).write();
        assert_eq!(once, twice, "{}", path.display());
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4000))]

    #[test]
    fn any_double_reads_back_and_no_shorter_text_does(bits in any::<u64>()) {
        let x = f64::from_bits(bits);
        prop_assume!(x.is_finite());
        let theirs = format!("{x:?}");
        let text = written(&theirs);
        prop_assert_eq!(text.parse::<f64>().unwrap().to_bits(), bits);
        prop_assert!(text.contains(['.', 'e']));
        let digits = |t: &str| t.split('e').next().unwrap().trim_matches(['-', '0', '.']).replace('.', "").trim_matches('0').len();
        prop_assert_eq!(digits(&text), digits(&theirs));
    }
}
