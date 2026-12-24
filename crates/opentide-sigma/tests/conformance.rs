//! The engine against the conformance data of specifications sigma-1.0
//! (`crates/testdata/conformance/sigma/`, SOURCES.md): every valid file is clean under the
//! dialect its name ends in, every invalid one reports exactly its code, at the severity the
//! specification's table gives that code under that dialect.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::{Severity, codes};
use opentide_sigma::{Dialect, analyze};
use std::collections::BTreeSet;
use std::path::PathBuf;

fn files(name: &str) -> Vec<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/sigma")
        .join(name);
    let mut out: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "sigma"))
        .collect();
    out.sort();
    out
}

fn dialect_of(parts: &[&str]) -> Dialect {
    if parts.contains(&"harfanglab") {
        Dialect::HarfangLab
    } else {
        assert!(parts.contains(&"standard"), "{parts:?}");
        Dialect::Standard
    }
}

#[test]
fn every_valid_file_is_clean() {
    let paths = files("valid");
    assert!(paths.len() >= 10);
    for path in paths {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let parts: Vec<&str> = name.split('.').collect();
        let text = std::fs::read_to_string(&path).unwrap();
        let found = analyze(&text, dialect_of(&parts)).diagnostics;
        assert!(found.is_empty(), "{name}: {found:?}");
    }
}

/// The severity the specification's table gives `code` under `dialect`; `warning` is the
/// fixture of a code's second severity.
fn expected(code: &str, dialect: Dialect, warning: bool) -> Severity {
    if warning {
        return Severity::Warning;
    }
    match (code, dialect) {
        (codes::SIGMA_UNUSED_IDENTIFIER, _) => Severity::Warning,
        // HarfangLab's tenant refuses `count()`, a modifier outside its list, and the log sources
        // and fields it does not know (#4196): errors; what it is not known to refuse is the
        // `warning` fixture.
        (codes::SIGMA_UNKNOWN_LOGSOURCE | codes::SIGMA_UNKNOWN_FIELD, Dialect::HarfangLab) => {
            Severity::Error
        }
        (
            codes::SIGMA_UNKNOWN_LOGSOURCE
            | codes::SIGMA_UNKNOWN_FIELD
            | codes::SIGMA_ALL_OF_THEM
            | codes::SIGMA_UNKNOWN_ATTRIBUTE,
            _,
        ) => Severity::Hint,
        _ => Severity::Error,
    }
}

#[test]
fn every_invalid_file_reports_exactly_its_code() {
    let paths = files("invalid");
    let mut covered: BTreeSet<String> = BTreeSet::new();
    for path in &paths {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let parts: Vec<&str> = name.split('.').collect();
        let code = parts[0];
        assert!(codes::ALL.contains(&code), "{name}: not a code");
        let dialect = dialect_of(&parts);
        let text = std::fs::read_to_string(path).unwrap();
        let found = analyze(&text, dialect).diagnostics;
        let found_codes: BTreeSet<&str> = found.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(found_codes, BTreeSet::from([code]), "{name}: {found:?}");
        let severity = expected(code, dialect, parts.contains(&"warning"));
        assert!(
            found.iter().all(|d| d.severity == severity),
            "{name}: expected {severity:?}: {found:?}"
        );
        covered.insert(code.to_owned());
    }
    // Every code of the language has a fixture.
    let sigma: BTreeSet<String> = codes::ALL
        .iter()
        .filter(|c| c.starts_with("sigma_"))
        .map(|c| (*c).to_owned())
        .collect();
    assert_eq!(covered, sigma);
}
