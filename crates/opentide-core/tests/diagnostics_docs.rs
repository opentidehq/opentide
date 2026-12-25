//! Every diagnostic code has a section in one of opentide's two references,
//! which the server's `codeDescription.href` links to
//! (`https://opentide.org/docs/cli/diagnostics/#<code>`, #185 P2.3).
//!
//! They are this repository's `docs/cli/diagnostics.md` and, for the lints,
//! `docs/cli/lint-rules.md` (`https://opentide.org/docs/cli/lint-rules/<code>/`);
//! `OPENTIDE_DIAGNOSTICS_DOCS` names another copy of the first.

use opentide_core::codes;

#[test]
fn every_code_has_a_section_in_the_diagnostics_reference() {
    let path = std::env::var("OPENTIDE_DIAGNOSTICS_DOCS").unwrap_or_else(|_| {
        concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/cli/diagnostics.md").to_string()
    });
    let text = std::fs::read_to_string(&path).unwrap_or_else(|err| panic!("{path}: {err}"));
    let lints = concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/cli/lint-rules.md");
    let lints = std::fs::read_to_string(lints).unwrap_or_else(|err| panic!("{lints}: {err}"));
    let sections: std::collections::BTreeSet<&str> = text
        .lines()
        .chain(lints.lines())
        .filter_map(|line| line.strip_prefix("## "))
        .map(str::trim)
        .collect();
    let missing: Vec<&str> = codes::ALL
        .iter()
        .copied()
        .filter(|code| !sections.contains(code))
        .collect();
    assert!(
        missing.is_empty(),
        "neither {path} nor lint-rules.md has a `## <code>` section for: {missing:?}"
    );
}
