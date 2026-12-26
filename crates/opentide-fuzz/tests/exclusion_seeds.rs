//! The named seeds of exclusions (#5470) reach what their names say.

use arbitrary::Unstructured;
use opentide_fuzz::generate::{Draw, workspace};
use opentide_fuzz::saved::crate_dir;
use opentide_fuzz::targets::cli::{Folder, run_cli_with};
use opentide_fuzz::targets::tide::semantic_run_in;

fn seed(target: &str, name: &str) -> Vec<u8> {
    std::fs::read(crate_dir().join("seeds").join(target).join(name))
        .unwrap_or_else(|e| panic!("seeds/{target}/{name}: {e}"))
}

#[test]
fn each_semantic_seed_reaches_its_finding_or_compiles() {
    for (name, expected) in [
        ("own", None),
        ("expired", Some("exclusion_expired")),
        ("unknown-field", Some("exclusion_field_unknown")),
        ("legacy", Some("exclusion_invalid")),
        ("sigma", None),
        ("falco", None),
        ("yaral", None),
    ] {
        let data = seed("semantic", &format!("exclusions-{name}.yaml"));
        // The first byte is the mode: `0`, the rest is the rule file.
        assert_eq!(data[0], 0, "{name}");
        let (validation, _) = semantic_run_in(&data[1..], None).expect("the workspace opens");
        let report = &validation.report;
        let found: Vec<&str> = report
            .issues
            .iter()
            .chain(&report.warnings)
            .map(|issue| issue.code.as_str())
            .filter(|code| code.starts_with("exclusion"))
            .collect();
        match expected {
            None => assert!(found.is_empty(), "{name}: {found:?}"),
            Some(code) => assert!(found.contains(&code), "{name}: {found:?}"),
        }
    }
}

/// The two migrations only a command runs. The seed is read as the `cli`
/// target reads it: the bit, the workspace's length and bytes, no variable,
/// no credential, then the arguments.
#[test]
fn each_cli_seed_rewrites_a_rule() {
    for (name, said) in [("migrate", "Rewrote 1 file"), ("hygiene", "Removed")] {
        let data = seed("cli", &format!("workspace-exclusions-{name}"));
        assert_eq!(data[0] & 1, 1, "{name}");
        let (drawn, rest) = data[2..].split_at(usize::from(data[1]));
        let mut u = Unstructured::new(drawn);
        let generated = workspace::workspace(&mut Draw::new(&mut u));
        assert_eq!(&rest[..2], [0, 0], "{name}");
        let argv: Vec<String> = String::from_utf8_lossy(&rest[2..])
            .split('\0')
            .map(str::to_owned)
            .collect();
        let (code, out, err) = run_cli_with(&argv, Vec::new(), Folder::Generated(Some(&generated)));
        assert_eq!(code, 0, "{name}: {out}{err}");
        assert!(out.contains(said), "{name}: {out}{err}");
    }
}

/// Sharing leaves a tenant's own entry and the tickets out.
#[test]
fn the_share_seed_holds_an_entry_to_leave_out_and_a_ticket() {
    let data = seed("share", "document-exclusions");
    assert_eq!(data[0], 3, "the byte of the document mode");
    let text = std::str::from_utf8(&data[1..]).expect("UTF-8");
    let shared = opentide_schema::migration::shared::rule(text)
        .expect("the rule is shared")
        .expect("and rewritten");
    assert!(!shared.contains("build-agent"), "{shared}");
    assert!(!shared.contains("ticket"), "{shared}");
    assert!(shared.contains("scanner"), "{shared}");
}
