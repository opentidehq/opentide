//! The editor and the command line pick one workspace root for one file
//! (#2311): `opentide-lsp analyze` stops at the run's `GIT_CEILING_DIRECTORIES`
//! as `opentide validate` does, so a workspace above a ceiling is not found.

#![expect(clippy::unwrap_used, reason = "a test: a panic is a failed test")]

use std::path::Path;
use std::process::Command;

fn analyze(file: &Path, ceiling: Option<&Path>) -> String {
    analyze_from(None, file, ceiling)
}

/// `analyze file`, from the folder `from` if given.
fn analyze_from(from: Option<&Path>, file: &Path, ceiling: Option<&Path>) -> String {
    let mut command = Command::new(env!("CARGO_BIN_EXE_opentide-lsp"));
    command
        .arg("analyze")
        .arg(file)
        .env_remove("GIT_CEILING_DIRECTORIES");
    if let Some(from) = from {
        command.current_dir(from);
    }
    if let Some(ceiling) = ceiling {
        command.env("GIT_CEILING_DIRECTORIES", ceiling);
    }
    let output = command.output().unwrap();
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn analyze_finds_the_workspace_below_a_ceiling_and_not_above_it() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/objects");
    let base = std::env::temp_dir().join(format!("opentide-lsp-ceiling-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let objects = base.join("outer/objects");
    std::fs::create_dir_all(objects.join("rules")).unwrap();
    std::fs::create_dir_all(objects.join("objectives")).unwrap();
    std::fs::copy(
        repo.join("objective-1.0.yaml"),
        objects.join("objectives/o.yaml"),
    )
    .unwrap();
    let rule = objects.join("rules/r.yaml");
    std::fs::copy(repo.join("rules/rule-1.0.yaml"), &rule).unwrap();

    // The workspace holds the rule's objective: no unknown reference.
    let found = analyze(&rule, None);
    assert!(!found.contains("invalid_ref"), "{found}");
    // `outer` is a ceiling above the rule's folder: it is not searched, the
    // rule is checked on its own, and its objective is not found.
    let stopped = analyze(&rule, Some(&base.join("outer")));
    assert!(stopped.contains("invalid_ref"), "{stopped}");
    // The path as it is typed from the workspace's folder: relative.
    let outer = base.join("outer");
    let typed = Path::new("objects/rules/r.yaml");
    let relative = analyze_from(Some(&outer), typed, None);
    assert!(!relative.contains("invalid_ref"), "{relative}");
    let stopped = analyze_from(Some(&outer), typed, Some(&outer));
    assert!(stopped.contains("invalid_ref"), "{stopped}");
    let _ = std::fs::remove_dir_all(&base);
}
