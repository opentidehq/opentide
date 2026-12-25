//! `verify-scope`'s `run` on a one-crate workspace of its own: what `cargo metadata` and the pin
//! say decides the verdict. Its own test binary: `run` reads the workspace of the current
//! directory, which this test changes.

use std::path::PathBuf;

use xtask_verus::scope::{ScopeArgs, run};

/// Puts the working directory back, then removes the scratch workspace, even when an assert
/// fails. Windows cannot remove a directory that is a process's working directory, so the order
/// matters there (the nightly runs this test on Windows).
struct Leave {
    root: PathBuf,
    before: PathBuf,
}

impl Drop for Leave {
    fn drop(&mut self) {
        let _ = std::env::set_current_dir(&self.before);
        let _ = std::fs::remove_dir_all(&self.root);
    }
}

#[test]
fn verify_scope_passes_a_file_that_answers_the_question_and_fails_one_that_does_not() {
    let root = std::env::temp_dir().join(format!("verify-scope-run-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("crates/opentide-spec/src")).unwrap();
    std::fs::create_dir_all(root.join("xtask")).unwrap();
    std::fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/opentide-spec\"]\nresolver = \"3\"\n",
    )
    .unwrap();
    std::fs::write(
        root.join("crates/opentide-spec/Cargo.toml"),
        "[package]\nname = \"opentide-spec\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    // The one module the unsafe gate asks for, with its attribute.
    std::fs::write(
        root.join("crates/opentide-spec/src/std_specs.rs"),
        "//! Verus: pending #1\n#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]\n",
    )
    .unwrap();
    // The real pin's toolchain tables, with a `[crates]` of that crate and an empty baseline.
    let real = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../verus.toml"),
    )
    .unwrap();
    let (head, _) = real.split_once("[crates]").unwrap();
    std::fs::write(
        root.join("xtask/verus.toml"),
        format!("{head}[crates]\nverified = [\"opentide-spec\"]\nunverified = []\n\n[modules]\nbaseline = []\n"),
    )
    .unwrap();
    // Keep this file to one test: `run` reads the workspace of the current directory, which is
    // the whole process's, so a second test here would race this one under `cargo test`.
    let _leave = Leave {
        root: root.clone(),
        before: std::env::current_dir().unwrap(),
    };
    std::env::set_current_dir(&root).unwrap();
    let args = ScopeArgs {
        update_baseline: false,
        base: None,
        issues: false,
        by_crate: false,
        unanswered: None,
    };

    std::fs::write(
        root.join("crates/opentide-spec/src/lib.rs"),
        "//! Verus: pending #1\n",
    )
    .unwrap();
    assert!(run(&args).unwrap());

    std::fs::write(
        root.join("crates/opentide-spec/src/lib.rs"),
        "//! A crate.\nfn f(x: u8) -> bool { x > 1 }\n",
    )
    .unwrap();
    assert!(!run(&args).unwrap());

    // The file answers, its function does not: printed, and a failure only once enforced.
    std::fs::write(
        root.join("crates/opentide-spec/src/lib.rs"),
        "//! Verus: pending #1\n// unproved(soon): when there is time\nfn f(x: u8) -> bool { x > 1 }\n",
    )
    .unwrap();
    assert!(run(&args).unwrap());
    // Nor does a base that git does not know fail what is only printed.
    let against = ScopeArgs {
        base: Some("nowhere".to_owned()),
        ..args.clone()
    };
    assert!(run(&against).unwrap());
    let pin = std::fs::read_to_string(root.join("xtask/verus.toml")).unwrap();
    std::fs::write(
        root.join("xtask/verus.toml"),
        pin.replace("[modules]", "[functions]\nenforce = true\n\n[modules]"),
    )
    .unwrap();
    assert!(!run(&args).unwrap());
    assert!(run(&against).is_err());
}
