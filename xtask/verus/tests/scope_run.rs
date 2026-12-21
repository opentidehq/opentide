//! `verify-scope`'s `run` on a one-crate workspace of its own: what `cargo metadata` and the pin
//! say decides the verdict. Its own test binary: `run` reads the workspace of the current
//! directory, which this test changes.

use xtask_verus::scope::{ScopeArgs, run};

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
    std::env::set_current_dir(&root).unwrap();
    let args = ScopeArgs {
        update_baseline: false,
    };

    std::fs::write(
        root.join("crates/opentide-spec/src/lib.rs"),
        "//! Verus: pending #1\n",
    )
    .unwrap();
    assert!(run(&args).unwrap());

    std::fs::write(
        root.join("crates/opentide-spec/src/lib.rs"),
        "//! A crate.\n",
    )
    .unwrap();
    assert!(!run(&args).unwrap());

    let _ = std::fs::remove_dir_all(&root);
}
