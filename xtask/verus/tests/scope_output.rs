//! What `verify-scope`'s `run` prints of the functions. It reads the workspace of the current
//! directory and prints on the process's standard output, so each run is a process of its own:
//! this test binary again, in a scratch workspace of one crate.

#![expect(clippy::unwrap_used, reason = "test helpers outside #[test] functions")]

use std::path::{Path, PathBuf};
use std::process::Command;

use xtask_verus::scope::{ScopeArgs, run};

/// Set on the child: the `--base` it passes, empty for none.
const BASE: &str = "XTASK_VERUS_SCOPE_BASE";

/// The child's run; nothing without [`BASE`].
#[test]
fn child() {
    let Ok(base) = std::env::var(BASE) else {
        return;
    };
    run(&ScopeArgs {
        update_baseline: false,
        base: Some(base).filter(|base| !base.is_empty()),
        issues: false,
        by_crate: false,
        unanswered: None,
    })
    .unwrap();
}

struct Workspace(PathBuf);

impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Workspace {
    fn new() -> Self {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("scope-output-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let it = Self(root);
        std::fs::create_dir_all(it.0.join("crates/opentide-spec/src")).unwrap();
        std::fs::create_dir_all(it.0.join("xtask")).unwrap();
        it.write(
            "Cargo.toml",
            "[workspace]\nmembers = [\"crates/opentide-spec\"]\nresolver = \"3\"\n",
        );
        it.write(
            "crates/opentide-spec/Cargo.toml",
            "[package]\nname = \"opentide-spec\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
        );
        it.write(
            "crates/opentide-spec/src/std_specs.rs",
            "//! Verus: pending #1\n#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]\n",
        );
        let real = include_str!("../../verus.toml");
        let (head, _) = real.split_once("[crates]").unwrap();
        it.write(
            "xtask/verus.toml",
            &format!(
                "{head}[crates]\nverified = [\"opentide-spec\"]\nunverified = []\n\n\
                 [modules]\nbaseline = []\n"
            ),
        );
        it
    }

    fn write(&self, path: &str, text: &str) {
        std::fs::write(self.0.join(path), text).unwrap();
    }

    /// The lines `verify-scope` prints with the crate's `lib.rs` as `lib`.
    fn says(&self, lib: &str, base: &str) -> Vec<String> {
        self.write("crates/opentide-spec/src/lib.rs", lib);
        let output = Command::new(std::env::current_exe().unwrap())
            .args(["child", "--exact", "--nocapture"])
            .current_dir(&self.0)
            .env(BASE, base)
            // The scratch workspace is no repository, whatever a hook has set.
            .env_remove("GIT_DIR")
            .env("GIT_CEILING_DIRECTORIES", env!("CARGO_TARGET_TMPDIR"))
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            // The test's own name may stand before the first one.
            .filter_map(|line| Some(line.get(line.find("verify-scope: ")?..)?.to_owned()))
            .collect()
    }
}

#[test]
fn the_functions_that_fail_nothing_yet_are_said_and_so_is_a_base_that_cannot_be_read() {
    let workspace = Workspace::new();
    let notice = "verify-scope: the 1 lines above about functions fail nothing yet \
                  ([functions] enforce in xtask/verus.toml)";
    let answered = "//! Verus: pending #1\n";
    let wrong = "//! Verus: pending #1\n// unproved(pending #2)\nfn getter() -> u8 { 1 }\n";

    let said = workspace.says(wrong, "");
    assert!(said.iter().any(|line| line == notice), "{said:?}");
    let said = workspace.says(answered, "");
    assert!(
        !said.iter().any(|line| line.contains("fail nothing yet")),
        "{said:?}"
    );

    let said = workspace.says(answered, "nowhere");
    let unread = "verify-scope: the functions could not be read: git ";
    assert!(said.iter().any(|line| line.starts_with(unread)), "{said:?}");
}
