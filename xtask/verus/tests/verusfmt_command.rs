//! `cargo run -p xtask-verus --bin verusfmt` end to end, on a scratch workspace with a stand-in
//! `cargo` (`metadata`), `git` (`ls-files`) and `verusfmt`: which files the formatter is given
//! (the list's, the ones named, `--all`'s: only those with a `verus!` block), that `--verus-only`
//! is always passed, that the pinned version is the one on PATH, and that a list that names a file
//! with no block, twice or out of order is a failure of its own (exit 1; 2 is a run that could
//! not happen).

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "test helpers outside #[test] functions"
)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Writes an executable from a `/bin/sh` child, so that no fork of this process holds the file
/// open for writing when it is run (the "text file busy" of a script written and run at once).
fn write_executable(path: &Path, text: &str) {
    use std::io::Write as _;
    let mut child = Command::new("/bin/sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh"])
        .arg(path)
        .stdin(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}

const BLOCK: &str = "verus! {\nspec fn a() -> int { 1 }\n}\n";

struct Scratch {
    dir: PathBuf,
    version: String,
}

impl Scratch {
    /// A workspace whose `[verusfmt] files` is `files`, holding `a.rs` and `b.rs` with a `verus!`
    /// block, `plain.rs` with none and `comment.rs` that only names the macro in a comment.
    fn new(name: &str, files: &[&str]) -> Self {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("verusfmt-{name}-{}", std::process::id()));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        let root = dir.join("root");
        std::fs::create_dir_all(root.join("xtask")).unwrap();
        std::fs::create_dir_all(root.join("crates/c/src")).unwrap();
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        let real = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        let pin = std::fs::read_to_string(real.join("xtask/verus.toml")).unwrap();
        let pin = xtask_verus::Pin::parse(&pin).unwrap();
        let text = std::fs::read_to_string(real.join("xtask/verus.toml")).unwrap();
        let (before, rest) = text.split_once("files = [\n").unwrap();
        let (_, after) = rest.split_once("\n]\n").unwrap();
        let list: Vec<String> = files.iter().map(|f| format!("  \"{f}\",\n")).collect();
        let text = format!("{before}files = [\n{}]\n{after}", list.concat());
        std::fs::write(root.join("xtask/verus.toml"), text).unwrap();
        for (file, body) in [
            ("a.rs", BLOCK),
            ("b.rs", BLOCK),
            ("plain.rs", "fn f() {}\n"),
            ("comment.rs", "// verus! { } is not a block\nfn f() {}\n"),
        ] {
            std::fs::write(root.join("crates/c/src").join(file), body).unwrap();
        }
        std::fs::write(
            dir.join("metadata.json"),
            serde_json::json!({"workspace_root": root.display().to_string(), "packages": []})
                .to_string(),
        )
        .unwrap();
        let here = dir.display();
        write_executable(
            &dir.join("bin/cargo"),
            &format!("#!/bin/sh\ncase \"$1\" in metadata) cat '{here}/metadata.json';; esac\n"),
        );
        write_executable(
            &dir.join("bin/git"),
            "#!/bin/sh\nprintf 'crates/c/src/a.rs\\0crates/c/src/plain.rs\\0crates/c/src/comment.rs\\0crates/c/src/b.rs\\0'\n",
        );
        let shown = &pin.verusfmt.version;
        write_executable(
            &dir.join("bin/verusfmt"),
            &format!(
                "#!/bin/sh\n\
                 if [ \"$1\" = --version ]; then echo 'verusfmt {shown}'; exit 0; fi\n\
                 echo \"$*\" >> '{here}/verusfmt.log'\n\
                 exit \"$(cat '{here}/verusfmt-status' 2>/dev/null || echo 0)\"\n"
            ),
        );
        Self {
            dir,
            version: pin.verusfmt.version,
        }
    }

    fn set(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).unwrap();
    }

    fn log(&self) -> String {
        std::fs::read_to_string(self.dir.join("verusfmt.log")).unwrap_or_default()
    }

    fn run(&self, args: &[&str]) -> Output {
        let path = format!(
            "{}:{}",
            self.dir.join("bin").display(),
            std::env::var("PATH").unwrap_or_default()
        );
        Command::new(env!("CARGO_BIN_EXE_verusfmt"))
            .args(args)
            .current_dir(&self.dir)
            .env("PATH", path)
            .env("CARGO", self.dir.join("bin/cargo"))
            .output()
            .expect("run verusfmt")
    }
}

fn text(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

const A: &str = "crates/c/src/a.rs";
const B: &str = "crates/c/src/b.rs";

#[test]
fn the_list_is_formatted_with_verus_only() {
    let scratch = Scratch::new("list", &[A, B]);
    let output = scratch.run(&[]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(scratch.log().trim(), format!("--verus-only {A} {B}"));
    assert!(
        text(&output).contains("verusfmt: 2 files, formatted"),
        "{}",
        text(&output)
    );
}

#[test]
fn check_passes_check_and_a_file_to_format_is_exit_1() {
    let scratch = Scratch::new("check", &[A]);
    scratch.set("verusfmt-status", "1");
    let output = scratch.run(&["--check"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert_eq!(scratch.log().trim(), format!("--verus-only --check {A}"));
    assert!(
        text(&output).contains("`cargo xtask verusfmt` formats them"),
        "{}",
        text(&output)
    );
}

#[test]
fn a_listed_file_without_a_block_is_named_and_the_formatter_never_runs() {
    let scratch = Scratch::new("noblock", &[A, "crates/c/src/comment.rs"]);
    let output = scratch.run(&["--check"]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output)
            .contains("crates/c/src/comment.rs: in [verusfmt] files but holds no `verus!` block"),
        "{}",
        text(&output)
    );
    assert!(scratch.log().is_empty());
}

#[test]
fn a_missing_a_twice_listed_and_an_unsorted_file_are_each_a_problem() {
    for (name, files, said) in [
        (
            "missing",
            vec![A, "crates/c/src/gone.rs"],
            "gone.rs: in [verusfmt] files but unreadable",
        ),
        ("twice", vec![A, A], "listed twice in [verusfmt] files"),
        ("unsorted", vec![B, A], "[verusfmt] files is not sorted"),
    ] {
        let scratch = Scratch::new(name, &files);
        let output = scratch.run(&["--check"]);
        assert_eq!(output.status.code(), Some(1), "{name}: {}", text(&output));
        assert!(text(&output).contains(said), "{name}: {}", text(&output));
        assert!(scratch.log().is_empty(), "{name}");
    }
}

#[test]
fn files_named_are_formatted_unless_they_hold_no_block() {
    let scratch = Scratch::new("named", &[A]);
    let output = scratch.run(&["crates/c/src/b.rs", "crates/c/src/plain.rs"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(scratch.log().trim(), format!("--verus-only {B}"));
    assert!(
        text(&output).contains("crates/c/src/plain.rs: no `verus!` block, skipped"),
        "{}",
        text(&output)
    );
}

#[test]
fn all_takes_every_tracked_file_with_a_block_and_only_those() {
    let scratch = Scratch::new("all", &[A]);
    let output = scratch.run(&["--all"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(scratch.log().trim(), format!("--verus-only {A} {B}"));
}

#[test]
fn nothing_to_format_runs_no_formatter() {
    let scratch = Scratch::new("none", &[]);
    let output = scratch.run(&["crates/c/src/plain.rs"]);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(scratch.log().is_empty());
}

#[test]
fn another_version_on_path_is_a_run_that_could_not_happen() {
    let scratch = Scratch::new("version", &[A]);
    // The stand-in prints the pinned version: rewrite it for another release.
    let bin = scratch.dir.join("bin/verusfmt");
    let script = std::fs::read_to_string(&bin)
        .unwrap()
        .replace(&format!("verusfmt {}", scratch.version), "verusfmt 0.0.1");
    write_executable(&bin, &script);
    let output = scratch.run(&["--check"]);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("verusfmt 0.0.1 is on PATH"),
        "{}",
        text(&output)
    );
    assert!(scratch.log().is_empty());
}
