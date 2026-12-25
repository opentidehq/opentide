//! `cargo run -p xtask-verus --bin verus-doc` end to end, on a copy of this workspace's pin and a
//! stand-in `cargo` (`metadata` and `doc`) and `verusdoc`, with a `PATH` of the test's making:
//! the Verus release must be a directory with both `verus` and `libvstd.rlib`, `verusdoc` must be
//! on `PATH` (exit 2 otherwise, before anything is built), a failed `cargo doc` or post-processor
//! exits 1, and a run that builds writes the index page and exits 0. An `exec const`'s page must
//! show its `ensures` (#4254), and `scripts/ci/verusdoc-wrapper.sh` runs rustdoc on the sources
//! rewritten for it.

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

/// A scratch directory, removed when the test ends.
struct Fake {
    dir: PathBuf,
}

impl Drop for Fake {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl Fake {
    /// A workspace with this one's pin, a `cargo` whose `doc` makes the output directory and
    /// exits with `doc-status`, a `verusdoc` that exits with `verusdoc-status` (in `tools/`),
    /// and a Verus release in `release/` that holds `release` (a list of file names).
    fn new(name: &str, release: &[&str]) -> Self {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("verusdoc-{name}-{}", std::process::id()));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        let root = dir.join("root");
        for sub in [
            "root/xtask",
            "root/crates/opentide-spec/src",
            "bin",
            "tools",
            "release",
        ] {
            std::fs::create_dir_all(dir.join(sub)).unwrap();
        }
        let real = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        std::fs::copy(real.join("xtask/verus.toml"), root.join("xtask/verus.toml")).unwrap();
        std::fs::write(
            dir.join("metadata.json"),
            serde_json::json!({
                "workspace_root": root.display().to_string(),
                "packages": [{
                    "name": "opentide-spec",
                    "version": "1.0.0",
                    "manifest_path": root.join("crates/opentide-spec/Cargo.toml"),
                    "targets": [{"kind": ["lib"], "name": "opentide_spec"}],
                    "metadata": {"verus": {"verify": true}},
                }],
            })
            .to_string(),
        )
        .unwrap();
        for file in release {
            std::fs::write(dir.join("release").join(file), "").unwrap();
        }
        let here = dir.display();
        write_executable(
            &dir.join("bin/cargo"),
            &format!(
                "#!/bin/sh\n\
                 case \"$1\" in\n\
                 metadata) cat '{here}/metadata.json';;\n\
                 doc) echo \"$*\" >> '{here}/cargo.log'\n\
                   echo \"${{VERUSDOC_SOURCES:-none}}\" >> '{here}/sources.log'\n\
                   mkdir -p \"$CARGO_TARGET_DIR/doc/opentide_spec\"\n\
                   cp '{here}'/constant.*.html \"$CARGO_TARGET_DIR/doc/opentide_spec\" 2>/dev/null\n\
                   exit \"$(cat '{here}/doc-status' 2>/dev/null || echo 0)\";;\n\
                 esac\n"
            ),
        );
        write_executable(
            &dir.join("tools/verusdoc"),
            &format!(
                "#!/bin/sh\necho ran >> '{here}/verusdoc.log'\n\
                 exit \"$(cat '{here}/verusdoc-status' 2>/dev/null || echo 0)\"\n"
            ),
        );
        Self { dir }
    }

    fn set(&self, name: &str, text: &str) {
        std::fs::write(self.dir.join(name), text).unwrap();
    }

    fn log(&self, name: &str) -> String {
        std::fs::read_to_string(self.dir.join(name)).unwrap_or_default()
    }

    /// The index page a run that builds writes.
    fn index(&self) -> Option<String> {
        std::fs::read_to_string(self.dir.join("target/verusdoc/doc/index.html")).ok()
    }

    /// `verus-doc -p opentide-spec`, the workspace's one crate, with `PATH` the release, `tools/`
    /// when `verusdoc` is to be found, the stand-in `cargo` and the system's shell tools.
    fn run(&self, verusdoc: bool) -> Output {
        let mut dirs = vec![self.dir.join("release")];
        if verusdoc {
            dirs.push(self.dir.join("tools"));
        }
        dirs.push(self.dir.join("bin"));
        dirs.extend(["/usr/bin", "/bin"].map(PathBuf::from));
        Command::new(env!("CARGO_BIN_EXE_verus-doc"))
            .args(["-p", "opentide-spec"])
            .current_dir(&self.dir)
            .env("PATH", std::env::join_paths(dirs).unwrap())
            .env("CARGO", self.dir.join("bin/cargo"))
            .env("CARGO_TARGET_DIR", self.dir.join("target"))
            .output()
            .expect("run verus-doc")
    }
}

fn text(output: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

const RELEASE: [&str; 2] = ["verus", "libvstd.rlib"];

#[test]
fn a_release_without_its_vstd_is_no_release() {
    for release in [&["verus"][..], &["libvstd.rlib"][..], &[][..]] {
        let fake = Fake::new("no-release", release);
        let output = fake.run(true);
        assert_eq!(
            output.status.code(),
            Some(2),
            "{release:?}: {}",
            text(&output)
        );
        assert!(
            text(&output).contains("no Verus release on PATH"),
            "{release:?}: {}",
            text(&output)
        );
        assert_eq!(fake.log("cargo.log"), "");
    }
}

#[test]
fn a_missing_verusdoc_stops_the_run_before_cargo_doc() {
    let fake = Fake::new("no-verusdoc", &RELEASE);
    let output = fake.run(false);
    assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    assert!(
        text(&output).contains("verusdoc is not on PATH"),
        "{}",
        text(&output)
    );
    assert_eq!(fake.log("cargo.log"), "");
}

#[test]
fn a_run_documents_the_crates_and_writes_the_index() {
    let fake = Fake::new("builds", &RELEASE);
    let output = fake.run(true);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert!(
        fake.log("cargo.log").starts_with("doc --no-deps"),
        "{}",
        fake.log("cargo.log")
    );
    assert_eq!(fake.log("verusdoc.log"), "ran\n");
    let index = fake.index().expect("the index page");
    assert!(index.contains("<code>opentide-spec</code>"), "{index}");
}

#[test]
fn a_failed_build_or_post_processor_exits_1_without_the_index() {
    let fake = Fake::new("doc-fails", &RELEASE);
    fake.set("doc-status", "101");
    let output = fake.run(true);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("cargo doc FAILED"),
        "{}",
        text(&output)
    );
    assert_eq!(fake.log("verusdoc.log"), "");
    assert_eq!(fake.index(), None);

    let fake = Fake::new("verusdoc-fails", &RELEASE);
    fake.set("verusdoc-status", "3");
    let output = fake.run(true);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("the post-processor FAILED"),
        "{}",
        text(&output)
    );
    assert_eq!(fake.index(), None);
}

const EXEC_CONST: &str = "verus! {

pub exec const LIMIT: usize
    ensures
        LIMIT == 3,
{
    3
}

} // verus!
";

/// #4254: rustdoc refuses the ghost-mode body of an `exec const` with an `ensures`, and Verus's
/// macros write no clause of one, so the seven there were hidden. A run documents one from a
/// rewritten copy, and fails when its page has no contract.
#[test]
fn an_exec_const_is_documented_with_its_ensures_or_the_run_fails() {
    let fake = Fake::new("exec-const", &RELEASE);
    let source = fake.dir.join("root/crates/opentide-spec/src/lib.rs");
    std::fs::write(&source, EXEC_CONST).unwrap();
    fake.set("constant.LIMIT.html", "<h1>Constant LIMIT</h1>");
    let output = fake.run(true);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        text(&output).contains("no page shows the const LIMIT with its contract"),
        "{}",
        text(&output)
    );
    assert_eq!(fake.index(), None);

    fake.set(
        "constant.LIMIT.html",
        "<span class=\"verus-spec-keyword\">ensures</span><pre>LIMIT == <span>3</span>,</pre>",
    );
    let output = fake.run(true);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let sources = fake.dir.join("target/verusdoc/sources");
    assert!(
        fake.log("sources.log")
            .lines()
            .all(|line| Path::new(line) == sources),
        "{}",
        fake.log("sources.log")
    );
    let read = std::fs::read_to_string(sources.join("crates/opentide-spec/src/lib.rs")).unwrap();
    assert!(read.contains("verusdoc_special_attr ensures"), "{read}");
    assert_eq!(std::fs::read_to_string(source).unwrap(), EXEC_CONST);
}

#[test]
fn a_run_without_such_a_const_documents_the_workspace_itself() {
    let fake = Fake::new("no-const", &RELEASE);
    let output = fake.run(true);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    assert_eq!(fake.log("sources.log"), "none\n");
}

/// Rustdoc alone reads the rewritten sources, in the ghost mode that keeps every contract:
/// without `verus_keep_ghost_body` Verus's macros drop the private ghost functions.
#[test]
fn the_wrapper_runs_rustdoc_in_ghost_mode_on_the_rewritten_sources() {
    let fake = Fake::new("wrapper", &RELEASE);
    let here = fake.dir.display();
    write_executable(
        &fake.dir.join("tools/rustdoc"),
        &format!("#!/bin/sh\n{{ pwd; echo \"$VERUSDOC $*\"; }} > '{here}/rustdoc.log'\n"),
    );
    write_executable(
        &fake.dir.join("release/rust_verify"),
        &format!("#!/bin/sh\npwd > '{here}/rustc.log'\n"),
    );
    let wrapper = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .unwrap()
        .join("scripts/ci/verusdoc-wrapper.sh");
    let root = std::fs::canonicalize(fake.dir.join("root")).unwrap();
    let sources = std::fs::canonicalize(fake.dir.join("tools")).unwrap();
    let run = |args: &[&str], rewritten: bool| {
        let mut command = Command::new(&wrapper);
        command
            .current_dir(&root)
            .args(args)
            .env("VERUS_DIR", fake.dir.join("release"))
            .env(
                "PATH",
                std::env::join_paths([
                    fake.dir.join("tools"),
                    PathBuf::from("/usr/bin"),
                    PathBuf::from("/bin"),
                ])
                .unwrap(),
            )
            .env_remove("VERUSDOC_SOURCES");
        if rewritten {
            command.env("VERUSDOC_SOURCES", &sources);
        }
        let output = command.output().unwrap();
        assert!(output.status.success(), "{}", text(&output));
    };
    let rustdoc = ["--edition=2024", "crates/a/src/lib.rs"];
    for (rewritten, dir) in [(true, &sources), (false, &root)] {
        run(&rustdoc, rewritten);
        let log = fake.log("rustdoc.log");
        let (cwd, line) = log.split_once('\n').unwrap();
        assert_eq!(Path::new(cwd), dir);
        assert!(
            line.starts_with("1 --edition=2024 crates/a/src/lib.rs"),
            "{line}"
        );
        assert!(
            line.contains("--cfg verus_keep_ghost --cfg verus_keep_ghost_body"),
            "{line}"
        );
        // A module hidden from a crate's API is proved, and its page is checked for.
        assert!(line.contains("--document-hidden-items"), "{line}");
    }
    // A compile reads the workspace, whatever rustdoc reads.
    run(&["rustc", "crates/a/src/lib.rs"], true);
    assert_eq!(Path::new(fake.log("rustc.log").trim()), root);
}
