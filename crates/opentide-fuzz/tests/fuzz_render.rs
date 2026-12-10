//! `fuzz-render` reads the paths of saved inputs on standard input and prints
//! each language target's input as one JSON line, for the weekly differentials
//! (`scripts/ci/weekly_fuzz.py`): the built binary is run on a corpus folder.

use std::error::Error;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use serde_json::{Value, json};

type Result<T = ()> = std::result::Result<T, Box<dyn Error>>;

/// A `lucene` input: format bytes, then the text the target reads.
const LUCENE: &[u8] = b"\x00\x01\x00\x00title:foo AND bar";
/// A `kql` input that reads a plain text, in no platform's dialect.
const KQL: &[u8] = b"\x00\x00\x00\x00T | take 1";

fn fuzz_render(arguments: &[&Path], stdin: &str) -> Result<Output> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_fuzz-render"))
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // A usage error ends the process before it reads: a broken pipe is not a failure here.
    child
        .stdin
        .take()
        .ok_or("no standard input")?
        .write_all(stdin.as_bytes())
        .ok();
    Ok(child.wait_with_output()?)
}

fn corpus() -> Result<tempfile::TempDir> {
    let root = tempfile::tempdir()?;
    for (path, bytes) in [("lucene/a", LUCENE), ("kql/b", KQL), ("nolang/c", KQL)] {
        let file = root.path().join(path);
        std::fs::create_dir_all(file.parent().ok_or("no folder")?)?;
        std::fs::write(file, bytes)?;
    }
    Ok(root)
}

#[test]
fn each_language_input_is_one_json_line_and_a_bad_line_is_named_and_skipped() -> Result {
    let root = corpus()?;
    let output = fuzz_render(
        &[root.path()],
        "lucene/a\n\n  kql/b  \nkql/missing\nnolang/c\n",
    )?;
    assert_eq!(output.status.code(), Some(0));
    let stdout = String::from_utf8(output.stdout)?;
    let rows = stdout
        .lines()
        .map(serde_json::from_str)
        .collect::<std::result::Result<Vec<Value>, _>>()?;
    assert_eq!(
        rows,
        [
            json!({
                "path": "lucene/a",
                "target": "lucene",
                "id": opentide_core::text::sha256_hex(LUCENE),
                "platform": "elastic",
                "profile": "file",
                "text": "title:foo AND bar",
            }),
            json!({
                "path": "kql/b",
                "target": "kql",
                "id": opentide_core::text::sha256_hex(KQL),
                "platform": "",
                "profile": "file",
                "text": "T | take 1",
            }),
        ]
    );
    let stderr = String::from_utf8(output.stderr)?;
    let lines: Vec<&str> = stderr.lines().collect();
    assert_eq!(lines.len(), 2, "{stderr}");
    assert!(
        lines[0].starts_with("fuzz-render: kql/missing: "),
        "{stderr}"
    );
    assert_eq!(
        lines[1],
        "fuzz-render: nolang/c: nolang is no language target"
    );
    Ok(())
}

#[test]
fn anything_but_one_folder_is_a_usage_error() -> Result {
    let root = corpus()?;
    for arguments in [vec![], vec![root.path(), root.path()]] {
        let output = fuzz_render(&arguments, "lucene/a\n")?;
        assert_eq!(output.status.code(), Some(2), "{arguments:?}");
        assert_eq!(output.stdout, b"", "{arguments:?}");
        assert_eq!(
            String::from_utf8(output.stderr)?,
            "usage: fuzz-render <corpus-dir> < paths\n"
        );
    }
    Ok(())
}
