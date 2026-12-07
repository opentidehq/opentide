//! Reads saved inputs of the language targets as the targets read them, and
//! prints each as one JSON line: the query text and the dialect it is read in.
//!
//! The weekly differentials (`.github/workflows/engine-fuzz-weekly.yml`,
//! `scripts/ci/weekly_fuzz.py`) feed other parsers and the last release with a
//! corpus the nightly grew; an input of a generating target (`kql`, `spl`,
//! `kuery`, `lucene`, `datadog`, `falco`, `cql`, `exabeam`) is the bytes a
//! generator draws a query from, so the text has to be made by the same code
//! the target runs.
//!
//! ```text
//! fuzz-render <corpus-dir> < paths
//! ```
//!
//! `paths` has one file a line, relative to `<corpus-dir>`, whose first folder
//! is the target (`kql/0a1b…`). A line whose target is no language, or whose
//! file cannot be read, is left out and named on standard error. One line of
//! output: `{"path", "target", "id", "platform", "profile", "text"}`, `id` the
//! SHA-256 of the file's bytes.

use std::io::{BufRead, Write};
use std::path::Path;
use std::process::ExitCode;

use opentide_fuzz::targets::lang::rendered;

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1);
    let (Some(root), None) = (arguments.next(), arguments.next()) else {
        eprintln!("usage: fuzz-render <corpus-dir> < paths");
        return ExitCode::from(2);
    };
    let root = Path::new(&root);
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let Ok(line) = line else {
            eprintln!("fuzz-render: cannot read standard input");
            return ExitCode::FAILURE;
        };
        let path = line.trim();
        if path.is_empty() {
            continue;
        }
        let Some(target) = path.split('/').next() else {
            continue;
        };
        let bytes = match std::fs::read(root.join(path)) {
            Ok(bytes) => bytes,
            Err(error) => {
                eprintln!("fuzz-render: {path}: {error}");
                continue;
            }
        };
        let Some(query) = rendered(target, &bytes) else {
            eprintln!("fuzz-render: {path}: {target} is no language target");
            continue;
        };
        let profile = format!("{:?}", query.profile).to_lowercase();
        let row = serde_json::json!({
            "path": path,
            "target": target,
            "id": opentide_core::text::sha256_hex(&bytes),
            "platform": query.platform,
            "profile": profile,
            "text": query.text,
        });
        if writeln!(out, "{row}").is_err() {
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
