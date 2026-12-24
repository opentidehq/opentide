//! The engine does not speak Pydantic (#2486).
//!
//! The Python SDK keeps a Pydantic-compatible surface, and what that needs
//! lives in the Python package. No Rust source of a crate (`crates/*/src`)
//! names Pydantic, in code or in a comment: a comment that says "as Pydantic
//! does" says the engine copies it. Say "the retired Python models" for what
//! the recorded comparison tables hold.

use std::error::Error;
use std::path::{Path, PathBuf};

type TestResult = Result<(), Box<dyn Error>>;

fn root() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestResult {
    for entry in std::fs::read_dir(dir).map_err(|err| format!("{}: {err}", dir.display()))? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

#[test]
fn no_crate_names_pydantic() -> TestResult {
    let root = root();
    let mut found = Vec::new();
    for entry in std::fs::read_dir(root.join("crates"))? {
        let src = entry?.path().join("src");
        if !src.is_dir() {
            continue;
        }
        let mut files = Vec::new();
        rust_files(&src, &mut files)?;
        for file in files {
            let relative = file
                .strip_prefix(&root)?
                .to_string_lossy()
                .replace('\\', "/");
            let text = std::fs::read_to_string(&file)?;
            for (number, line) in text.lines().enumerate() {
                if line.to_ascii_lowercase().contains("pydantic") {
                    found.push(format!("{relative}:{}: {}", number + 1, line.trim()));
                }
            }
        }
    }
    assert!(
        found.is_empty(),
        "Pydantic is the Python package's vocabulary; the engine has its own codes and words. \
         Found:\n{}",
        found.join("\n")
    );
    Ok(())
}
