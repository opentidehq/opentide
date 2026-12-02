//! The engine does not speak Pydantic (#2486).
//!
//! The Python SDK keeps a Pydantic-compatible surface, and whatever that
//! needs lives in the Python layer: `crates/opentide-schema/src/python.rs`
//! (the one table from the engine's error codes to pydantic-core's `type`
//! names) and `crates/opentide-schema/src/python/`. No other Rust source of a
//! crate (`crates/*/src`) names Pydantic, in code or in a comment: a comment
//! that says "as Pydantic does" says the engine copies it. Say "the retired
//! Python models" for what the recorded comparison tables hold.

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

/// The Python layer of the model crate, relative to the workspace root.
fn is_python_layer(relative: &str) -> bool {
    relative == "crates/opentide-schema/src/python.rs"
        || relative.starts_with("crates/opentide-schema/src/python/")
}

#[test]
fn only_the_python_layer_names_pydantic() -> TestResult {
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
            if is_python_layer(&relative) {
                continue;
            }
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
        "Pydantic is the Python layer's vocabulary (crates/opentide-schema/src/python.rs); the \
         engine has its own codes and words. Found outside it:\n{}",
        found.join("\n")
    );
    Ok(())
}
