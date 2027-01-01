//! The query files of the corpora: one file, which the language crates' tests
//! include (`#[path]`). A folder that cannot be read fails, and so do fewer
//! files than the test counts on, so that no corpus test passes over nothing.

#![allow(dead_code, reason = "each test binary uses part of the helpers")]

use std::path::{Path, PathBuf};

/// Every `.<extension>` file under `crates/testdata`, sorted: `at_least` of
/// them.
pub fn corpus(extension: &str, at_least: usize) -> Vec<PathBuf> {
    corpus_in(&["."], extension, at_least)
}

/// [`corpus`], of these folders of `crates/testdata`.
pub fn corpus_in(folders: &[&str], extension: &str, at_least: usize) -> Vec<PathBuf> {
    let testdata = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata");
    let mut files = Vec::new();
    for folder in folders {
        walk(&testdata.join(folder), extension, &mut files);
    }
    files.sort();
    assert!(
        files.len() >= at_least,
        "{} .{extension} files under {folders:?} of crates/testdata, fewer than {at_least}",
        files.len()
    );
    files
}

/// The name and the text of each file of [`corpus_in`].
pub fn texts_in(folders: &[&str], extension: &str, at_least: usize) -> Vec<(String, String)> {
    (corpus_in(folders, extension, at_least).iter())
        .map(|path| {
            let text = std::fs::read_to_string(path)
                .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
            let name = path.file_name().unwrap_or_default();
            (name.to_string_lossy().into_owned(), text)
        })
        .collect()
}

fn walk(folder: &Path, extension: &str, files: &mut Vec<PathBuf>) {
    let entries =
        std::fs::read_dir(folder).unwrap_or_else(|error| panic!("{}: {error}", folder.display()));
    for entry in entries {
        let path = entry
            .unwrap_or_else(|error| panic!("{}: {error}", folder.display()))
            .path();
        if path.is_dir() {
            walk(&path, extension, files);
        } else if path.extension().is_some_and(|found| found == extension) {
            files.push(path);
        }
    }
}
