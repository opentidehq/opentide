//! Shared by the corpus tests.

#[path = "../../../testdata/corpus_files.rs"]
mod corpus_files;

use std::path::PathBuf;

/// Every `.kql` file under `crates/testdata`, sorted.
pub fn corpus() -> Vec<PathBuf> {
    corpus_files::corpus("kql", 300)
}
