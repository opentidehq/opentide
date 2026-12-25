//! The stages that add every column of a file: `readFile()` and `match()`
//! without `include`.
//!
//! The file is not in the query, so its columns are not known. Where a later
//! stage gives columns of its own, as an aggregate does, only those the stages
//! between them read can matter. A first reading of the query collects them.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use std::collections::{BTreeMap, BTreeSet};

use super::{Columns, Lowerer};

/// The columns read of each file, by where its stage starts.
pub(super) type Files = BTreeMap<usize, Vec<String>>;

/// What the stages after those that add all columns read.
#[derive(Debug, Default)]
pub(super) struct Reads {
    /// The names read after each.
    pub open: BTreeMap<usize, BTreeSet<String>>,
    /// Those after which some stage gives columns of its own.
    closed: BTreeSet<usize>,
    /// Whether something reads all columns of a row.
    whole: bool,
    /// Those that parse an object, where an element of an array has a path.
    objects: BTreeSet<usize>,
}

impl Reads {
    /// The columns of each file, or none where some cannot be told.
    pub(super) fn files(self) -> Files {
        let known = !self.whole && self.open.keys().all(|stage| self.closed.contains(stage));
        // An element of an array of a file has no column of its own here.
        let plain = |name: &String| !name.contains('[');
        let files = self
            .open
            .iter()
            .filter(|(stage, _)| !self.objects.contains(stage));
        if !known || !files.flat_map(|(_, names)| names).all(plain) {
            return Files::new();
        }
        self.open
            .into_iter()
            .map(|(stage, names)| (stage, names.into_iter().collect()))
            .collect()
    }
}

impl Lowerer<'_> {
    /// The columns of the file that a stage adds, as far as the query reads
    /// them; `None` where they cannot be told.
    pub(super) fn file_columns(&self, stage: usize) -> Option<Vec<String>> {
        match &self.files {
            Some(files) => files.get(&stage).cloned(),
            None => {
                self.reads.borrow_mut().open.entry(stage).or_default();
                Some(Vec::new())
            }
        }
    }

    /// The stage parses an object: its columns may be elements of arrays.
    pub(super) fn parses_object(&self, stage: usize) {
        self.reads.borrow_mut().objects.insert(stage);
    }

    /// A column is read by its name.
    pub(super) fn wants(&self, name: &str, cols: &Columns) {
        for (stage, since) in &cols.open {
            if !since.contains(name) {
                let mut reads = self.reads.borrow_mut();
                reads
                    .open
                    .entry(*stage)
                    .or_default()
                    .insert(name.to_owned());
            }
        }
    }

    /// All columns of a row are read, or are in the result.
    pub(super) fn everything(&self, cols: &Columns) {
        if !cols.open.is_empty() {
            self.reads.borrow_mut().whole = true;
        }
    }

    /// The next rows have columns of their own.
    pub(super) fn closes(&self, cols: &Columns) {
        self.reads.borrow_mut().closed.extend(cols.open.keys());
    }
}
