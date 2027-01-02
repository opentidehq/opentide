//! The stages that add every column of a file: `readFile()` and `match()`
//! without `include`.
//!
//! The file is not in the query, so its columns are not known. Where a later
//! stage gives columns of its own, as an aggregate does, only those the stages
//! between them read can matter. A first reading of the query collects them.
//!
//! Verus: pending #5245

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use vstd::prelude::*;

use opentide_core::ByteSpan;
use opentide_cql::reading::Call;

use super::names::Names;
#[cfg(verus_keep_ghost)]
use super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::stages::named::lists_read;
use super::{Columns, Lowerer};

/// The columns read of each file, by where its stage starts.
pub(super) type Files = BTreeMap<usize, Vec<String>>;

/// A stage that added all columns of a file.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub(super) struct Since {
    /// What tells the stage, by where it starts.
    stage: usize,
    /// The columns set after it.
    set: Names,
    /// The array of a `split()`, whose elements may have fields that no one knows.
    splits: Option<String>,
}

/// A stage adds all columns of a file, and those of `known` whatever it has.
#[verus_verify]
pub(super) fn open(all: &mut Vec<Since>, stage: usize, known: Names) {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases all@.len() - next))]
    while next < all.len() {
        if all[next].stage == stage {
            all.remove(next);
        } else {
            next += 1;
        }
    }
    all.push(Since {
        stage,
        set: known,
        splits: None,
    });
}

/// A `split()` adds the fields of an object, which no module can name.
pub(super) fn open_split(all: &mut Vec<Since>, stage: usize, array: &str) {
    all.retain(|one| one.stage != stage);
    all.push(Since {
        stage,
        set: Names::new(),
        splits: Some(array.to_owned()),
    });
}

/// Whether some stage adds columns of which the query reads only those it names.
pub(super) fn parses(all: &[Since]) -> bool {
    all.iter().any(|one| one.splits.is_none())
}

/// A later stage sets a column.
// unproved(library): it changes each of a slice in turn, and claims nothing
#[verus_verify(external_body)]
pub(super) fn set(all: &mut [Since], name: &str) {
    for one in all {
        one.set.insert(name.to_owned());
    }
}

/// What was read so far, which a value that is only read adds to.
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Default)]
pub(super) struct Kept(RefCell<Reads>);

#[verus_verify]
impl Kept {
    /// Nothing, which is what was read before the first stage.
    // unproved(library): it makes a `RefCell`, and claims nothing
    #[verus_verify(external_body)]
    pub(super) fn none() -> Self {
        Self::default()
    }
}

impl Kept {
    /// What was read.
    pub(super) fn into_reads(self) -> Reads {
        self.0.into_inner()
    }
}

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
    /// The stages of `split()`.
    splits: BTreeSet<usize>,
    /// Those of them after which something reads all columns of a row, or an element of the
    /// array: an array in an array gives its rows such fields.
    shown: BTreeSet<usize>,
}

impl Reads {
    /// The columns of each file, or none where some cannot be told.
    pub(super) fn files(self) -> Files {
        let split: Vec<usize> = self
            .splits
            .iter()
            .filter(|stage| self.closed.contains(stage) && !self.shown.contains(stage))
            .copied()
            .collect();
        let mut files = self.of_files();
        files.extend(split.into_iter().map(|stage| (stage, Vec::new())));
        files
    }

    /// Whether no stage adds columns that are not known.
    pub(super) fn known(&self) -> bool {
        self.open.is_empty() && self.splits.is_empty()
    }

    fn of_files(self) -> Files {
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

#[verus_verify]
impl Lowerer<'_> {
    /// Notes that all columns of a row are read.
    // unproved(library): it writes down in a `RefCell` what was read, and claims nothing
    #[verus_verify(external_body)]
    pub(super) fn all_read(&self, cols: &Columns) {
        self.everything(cols);
    }

    /// Notes that a column is read by its name.
    // unproved(library): it writes down in a `RefCell` what was read, and claims nothing
    #[verus_verify(external_body)]
    pub(super) fn read_by_name(&self, name: &str, cols: &Columns) {
        self.wants(name, cols);
    }

    /// Notes that columns keep their own value in a row for which a stage that sets them
    /// has none, as one without a row in the file of a `match()`.
    // unproved(library): it writes down in a `RefCell` what was read, and claims nothing
    #[verus_verify(external_body)]
    pub(super) fn may_keep(&self, names: &[String], cols: &Columns) {
        for name in names {
            self.wants(name, cols);
        }
    }

    /// Notes that the next rows have columns of their own.
    // unproved(library): it writes down in a `RefCell` what was read, and claims nothing
    #[verus_verify(external_body)]
    pub(super) fn closes(&self, cols: &Columns) {
        self.reads
            .0
            .borrow_mut()
            .closed
            .extend(cols.open.iter().map(|one| one.stage));
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// [`Lowerer::file_columns`] of the stage that starts at `at`, with what tells the
    /// stage and what is taken for granted of the columns: every name that the query
    /// writes and a stage behind this call reads is among them. `None` in the first pass,
    /// which is the one that notes them.
    // unproved(pending #5245): the first pass notes what later stages read
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            r matches Some((_, columns)) ==> lists_read(self.query@, call.at, texts_of(columns@)),
    )]
    pub(super) fn later_columns(&self, call: &Call, at: ByteSpan) -> Option<(usize, Vec<String>)> {
        // Only the contract speaks of the call.
        let _ = call;
        self.files.as_ref()?;
        let stage = self.stage_key(at);
        Some((stage, self.file_columns(stage)?))
    }
}

impl Lowerer<'_> {
    /// The columns of the file that a stage adds, as far as the query reads
    /// them; `None` where they cannot be told.
    pub(super) fn file_columns(&self, stage: usize) -> Option<Vec<String>> {
        match &self.files {
            Some(files) => files.get(&stage).cloned(),
            None => {
                self.reads.0.borrow_mut().open.entry(stage).or_default();
                Some(Vec::new())
            }
        }
    }

    /// Whether all columns are shown of the rows that a `split()` makes, or read by a later
    /// stage that is not told which it needs.
    pub(super) fn shows_all(&self, stage: usize) -> bool {
        match &self.files {
            Some(files) => !files.contains_key(&stage),
            None => {
                self.reads.0.borrow_mut().splits.insert(stage);
                false
            }
        }
    }

    /// The stage parses an object: its columns may be elements of arrays.
    pub(super) fn parses_object(&self, stage: usize) {
        self.reads.0.borrow_mut().objects.insert(stage);
    }

    /// A column is read by its name.
    pub(super) fn wants(&self, name: &str, cols: &Columns) {
        for since in &cols.open {
            if since.set.contains(name) {
                continue;
            }
            let mut reads = self.reads.0.borrow_mut();
            if let Some(array) = &since.splits {
                let inside = name.strip_prefix(array.as_str());
                if inside.is_some_and(|rest| rest.starts_with('[')) {
                    reads.shown.insert(since.stage);
                }
            } else {
                reads
                    .open
                    .entry(since.stage)
                    .or_default()
                    .insert(name.to_owned());
            }
        }
    }

    /// All columns of a row are read, or are in the result.
    pub(super) fn everything(&self, cols: &Columns) {
        let mut reads = self.reads.0.borrow_mut();
        reads.whole |= parses(&cols.open);
        let split = cols.open.iter().filter(|one| one.splits.is_some());
        reads.shown.extend(split.map(|one| one.stage));
    }
}
