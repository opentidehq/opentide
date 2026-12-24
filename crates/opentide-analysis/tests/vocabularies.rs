//! The editor's vocabularies are the one bundled set (UC-1.6, #812).
//!
//! `src/opentide/data/vocabulary` is what opentide-schema compiles in for
//! `opentide validate` and what the upstream sync writes. The editor read a
//! second copy (`data/catalogs/tide/vocabs`) until #812, and it had drifted:
//! 5 of 35 files differed, `actors` by 538 lines. These tests hold every
//! vocabulary the editor offers to that one directory, so a copy cannot
//! come back unnoticed.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn vocabulary_dir() -> PathBuf {
    repo().join("src/opentide/data/vocabulary")
}

/// Every `*.vocab.toml` of the bundled directory, by field (the file name
/// without the suffix).
fn on_disk() -> BTreeSet<String> {
    std::fs::read_dir(vocabulary_dir())
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .filter_map(|name| name.strip_suffix(".vocab.toml").map(str::to_owned))
        .collect()
}

#[test]
fn the_editor_reads_every_bundled_vocabulary() {
    let compiled: BTreeSet<String> = opentide_analysis::tide::bundled_vocabs()
        .values()
        .map(|vocab| vocab.field.clone())
        .collect();
    // A file's field is its name, but for the two that spell a dot
    // differently (`att&ck.groups` is the field `actors`' companion): every
    // file is compiled in, and every vocabulary comes from a file.
    let files = on_disk();
    assert_eq!(files.len(), 33, "{files:?}");
    assert_eq!(compiled.len(), files.len(), "{compiled:?} vs {files:?}");
    for field in &compiled {
        assert!(files.contains(field), "{field} is in no bundled file");
    }
}

#[test]
fn the_editor_reads_the_bundled_file_itself() {
    let actors = opentide_analysis::tide::vocab_for_field("actors").unwrap();
    let text = std::fs::read_to_string(vocabulary_dir().join("actors.vocab.toml")).unwrap();
    let document: toml::Value = toml::from_str(&text).unwrap();
    // `actors` is scoped (`scoped` in the model), so a key is written
    // `<stage>::<id>`: every id of the file is one of the editor's keys.
    let keys = document.get("keys").and_then(|k| k.as_array()).unwrap();
    assert!(keys.len() > 1000, "{}", keys.len());
    for key in keys {
        let id = key.get("id").unwrap().as_str().unwrap();
        assert!(
            actors
                .keys
                .iter()
                .any(|k| k.name.ends_with(&format!("::{id}"))),
            "{id} is in the file, not the editor"
        );
    }
    // The MISP galaxy entries the stale copy did not have (it was the
    // ATT&CK 19.2 refresh; the bundled file is 20.0).
    assert!(
        actors
            .keys
            .iter()
            .any(|k| k.name.ends_with("::01219d2a-9038-4a42-9090-2b4e964afb26")),
        "the editor reads an older vocabulary than `validate`"
    );
}

#[test]
fn there_is_no_second_vocabulary_directory() {
    let stale = repo().join("data/catalogs/tide/vocabs");
    assert!(
        !stale.exists(),
        "{} is back: the editor and `validate` read one set of vocabularies (#812)",
        stale.display()
    );
}

/// The vocabulary a field reference names: `actors::1.1` and `surface` are `actors` and `surface`.
fn vocabulary_of(reference: &str) -> &str {
    reference
        .split_once("::")
        .map_or(reference, |(field, _)| field)
}

#[test]
fn the_editor_scopes_the_vocabularies_the_model_scopes() {
    // The model's `tide.vocab.scoped` attributes (`opentide generate schemas`'s `vocab_scoped`)
    // are what `validate` reads; the editor's vocabulary model reads the vocabulary files' own
    // `scoped` (specifications RFC 0009). They must agree, or one writes `Process` where the
    // other wants `Host::Process`.
    let mut scoped = BTreeSet::new();
    let mut unscoped = BTreeSet::new();
    for schema in [
        "rule::1.0",
        "rule::1.1",
        "threat::1.0",
        "threat::1.1",
        "objective::1.0",
        "objective::1.1",
    ] {
        let fields = opentide_highlight::tide_fields_of(schema);
        assert!(!fields.is_empty(), "{schema}");
        for field in fields {
            let (references, is_scoped) = opentide_highlight::tide_field_vocab(&field);
            for reference in references {
                let vocabulary = vocabulary_of(reference).to_owned();
                if is_scoped {
                    scoped.insert(vocabulary);
                } else {
                    unscoped.insert(vocabulary);
                }
            }
        }
    }
    assert_eq!(
        scoped.iter().map(String::as_str).collect::<Vec<_>>(),
        ["actors", "signal.entities", "surface"],
        "{unscoped:?}"
    );
    let editor = opentide_analysis::tide::bundled_vocabs();
    for field in &scoped {
        assert!(editor[field].scoped, "{field} is scoped in the model");
    }
    for field in &unscoped {
        assert!(!editor[field].scoped, "{field} is not scoped in the model");
    }
    // `threat.chaining` names its vocabulary in no field of the model (its entries are open
    // mappings), `validate` reads it scoped (`relation: sequence::precedes`, RFC 0009, with the
    // bare relation as a shorthand): so does the editor, which offers the scoped relation.
    let chaining = &editor["chaining_relations"];
    assert!(chaining.scoped && chaining.shorthand);
    assert!(
        chaining
            .keys
            .iter()
            .any(|key| key.name == "sequence::precedes")
    );
    assert!(chaining.keys.iter().all(|key| key.name.contains("::")));
}
