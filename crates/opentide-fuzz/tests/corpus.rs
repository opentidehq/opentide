//! What the replay reads: the language corpora without their metadata line,
//! and the schemas the `config` target compiles in.

use opentide_fuzz::saved::{self, crate_dir, files, with_lf_line_ends, without_first_line};
use opentide_fuzz::targets::{lang, tide};

/// A language corpus file, `crates/testdata/corpus/<lang>/…`, starts with
/// its metadata tag (`// prod:…`, `# prod:…`, a fenced `prod:…` in SPL): a
/// line that is no part of a query, and in SPL opens a comment that never
/// closes, so no seed meant to be valid parsed. No target may be handed it.
#[test]
fn no_corpus_seed_reaches_a_target_with_its_metadata_line() {
    let corpus = crate_dir().join("../testdata/corpus");
    let mut checked = 0;
    // `query_at` is no language: it has no corpus.
    for target in lang::TARGETS.iter().filter(|t| t.name != "query_at") {
        let dir = corpus.join(target.name);
        let on_disk = files(&dir);
        assert!(
            !on_disk.is_empty(),
            "{}: no corpus under {}",
            target.name,
            dir.display()
        );
        let inputs = saved::inputs(target.name, None, &[]);
        for path in on_disk {
            let text = with_lf_line_ends(&std::fs::read(&path).unwrap());
            let tag_end = text.iter().position(|b| *b == b'\n').unwrap();
            let tag = &text[..tag_end];
            assert!(
                String::from_utf8_lossy(tag).contains("prod:"),
                "{}: the first line is not a metadata tag: {tag:?}",
                path.display()
            );
            let input = inputs
                .iter()
                .find(|input| input.path == path)
                .unwrap_or_else(|| panic!("{}: not replayed", path.display()));
            // A language target reads its setting first: the default's, in front.
            let prefix = lang::corpus_prefix(target.name);
            assert_eq!(
                input.bytes,
                [prefix, without_first_line(&text)].concat(),
                "{}",
                path.display()
            );
            assert!(
                !input.bytes[prefix.len()..].starts_with(tag),
                "{}: replayed with its metadata line",
                path.display()
            );
            checked += 1;
        }
    }
    assert!(checked > 600, "only {checked} corpus seeds");
}

/// The external conformance sets are inputs as they are: their first line is
/// query text.
#[test]
fn the_external_conformance_sets_are_replayed_whole() {
    let external = crate_dir().join("../testdata/conformance/external");
    let mut checked = 0;
    for target in lang::TARGETS {
        let inputs = saved::inputs(target.name, None, &[]);
        for path in files(&external.join(target.name)) {
            let input = inputs
                .iter()
                .find(|input| input.path == path)
                .unwrap_or_else(|| panic!("{}: not replayed", path.display()));
            assert_eq!(
                input.bytes,
                [
                    lang::corpus_prefix(target.name),
                    &with_lf_line_ends(&std::fs::read(&path).unwrap())
                ]
                .concat(),
                "{}",
                path.display()
            );
            checked += 1;
        }
    }
    assert!(checked > 500, "only {checked} external files");
}

/// The hand-written seeds and the saved regressions come in whole too, for
/// the targets that have them.
#[test]
fn seeds_and_regressions_are_replayed_whole() {
    let mut checked = 0;
    for target in opentide_fuzz::all() {
        let inputs = saved::inputs(target.name, None, &[]);
        for directory in ["seeds", "regressions"] {
            for path in files(&crate_dir().join(directory).join(target.name)) {
                let input = inputs
                    .iter()
                    .find(|input| input.path == path)
                    .unwrap_or_else(|| panic!("{}: not replayed", path.display()));
                assert_eq!(input.bytes, std::fs::read(&path).unwrap());
                checked += 1;
            }
        }
    }
    assert!(checked > 150, "only {checked} seeds and regressions");
}

/// A target a feature turns on, with the feature off: its folders and rows
/// name a target this build does not have.
fn gated_off(name: &str) -> bool {
    name == "answers" && !cfg!(feature = "paused-clock")
}

/// Every saved directory belongs to a target: a folder with a typo's name
/// would be replayed by nothing.
#[test]
fn every_seed_and_regression_folder_names_a_target() {
    for directory in ["seeds", "regressions"] {
        for entry in std::fs::read_dir(crate_dir().join(directory)).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name().to_string_lossy().into_owned();
            if gated_off(&name) {
                continue;
            }
            assert!(
                opentide_fuzz::find(&name).is_some(),
                "{directory}/{name}: no target of that name"
            );
        }
    }
}

/// `config` compiles the schemas in; the editor reads the directory. A schema
/// added to one and not the other would fuzz a host the editor is not.
#[test]
fn the_compiled_in_schemas_are_the_ones_in_the_directory() {
    let dir = crate_dir().join("../testdata/config/schemas");
    let mut on_disk: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .flatten()
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .filter(|name| {
            name != "configurations.router.json"
                && std::path::Path::new(name)
                    .extension()
                    .is_some_and(|ext| ext == "json")
        })
        .collect();
    on_disk.sort();
    let mut compiled: Vec<String> = tide::SCHEMAS
        .iter()
        .map(|(name, _)| (*name).to_owned())
        .collect();
    compiled.sort();
    assert_eq!(compiled, on_disk);
    for (name, text) in tide::SCHEMAS {
        assert_eq!(
            *text,
            std::fs::read_to_string(dir.join(name)).unwrap(),
            "{name}"
        );
    }
    // The router names the files an input's first byte picks.
    let _ = tide::schemas();
}

/// An input's first byte picks its configuration file by index; the seeds
/// were written for this order.
#[test]
fn the_configuration_files_keep_their_order() {
    assert_eq!(tide::CONFIGURATION_FILES.len(), 16);
    assert_eq!(tide::CONFIGURATION_FILES[0], "paths.toml");
    assert_eq!(tide::CONFIGURATION_FILES[15], "platforms/other.toml");
}

/// How many seeds each target that has them keeps: deleting a folder, or
/// renaming it, must not leave the replay green with nothing in it.
#[test]
fn the_seeds_of_each_target_are_all_there() {
    for (target, at_least) in [
        ("from_node", 100),
        ("config", 10),
        ("cli", 10),
        ("semantic", 6),
        ("serve", 5),
        ("framing", 3),
        ("protocol", 3),
    ] {
        let found = files(&crate_dir().join("seeds").join(target)).len();
        assert!(
            found >= at_least,
            "seeds/{target}/: {found}, at least {at_least}"
        );
    }
}
