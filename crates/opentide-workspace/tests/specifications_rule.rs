//! The fixtures of `response.procedure.searches[].language` (`specs/objects/rule-1.1.md` in
//! opentidehq/specifications), vendored verbatim under `tests/fixtures/specifications/rule/`:
//! the valid ones raise nothing, and the invalid one raises `search_language` at each search
//! `specs/validation.md` refuses, and nothing else (#4490).

#![expect(clippy::expect_used, reason = "a test: a panic fails it")]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_workspace::validate::{Check, Options};
use opentide_workspace::{Diagnostic, FileSystem, MemoryFs, RootOptions, Workspace};

fn fixture(path: &str) -> String {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/specifications/rule")
        .join(path);
    std::fs::read_to_string(&file).unwrap_or_else(|error| panic!("{}: {error}", file.display()))
}

/// What the `schema` check finds in `text`, the one rule of a workspace.
fn errors(text: &str) -> Vec<Diagnostic> {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/fixture.yaml", text);
    let workspace = Workspace::open(
        Arc::clone(&fs) as Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .expect("the workspace opens");
    workspace
        .validate(&Options {
            check: Some(Check::Schema),
            ..Options::default()
        })
        .report
        .issues
}

fn found(issues: &[Diagnostic]) -> Vec<(&str, String)> {
    issues
        .iter()
        .map(|issue| (issue.code.as_str(), issue.field_path.join(".")))
        .collect()
}

#[test]
fn a_search_that_names_an_elastic_language_is_valid_on_both_revisions() {
    for name in [
        "valid/rule-1.0-search-language.yaml",
        "valid/rule-1.1-search-language.yaml",
    ] {
        let issues = errors(&fixture(name));
        assert_eq!(found(&issues), [], "{name}");
    }
}

#[test]
fn each_language_outside_elastics_is_search_language_at_its_key() {
    let issues = errors(&fixture("invalid/rule-search-language.yaml"));
    let expected: Vec<(&str, String)> = (0..4)
        .map(|index| {
            (
                "search_language",
                format!("response.procedure.searches.{index}.language"),
            )
        })
        .collect();
    assert_eq!(found(&issues), expected);
    assert_eq!(
        issues[0].message,
        "\"kql\" is not a language of an Elastic search: write `kuery`, `lucene`, `eql` or `esql`"
    );
    assert_eq!(
        issues[1].message,
        "`language` is set with `system: elastic` only, and this search's `system` is \"sentinel\""
    );
}

/// An empty `language:` is an omitted one, on every system; a `system` that is not the platform
/// identifier (`Elastic`) takes none.
#[test]
fn an_empty_language_is_omitted_and_only_the_identifier_takes_one() {
    let valid = fixture("valid/rule-1.1-search-language.yaml");
    let empty = valid.replace("language: esql", "language:").replace(
        "        system: splunk\n",
        "        system: splunk\n        language:\n",
    );
    assert_ne!(empty, valid);
    assert_eq!(found(&errors(&empty)), []);
    let label = valid.replacen("system: elastic", "system: Elastic", 1);
    assert_eq!(
        found(&errors(&label)),
        [(
            "search_language",
            "response.procedure.searches.0.language".to_owned()
        )]
    );
}
