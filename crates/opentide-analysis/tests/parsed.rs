//! The parse-taking entry points (#1233): [`diagnostics_parsed`] and
//! [`block_diagnostics_parsed`] read the host's parse of the object and
//! report exactly what [`analyze`] and [`block_diagnostics`], which parse it
//! themselves, report: on every YAML file of the test data, with and
//! without a byte-order mark.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every file read is the repository's own"
)]

use opentide_analysis::tide::{
    AnalyzeInput, analyze, block_diagnostics, block_diagnostics_parsed, diagnostics_parsed,
};
use std::path::{Path, PathBuf};

fn yaml_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            yaml_files(&path, out);
        } else if path
            .extension()
            .is_some_and(|ext| ext == "yaml" || ext == "yml")
        {
            out.push(path);
        }
    }
}

/// Every finding, as text.
fn both(source: &str, document: &opentide_core::node::Document) -> [(String, String); 2] {
    let own = analyze(AnalyzeInput {
        path: "objects/rules/a.yaml",
        source,
        elastic_tenants: &[],
    });
    [
        (
            format!("{:?}", own.diagnostics),
            format!("{:?}", diagnostics_parsed(source, document, &[])),
        ),
        (
            format!("{:?}", block_diagnostics(source, &[])),
            format!("{:?}", block_diagnostics_parsed(source, document, &[])),
        ),
    ]
}

#[test]
fn a_parse_given_finds_what_the_engine_s_own_parse_finds() {
    let mut files = Vec::new();
    yaml_files(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut files,
    );
    files.sort();
    // A rule whose Elastic block advises (a zero lookback) and declares
    // nothing its query carries.
    let advised = "name: A\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
                   schema: rule::1.1\nconfigurations:\n  elastic:\n    type: query\n    \
                   language: kuery\n    query: 'process.name: \"a\"'\n    scheduling:\n      \
                   interval: 5m\n      lookback: 0m\n";
    let mut sources: Vec<(String, String)> = vec![("advised".into(), advised.into())];
    for file in &files {
        if let Ok(text) = std::fs::read_to_string(file) {
            sources.push((file.display().to_string(), text));
        }
    }
    let mut compared = 0;
    let mut with_blocks = 0;
    for (file, text) in &sources {
        let text = text.trim_start_matches('\u{feff}').to_owned();
        let Ok(document) = opentide_core::node::load(&text) else {
            continue;
        };
        // The host parses the text after its byte-order mark.
        for source in [text.clone(), format!("\u{feff}{text}")] {
            let [(own, parsed), (blocks, blocks_parsed)] = both(&source, &document);
            assert_eq!(own, parsed, "{file}");
            assert_eq!(blocks, blocks_parsed, "{file}");
            with_blocks += usize::from(blocks != "[]");
        }
        compared += 1;
    }
    // The corpus has objects with blocks that report something.
    assert!(compared >= 100, "{compared} files");
    assert!(with_blocks > 0);
}

/// `validate`'s queries check on the document the workspace loaded (#4806)
/// finds what the check finds in the file's text, whatever ends its lines.
#[cfg(feature = "queries")]
#[test]
fn a_document_s_queries_are_checked_as_its_text_s() {
    let mut files = Vec::new();
    yaml_files(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut files,
    );
    let profiles = opentide_analysis::queries::Profiles::install(
        &opentide_workspace::MemoryFs::new(),
        Some(Path::new("/ws")),
    );
    let (mut queries, mut findings) = (0, 0);
    for text in files.iter().filter_map(|f| std::fs::read_to_string(f).ok()) {
        let unix = text.replace("\r\n", "\n");
        for text in [
            format!("\u{feff}{unix}"),
            unix.replace('\n', "\r\n"),
            unix.replace('\n', "\r"),
            unix,
        ] {
            let Ok(document) = opentide_core::node::load(&text) else {
                continue;
            };
            let checked = profiles.check_document(&document);
            assert_eq!(checked, profiles.check_object(document.source()), "{text}");
            queries += checked.len();
            findings += checked.iter().map(|q| q.findings.len()).sum::<usize>();
        }
    }
    assert!(queries > 0 && findings > 0, "{queries} {findings}");
}

/// What the language server shows of a file no editor has open (#4816):
/// [`analyze`](opentide_analysis::analyze)'s diagnostics, every one, with the
/// host's parse, without it, and on a text that is not YAML.
#[test]
fn tide_diagnostics_are_the_analysis_s() {
    let mut files = Vec::new();
    yaml_files(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut files,
    );
    let policy = "name: r\nconfigurations:\n  sysdig:\n    schema: platform::sysdig::1.1\n    \
                  source: syscall\n    condition: evt.type=execve\n    policies: [999]\n";
    let mut sources = vec![policy.to_owned(), "a: [\n".to_owned()];
    sources.extend(files.iter().filter_map(|f| std::fs::read_to_string(f).ok()));
    let mut found = 0;
    for source in &sources {
        for text in [source.clone(), format!("\u{feff}{source}")] {
            let request = opentide_analysis::AnalyzeRequest {
                uri: "objects/rules/a.yaml".to_owned(),
                language: opentide_core::LanguageId::TideYaml,
                text: text.clone(),
            };
            let whole = opentide_analysis::analyze(&Snapshotted, request).diagnostics;
            let document = opentide_core::node::load(&text).ok();
            for held in [None, document.as_ref()] {
                assert_eq!(
                    format!("{whole:?}"),
                    format!(
                        "{:?}",
                        opentide_analysis::tide_diagnostics(&Snapshotted, &text, held)
                    ),
                    "{text}"
                );
            }
            found += whole.len();
        }
    }
    assert!(found > 0);
    let policies = opentide_analysis::tide_diagnostics(&Snapshotted, policy, None);
    assert!(
        policies
            .iter()
            .any(|d| d.code == opentide_analysis::codes::SYSDIG_POLICY_MISSING),
        "{policies:?}"
    );
}

/// A host with one snapshotted Sysdig tenant that has no rule and no policy.
struct Snapshotted;

impl opentide_analysis::WorkspaceHost for Snapshotted {
    fn document(&self, _uri: &str) -> Option<String> {
        None
    }

    fn documents(&self) -> Vec<(String, String)> {
        Vec::new()
    }

    fn sysdig_policies(&self) -> std::sync::Arc<[opentide_analysis::SysdigTenantPolicies]> {
        std::sync::Arc::from([opentide_analysis::SysdigTenantPolicies {
            tenant: "eu3".to_owned(),
            ..opentide_analysis::SysdigTenantPolicies::default()
        }])
    }

    fn sysdig_tenants(&self) -> Option<std::sync::Arc<opentide_core::sysdig::Tenants>> {
        Some(std::sync::Arc::new(
            [(
                "eu3".to_owned(),
                std::sync::Arc::new(opentide_core::sysdig::TenantNames::default()),
            )]
            .into_iter()
            .collect(),
        ))
    }
}

/// #3493 (c): the parse-taking entry point resolves a Sysdig block's names
/// against the host's tenant snapshots, as [`analyze_blocks`] does: an `append_to_rule`
/// the tenant lacks is an error naming it, and not an empty result.
#[test]
fn analyze_blocks_parsed_resolves_names_against_the_snapshots() {
    let text = "name: A\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
                schema: rule::1.1\nconfigurations:\n  sysdig:\n    enabled: true\n    \
                schema: platform::sysdig::1.0\n    name: A\n    source: syscall\n    \
                append_to_rule: Terminal shell in container\n    condition: evt.type=execve\n";
    let document = opentide_core::node::load(text).unwrap();
    let parsed = opentide_analysis::analyze_blocks_parsed(&Snapshotted, text, &document);
    let unknown: Vec<_> = parsed
        .iter()
        .filter(|d| d.code == opentide_analysis::codes::FALCO_UNKNOWN_RULE)
        .collect();
    assert_eq!(unknown.len(), 1, "{parsed:?}");
    assert!(unknown[0].message.contains("eu3"), "{}", unknown[0].message);
    assert_eq!(
        format!("{parsed:?}"),
        format!(
            "{:?}",
            opentide_analysis::analyze_blocks(&Snapshotted, text)
        ),
        "the parsed entry point reports what the text one does"
    );
}

/// An objective: no platform block and no hunt, so no query.
const OBJECTIVE: &str = "name: O\nmetadata:\n  uuid: 22222222-2222-4222-8222-222222222222\n  \
                         schema: objective::1.0\nobjective:\n  priority: High\n  signals: []\n";

/// A rule with one query, in `platform`'s block.
fn rule(platform: &str) -> String {
    format!(
        "name: A\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  \
         schema: rule::1.1\nconfigurations:\n  {platform}:\n    query: 'process.name: \"a\"'\n"
    )
}

/// Most objects of a workspace carry no query: for `validate`'s queries check
/// and for `lint`'s, such an object is given no line table (a work count,
/// ADR 0014 §1).
#[test]
fn an_object_without_a_query_costs_no_line_table() {
    let host = opentide_analysis::MemoryWorkspace::default();
    let tables = |text: &str| {
        let document = opentide_core::node::load(text).unwrap();
        let before = opentide_core::line_tables_built();
        let queries = opentide_analysis::analyze_queries(&host, text);
        let validate = opentide_core::line_tables_built();
        opentide_analysis::tide_diagnostics_parsed(&host, text, &document);
        let lint = opentide_core::line_tables_built();
        (queries.len(), validate - before, lint - validate)
    };
    assert_eq!(tables(OBJECTIVE), (0, 0, 0));
    let (queries, validate, lint) = tables(&rule("graylog"));
    assert_eq!(queries, 1);
    assert!(validate > 0 && lint > 0, "{validate}, {lint}");
}

/// A host that counts what an analysis asks it for.
#[derive(Default)]
struct Asked {
    configuration: std::cell::Cell<usize>,
    documents: std::cell::Cell<usize>,
}

impl opentide_analysis::WorkspaceHost for Asked {
    fn document(&self, _uri: &str) -> Option<String> {
        None
    }

    fn documents(&self) -> Vec<(String, String)> {
        self.documents.set(self.documents.get() + 1);
        Vec::new()
    }

    fn elastic_configuration(&self) -> Option<String> {
        self.configuration.set(self.configuration.get() + 1);
        None
    }
}

/// `elastic.toml` and the workspace's other objects are read for an object
/// with an Elastic block only: both were read again for every file checked.
#[test]
fn only_an_elastic_object_asks_for_the_elastic_tenants_and_the_index() {
    let asked = |text: &str| {
        let host = Asked::default();
        let document = opentide_core::node::load(text).unwrap();
        opentide_analysis::analyze_queries(&host, text);
        opentide_analysis::tide_diagnostics_parsed(&host, text, &document);
        opentide_analysis::analyze_blocks_parsed(&host, text, &document);
        opentide_analysis::analyze_blocks(&host, text);
        (host.configuration.get(), host.documents.get())
    };
    assert_eq!(asked(&rule("graylog")), (0, 0));
    assert_eq!(asked(OBJECTIVE), (0, 0));
    assert_eq!(asked(&rule("elastic")), (2, 2));
    // The same block, its key written with an escape.
    assert_eq!(asked(&rule(r#""\x65lastic""#)), (2, 2));
}
