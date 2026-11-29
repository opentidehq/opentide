//! `check` on a fixture repository holding one language, `demo`, with every
//! artefact, then without each one in turn.

use super::*;
use std::path::Path;

/// One piece of the fixture: a line of a file, which the artefact (or, for
/// `None`, the layout itself) contributes.
type Piece = (&'static str, Option<Artefact>, &'static str);

/// The fixture's files, piece by piece and in order: one piece a line, so the
/// table reads as the files it writes.
#[rustfmt::skip]
const PIECES: &[Piece] = &[
    (
        "crates/opentide-core/src/lib.rs",
        None,
        "pub enum LanguageId {\n    #[serde(rename = \"demo\")]\n    Demo,\n    /// Tide.\n    TideYaml,\n    Config,\n}\n",
    ),
    ("crates/opentide-demo/Cargo.toml", Some(Artefact::Crate), "[package]\n"),
    ("crates/opentide-demo/Cargo.toml", Some(Artefact::CrateReadme), "readme = \"../COMPONENT.md\"\n"),
    ("crates/opentide-demo/AGENTS.md", Some(Artefact::AgentsMd), "# opentide-demo\n"),
    ("Cargo.toml", None, "[workspace]\nmembers = [\n"),
    ("Cargo.toml", Some(Artefact::Workspace), "    \"crates/opentide-demo\",\n"),
    ("Cargo.toml", None, "]\n[workspace.dependencies]\n"),
    ("Cargo.toml", Some(Artefact::Workspace), "opentide-demo = { path = \"crates/opentide-demo\" }\n"),
    ("xtask/layers.toml", Some(Artefact::LayerTable), "tiers = [[\"opentide-demo\"]]\n"),
    ("xtask/src/layers.rs", Some(Artefact::LayerTest), "(\"opentide-demo\", &[]),\n"),
    ("scripts/ci/changes.py", None, "PARSER_CRATES = (\n"),
    ("scripts/ci/changes.py", Some(Artefact::ParserCrates), "    \"opentide-demo\",\n"),
    ("scripts/ci/changes.py", None, ")\n"),
    ("scripts/engine/check-io-free.sh", Some(Artefact::IoFree), "for crate in opentide-demo; do\n"),
    ("crates/opentide-demo/src/demo.ungram", Some(Artefact::Ungram), "Query = 'x'\n"),
    // Generated code, a comment, the hooks and the toolkit's `ast` do not count.
    ("crates/opentide-demo/src/generated/ast.rs", Some(Artefact::GeneratedAst), "use crate::ast::Query;\n"),
    (
        "crates/opentide-demo/src/lib.rs",
        None,
        "#[path = \"generated/ast.rs\"]\npub mod ast;\n// see ast::Query\nuse opentide_parse::ast::AstNode;\nfn hooks() { crate::ast::exercise(); opentide_demo::ast::RULES; }\nuse crate::ast::{self, RULES};\n",
    ),
    ("crates/opentide-demo/src/check.rs", Some(Artefact::AstUsed), "use crate::ast::{\n    Query,\n};\n"),
    ("crates/opentide-demo/tests/ast_conformance.rs", Some(Artefact::AstConformance), "use opentide_parse::conformance::check;\n"),
    ("crates/opentide-analysis/src/lib.rs", None, "LanguageId::Demonstration => (),\n"),
    ("crates/opentide-analysis/src/lib.rs", Some(Artefact::AnalysisDispatch), "LanguageId::Demo => (),\n"),
    ("crates/opentide-highlight/src/keywords/demo.rs", Some(Artefact::Keywords), "pub const KEYWORDS: &[&str] = &[];\n"),
    ("crates/opentide-highlight/src/keywords.rs", Some(Artefact::Keywords), "mod demo;\n"),
    ("highlights/generated/demo.tmLanguage.json", Some(Artefact::TextMate), "{}\n"),
    ("crates/opentide-cli/data/output-schemas.json", None, "{\"$defs\": {\"QueryChecked\": {\"properties\": {\"language\": {\"enum\": [\"kql\""),
    ("crates/opentide-cli/data/output-schemas.json", Some(Artefact::OutputSchema), ", \"demo\""),
    ("crates/opentide-cli/data/output-schemas.json", None, "]}}}}}\n"),
    ("src/opentide/_native/__init__.pyi", None, "Language = Literal[\n"),
    ("src/opentide/_native/__init__.pyi", Some(Artefact::PythonStub), "    \"demo\",\n"),
    ("src/opentide/_native/__init__.pyi", None, "]\n"),
    ("packages/lsp-client/src/index.ts", Some(Artefact::LspClient), "{ id: \"demo\" },\n"),
    ("scripts/engine/wasm-smoke.mjs", None, "  const samples = {\n"),
    ("scripts/engine/wasm-smoke.mjs", Some(Artefact::WasmSmoke), "    demo: 'x',\n"),
    ("scripts/engine/wasm-smoke.mjs", None, "  };\n"),
    ("editors/helix/languages.toml", Some(Artefact::Helix), "name = \"demo\"\n"),
    ("editors/nvim/opentide.lua", Some(Artefact::Nvim), "demo = \"demo\",\n"),
    ("editors/zed/opentide.json", Some(Artefact::Zed), "\"demo\": {}\n"),
    ("crates/testdata/corpus/demo/one.demo", Some(Artefact::Corpus), "# prod:query valid\n"),
    ("docs/engine/LANGUAGE.md", None, "# Languages\n## Elastic indices\n"),
    ("docs/engine/LANGUAGE.md", Some(Artefact::LanguageDoc), "## Demo (`demo`)\n"),
    ("crates/opentide-analysis/tests/corpus_gate.rs", Some(Artefact::CorpusGate), "        LanguageId::Demo => Box::new(DemoNames),\n"),
    ("crates/opentide-analysis/tests/deep_queries.rs", Some(Artefact::DepthFloors), "const DEMO_NEST_FLOOR: usize = 1;\nconst DEMO_CHAIN_FLOOR: usize = 1;\n"),
    ("crates/opentide-demo/tests/parser_depth.rs", Some(Artefact::SmallStack), "std::thread::Builder::new().stack_size(1 << 20);\n"),
    ("crates/opentide-analysis/tests/parser_baseline.rs", Some(Artefact::ParserBaseline), "    demo => LanguageId::Demo,\n"),
    ("scripts/engine/oracles/README.md", None, "| Language | Reference |\n| --- | --- |\n| KQL | Kusto |\n"),
    ("scripts/engine/oracles/README.md", Some(Artefact::Differential), "| Demo search syntax, Other | None: none is public |\n"),
    ("crates/opentide-analysis/benches/throughput.rs", None, "const LANGUAGES: &[Language] = &[\n"),
    ("crates/opentide-analysis/benches/throughput.rs", Some(Artefact::ThroughputBench), "    Language { id: LanguageId::Demo, },\n"),
    ("crates/opentide-analysis/benches/throughput.rs", None, "\n];\n"),
    ("docs/engine/THROUGHPUT.md", None, "| Language | parse |\n|---|---:|\n"),
    ("docs/engine/THROUGHPUT.md", Some(Artefact::ThroughputDoc), "| Demo † | 1.0 |\n"),
    ("tests/bench/instructions.toml", Some(Artefact::Budgets), "[demo]\n"),
    ("fuzz/fuzz_targets/demo.rs", Some(Artefact::FuzzTarget), "fuzz_target!(|d| ());\n"),
    ("fuzz/Cargo.toml", Some(Artefact::FuzzTarget), "[[bin]]\nname = \"demo\"\n"),
    (".github/workflows/engine-fuzz.yml", None, "        target: [kql, "),
    (".github/workflows/engine-fuzz.yml", Some(Artefact::FuzzMatrix), "demo, "),
    (".github/workflows/engine-fuzz.yml", None, "tide]\n"),
    ("scripts/engine/fuzz.sh", None, "seeds=()\ncase \"$target\" in\n  kql"),
    ("scripts/engine/fuzz.sh", Some(Artefact::FuzzScript), "|demo"),
    ("scripts/engine/fuzz.sh", None, ")\n"),
    ("fuzz/README.md", Some(Artefact::FuzzSeeds), "| `demo` | corpus |\n"),
];

/// The registry artefacts of the fixture, unless `without` is one.
fn registry(without: Option<Artefact>) -> Registry {
    let keep = |artefact: Artefact, values: Vec<&'static str>| {
        if without == Some(artefact) {
            Vec::new()
        } else {
            values
        }
    };
    Registry {
        codes: keep(Artefact::Codes, vec!["demo_unknown", "kql_unknown"]),
        engine_references: keep(Artefact::EngineReferences, vec!["demo_"]),
        offline_languages: keep(Artefact::OfflineLanguages, vec!["demo"]),
        query_file_languages: keep(Artefact::QueryFileSuffixes, vec!["demo"]),
    }
}

/// Writes the fixture without `without`'s pieces under `root`.
fn write(root: &Path, without: Option<Artefact>, extra: &[Piece]) {
    let mut files: Vec<(&str, String)> = Vec::new();
    for (path, artefact, text) in PIECES.iter().chain(extra) {
        if artefact.is_some() && *artefact == without {
            continue;
        }
        match files.iter_mut().find(|(known, _)| known == path) {
            Some((_, body)) => body.push_str(text),
            None => files.push((path, (*text).to_owned())),
        }
    }
    for (path, body) in files {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("a fixture file has a directory"))
            .expect("create the fixture's directory");
        fs::write(&path, body).expect("write a fixture file");
    }
}

fn demo() -> Vec<Language> {
    vec![Language {
        id: "demo",
        variant: "Demo".to_owned(),
    }]
}

fn name(label: &str) -> Option<&'static str> {
    label.eq_ignore_ascii_case("demo").then_some("demo")
}

fn run(without: Option<Artefact>, extra: &[Piece], exceptions: &[Exception]) -> Report {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), without, extra);
    check(root.path(), &demo(), &registry(without), exceptions, name)
}

#[test]
fn the_complete_fixture_passes() {
    let report = run(None, &[], &[]);
    assert_eq!(report.violations, []);
    assert_eq!(report.found, Artefact::ALL.len());
}

#[test]
fn each_missing_artefact_fails_alone() {
    for &artefact in Artefact::ALL {
        let report = run(Some(artefact), &[], &[]);
        assert_eq!(
            report.violations,
            [Violation::Missing {
                language: "demo",
                artefact
            }],
            "without {artefact:?}"
        );
        assert!(!report.passed());
        let message = report.violations[0].to_string();
        assert!(message.starts_with("demo: "), "{message}");
    }
}

#[test]
fn no_ungram_skips_what_needs_one() {
    let report = run(Some(Artefact::Ungram), &[], &[]);
    assert_eq!(report.found, Artefact::ALL.len() - 4);
}

#[test]
fn an_exception_waives_its_gap() {
    let exception = Exception {
        language: "demo",
        artefact: Artefact::AstUsed,
        owner: "#2236",
        why: "walks children by kind",
    };
    let report = run(Some(Artefact::AstUsed), &[], &[exception]);
    assert_eq!(report.violations, []);
    assert_eq!(report.waived, 1);
}

#[test]
fn an_exception_that_waives_nothing_is_stale() {
    for (without, artefact) in [
        (None, Artefact::Ungram),
        // Not checked without a .ungram: the entry would hide nothing.
        (Some(Artefact::Ungram), Artefact::AstUsed),
    ] {
        let exception = Exception {
            language: "demo",
            artefact,
            owner: "ADR 0012",
            why: "older than the rule",
        };
        let report = run(without, &[], &[exception]);
        assert!(
            report.violations.contains(&Violation::Stale {
                language: "demo",
                artefact,
                owner: "ADR 0012"
            }),
            "{:?}",
            report.violations
        );
    }
}

#[test]
fn an_exception_needs_a_language_and_an_owner() {
    for (language, owner) in [
        ("sql", "#1"),
        ("demo", "soon"),
        ("demo", "#"),
        ("demo", "ADR x"),
    ] {
        let exception = Exception {
            language,
            artefact: Artefact::AstUsed,
            owner,
            why: "x",
        };
        let report = run(Some(Artefact::AstUsed), &[], &[exception]);
        assert!(
            report
                .violations
                .iter()
                .any(|v| matches!(v, Violation::BadException { .. })),
            "{language} {owner}: {:?}",
            report.violations
        );
    }
}

#[test]
fn an_unlisted_variant_fails() {
    let extra: &[Piece] = &[(
        "crates/opentide-core/src/lib.rs",
        None,
        "pub enum Other {\n    Sigma,\n}\n",
    )];
    assert_eq!(run(None, extra, &[]).violations, []);
    let root = tempfile::tempdir().unwrap();
    write(root.path(), None, &[]);
    let source = root.path().join("crates/opentide-core/src/lib.rs");
    let text = fs::read_to_string(&source).unwrap();
    fs::write(
        &source,
        text.replace("    Config,\n", "    Config,\n    Sigma,\n"),
    )
    .unwrap();
    let report = check(root.path(), &demo(), &registry(None), &[], name);
    assert_eq!(
        report.violations,
        [Violation::Variant {
            name: "Sigma".to_owned()
        }]
    );
}

#[test]
fn a_generated_ast_use_is_an_item_of_the_crate_s_own_module() {
    for (text, used) in [
        ("ast::Query::cast(node)", true),
        ("use crate::ast::{self, Query};", true),
        ("use opentide_demo::ast::*;", true),
        ("super::ast::Where", true),
        ("use crate::ast::{self, RULES};", false),
        ("crate::ast::exercise(&root)", false),
        ("use opentide_parse::ast::AstNode;", false),
        ("rowan::ast::AstNode", false),
        ("let past::x = 1; // ast::Query", false),
    ] {
        assert_eq!(reads_generated_ast(text, "opentide_demo"), used, "{text}");
    }
}

#[test]
fn documentation_names_are_read_as_languages() {
    let names = |label: &str| -> Vec<Option<&'static str>> {
        doc_names(label).iter().map(|n| parse_name(n)).collect()
    };
    for (label, id) in [
        ("Kibana KQL (`kuery`)", "kuery"),
        ("ES\\|QL", "esql"),
        ("YARA-L †", "yaral"),
        ("Exabeam Query Language", "exabeam"),
        ("Datadog search syntax", "datadog"),
        ("Lucene, Graylog", "lucene"),
    ] {
        assert!(names(label).contains(&Some(id)), "{label}");
    }
    assert_eq!(first_cell("| ES\\|QL | 6.2 |"), Some(" ES\\|QL "));
    assert_eq!(first_cell("no row"), None);
}

/// The table names real languages and issues: a typo would be a stale entry
/// on the repository, but an owner without an issue number would be easy to
/// miss in review.
#[test]
fn the_exceptions_name_their_owners() {
    for exception in EXCEPTIONS {
        assert!(is_owner(exception.owner), "{exception:?}");
        assert!(!exception.why.is_empty(), "{exception:?}");
        assert!(
            LanguageId::QUERY_LANGUAGES
                .iter()
                .any(|l| l.as_str() == exception.language),
            "{exception:?}"
        );
    }
}
