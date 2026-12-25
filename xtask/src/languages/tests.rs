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
        "pub enum LanguageId {\n    #[serde(rename = \"demo\")]\n    Demo,\n    /// Tide.\n    TideYaml,\n    Config,\n    Leql,\n}\n",
    ),
    ("crates/opentide-demo/Cargo.toml", Some(Artefact::Crate), "[package]\n"),
    ("crates/opentide-demo/Cargo.toml", Some(Artefact::CrateReadme), "readme = \"../COMPONENT.md\"\n"),
    ("crates/opentide-demo/AGENTS.md", Some(Artefact::AgentsMd), "# opentide-demo\n"),
    // ADR 0017's layout: `parser` as a directory, the rest as files.
    ("crates/opentide-demo/src/syntax.rs", Some(Artefact::Layout("syntax")), "pub enum SyntaxKind {}\n"),
    ("crates/opentide-demo/src/lexer.rs", Some(Artefact::Layout("lexer")), "// the lexer\n"),
    ("crates/opentide-demo/src/parser/mod.rs", Some(Artefact::Layout("parser")), "mod expr;\n"),
    ("crates/opentide-demo/src/parser/expr.rs", None, "// expressions\n"),
    ("crates/opentide-demo/src/check.rs", Some(Artefact::Layout("check")), "// the one walk\n"),
    ("crates/opentide-demo/src/highlight.rs", Some(Artefact::Layout("highlight")), "// captures\n"),
    ("crates/opentide-demo/src/assist.rs", Some(Artefact::Layout("assist")), "// hover\n"),
    ("data/catalogs/demo/functions.toml", None, "[[functions]]\n"),
    ("crates/opentide-demo/src/catalog.rs", Some(Artefact::Layout("catalog")), "// Catalog::cached\n"),
    ("crates/opentide-demo/src/catalog_model.rs", Some(Artefact::Layout("catalog model")), "// serde\n"),
    ("crates/opentide-demo/tests/lexer_corpus.rs", Some(Artefact::Layout("lexer corpus")), "// lexer\n"),
    ("crates/opentide-demo/tests/parser_corpus.rs", Some(Artefact::Layout("parser corpus")), "// parser\n"),
    ("crates/opentide-demo/tests/ast_conformance.rs", Some(Artefact::Layout("ast conformance")), "// .ungram\n"),
    ("crates/opentide-demo/tests/parser_depth.rs", Some(Artefact::Layout("parser depth")), "// depth\n"),
    ("crates/opentide-demo/tests/long_runs.rs", Some(Artefact::Layout("long runs")), "// growth\n"),
    ("crates/opentide-demo/tests/keywords.rs", Some(Artefact::Layout("keywords")), "// keywords\n"),
    ("crates/opentide-demo/tests/trees.rs", Some(Artefact::Layout("trees")), "// trees\n"),
    ("Cargo.toml", None, "[workspace]\nmembers = [\n"),
    ("Cargo.toml", Some(Artefact::Workspace), "    \"crates/opentide-demo\",\n"),
    ("Cargo.toml", None, "]\n[workspace.dependencies]\n"),
    ("Cargo.toml", Some(Artefact::Workspace), "opentide-demo = { path = \"crates/opentide-demo\" }\n"),
    ("xtask/layers.toml", Some(Artefact::LayerTable), "tiers = [[\"opentide-demo\"]]\n"),
    ("xtask/src/layers.rs", Some(Artefact::LayerTest), "(\"opentide-demo\", &[]),\n"),
    ("scripts/ci/changes.py", None, "PARSER_CRATES = (\n"),
    ("scripts/ci/changes.py", Some(Artefact::ParserCrates), "    \"opentide-demo\",\n"),
    ("scripts/ci/changes.py", None, ")\n"),
    ("scripts/engine/check-io-free.sh", Some(Artefact::IoFree), "io_crates=\"opentide-cli\n  opentide-lsp\"\n"),
    ("crates/opentide-demo/src/demo.ungram", Some(Artefact::Ungram), "Query = 'x'\n"),
    // Generated code, a comment, the hooks and the toolkit's `ast` do not count.
    ("crates/opentide-demo/src/generated/ast.rs", Some(Artefact::GeneratedAst), "use crate::ast::Query;\n"),
    (
        "crates/opentide-demo/src/lib.rs",
        Some(Artefact::Layout("lib")),
        "#[path = \"generated/ast.rs\"]\npub mod ast;\n// see ast::Query\nuse opentide_parse::ast::AstNode;\nfn hooks() { crate::ast::exercise(); opentide_demo::ast::RULES; }\nuse crate::ast::{self, RULES};\n",
    ),
    ("crates/opentide-demo/src/ast_ext.rs", Some(Artefact::AstUsed), "use crate::ast::{\n    Query,\n};\n"),
    ("crates/opentide-demo/tests/ast_accessors.rs", Some(Artefact::AstConformance), "use opentide_parse::conformance::check;\n"),
    ("crates/opentide-analysis/src/tide/engines.rs", None, "    &opentide_demonstration::Engine,\n"),
    ("crates/opentide-analysis/src/tide/engines.rs", Some(Artefact::EngineRegistry), "    &opentide_demo::Engine,\n"),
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
    ("crates/opentide-demo/tests/lexer_stack.rs", Some(Artefact::SmallStack), "std::thread::Builder::new().stack_size(1 << 20);\n"),
    ("crates/opentide-analysis/tests/parser_baseline.rs", Some(Artefact::ParserBaseline), "    demo => LanguageId::Demo,\n"),
    ("scripts/engine/oracles/README.md", None, "| Language | Reference |\n| --- | --- |\n| KQL | Kusto |\n"),
    ("scripts/engine/oracles/README.md", Some(Artefact::Differential), "| Demo search syntax, Other | None: none is public |\n"),
    ("crates/opentide-analysis/benches/throughput.rs", None, "const LANGUAGES: &[Language] = &[\n"),
    ("crates/opentide-analysis/benches/throughput.rs", Some(Artefact::ThroughputBench), "    Language { id: LanguageId::Demo, },\n"),
    ("crates/opentide-analysis/benches/throughput.rs", None, "\n];\n"),
    ("docs/engine/THROUGHPUT.md", None, "| Language | parse |\n|---|---:|\n"),
    ("docs/engine/THROUGHPUT.md", Some(Artefact::ThroughputDoc), "| Demo † | 1.0 |\n"),
    ("tests/bench/instructions.toml", Some(Artefact::Budgets), "[demo]\n"),
    ("crates/opentide-fuzz/src/targets/lang.rs", None, "language! {\n    kql: \"kql\" => Kql,\n"),
    ("crates/opentide-fuzz/src/targets/lang.rs", Some(Artefact::FuzzTarget), "    demo: \"demo\" => Demo,\n"),
    ("crates/opentide-fuzz/src/targets/lang.rs", None, "}\n"),
    ("xtask/fuzz.toml", None, "[class.deep]\ncores = 4\n\n[target]\nkql = { class = \"deep\" }\n"),
    ("xtask/fuzz.toml", Some(Artefact::FuzzClass), "demo = { class = \"deep\" }\n"),
    ("xtask/fuzz.toml", None, "tide = { class = \"structured\" }\n"),
    ("crates/opentide-fuzz/seeds/demo/seed", Some(Artefact::FuzzSeeds), "demo\n"),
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
    for (path, body) in contents(without, extra) {
        let path = root.join(path);
        fs::create_dir_all(path.parent().expect("a fixture file has a directory"))
            .expect("create the fixture's directory");
        fs::write(&path, body).expect("write a fixture file");
    }
}

/// The fixture's files without `without`'s pieces: a path and its text.
fn contents(without: Option<Artefact>, extra: &[Piece]) -> Vec<(&'static str, String)> {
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
    files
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
    assert_eq!(report.found, Artefact::every().len());
}

#[test]
fn each_missing_artefact_fails_alone() {
    // One fixture: each artefact's files are rewritten without it, checked,
    // then put back (a fixture per artefact took minutes on a loaded host).
    let root = tempfile::tempdir().unwrap();
    write(root.path(), None, &[]);
    let complete = contents(None, &[]);
    for artefact in Artefact::every() {
        let without = contents(Some(artefact), &[]);
        let changed: Vec<&str> = complete
            .iter()
            .filter(|file| !without.contains(file))
            .map(|(path, _)| *path)
            .collect();
        for path in &changed {
            match without.iter().find(|(known, _)| known == path) {
                Some((_, body)) => fs::write(root.path().join(path), body).unwrap(),
                None => {
                    // And the directories it leaves empty (the corpus is a directory).
                    let file = root.path().join(path);
                    fs::remove_file(&file).unwrap();
                    let mut dir = file.parent();
                    while let Some(empty) = dir.filter(|d| fs::remove_dir(d).is_ok()) {
                        dir = empty.parent();
                    }
                }
            }
        }
        let report = check(root.path(), &demo(), &registry(Some(artefact)), &[], name);
        for path in &changed {
            let (_, body) = complete.iter().find(|(known, _)| known == path).unwrap();
            let file = root.path().join(path);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, body).unwrap();
        }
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
    // The generated AST, its use, the conformance content and file.
    assert_eq!(report.found, Artefact::every().len() - 5);
    assert_eq!(report.violations.len(), 1);
}

#[test]
fn every_layout_role_is_one_artefact() {
    let every = Artefact::every();
    for slot in LAYOUT {
        assert_eq!(
            every.iter().filter(|a| **a == slot.artefact).count(),
            1,
            "{slot:?}"
        );
        assert!(
            slot.path.strip_suffix(".rs").is_some() || slot.shape == Shape::File,
            "{slot:?}"
        );
    }
    assert_eq!(every.len(), Artefact::ALL.len() + LAYOUT.len() - 3);
}

/// The fixture written, then changed by `edit` before the check.
fn run_edited(edit: impl FnOnce(&Path)) -> Report {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), None, &[]);
    edit(&root.path().join("crates/opentide-demo"));
    check(root.path(), &demo(), &registry(None), &[], name)
}

#[test]
fn a_file_or_directory_role_takes_either_shape() {
    // `parser` is a directory in the fixture; as a file it passes too.
    let report = run_edited(|krate| {
        fs::remove_dir_all(krate.join("src/parser")).unwrap();
        fs::write(krate.join("src/parser.rs"), "// the grammar\n").unwrap();
    });
    assert_eq!(report.violations, []);
    // A directory without its mod.rs is no module.
    let report = run_edited(|krate| fs::remove_file(krate.join("src/parser/mod.rs")).unwrap());
    assert_eq!(
        report.violations,
        [Violation::Missing {
            language: "demo",
            artefact: Artefact::Layout("parser")
        }]
    );
    // A file role is not met by a directory.
    let report = run_edited(|krate| {
        fs::remove_file(krate.join("src/catalog_model.rs")).unwrap();
        fs::create_dir_all(krate.join("src/catalog_model")).unwrap();
        fs::write(krate.join("src/catalog_model/mod.rs"), "// serde\n").unwrap();
    });
    assert_eq!(
        report.violations,
        [Violation::Missing {
            language: "demo",
            artefact: Artefact::Layout("catalog model")
        }]
    );
}

#[test]
fn the_catalog_is_required_by_its_data() {
    let report = run_edited(|krate| {
        let root = krate.parent().and_then(Path::parent).unwrap();
        fs::remove_dir_all(root.join("data/catalogs/demo")).unwrap();
        fs::remove_file(krate.join("src/catalog.rs")).unwrap();
        fs::remove_file(krate.join("src/catalog_model.rs")).unwrap();
    });
    assert_eq!(report.violations, []);
    assert_eq!(report.found, Artefact::every().len() - 2);
    // A profile of the language's meaning is no catalog, alone or beside one.
    for alone in [true, false] {
        let report = run_edited(|krate| {
            let root = krate.parent().and_then(Path::parent).unwrap();
            let data = root.join("data/catalogs/demo");
            if alone {
                fs::remove_dir_all(&data).unwrap();
            }
            fs::create_dir_all(data.join("mir")).unwrap();
            fs::write(data.join("mir/answers.toml"), "").unwrap();
            fs::remove_file(krate.join("src/catalog.rs")).unwrap();
            fs::remove_file(krate.join("src/catalog_model.rs")).unwrap();
        });
        let missing = if alone { 0 } else { 2 };
        assert_eq!(report.violations.len(), missing, "{:?}", report.violations);
    }
    // A catalog exception without the data waives nothing.
    let root = tempfile::tempdir().unwrap();
    write(root.path(), None, &[]);
    fs::remove_dir_all(root.path().join("data/catalogs/demo")).unwrap();
    let exception = layout("demo", "catalog", "src/tables.rs");
    let report = check(root.path(), &demo(), &registry(None), &[exception], name);
    assert!(
        matches!(report.violations.as_slice(), [Violation::Stale { .. }]),
        "{:?}",
        report.violations
    );
}

#[test]
fn a_layout_exception_waives_its_role_and_goes_stale_with_it() {
    let exception = layout("demo", "check", "src/diagnose.rs");
    let report = run(Some(Artefact::Layout("check")), &[], &[exception]);
    assert_eq!(report.violations, []);
    assert_eq!(report.waived, 1);
    let report = run(None, &[], &[exception]);
    assert_eq!(
        report.violations,
        [Violation::Stale {
            language: "demo",
            artefact: Artefact::Layout("check"),
            owner: "#2239"
        }]
    );
    let unknown = layout("demo", "checks", "src/diagnose.rs");
    let report = run(None, &[], &[unknown]);
    assert!(
        matches!(
            report.violations.as_slice(),
            [Violation::BadException { .. }]
        ),
        "{:?}",
        report.violations
    );
}

/// The script measures every crate but those it excuses: a language crate among them is not held.
#[test]
fn a_language_the_io_script_excuses_fails() {
    let root = tempfile::tempdir().unwrap();
    write(root.path(), None, &[]);
    let script = root.path().join("scripts/engine/check-io-free.sh");
    fs::write(script, "io_crates=\"opentide-cli\n  opentide-demo\"\n").unwrap();
    let report = check(root.path(), &demo(), &registry(None), &[], name);
    assert_eq!(
        report.violations,
        [Violation::Missing {
            language: "demo",
            artefact: Artefact::IoFree
        }]
    );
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

#[test]
fn a_relocated_role_is_held_at_its_new_path_only() {
    let root = tempfile::tempdir().unwrap();
    let krate = root.path().join("crates/opentide-falco/src");
    fs::create_dir_all(&krate).unwrap();
    let files = Files {
        root: root.path().to_path_buf(),
        name,
    };
    let falco = Language {
        id: "falco",
        variant: "Falco".to_owned(),
    };
    let parser = Artefact::Layout("parser").slot().expect("the parser role");
    // The role's canonical file is another thing in Falco: it does not stand for the grammar.
    fs::write(krate.join("parser.rs"), "// the libsinsp port\n").unwrap();
    assert!(!files.has_slot(&falco, parser));
    fs::write(krate.join("cst.rs"), "// the grammar\n").unwrap();
    assert!(files.has_slot(&falco, parser));
    // Any other language is held to the canonical path.
    let demo = &demo()[0];
    let other = root.path().join("crates/opentide-demo/src");
    fs::create_dir_all(&other).unwrap();
    fs::write(other.join("cst.rs"), "// not the grammar\n").unwrap();
    assert!(!files.has_slot(demo, parser));
    fs::write(other.join("parser.rs"), "// the grammar\n").unwrap();
    assert!(files.has_slot(demo, parser));
}

#[test]
fn a_relocation_names_a_role_of_the_layout() {
    for (language, role, path) in RELOCATED {
        assert!(
            Artefact::Layout(role).slot().is_some(),
            "{language}: `{role}` is not a role of LAYOUT"
        );
        assert!(path.starts_with("src/"), "{language}: {path}");
    }
}

#[test]
fn describe_names_what_is_missing_and_where_it_goes() {
    assert_eq!(
        Artefact::Crate.describe(),
        "its crate (crates/opentide-<id>/Cargo.toml)"
    );
    assert_eq!(
        Artefact::Layout("lexer").describe(),
        "its lexer, the lexer (a file or a directory with its mod.rs), \
         crates/opentide-<id>/src/lexer.rs (ADR 0017)"
    );
    assert_eq!(
        Artefact::Layout("nope").describe(),
        "the role `nope`, which ADR 0017's LAYOUT does not name"
    );
    let mut seen = std::collections::HashSet::new();
    for artefact in Artefact::ALL {
        let text = artefact.describe();
        assert!(
            text.contains('(') || text.contains('/'),
            "{artefact:?}: {text:?} names no place"
        );
        assert!(seen.insert(text.clone()), "{artefact:?}: {text:?} repeats");
    }
}

#[test]
fn the_report_counts_the_languages_checked() {
    let report = run(None, &[], &[]);
    assert_eq!(report.languages, demo().len());
    assert_eq!(report.languages, 1);
}
