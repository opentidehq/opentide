//! `cargo xtask check-languages`: every query language has the artefacts the
//! add-language checklist names (`.agents/skills/add-language/SKILL.md`), and
//! is wired where a language must be (#2237).
//!
//! The languages come from `LanguageId::QUERY_LANGUAGES`, and that list is
//! held to the enum's declared variants, so a new variant is checked without
//! an edit here. Each [`Artefact`] is a file, a row or a table entry the
//! checklist names; most fail quietly when one is left out (lint drops a
//! language's findings without `ENGINE_REFERENCES`, a pull request to a parser
//! crate skips the WASM job without `PARSER_CRATES`).
//!
//! Where each part lives inside the crate is [`LAYOUT`], ADR 0017's table of
//! roles (`docs/internal/adr/0017-language-crate-layout.md`): one row a role,
//! with its path, its shape (a file, or a file that may be a directory) and
//! when it is required.
//!
//! The gaps that predate the check are in [`EXCEPTIONS`], each with the issue
//! or ADR that owns it. An exception that no longer waives a missing artefact
//! fails too, so the table only shrinks.

use opentide_core::LanguageId;
use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// A query language as the check reads it.
#[derive(Debug, Clone)]
pub struct Language {
    /// The public id (`kql`, `yaral`): `LanguageId::as_str`.
    pub id: &'static str,
    /// The `LanguageId` variant (`Kql`, `Yaral`).
    pub variant: String,
}

/// What the check reads from the compiled engine rather than from files.
#[derive(Debug, Clone, Default)]
pub struct Registry {
    /// `opentide_core::codes::ALL`.
    pub codes: Vec<&'static str>,
    /// The code prefixes of `opentide_analysis::queries::ENGINE_REFERENCES`.
    pub engine_references: Vec<&'static str>,
    /// Every platform's `offline_languages` (`opentide_schema::platforms`).
    pub offline_languages: Vec<&'static str>,
    /// The languages of every platform's `query_file_suffixes`, through
    /// `LanguageId::from_extension`.
    pub query_file_languages: Vec<&'static str>,
}

/// The `LanguageId` variants that are not query languages, and why.
pub const NOT_QUERY_LANGUAGES: &[(&str, &str)] = &[
    ("TideYaml", "the Tide object files themselves"),
    ("Config", "opentide's configuration TOML"),
];

/// One thing a query language must have.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Artefact {
    /// `crates/opentide-<id>/Cargo.toml`.
    Crate,
    /// `readme = "../COMPONENT.md"` in the crate's manifest.
    CrateReadme,
    /// `crates/opentide-<id>/AGENTS.md` ([`LAYOUT`]'s `guide`).
    AgentsMd,
    /// A member and a `[workspace.dependencies]` entry in the root `Cargo.toml`.
    Workspace,
    /// A place in `xtask/layers.toml`.
    LayerTable,
    /// The crate in `xtask/src/layers.rs`'s test graph.
    LayerTest,
    /// `PARSER_CRATES` in `scripts/ci/changes.py`.
    ParserCrates,
    /// `scripts/engine/check-io-free.sh`.
    IoFree,
    /// `src/<id>.ungram` ([`LAYOUT`]'s `ungram`).
    Ungram,
    /// `src/generated/ast.rs`, from `cargo xtask codegen` ([`LAYOUT`]'s `ast`).
    GeneratedAst,
    /// A use of the generated `ast` module outside `generated/`, other than
    /// its conformance hooks (`ast::RULES`, `ast::exercise`).
    AstUsed,
    /// A crate test that holds the trees to the `.ungram`.
    AstConformance,
    /// A `<id>_` code in `opentide_core::codes::ALL`.
    Codes,
    /// `ENGINE_REFERENCES`.
    EngineReferences,
    /// `LanguageId::<Id>` in `opentide-analysis`'s dispatch.
    AnalysisDispatch,
    /// The `KEYWORDS` table and its `mod` in `keywords.rs`.
    Keywords,
    /// The generated TextMate grammar.
    TextMate,
    /// A platform's `offline_languages`.
    OfflineLanguages,
    /// A platform's `query_file_suffixes`.
    QueryFileSuffixes,
    /// `QueryChecked.language` in the CLI's output schemas.
    OutputSchema,
    /// The Python stub's `Language` literal.
    PythonStub,
    /// `packages/lsp-client`.
    LspClient,
    /// A sample in `scripts/engine/wasm-smoke.mjs`.
    WasmSmoke,
    /// `editors/helix/languages.toml`.
    Helix,
    /// `editors/nvim/opentide.lua`.
    Nvim,
    /// `editors/zed/opentide.json`.
    Zed,
    /// `crates/testdata/corpus/<id>/`.
    Corpus,
    /// A section of `docs/engine/LANGUAGE.md`.
    LanguageDoc,
    /// An arm of `corpus_gate.rs`'s `kind_names`.
    CorpusGate,
    /// `*_NEST_FLOOR` and `*_CHAIN_FLOOR` in `deep_queries.rs`.
    DepthFloors,
    /// A crate test on a 1 MB stack.
    SmallStack,
    /// A row of `parser_baseline.rs`.
    ParserBaseline,
    /// `external_<id>.rs`, or a row of `scripts/engine/oracles/README.md`.
    Differential,
    /// A row of the throughput bench's `LANGUAGES`.
    ThroughputBench,
    /// A row of `docs/engine/THROUGHPUT.md`.
    ThroughputDoc,
    /// Its budgets in `tests/bench/instructions.toml`.
    Budgets,
    /// `fuzz/fuzz_targets/<id>.rs` and its `[[bin]]`.
    FuzzTarget,
    /// The target in `engine-fuzz.yml`'s matrix.
    FuzzMatrix,
    /// The language targets of `scripts/engine/fuzz.sh`.
    FuzzScript,
    /// Its seeds row in `fuzz/README.md`.
    FuzzSeeds,
    /// A role of [`LAYOUT`] that no artefact above stands for, by its name
    /// (`check`, `lexer corpus`).
    Layout(&'static str),
}

/// What a [`Slot`]'s path may be.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// A file.
    File,
    /// A file `<name>.rs`, or the directory `<name>/` with its `mod.rs`.
    FileOrDir,
}

/// When a [`Slot`] is required.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum When {
    /// For every query language.
    Always,
    /// When the crate has its `.ungram` ([`Artefact::Ungram`]).
    WithUngram,
    /// When `data/catalogs/<id>/` exists.
    WithCatalog,
}

/// One role of the crate layout.
#[derive(Debug, Clone, Copy)]
pub struct Slot {
    /// The artefact the role is: [`Artefact::Layout`] with the role's name,
    /// or the artefact that already stood for it.
    pub artefact: Artefact,
    /// The role's path under `crates/opentide-<id>/` (`<id>` the language).
    pub path: &'static str,
    /// A file, or a file that may be a directory.
    pub shape: Shape,
    /// When it is required.
    pub when: When,
    /// What the role holds.
    pub what: &'static str,
}

/// The layout of a query-language crate: ADR 0017's table, one row a role.
/// The optional files (`src/ast_ext.rs`, `src/tests.rs`) and the domain
/// modules beside these are not checked. One row a line: the table reads
/// as ADR 0017's.
#[rustfmt::skip]
pub const LAYOUT: &[Slot] = &[
    slot(Artefact::AgentsMd, "AGENTS.md", Shape::File, When::Always, "the crate's guide"),
    slot(Artefact::Layout("lib"), "src/lib.rs", Shape::File, When::Always, "the public API and dispatch"),
    slot(Artefact::Layout("syntax"), "src/syntax.rs", Shape::FileOrDir, When::Always, "SyntaxKind, Lang, SyntaxNode, SyntaxToken"),
    slot(Artefact::Layout("lexer"), "src/lexer.rs", Shape::FileOrDir, When::Always, "the lexer"),
    slot(Artefact::Layout("parser"), "src/parser.rs", Shape::FileOrDir, When::Always, "the grammar"),
    slot(Artefact::Ungram, "src/<id>.ungram", Shape::File, When::Always, "the tree's shape"),
    slot(Artefact::GeneratedAst, "src/generated/ast.rs", Shape::File, When::WithUngram, "the typed AST (cargo xtask codegen)"),
    slot(Artefact::Layout("check"), "src/check.rs", Shape::FileOrDir, When::Always, "the one walk: the diagnostics"),
    slot(Artefact::Layout("highlight"), "src/highlight.rs", Shape::FileOrDir, When::Always, "a token's capture"),
    slot(Artefact::Layout("assist"), "src/assist.rs", Shape::FileOrDir, When::Always, "hover, completion and signature help"),
    slot(Artefact::Layout("catalog"), "src/catalog.rs", Shape::FileOrDir, When::WithCatalog, "Catalog::cached()"),
    slot(Artefact::Layout("catalog model"), "src/catalog_model.rs", Shape::File, When::WithCatalog, "the catalog files' serde model"),
    slot(Artefact::Layout("lexer corpus"), "tests/lexer_corpus.rs", Shape::File, When::Always, "the lexer over the corpus"),
    slot(Artefact::Layout("parser corpus"), "tests/parser_corpus.rs", Shape::File, When::Always, "the parser over the corpus"),
    slot(Artefact::Layout("ast conformance"), "tests/ast_conformance.rs", Shape::File, When::WithUngram, "the corpus trees against the .ungram"),
    slot(Artefact::Layout("parser depth"), "tests/parser_depth.rs", Shape::File, When::Always, "max_depth and TooDeep at the nesting floor"),
    slot(Artefact::Layout("long runs"), "tests/long_runs.rs", Shape::File, When::Always, "n against 4n growth"),
    slot(Artefact::Layout("keywords"), "tests/keywords.rs", Shape::File, When::Always, "the KEYWORDS table against the lexer"),
    slot(Artefact::Layout("trees"), "tests/trees.rs", Shape::File, When::Always, "tree snapshots"),
];

/// A row of [`LAYOUT`].
const fn slot(
    artefact: Artefact,
    path: &'static str,
    shape: Shape,
    when: When,
    what: &'static str,
) -> Slot {
    Slot {
        artefact,
        path,
        shape,
        when,
        what,
    }
}

impl Artefact {
    /// Every artefact but the [`LAYOUT`] roles of their own
    /// ([`Artefact::Layout`]); [`Artefact::every`] adds them.
    pub const ALL: &'static [Self] = &[
        Self::Crate,
        Self::CrateReadme,
        Self::AgentsMd,
        Self::Workspace,
        Self::LayerTable,
        Self::LayerTest,
        Self::ParserCrates,
        Self::IoFree,
        Self::Ungram,
        Self::GeneratedAst,
        Self::AstUsed,
        Self::AstConformance,
        Self::Codes,
        Self::EngineReferences,
        Self::AnalysisDispatch,
        Self::Keywords,
        Self::TextMate,
        Self::OfflineLanguages,
        Self::QueryFileSuffixes,
        Self::OutputSchema,
        Self::PythonStub,
        Self::LspClient,
        Self::WasmSmoke,
        Self::Helix,
        Self::Nvim,
        Self::Zed,
        Self::Corpus,
        Self::LanguageDoc,
        Self::CorpusGate,
        Self::DepthFloors,
        Self::SmallStack,
        Self::ParserBaseline,
        Self::Differential,
        Self::ThroughputBench,
        Self::ThroughputDoc,
        Self::Budgets,
        Self::FuzzTarget,
        Self::FuzzMatrix,
        Self::FuzzScript,
        Self::FuzzSeeds,
    ];

    /// Every artefact, in the order the check reports them: the [`LAYOUT`]
    /// roles in the table's order, then the rest of [`Artefact::ALL`].
    #[must_use]
    pub fn every() -> Vec<Self> {
        let layout = LAYOUT.iter().map(|slot| slot.artefact);
        let rest = Self::ALL
            .iter()
            .copied()
            .filter(|artefact| artefact.slot().is_none());
        layout.chain(rest).collect()
    }

    /// The [`LAYOUT`] row of this artefact, if it is a role of the layout.
    #[must_use]
    pub fn slot(self) -> Option<&'static Slot> {
        LAYOUT.iter().find(|slot| slot.artefact == self)
    }

    /// The artefact this one is checked only after: without a `.ungram`
    /// there is no generated AST to use or conform to.
    #[must_use]
    pub fn requires(self) -> Option<Self> {
        match self {
            Self::CrateReadme => Some(Self::Crate),
            Self::GeneratedAst | Self::AstConformance => Some(Self::Ungram),
            Self::AstUsed => Some(Self::GeneratedAst),
            _ => self
                .slot()
                .filter(|slot| slot.when == When::WithUngram)
                .map(|_| Self::Ungram),
        }
    }

    /// What is missing, and where it goes.
    #[must_use]
    pub fn describe(self) -> String {
        if let Self::Layout(role) = self {
            return describe_role(role);
        }
        let text: &'static str = match self {
            Self::Crate => "its crate (crates/opentide-<id>/Cargo.toml)",
            Self::CrateReadme => "readme = \"../COMPONENT.md\" in crates/opentide-<id>/Cargo.toml",
            Self::AgentsMd => "its agent guide (crates/opentide-<id>/AGENTS.md)",
            Self::Workspace => {
                "a member and a [workspace.dependencies] entry (the root Cargo.toml)"
            }
            Self::LayerTable => "its place in the layer table (xtask/layers.toml)",
            Self::LayerTest => "its place in the test graph of xtask/src/layers.rs",
            Self::ParserCrates => {
                "PARSER_CRATES (scripts/ci/changes.py): without it its pull requests skip the WASM job"
            }
            Self::IoFree => "the I/O-free crates (scripts/engine/check-io-free.sh)",
            Self::Ungram => "its grammar, crates/opentide-<id>/src/<id>.ungram (the parser skill)",
            Self::GeneratedAst => {
                "its typed AST, crates/opentide-<id>/src/generated/ast.rs (cargo xtask codegen)"
            }
            Self::AstUsed => {
                "analysis that reads the generated AST: no use of `ast::` in crates/opentide-<id>/src \
                 outside generated/ but the conformance hooks (ast::RULES, ast::exercise)"
            }
            Self::AstConformance => {
                "a test that holds its trees to the .ungram (crates/opentide-<id>/tests/, \
                 opentide_parse::conformance)"
            }
            Self::Codes => {
                "a <id>_ code in opentide_core::codes::ALL (crates/opentide-core/src/lib.rs)"
            }
            Self::EngineReferences => {
                "ENGINE_REFERENCES (crates/opentide-analysis/src/queries.rs): without it lint drops \
                 its findings"
            }
            Self::AnalysisDispatch => {
                "its arms in the engine's dispatch (crates/opentide-analysis/src/lib.rs)"
            }
            Self::Keywords => {
                "its KEYWORDS table (crates/opentide-highlight/src/keywords/<id>.rs, `mod <id>;` in \
                 keywords.rs)"
            }
            Self::TextMate => {
                "its TextMate grammar (highlights/generated/<id>.tmLanguage.json: opentide-lsp \
                 generate-highlights)"
            }
            Self::OfflineLanguages => {
                "a platform's offline_languages (crates/opentide-schema/src/platforms.rs)"
            }
            Self::QueryFileSuffixes => {
                "a platform's query_file_suffixes (crates/opentide-schema/src/platforms.rs)"
            }
            Self::OutputSchema => {
                "QueryChecked.language (crates/opentide-cli/data/output-schemas.json)"
            }
            Self::PythonStub => {
                "the Python stub's Language literal (src/opentide/_native/__init__.pyi)"
            }
            Self::LspClient => "a language (packages/lsp-client/src/index.ts)",
            Self::WasmSmoke => "a sample (scripts/engine/wasm-smoke.mjs)",
            Self::Helix => "a language (editors/helix/languages.toml)",
            Self::Nvim => "a filetype (editors/nvim/opentide.lua)",
            Self::Zed => "a language (editors/zed/opentide.json)",
            Self::Corpus => "its corpus (crates/testdata/corpus/<id>/)",
            Self::LanguageDoc => "its section (docs/engine/LANGUAGE.md)",
            Self::CorpusGate => {
                "its kind_names arm (crates/opentide-analysis/tests/corpus_gate.rs)"
            }
            Self::DepthFloors => {
                "its <ID>_NEST_FLOOR and <ID>_CHAIN_FLOOR (crates/opentide-analysis/tests/deep_queries.rs)"
            }
            Self::SmallStack => {
                "a test on a 1 MB stack (`.stack_size(` in crates/opentide-<id>/tests/)"
            }
            Self::ParserBaseline => {
                "its baseline (crates/opentide-analysis/tests/parser_baseline.rs)"
            }
            Self::Differential => {
                "a differential: crates/opentide-analysis/tests/external_<id>.rs or a row of \
                 scripts/engine/oracles/README.md"
            }
            Self::ThroughputBench => {
                "a LANGUAGES row (crates/opentide-analysis/benches/throughput.rs)"
            }
            Self::ThroughputDoc => "a row (docs/engine/THROUGHPUT.md)",
            Self::Budgets => {
                "its budgets (tests/bench/instructions.toml: cargo xtask throughput --record)"
            }
            Self::FuzzTarget => "a fuzz target (fuzz/fuzz_targets/<id>.rs, fuzz/Cargo.toml)",
            Self::FuzzMatrix => "the fuzz matrix (.github/workflows/engine-fuzz.yml)",
            Self::FuzzScript => "the language targets of scripts/engine/fuzz.sh",
            Self::FuzzSeeds => "its seeds row (fuzz/README.md)",
            Self::Layout(_) => "",
        };
        text.to_owned()
    }
}

/// What a missing [`LAYOUT`] role of its own is, and where it goes.
fn describe_role(role: &'static str) -> String {
    match LAYOUT
        .iter()
        .find(|slot| slot.artefact == Artefact::Layout(role))
    {
        Some(slot) => format!(
            "its {role}, {} ({}{}), crates/opentide-<id>/{} (ADR 0017)",
            slot.what,
            match slot.shape {
                Shape::File => "a file",
                Shape::FileOrDir => "a file or a directory with its mod.rs",
            },
            match slot.when {
                When::Always => "",
                When::WithUngram => ", with a .ungram",
                When::WithCatalog => ", with data/catalogs/<id>/",
            },
            slot.path
        ),
        None => format!("the role `{role}`, which ADR 0017's LAYOUT does not name"),
    }
}

/// A gap that predates the check, with what owns it.
#[derive(Debug, Clone, Copy)]
pub struct Exception {
    /// The language id.
    pub language: &'static str,
    /// What it lacks.
    pub artefact: Artefact,
    /// The issue (`#1612`) or ADR (`ADR 0012`) that owns the gap.
    pub owner: &'static str,
    /// Why, in a few words.
    pub why: &'static str,
}

/// The grandfathered gaps. Remove an entry with the change that closes it; a
/// new language gets none.
pub const EXCEPTIONS: &[Exception] = &[
    Exception {
        language: "falco",
        artefact: Artefact::Ungram,
        owner: "#1612",
        why: "a ported libsinsp verdict parser beside a rowan tree that only highlights",
    },
    Exception {
        language: "exabeam",
        artefact: Artefact::Ungram,
        owner: "#1612",
        why: "a ported reference checker beside a rowan tree that only highlights",
    },
    Exception {
        language: "kuery",
        artefact: Artefact::Ungram,
        owner: "ADR 0012",
        why: "a tree of a few kinds, older than the .ungram rule",
    },
    Exception {
        language: "lucene",
        artefact: Artefact::Ungram,
        owner: "ADR 0012",
        why: "a tree of a few kinds, older than the .ungram rule",
    },
    Exception {
        language: "yara",
        artefact: Artefact::Ungram,
        owner: "ADR 0012",
        why: "reads yara-x-parser's CST and AST: YARA-X is the language (#1225, decision 7.3)",
    },
    Exception {
        language: "datadog",
        artefact: Artefact::AstUsed,
        owner: "#2236",
        why: "checks and assists match SyntaxKind and walk children by hand",
    },
    Exception {
        language: "cql",
        artefact: Artefact::AstUsed,
        owner: "#2236",
        why: "checks and assists match SyntaxKind and walk children by hand",
    },
    Exception {
        language: "spl",
        artefact: Artefact::AstUsed,
        owner: "#2236",
        why: "checks match SyntaxKind and walk children by hand",
    },
    Exception {
        language: "kql",
        artefact: Artefact::AstUsed,
        owner: "#2236",
        why: "only the conformance hooks of src/inspect.rs read the generated AST",
    },
    // ADR 0017's layout (#2239): each entry says where the role is today, or
    // "none" for a part the crate lacks. A crate's rename pull request removes
    // its entries.
    layout("kql", "check", "src/diagnose.rs"),
    layout("kql", "assist", "src/lib.rs"),
    layout("kql", "catalog", "src/tables.rs"),
    layout("kql", "catalog model", "src/tables_model.rs"),
    layout("kql", "ast conformance", "tests/ast_accessors.rs"),
    layout("kql", "parser depth", "none in the crate"),
    layout("kql", "long runs", "none"),
    layout("kql", "trees", "none"),
    layout("spl", "lexer", "src/syntax/lexer.rs"),
    layout("spl", "parser", "src/syntax/parser.rs"),
    layout("spl", "check", "src/syntax/analyze.rs, src/scan.rs"),
    layout("spl", "highlight", "src/syntax/analyze.rs"),
    layout("spl", "assist", "src/lib.rs"),
    layout("spl", "catalog", "src/index.rs"),
    layout("spl", "parser corpus", "tests/*_parse.rs"),
    layout("spl", "ast conformance", "tests/conformance.rs"),
    layout("spl", "parser depth", "tests/depth.rs"),
    layout("spl", "long runs", "none"),
    layout("spl", "trees", "tests/*_parse.rs"),
    layout("esql", "check", "src/gates.rs, src/lib.rs"),
    layout("esql", "highlight", "src/lib.rs"),
    layout("esql", "assist", "src/lib.rs"),
    layout("esql", "long runs", "none"),
    layout("esql", "keywords", "none"),
    layout("esql", "trees", "tests/parser_snapshots.rs"),
    layout("eql", "check", "src/semantics.rs"),
    layout("eql", "assist", "src/lib.rs"),
    layout("eql", "catalog", "src/lib.rs"),
    layout("eql", "catalog model", "src/lib.rs"),
    layout("eql", "trees", "tests/parser_trees.rs"),
    layout("kuery", "lexer", "src/syntax.rs"),
    layout("kuery", "check", "src/lib.rs"),
    layout("kuery", "highlight", "src/lib.rs"),
    layout("kuery", "assist", "src/lib.rs"),
    layout("kuery", "lexer corpus", "none"),
    layout("kuery", "parser corpus", "tests/trees.rs"),
    layout("kuery", "parser depth", "none in the crate"),
    layout("lucene", "lexer", "src/syntax.rs"),
    layout("lucene", "check", "src/lib.rs, src/tree.rs"),
    layout("lucene", "highlight", "src/lib.rs"),
    layout("lucene", "assist", "src/lib.rs"),
    layout("lucene", "lexer corpus", "none"),
    layout("lucene", "parser corpus", "tests/parses_corpus.rs"),
    layout("lucene", "parser depth", "none in the crate"),
    layout("lucene", "keywords", "none"),
    layout("falco", "lexer", "src/syntax.rs"),
    layout("falco", "check", "src/lib.rs"),
    layout("falco", "highlight", "src/lib.rs"),
    layout("falco", "assist", "src/lib.rs"),
    layout("falco", "lexer corpus", "none"),
    layout("falco", "parser corpus", "tests/trees.rs"),
    layout("falco", "parser depth", "none in the crate"),
    layout("cql", "trees", "tests/parser_trees.rs"),
    layout("yara", "highlight", "src/cst.rs"),
    layout("yara", "assist", "src/editor.rs"),
    layout("yara", "long runs", "tests/cst_long_runs.rs"),
    layout("yara", "keywords", "none"),
    layout("yara", "trees", "none"),
    layout("exabeam", "lexer", "src/syntax.rs"),
    layout("exabeam", "parser", "src/cst.rs"),
    layout("exabeam", "highlight", "src/cst.rs"),
    layout("exabeam", "lexer corpus", "none"),
    layout("exabeam", "parser corpus", "tests/trees.rs"),
    layout("exabeam", "parser depth", "none in the crate"),
    layout("yaral", "check", "src/analysis/checker.rs"),
    layout("yaral", "highlight", "src/analysis/highlight.rs"),
    layout("yaral", "assist", "src/editor.rs"),
    layout("yaral", "ast conformance", "tests/ast_accessors.rs"),
    layout("yaral", "parser depth", "none in the crate"),
    layout("yaral", "keywords", "none"),
    layout("datadog", "highlight", "src/check.rs"),
    layout("datadog", "lexer corpus", "none"),
    layout("datadog", "parser corpus", "tests/trees.rs"),
    // YARA's subset (ADR 0012 §7.3, ADR 0017 §4): its syntax, lexer, grammar
    // and their tests are yara-x-parser's. These entries stay.
    yara_x("syntax"),
    yara_x("lexer"),
    yara_x("parser"),
    yara_x("lexer corpus"),
    yara_x("parser corpus"),
    yara_x("parser depth"),
];

/// A deviation from ADR 0017's layout, owned by #2239: `today` says where
/// the role is, or `none`.
const fn layout(language: &'static str, role: &'static str, today: &'static str) -> Exception {
    Exception {
        language,
        artefact: Artefact::Layout(role),
        owner: "#2239",
        why: today,
    }
}

/// A role of ADR 0017's layout that YARA leaves to yara-x-parser (ADR 0012).
const fn yara_x(role: &'static str) -> Exception {
    Exception {
        language: "yara",
        artefact: Artefact::Layout(role),
        owner: "ADR 0012",
        why: "yara-x-parser's: YARA-X is the language (ADR 0017 section 4)",
    }
}

/// A failure of the check.
#[derive(Debug, PartialEq, Eq)]
pub enum Violation {
    /// A language lacks an artefact no exception waives.
    Missing {
        /// The language id.
        language: &'static str,
        /// What it lacks.
        artefact: Artefact,
    },
    /// An exception that waives nothing.
    Stale {
        /// The exception's language.
        language: &'static str,
        /// The exception's artefact.
        artefact: Artefact,
        /// Its owner.
        owner: &'static str,
    },
    /// An exception for a language that is not a query language, or without
    /// an issue or ADR.
    BadException {
        /// The exception's language.
        language: &'static str,
        /// What is wrong.
        why: &'static str,
    },
    /// A `LanguageId` variant in neither `QUERY_LANGUAGES` nor
    /// [`NOT_QUERY_LANGUAGES`], or listed there without being declared.
    Variant {
        /// The variant.
        name: String,
    },
}

impl fmt::Display for Violation {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing { language, artefact } => write!(
                out,
                "{language}: {}",
                artefact
                    .describe()
                    .replace("<id>", language)
                    .replace("<ID>", &language.to_ascii_uppercase())
            ),
            Self::Stale {
                language,
                artefact,
                owner,
            } => write!(
                out,
                "xtask/src/languages.rs EXCEPTIONS waives {language}'s {artefact:?} ({owner}), \
                 which is no longer missing (or not checked): remove the entry"
            ),
            Self::BadException { language, why } => {
                write!(out, "xtask/src/languages.rs EXCEPTIONS: {language}: {why}")
            }
            Self::Variant { name } => write!(
                out,
                "LanguageId::{name}: LanguageId::QUERY_LANGUAGES (crates/opentide-core/src/lib.rs) \
                 and NOT_QUERY_LANGUAGES (xtask/src/languages.rs) must name every declared \
                 variant once"
            ),
        }
    }
}

/// The result of the check.
#[derive(Debug, Default)]
pub struct Report {
    /// The languages checked.
    pub languages: usize,
    /// The artefacts found.
    pub found: usize,
    /// The missing artefacts an exception waived.
    pub waived: usize,
    /// What failed.
    pub violations: Vec<Violation>,
}

impl Report {
    /// Whether every language has every artefact, but the waived ones.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.violations.is_empty()
    }
}

/// The repository's query languages and the compiled registry.
#[must_use]
pub fn repository_inputs() -> (Vec<Language>, Registry) {
    let languages = LanguageId::QUERY_LANGUAGES
        .iter()
        .map(|language| Language {
            id: language.as_str(),
            variant: format!("{language:?}"),
        })
        .collect();
    let platforms = opentide_schema::platforms::PLATFORMS;
    let registry = Registry {
        codes: opentide_core::codes::ALL.to_vec(),
        engine_references: opentide_analysis::queries::ENGINE_REFERENCES
            .iter()
            .map(|(prefix, _, _)| *prefix)
            .collect(),
        offline_languages: platforms
            .iter()
            .flat_map(|platform| platform.offline_languages.iter().copied())
            .collect(),
        query_file_languages: platforms
            .iter()
            .flat_map(|platform| platform.query_file_suffixes.iter())
            .filter_map(|suffix| LanguageId::from_extension(suffix))
            .map(LanguageId::as_str)
            .collect(),
    };
    (languages, registry)
}

/// The language a documentation name stands for (`Kibana KQL`, `ES|QL`), as
/// `LanguageId::parse` reads it.
#[must_use]
pub fn parse_name(name: &str) -> Option<&'static str> {
    LanguageId::parse(name).map(LanguageId::as_str)
}

/// Checks `languages` in the repository at `root` against `exceptions`;
/// `name` reads a language's name in the docs' tables and headings.
#[must_use]
pub fn check(
    root: &Path,
    languages: &[Language],
    registry: &Registry,
    exceptions: &[Exception],
    name: fn(&str) -> Option<&'static str>,
) -> Report {
    let files = Files {
        root: root.to_path_buf(),
        name,
    };
    let mut report = Report {
        languages: languages.len(),
        ..Report::default()
    };
    report.violations.extend(check_variants(
        &files.text("crates/opentide-core/src/lib.rs"),
        languages,
    ));
    let mut waived = BTreeSet::new();
    for language in languages {
        let mut absent = BTreeSet::new();
        for artefact in Artefact::every() {
            if !files.applies(language, artefact) {
                continue;
            }
            if artefact
                .requires()
                .is_some_and(|first| absent.contains(&first))
            {
                absent.insert(artefact);
                continue;
            }
            if files.has(language, registry, artefact) {
                report.found += 1;
                continue;
            }
            absent.insert(artefact);
            let exception = exceptions
                .iter()
                .position(|e| e.language == language.id && e.artefact == artefact);
            if let Some(index) = exception {
                waived.insert(index);
                report.waived += 1;
            } else {
                report.violations.push(Violation::Missing {
                    language: language.id,
                    artefact,
                });
            }
        }
    }
    for (index, exception) in exceptions.iter().enumerate() {
        let language = exception.language;
        if !languages.iter().any(|l| l.id == language) {
            report.violations.push(Violation::BadException {
                language,
                why: "not a query language (LanguageId::QUERY_LANGUAGES)",
            });
        } else if matches!(exception.artefact, Artefact::Layout(_))
            && exception.artefact.slot().is_none()
        {
            report.violations.push(Violation::BadException {
                language,
                why: "a layout exception names a role of LAYOUT (ADR 0017)",
            });
        } else if !is_owner(exception.owner) || exception.why.is_empty() {
            report.violations.push(Violation::BadException {
                language,
                why: "an exception names its issue (#123) or ADR (ADR 0012) and why",
            });
        } else if !waived.contains(&index) {
            report.violations.push(Violation::Stale {
                language,
                artefact: exception.artefact,
                owner: exception.owner,
            });
        }
    }
    report
}

/// `#123` or `ADR 0012`.
fn is_owner(owner: &str) -> bool {
    let digits = owner
        .strip_prefix('#')
        .or_else(|| owner.strip_prefix("ADR "));
    digits.is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()))
}

/// `QUERY_LANGUAGES` and [`NOT_QUERY_LANGUAGES`] against the variants
/// `pub enum LanguageId` declares in `source`.
fn check_variants(source: &str, languages: &[Language]) -> Vec<Violation> {
    let declared = declared_variants(source);
    let listed: BTreeSet<String> = languages
        .iter()
        .map(|l| l.variant.clone())
        .chain(
            NOT_QUERY_LANGUAGES
                .iter()
                .map(|(name, _)| (*name).to_owned()),
        )
        .collect();
    declared
        .symmetric_difference(&listed)
        .map(|name| Violation::Variant { name: name.clone() })
        .collect()
}

/// The variants of `pub enum LanguageId` in `source`: each line of its body
/// that starts with an upper-case identifier (attributes and doc comments
/// skipped).
#[must_use]
pub fn declared_variants(source: &str) -> BTreeSet<String> {
    source
        .split_once("pub enum LanguageId {")
        .and_then(|(_, body)| body.split_once("\n}"))
        .map(|(body, _)| body)
        .unwrap_or_default()
        .lines()
        .map(|line| line.split("//").next().unwrap_or_default().trim())
        .filter(|line| !line.starts_with('#'))
        .filter_map(|line| {
            let name: String = line
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            name.chars()
                .next()
                .is_some_and(char::is_uppercase)
                .then_some(name)
        })
        .collect()
}

/// The repository's files, read on demand. A file that cannot be read has
/// nothing in it, so its artefacts are missing.
struct Files {
    root: PathBuf,
    name: fn(&str) -> Option<&'static str>,
}

impl Files {
    fn text(&self, relative: &str) -> String {
        fs::read_to_string(self.root.join(relative)).unwrap_or_default()
    }

    fn is_file(&self, relative: &str) -> bool {
        self.root.join(relative).is_file()
    }

    /// Whether `artefact` is required of `language` at all: a [`LAYOUT`]
    /// role `When::WithCatalog` only when `data/catalogs/<id>/` exists.
    fn applies(&self, language: &Language, artefact: Artefact) -> bool {
        artefact.slot().is_none_or(|slot| {
            slot.when != When::WithCatalog
                || self.root.join("data/catalogs").join(language.id).is_dir()
        })
    }

    /// Whether the crate of `language` has `slot`'s path, in its shape.
    fn has_slot(&self, language: &Language, slot: &Slot) -> bool {
        let path = format!(
            "crates/opentide-{}/{}",
            language.id,
            slot.path.replace("<id>", language.id)
        );
        self.is_file(&path)
            || (slot.shape == Shape::FileOrDir
                && path
                    .strip_suffix(".rs")
                    .is_some_and(|stem| self.is_file(&format!("{stem}/mod.rs"))))
    }

    /// The text of every `.rs` file under `relative`, but `skip`'s subtree.
    fn rust_files(&self, relative: &str, skip: Option<&str>) -> Vec<String> {
        let mut out = Vec::new();
        let mut pending = vec![self.root.join(relative)];
        let skip = skip.map(|skip| self.root.join(skip));
        while let Some(dir) = pending.pop() {
            let Ok(entries) = fs::read_dir(&dir) else {
                continue;
            };
            for path in entries.flatten().map(|entry| entry.path()) {
                if skip.as_ref().is_some_and(|skip| path == *skip) {
                    continue;
                }
                if path.is_dir() {
                    pending.push(path);
                } else if path.extension().is_some_and(|ext| ext == "rs") {
                    out.push(fs::read_to_string(&path).unwrap_or_default());
                }
            }
        }
        out
    }

    /// Whether a heading or a table row's first cell of `relative` names
    /// `id`.
    fn names(&self, relative: &str, id: &str) -> bool {
        self.text(relative).lines().any(|line| {
            let line = line.trim();
            let label = if line.starts_with('#') {
                Some(line.trim_start_matches('#'))
            } else {
                first_cell(line)
            };
            label.is_some_and(|label| {
                doc_names(label)
                    .iter()
                    .any(|candidate| (self.name)(candidate) == Some(id))
            })
        })
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm per artefact, each naming the file it reads: read top to bottom"
    )]
    fn has(&self, language: &Language, registry: &Registry, artefact: Artefact) -> bool {
        let id = language.id;
        let variant = &language.variant;
        let krate = format!("opentide-{id}");
        let prefix = format!("{id}_");
        if let Some(slot) = artefact.slot() {
            return self.has_slot(language, slot);
        }
        match artefact {
            Artefact::Crate => self
                .text(&format!("crates/{krate}/Cargo.toml"))
                .contains("[package]"),
            Artefact::CrateReadme => self
                .text(&format!("crates/{krate}/Cargo.toml"))
                .contains("readme = \"../COMPONENT.md\""),
            Artefact::Workspace => {
                let manifest = self.text("Cargo.toml");
                manifest.contains(&format!("\"crates/{krate}\""))
                    && manifest
                        .lines()
                        .any(|line| line.starts_with(&format!("{krate} = ")))
            }
            Artefact::LayerTable => self
                .text("xtask/layers.toml")
                .contains(&format!("\"{krate}\"")),
            Artefact::LayerTest => self
                .text("xtask/src/layers.rs")
                .contains(&format!("\"{krate}\"")),
            Artefact::ParserCrates => between(
                &self.text("scripts/ci/changes.py"),
                "PARSER_CRATES = (",
                ")",
            )
            .contains(&format!("\"{krate}\"")),
            Artefact::IoFree => self
                .text("scripts/engine/check-io-free.sh")
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
                .any(|word| word == krate),
            // Read through LAYOUT above.
            Artefact::AgentsMd
            | Artefact::Ungram
            | Artefact::GeneratedAst
            | Artefact::Layout(_) => false,
            Artefact::AstUsed => {
                let own = krate.replace('-', "_");
                self.rust_files(
                    &format!("crates/{krate}/src"),
                    Some(&format!("crates/{krate}/src/generated")),
                )
                .iter()
                .any(|text| reads_generated_ast(text, &own))
            }
            Artefact::AstConformance => self
                .rust_files(&format!("crates/{krate}/tests"), None)
                .iter()
                .any(|text| text.contains("opentide_parse::conformance")),
            Artefact::Codes => registry.codes.iter().any(|code| code.starts_with(&prefix)),
            Artefact::EngineReferences => registry.engine_references.contains(&prefix.as_str()),
            Artefact::AnalysisDispatch => contains_path(
                &self.text("crates/opentide-analysis/src/lib.rs"),
                &format!("LanguageId::{variant}"),
            ),
            Artefact::Keywords => {
                self.is_file(&format!("crates/opentide-highlight/src/keywords/{id}.rs"))
                    && self
                        .text("crates/opentide-highlight/src/keywords.rs")
                        .lines()
                        .any(|line| line.trim() == format!("mod {id};"))
            }
            Artefact::TextMate => {
                self.is_file(&format!("highlights/generated/{id}.tmLanguage.json"))
            }
            Artefact::OfflineLanguages => registry.offline_languages.contains(&id),
            Artefact::QueryFileSuffixes => registry.query_file_languages.contains(&id),
            Artefact::OutputSchema => serde_json::from_str::<serde_json::Value>(
                &self.text("crates/opentide-cli/data/output-schemas.json"),
            )
            .ok()
            .and_then(|schemas| {
                schemas
                    .pointer("/$defs/QueryChecked/properties/language/enum")
                    .and_then(serde_json::Value::as_array)
                    .map(|values| values.iter().any(|value| value.as_str() == Some(id)))
            })
            .unwrap_or(false),
            Artefact::PythonStub => between(
                &self.text("src/opentide/_native/__init__.pyi"),
                "Language = Literal[",
                "]",
            )
            .contains(&format!("\"{id}\"")),
            Artefact::LspClient => self
                .text("packages/lsp-client/src/index.ts")
                .contains(&format!("id: \"{id}\"")),
            Artefact::WasmSmoke => between(
                &self.text("scripts/engine/wasm-smoke.mjs"),
                "const samples = {",
                "};",
            )
            .contains(&format!("\n    {id}: ")),
            Artefact::Helix => self
                .text("editors/helix/languages.toml")
                .contains(&format!("name = \"{id}\"")),
            Artefact::Nvim => self
                .text("editors/nvim/opentide.lua")
                .contains(&format!("\"{id}\"")),
            Artefact::Zed => self
                .text("editors/zed/opentide.json")
                .contains(&format!("\"{id}\": {{")),
            Artefact::Corpus => self.root.join("crates/testdata/corpus").join(id).is_dir(),
            Artefact::LanguageDoc => self.names("docs/engine/LANGUAGE.md", id),
            Artefact::CorpusGate => self
                .text("crates/opentide-analysis/tests/corpus_gate.rs")
                .contains(&format!("LanguageId::{variant} =>")),
            Artefact::DepthFloors => {
                let deep = self.text("crates/opentide-analysis/tests/deep_queries.rs");
                let upper = id.to_ascii_uppercase();
                deep.contains(&format!("const {upper}_NEST_FLOOR:"))
                    && deep.contains(&format!("const {upper}_CHAIN_FLOOR:"))
            }
            Artefact::SmallStack => self
                .rust_files(&format!("crates/{krate}/tests"), None)
                .iter()
                .any(|text| text.contains(".stack_size(")),
            Artefact::ParserBaseline => self
                .text("crates/opentide-analysis/tests/parser_baseline.rs")
                .contains(&format!("{id} => LanguageId::{variant},")),
            Artefact::Differential => {
                self.is_file(&format!("crates/opentide-analysis/tests/external_{id}.rs"))
                    || self.names("scripts/engine/oracles/README.md", id)
            }
            Artefact::ThroughputBench => between(
                &self.text("crates/opentide-analysis/benches/throughput.rs"),
                "const LANGUAGES: &[Language] = &[",
                "\n];",
            )
            .contains(&format!("id: LanguageId::{variant},")),
            Artefact::ThroughputDoc => self.names("docs/engine/THROUGHPUT.md", id),
            Artefact::Budgets => self
                .text("tests/bench/instructions.toml")
                .lines()
                .any(|line| line.trim() == format!("[{id}]")),
            Artefact::FuzzTarget => {
                self.is_file(&format!("fuzz/fuzz_targets/{id}.rs"))
                    && self
                        .text("fuzz/Cargo.toml")
                        .contains(&format!("name = \"{id}\""))
            }
            Artefact::FuzzMatrix => between(
                &self.text(".github/workflows/engine-fuzz.yml"),
                "target: [",
                "]",
            )
            .split(',')
            .any(|target| target.trim() == id),
            Artefact::FuzzScript => self
                .text("scripts/engine/fuzz.sh")
                .lines()
                .filter_map(|line| line.trim().strip_suffix(')'))
                .filter(|arm| {
                    arm.split('|').all(|word| {
                        !word.is_empty()
                            && word
                                .chars()
                                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
                    })
                })
                .any(|arm| arm.split('|').any(|word| word == id)),
            Artefact::FuzzSeeds => self.text("fuzz/README.md").contains(&format!("`{id}`")),
        }
    }
}

/// The text between `open` and the next `close` after it, or nothing.
fn between<'t>(text: &'t str, open: &str, close: &str) -> &'t str {
    text.split_once(open)
        .and_then(|(_, rest)| rest.split_once(close))
        .map_or("", |(inside, _)| inside)
}

/// Whether `text` holds `path` not followed by more of an identifier
/// (`LanguageId::Yara` is not in `LanguageId::Yaral`).
fn contains_path(text: &str, path: &str) -> bool {
    text.match_indices(path).any(|(at, _)| {
        text.get(at + path.len()..)
            .and_then(|rest| rest.chars().next())
            .is_none_or(|next| !(next.is_alphanumeric() || next == '_'))
    })
}

/// Whether `text`, a source file of the crate `own` (`opentide_kql`), names
/// an item of its generated `ast` module other than the conformance hooks:
/// `ast::Query`, `crate::ast::{Query, RULES}`, `own::ast::*`. Line comments
/// do not count, and neither does another crate's `ast` (the toolkit's
/// `opentide_parse::ast::AstNode`).
fn reads_generated_ast(text: &str, own: &str) -> bool {
    let code: String = text
        .lines()
        .map(|line| line.split("//").next().unwrap_or_default())
        .collect::<Vec<_>>()
        .join("\n");
    let mut rest = code.as_str();
    while let Some((before, after)) = rest.split_once("ast::") {
        rest = after;
        let ours = match before.strip_suffix("::") {
            Some(path) => {
                let module = path
                    .rsplit(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .next()
                    .unwrap_or_default();
                matches!(module, "crate" | "super" | "self") || module == own
            }
            None => !before.ends_with(|c: char| c.is_alphanumeric() || c == '_'),
        };
        if !ours {
            continue;
        }
        let names: Vec<&str> = match after.strip_prefix('{') {
            Some(group) => group
                .split('}')
                .next()
                .unwrap_or_default()
                .split(',')
                .map(str::trim)
                .collect(),
            None => vec![
                after
                    .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '*'))
                    .next()
                    .unwrap_or_default(),
            ],
        };
        if names
            .iter()
            .any(|name| !name.is_empty() && !matches!(*name, "self" | "RULES" | "exercise"))
        {
            return true;
        }
    }
    false
}

/// The first cell of a Markdown table row, `\|` unescaped; `None` for a line
/// that is no row.
fn first_cell(line: &str) -> Option<&str> {
    let row = line.strip_prefix('|')?;
    let mut escaped = false;
    for (at, c) in row.char_indices() {
        match c {
            '|' if !escaped => return row.get(..at),
            '\\' => escaped = true,
            _ => escaped = false,
        }
    }
    None
}

/// The names a heading or a cell may give a language: `Kibana KQL (kuery)`
/// gives `Kibana KQL`, `kibana-kql`, `Kibana` and `kuery`; `Lucene, Graylog`
/// each part; marks and code spans (`†`, `` ` ``, `\`) are dropped.
fn doc_names(label: &str) -> Vec<String> {
    let clean: String = label
        .chars()
        .filter(|c| !matches!(c, '`' | '\\' | '†' | '‡' | '*'))
        .collect();
    let mut outside = String::new();
    let mut names = Vec::new();
    let mut inside = String::new();
    let mut depth = 0usize;
    for c in clean.chars() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                names.push(inside.trim().to_owned());
                inside.clear();
            }
            _ if depth > 0 => inside.push(c),
            _ => outside.push(c),
        }
    }
    for piece in outside.split(',').map(str::trim) {
        names.push(piece.to_owned());
        names.push(piece.to_lowercase().replace(' ', "-"));
        if let Some(first) = piece.split_whitespace().next() {
            names.push(first.to_owned());
        }
    }
    names
}

#[cfg(test)]
mod tests;
