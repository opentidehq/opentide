//! Opt-in sweep over Elastic's public detection rules.
//!
//! Set `OPENTIDE_DETECTION_RULES` to an `elastic/detection-rules` checkout
//! and run `cargo test -p opentide-analysis --test elastic_detection_rules --
//! --ignored`.
//! The rules are Elastic License 2.0, so they are read from the checkout and
//! never copied into this repository.
//!
//! Every rule there passes Elasticsearch's parser, so any *error* from the
//! ES|QL, EQL, kuery, or Lucene engine is an engine bug. A rule whose `index`
//! list is all `logs-*` data streams (and every ES|QL `FROM logs-*`) also gets
//! the ECS checks, so an `ecs_type_mismatch` there is an engine bug too. Warnings are
//! reported as a tally only: they are advisories about real rules. List them
//! with `OPENTIDE_SWEEP_SHOW=eql_literal_wildcard,kuery_escape`.

use opentide_analysis::tide::elastic_query_language;
use opentide_core::{Diagnostic, LanguageId, Severity};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

fn rule_files(root: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(root).unwrap_or_else(|error| panic!("{}: {error}", root.display()));
    for entry in entries {
        let path = entry
            .unwrap_or_else(|error| panic!("{}: {error}", root.display()))
            .path();
        if path.is_dir() {
            rule_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "toml") {
            out.push(path);
        }
    }
}

/// A rule's `metadata.min_stack_version` (`"9.5.0"`) as the stack its ES|QL
/// must run on, so a rule built for 9.5 is not checked against 8.19.
fn min_stack(doc: &toml::Table) -> Option<opentide_esql::StackTarget> {
    let version = doc.get("metadata")?.get("min_stack_version")?.as_str()?;
    let mut parts = version.split('.');
    let major_minor = format!("{}.{}", parts.next()?, parts.next()?);
    opentide_esql::StackTarget::parse(&major_minor)
}

/// The engine's diagnostics, plus the ECS checks when every index the rule
/// reads holds ECS documents (`logs-*`). ES|QL reads its indices from `FROM`.
fn analyze(
    language: LanguageId,
    query: &str,
    stack: Option<opentide_esql::StackTarget>,
    indices: &[&str],
) -> Vec<Diagnostic> {
    let ecs = opentide_ecs::indices_are_ecs(indices);
    let (mut found, extra) = match language {
        LanguageId::Esql => (
            opentide_esql::analyze_with(query, stack).diagnostics,
            Vec::new(),
        ),
        LanguageId::Eql => (
            opentide_eql::analyze(query).diagnostics,
            if ecs {
                opentide_eql::ecs_diagnostics(query)
            } else {
                Vec::new()
            },
        ),
        LanguageId::Kuery => (
            opentide_kuery::analyze(query, opentide_lucene::parses).diagnostics,
            if ecs {
                opentide_kuery::ecs_diagnostics(query)
            } else {
                Vec::new()
            },
        ),
        LanguageId::Lucene => (
            opentide_lucene::analyze(query).diagnostics,
            if ecs {
                opentide_lucene::ecs_diagnostics(query)
            } else {
                Vec::new()
            },
        ),
        _ => (Vec::new(), Vec::new()),
    };
    opentide_ecs::merge(&mut found, extra);
    found
}

/// Whether the ECS checks apply to the query.
fn reads_ecs(language: LanguageId, query: &str, indices: &[&str]) -> bool {
    match language {
        LanguageId::Esql => {
            opentide_esql::source_indices(query).is_some_and(|i| opentide_ecs::indices_are_ecs(&i))
        }
        _ => opentide_ecs::indices_are_ecs(indices),
    }
}

fn strings(value: Option<&toml::Value>) -> Vec<&str> {
    value
        .and_then(|v| v.as_array())
        .map(|a| a.iter().filter_map(|v| v.as_str()).collect())
        .unwrap_or_default()
}

/// A query to check: its language, text and the indices it reads.
type Query<'a> = (LanguageId, &'a str, Vec<&'a str>);

/// The queries of a hunt that lists exactly one language the engine reads.
fn hunt_queries(doc: &toml::Table) -> Vec<Query<'_>> {
    let mut queries = Vec::new();
    if let Some(hunt) = doc.get("hunt").and_then(|h| h.as_table()) {
        // Hunts list their languages; analyse those with exactly one.
        let languages: Vec<&str> = hunt
            .get("language")
            .and_then(|l| l.as_array())
            .map(|l| l.iter().filter_map(|v| v.as_str()).collect())
            .unwrap_or_default();
        let language = match languages.as_slice() {
            ["ES|QL"] => Some(LanguageId::Esql),
            ["EQL"] => Some(LanguageId::Eql),
            _ => None,
        };
        let hunt_queries = hunt.get("query").and_then(|q| q.as_array());
        if let (Some(language), Some(list)) = (language, hunt_queries) {
            queries.extend(
                list.iter()
                    .filter_map(|q| q.as_str())
                    .map(|q| (language, q, Vec::new())),
            );
        }
    }
    queries
}

/// The query and the threat query of a rule, with their indices.
fn rule_queries(rule: &toml::Table) -> Vec<Query<'_>> {
    let mut queries = Vec::new();
    let get = |key: &str| rule.get(key).and_then(|v| v.as_str());
    // A data view's fields are Kibana's: no index list to check against.
    let index = if get("data_view_id").is_some() {
        Vec::new()
    } else {
        strings(rule.get("index"))
    };
    if let (Some(query), Some(language)) = (
        get("query"),
        elastic_query_language(get("type"), get("language")),
    ) {
        queries.push((language, query, index));
    }
    if let (Some(query), Some(language)) = (
        get("threat_query"),
        elastic_query_language(Some("threat_match"), get("threat_language")),
    ) {
        queries.push((language, query, strings(rule.get("threat_index"))));
    }
    queries
}

/// `path: code line:column message`, the path relative to `root`.
fn error_line(root: &Path, path: &Path, d: &Diagnostic) -> String {
    format!(
        "{}: {} {}:{} {}",
        path.strip_prefix(root).unwrap_or(path).display(),
        d.code,
        d.range.start.line + 1,
        d.range.start.character + 1,
        d.message
    )
}

/// What the sweep has counted and found so far.
#[derive(Default)]
struct Sweep {
    checked: BTreeMap<&'static str, usize>,
    ecs_checked: BTreeMap<&'static str, usize>,
    warnings: BTreeMap<String, usize>,
    errors: Vec<String>,
    /// Diagnostic codes whose findings are printed
    /// (`OPENTIDE_SWEEP_SHOW`, comma separated).
    show: Vec<String>,
}

impl Sweep {
    /// Counts `query` as checked, and as read on ECS indices when it is.
    fn count(&mut self, language: LanguageId, query: &str, indices: &[&str]) {
        *self.checked.entry(language.as_str()).or_default() += 1;
        if reads_ecs(language, query, indices) {
            *self.ecs_checked.entry(language.as_str()).or_default() += 1;
        }
    }

    /// A hunt's queries: only errors are collected.
    fn hunt(&mut self, root: &Path, path: &Path, doc: &toml::Table, queries: Vec<Query<'_>>) {
        for (language, query, indices) in queries {
            let query = query.trim();
            self.count(language, query, &indices);
            for d in analyze(language, query, min_stack(doc), &indices) {
                if d.severity == Severity::Error {
                    self.errors.push(error_line(root, path, &d));
                }
            }
        }
    }

    /// A rule's queries: errors are collected, other findings counted, and
    /// those in `show` printed.
    fn rule(&mut self, root: &Path, path: &Path, doc: &toml::Table, queries: Vec<Query<'_>>) {
        for (language, query, indices) in queries {
            let query = query.trim_end();
            self.count(language, query, &indices);
            for d in analyze(language, query, min_stack(doc), &indices) {
                if self.show.contains(&d.code) {
                    let line = query.lines().nth(d.range.start.line as usize).unwrap_or("");
                    eprintln!(
                        "{} {}: {} | {}",
                        d.code,
                        path.strip_prefix(root).unwrap_or(path).display(),
                        d.message,
                        line.trim()
                    );
                }
                if d.severity == Severity::Error {
                    self.errors.push(error_line(root, path, &d));
                } else {
                    *self.warnings.entry(d.code).or_default() += 1;
                }
            }
        }
    }
}

#[test]
#[ignore = "needs an elastic/detection-rules checkout (OPENTIDE_DETECTION_RULES)"]
fn every_public_elastic_rule_is_free_of_engine_errors() {
    let root = std::env::var_os("OPENTIDE_DETECTION_RULES")
        .map(PathBuf::from)
        .expect("OPENTIDE_DETECTION_RULES names the checkout");
    let mut files = Vec::new();
    for dir in ["rules", "rules_building_block", "hunting"] {
        rule_files(&root.join(dir), &mut files);
    }
    files.sort();
    let mut sweep = Sweep {
        show: std::env::var("OPENTIDE_SWEEP_SHOW")
            .map(|v| v.split(',').map(str::to_string).collect())
            .unwrap_or_default(),
        ..Sweep::default()
    };
    for path in &files {
        let Ok(text) = fs::read_to_string(path) else {
            continue;
        };
        let Ok(doc) = text.parse::<toml::Table>() else {
            continue;
        };
        let mut queries = hunt_queries(&doc);
        let Some(rule) = doc.get("rule").and_then(|r| r.as_table()) else {
            sweep.hunt(&root, path, &doc, queries);
            continue;
        };
        queries.extend(rule_queries(rule));
        sweep.rule(&root, path, &doc, queries);
    }
    let Sweep {
        checked,
        ecs_checked,
        warnings,
        errors,
        ..
    } = sweep;
    eprintln!(
        "checked {checked:?} (on ECS indices {ecs_checked:?}); non-error diagnostics {warnings:?}"
    );
    assert!(
        checked.values().sum::<usize>() > 1000,
        "expected the detection-rules corpus under {}",
        root.display()
    );
    assert!(
        errors.is_empty(),
        "{} engine errors on public rules:\n{}",
        errors.len(),
        errors.join("\n")
    );
}
