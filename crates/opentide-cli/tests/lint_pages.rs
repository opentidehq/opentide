//! The page of each lint (`data/catalogs/lints/pages/`, `specs/linting.md`,
//! "Pages"): every lint this version reports has one, no other does, and every
//! example of every page is run. A page cannot claim what the lint does not do.
//!
//! An example is a query, which is put in a block of each platform its page
//! names; or `yaml`, a part of an object, whose other keys come from a rule
//! that has no finding. Comments at its top say what it depends on:
//!
//! - `file: objects/threats/x.yaml`, where the object is;
//! - `declared: SigninLogs, Audit_CL`, the log sources of `visibility.toml`;
//! - `lint.toml: filenames.pattern = 'x'`, a line of `lint.toml`;
//! - `tenant: live`, a tenant of the platform that sets nothing else;
//! - `rule: Name`, above each query of an example of several rules.
//!
//! A lint that needs a tenant is measured there, so `lint` cannot report it. Its
//! example is a `lint.toml`, which has to load and to have `lint` say that it
//! skips the code; `tests/validate_live.rs` runs both examples on a tenant.
//!
//! An object with a `metadata` of its own is whole: nothing is added to it.
//!
//! The pages are read from the folder, so a change to one is tested without a
//! build. `LINT_PAGE=kql_` runs the pages whose code starts so.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a command that does not answer as expected is a failure"
)]

#[path = "common/cli.rs"]
mod cli;
#[path = "common/isolate.rs"]
mod isolate;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use cli::Cli;
use opentide_schema::configuration::level::Level;
use opentide_schema::configuration::lints::CATALOGUE;
use opentide_schema::configuration::pages::{self, Example, LintPage};
use opentide_schema::platforms::{PLATFORMS, Platform};
use rayon::prelude::*;

fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../data/catalogs/lints/pages")
}

/// The pages of the folder, or those `LINT_PAGE` names.
fn on_disk() -> Vec<LintPage> {
    let wanted = std::env::var("LINT_PAGE").unwrap_or_default();
    let mut pages: Vec<LintPage> = std::fs::read_dir(folder())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|kind| kind == "toml"))
        .filter(|path| {
            path.file_stem()
                .unwrap()
                .to_str()
                .unwrap()
                .starts_with(&wanted)
        })
        .map(|path| {
            let text = std::fs::read_to_string(&path).unwrap();
            toml::from_str(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
        })
        .collect();
    pages.sort_by(|a, b| a.code.cmp(&b.code));
    pages
}

/// The rule an example is a part of: it has no finding of its own.
const RULE: [(&str, &str); 6] = [
    ("name", "name: Example\n"),
    (
        "metadata",
        "metadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.1\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n  author: a@b.c\n  organisation:\n    \
         uuid: 00000000-0000-4000-8009-000000000001\n    name: Example\n",
    ),
    ("description", "description: An example.\n"),
    (
        "detection_model",
        "detection_model: 00000000-0000-4000-8002-000000000001\n",
    ),
    (
        "response",
        "response:\n  alert_severity: High\n  procedure:\n    analysis: Read the alert.\n",
    ),
    (
        "configurations",
        "configurations:\n  sentinel:\n    status: PRODUCTION\n    query: SigninLogs\n",
    ),
];

fn indented(text: &str, by: usize) -> String {
    let pad = " ".repeat(by);
    text.lines()
        .map(|line| {
            if line.is_empty() {
                "\n".to_owned()
            } else {
                format!("{pad}{line}\n")
            }
        })
        .collect()
}

/// A block of `platform` that runs `query`, as the part of an object.
fn block(platform: &str, language: &str, query: &str) -> String {
    let (keys, depth) = match platform {
        "elastic" => {
            let kind = match language {
                "esql" => "type: esql",
                "eql" => "type: eql\nlanguage: eql",
                "lucene" => "type: query\nlanguage: lucene",
                _ => "type: query\nlanguage: kuery",
            };
            (
                format!("{kind}\nscheduling:\n  interval: 5m\n  lookback: 10m\nquery: |\n"),
                2,
            )
        }
        "sentinel_one" => ("condition:\n  single_event:\n    query: |\n".to_owned(), 6),
        "sysdig" => ("condition: |\n".to_owned(), 2),
        "exabeam" => ("sequences:\n  - name: one\n    query: |\n".to_owned(), 6),
        "datadog" => ("queries:\n  - name: one\n    query: |\n".to_owned(), 6),
        "bitdefender" | "harfanglab" => ("yara:\n  signature: |\n".to_owned(), 4),
        _ => ("query: |\n".to_owned(), 2),
    };
    let body = format!(
        "enabled: true\nstatus: PRODUCTION\n{keys}{}",
        indented(query, depth)
    );
    format!("{platform}:\n{}", indented(&body, 2))
}

/// The value of the comment `key: value` at the top of `text`.
fn said<'t>(text: &'t str, key: &str) -> Option<&'t str> {
    text.lines()
        .map(|line| line.trim_start_matches(['/', '#', '`', ' ']))
        .find_map(|line| line.strip_prefix(key)?.strip_prefix(": "))
        .map(|value| value.trim_end_matches(['`', ' ']))
}

/// The rules of an example of several, each with its name and its query.
fn rules(text: &str) -> Vec<(&str, &str)> {
    text.split("// rule: ")
        .skip(1)
        .filter_map(|rule| rule.split_once('\n'))
        .collect()
}

/// The query of the example's first rule: all of it, where it names none.
fn first(text: &str) -> &str {
    rules(text).first().map_or(text, |(_, query)| query)
}

/// The top-level keys of a part of an object.
fn keys(part: &str) -> Vec<&str> {
    part.lines()
        .filter(|line| !line.starts_with([' ', '#', '-']))
        .filter_map(|line| Some(line.split_once(':')?.0))
        .collect()
}

/// The object `part` is a part of.
fn object(part: &str) -> String {
    let named = keys(part);
    let of_platform = |key: &&str| PLATFORMS.iter().any(|platform| platform.id == *key);
    let part = if named.first().is_some_and(of_platform) {
        format!("configurations:\n{}", indented(part, 2))
    } else {
        part.to_owned()
    };
    let named = keys(&part);
    if named.contains(&"metadata") {
        return part;
    }
    let mut whole = String::new();
    for (key, text) in RULE {
        if !named.contains(&key) {
            whole.push_str(text);
        }
    }
    whole + &part
}

fn write(at: &Path, path: &str, text: &str) {
    let file = at.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// What `opentide lint` says of the example on `platform`, and what `opentide
/// validate query` refuses it for: the codes of each.
fn codes(example: &Example, platform: &Platform) -> (BTreeSet<String>, BTreeSet<String>) {
    let scratch = tempfile::tempdir().unwrap();
    let at = scratch.path();
    write(
        at,
        ".opentide/configurations/lint.toml",
        said(&example.text, "lint.toml").unwrap_or_default(),
    );
    if let Some(tenant) = said(&example.text, "tenant") {
        write(
            at,
            &format!(".opentide/configurations/platforms/{}.toml", platform.id),
            &format!(
                "[platform]\nenabled = true\n\n[[tenants]]\nname = \"{tenant}\"\nstrategies = [\"RELEASE\"]\n"
            ),
        );
    }
    if let Some(declared) = said(&example.text, "declared") {
        let mut file = String::new();
        for name in declared.split(", ") {
            let _ = write!(
                file,
                "[[logsources]]\nname = \"{name}\"\ndescription = \"A log source.\"\nsystem = \"{}\"\n\n",
                platform.id
            );
        }
        write(at, ".opentide/configurations/visibility.toml", &file);
    }
    let file = match example.language.as_str() {
        language @ ("sigma" | "yaral") => {
            let file = format!("example.{language}");
            write(at, &file, &example.text);
            file
        }
        language => {
            for (n, (name, query)) in rules(&example.text).into_iter().enumerate().skip(1) {
                let other = object(&block(platform.id, language, query))
                    .replace("name: Example\n", &format!("name: {name}\n"))
                    .replace("-8003-000000000001", &format!("-8003-{:012}", n + 1));
                write(at, &format!("objects/rules/example-{n}.yaml"), &other);
            }
            let file = said(&example.text, "file").unwrap_or("objects/rules/example.yaml");
            let text = if language == "yaml" {
                object(&example.text)
            } else {
                object(&block(platform.id, language, first(&example.text)))
            };
            write(at, file, &text);
            file.to_owned()
        }
    };
    let mut found = BTreeSet::new();
    let mut errors = BTreeSet::new();
    // The whole workspace for an object: a file in a subfolder is no file that `--file` takes.
    let linted = if file.starts_with("objects/") {
        Cli::at(at).run(&["--json", "lint"])
    } else {
        Cli::at(at).run(&["--json", "lint", "--file", &file])
    };
    let checked = Cli::at(at).run(&["--json", "validate", "query", "--file", &file]);
    for finding in linted.json()["findings"].as_array().unwrap() {
        found.insert(finding["code"].as_str().unwrap().to_owned());
    }
    for finding in checked.json()["diagnostics"]
        .as_array()
        .into_iter()
        .flatten()
    {
        if finding["severity"] == "error" {
            errors.insert(finding["code"].as_str().unwrap().to_owned());
        }
    }
    (found, errors)
}

/// The platforms an example is run on: those of its page that take its
/// language, and the first for a part of an object.
fn platforms(page: &LintPage, example: &Example) -> Vec<&'static Platform> {
    let named = |platform: &&Platform| {
        page.platforms.is_empty() || page.platforms.iter().any(|id| id == platform.id)
    };
    let mut on: Vec<&Platform> = PLATFORMS.iter().filter(named).collect();
    if example.language == "yaml" {
        let part = keys(&example.text);
        if let Some(own) = PLATFORMS
            .iter()
            .find(|platform| part.first() == Some(&platform.id))
        {
            return vec![own];
        }
        on.truncate(1);
    } else if matches!(example.language.as_str(), "sigma" | "yaral") {
        on.truncate(1);
    } else {
        on.retain(|platform| {
            platform
                .offline_languages
                .contains(&example.language.as_str())
        });
    }
    on
}

/// Whether `opentide lint` loads the `lint.toml` of `example` and says that it
/// skips `code`, which only a tenant can measure.
fn skipped(code: &str, example: &Example) -> bool {
    let scratch = tempfile::tempdir().unwrap();
    let at = scratch.path();
    write(at, ".opentide/configurations/lint.toml", &example.text);
    write(
        at,
        "objects/rules/example.yaml",
        &object("sentinel:\n  enabled: true\n  status: PRODUCTION\n  query: SigninLogs\n"),
    );
    let report = Cli::at(at).run(&["--json", "lint"]).json();
    report["skipped"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| entry["codes"].as_array())
        .flatten()
        .any(|skipped| skipped == code)
}

/// What is wrong with the examples of `page`.
fn wrong(page: &LintPage) -> Vec<String> {
    let mut wrong = Vec::new();
    let mut linted = false;
    if page.finds.is_empty() || page.accepts.is_empty() {
        wrong.push(format!("{}: an example of each kind is needed", page.code));
    }
    let on_a_tenant = CATALOGUE
        .lint(&page.code)
        .is_some_and(|lint| lint.needs.iter().any(|need| need == "tenant"));
    if on_a_tenant {
        for example in page.finds.iter().chain(&page.accepts) {
            if example.language != "toml" || !skipped(&page.code, example) {
                wrong.push(format!(
                    "{}: no lint.toml that `lint` skips the code for\n{}",
                    page.code, example.text
                ));
            }
        }
        return wrong;
    }
    for (example, reported) in page
        .finds
        .iter()
        .map(|example| (example, true))
        .chain(page.accepts.iter().map(|example| (example, false)))
    {
        let on = platforms(page, example);
        if on.is_empty() {
            wrong.push(format!(
                "{}: no platform of the page takes {}",
                page.code, example.language
            ));
        }
        for platform in on {
            let (mut found, errors) = codes(example, platform);
            linted |= found.contains(&page.code);
            // Where the platform refuses the query, `validate` reports the code.
            found.extend(errors.iter().cloned());
            if found.contains(&page.code) != reported {
                wrong.push(format!(
                    "{} on {}: {} (found {found:?})\n{}",
                    page.code,
                    platform.id,
                    if reported {
                        "not reported"
                    } else {
                        "reported, and the page says it is not"
                    },
                    example.text
                ));
            }
            if !reported && !errors.is_empty() {
                wrong.push(format!(
                    "{} on {}: an example that is not reported has the errors {errors:?}\n{}",
                    page.code, platform.id, example.text
                ));
            }
        }
    }
    let error = CATALOGUE
        .lint(&page.code)
        .is_some_and(|lint| lint.level == Level::Error);
    if !linted && !error {
        wrong.push(format!(
            "{}: `opentide lint` reports none of its examples",
            page.code
        ));
    }
    wrong
}

#[test]
fn every_example_of_every_page_does_what_the_page_says() {
    let wrong: Vec<String> = on_disk().par_iter().flat_map(wrong).collect();
    assert!(
        wrong.is_empty(),
        "{} wrong:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

#[test]
fn a_lint_has_a_page_exactly_when_this_version_reports_it() {
    let reported: BTreeSet<&str> = CATALOGUE
        .lints
        .values()
        .filter(|lint| lint.is_reported())
        .map(|lint| lint.code.as_str())
        .collect();
    let paged: BTreeSet<&str> = pages::all().iter().map(|page| page.code.as_str()).collect();
    let missing: Vec<_> = reported.difference(&paged).collect();
    let early: Vec<_> = paged.difference(&reported).collect();
    assert!(missing.is_empty(), "no page: {missing:?}");
    assert!(early.is_empty(), "a page and no lint: {early:?}");
}
