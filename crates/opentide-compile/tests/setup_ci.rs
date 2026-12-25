//! `setup ci`'s pipelines against the recorded ones (UC-3.2c, #916): each case of
//! `tests/ci/` (recorded from opentide 0.23.0 by `tests/ci/record.py`) is
//! rendered from its inputs and compared with the recorded file: first as
//! the YAML data it holds (the jobs, steps, commands and triggers), then as
//! text, line for line. The recorded GitLab pipeline was written with PyYAML's
//! dumper; the template writes the same layout, quoting a value only where
//! YAML would read it as something else. The recorder is retired (#1142): a
//! deliberate change to a pipeline updates its `.yml` here in the same
//! change (`OPENTIDE_CI_RENDERED=<dir>` writes what the templates render),
//! as the tenants' own credential variables did (#1655).

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a broken case is a failure"
)]

use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_compile::Json;
use opentide_compile::ci::{Options, Provider, render, render_cleanup};

fn cases() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ci");
    let mut found: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "toml"))
        .collect();
    found.sort();
    found
}

fn options(inputs: &toml::Table) -> Options {
    let text = |key: &str| inputs[key].as_str().unwrap().to_owned();
    let flag = |key: &str| inputs[key].as_bool().unwrap();
    let list = |value: &toml::Value| -> Vec<String> {
        value
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item.as_str().unwrap().to_owned())
            .collect()
    };
    let credentials: IndexMap<String, Vec<String>> = inputs["credentials"]
        .as_table()
        .unwrap()
        .iter()
        .map(|(platform, names)| (platform.clone(), list(names)))
        .collect();
    Options {
        provider: Provider::from_name(&text("ci")).unwrap(),
        platforms: list(&inputs["platforms"]),
        staging: flag("staging"),
        inflight: flag("inflight"),
        sharing: flag("sharing"),
        lint_changed: flag("lint_changed"),
        explorer_pages: flag("explorer_pages"),
        python_version: text("python_version"),
        opentide_version: text("opentide_version"),
        default_branch: text("default_branch"),
        docs_output: "docs".into(),
        rules_folder: text("rules_folder"),
        credentials,
        sharing_credentials: Vec::new(),
        variable_groups: inputs.get("variable_groups").map(list).unwrap_or_default(),
        app_token: inputs
            .get("app_token")
            .is_some_and(|value| value.as_bool().unwrap()),
        prune: !inputs
            .get("no_prune")
            .is_some_and(|value| value.as_bool().unwrap()),
        drift: inputs
            .get("drift")
            .is_some_and(|value| value.as_bool().unwrap()),
        drift_options: opentide_compile::ci::DriftOptions::default(),
        exclusions: false,
        exclusions_options: opentide_compile::ci::ExclusionsOptions::default(),
        // On, as for a new pipeline, with no platform that can backtest: the
        // recorded pipelines are today's, byte for byte (#3662).
        backtest: true,
        backtest_platforms: Vec::new(),
        backtest_credentials: IndexMap::new(),
        shared_tenants: inputs.get("shared_tenants").map(list).unwrap_or_default(),
        user_region: None,
    }
}

/// The first line the two texts differ on.
fn first_difference(recorded: &str, rendered: &str) -> Option<String> {
    let (a, b): (Vec<&str>, Vec<&str>) = (recorded.lines().collect(), rendered.lines().collect());
    for index in 0..a.len().max(b.len()) {
        let (left, right) = (a.get(index), b.get(index));
        if left != right {
            return Some(format!(
                "line {}:\n  recorded: {left:?}\n  rust:   {right:?}",
                index + 1
            ));
        }
    }
    (recorded != rendered).then(|| "line endings differ".to_owned())
}

fn data(text: &str) -> Option<Json> {
    let document = opentide_schema::node::load(text).ok()?;
    document.root_node().map(Json::from_node)
}

#[test]
fn pipelines_match_the_recording() {
    let mut problems = Vec::new();
    let found = cases();
    assert!(found.len() >= 12, "only {} cases", found.len());
    for case in found {
        let name = case.file_stem().unwrap().to_string_lossy().into_owned();
        let inputs: toml::Table = std::fs::read_to_string(&case).unwrap().parse().unwrap();
        let options = options(&inputs);
        assert_eq!(options.provider.path(), inputs["path"].as_str().unwrap());
        let recorded = std::fs::read_to_string(case.with_extension("yml")).unwrap();
        let rendered = match render(&options) {
            Ok(rendered) => rendered,
            Err(error) => {
                problems.push(format!("{name}: {error}"));
                continue;
            }
        };
        // A file the user commits: LF on every OS, as it was recorded.
        if rendered.contains('\r') || recorded.contains('\r') {
            problems.push(format!(
                "{name}: CR in the {} pipeline",
                if rendered.contains('\r') {
                    "rendered"
                } else {
                    "recorded"
                }
            ));
            continue;
        }
        if let Some(dir) = std::env::var_os("OPENTIDE_CI_RENDERED") {
            std::fs::write(Path::new(&dir).join(format!("{name}.yml")), &rendered).unwrap();
        }
        let same_data = data(&rendered).is_some() && data(&recorded) == data(&rendered);
        if !same_data {
            problems.push(format!(
                "{name}: the pipeline holds other data\n{}",
                first_difference(&recorded, &rendered).unwrap_or_default()
            ));
        } else if let Some(difference) = first_difference(&recorded, &rendered) {
            problems.push(format!("{name}: {difference}"));
        }
        // The staging cleanup's own file (GitHub, Azure), recorded beside
        // the pipeline as `<case>.cleanup.yml`; none for GitLab or without
        // the staging job.
        let cleanup = case.with_extension("cleanup.yml");
        let recorded = std::fs::read_to_string(&cleanup).ok();
        let rendered = render_cleanup(&options).unwrap().map(|(_, text)| text);
        if let (Some(dir), Some(rendered)) = (std::env::var_os("OPENTIDE_CI_RENDERED"), &rendered) {
            std::fs::write(
                Path::new(&dir).join(format!("{name}.cleanup.yml")),
                rendered,
            )
            .unwrap();
        }
        match (recorded, rendered) {
            (None, None) => {}
            (Some(recorded), Some(rendered)) => {
                if let Some(difference) = first_difference(&recorded, &rendered) {
                    problems.push(format!("{name} (cleanup): {difference}"));
                }
            }
            (recorded, rendered) => problems.push(format!(
                "{name}: a cleanup file is {} but {}",
                if recorded.is_some() {
                    "recorded"
                } else {
                    "not recorded"
                },
                if rendered.is_some() {
                    "rendered"
                } else {
                    "not rendered"
                }
            )),
        }
    }
    assert!(problems.is_empty(), "{}", problems.join("\n\n"));
}

/// The major of each `actions/<name>` this repository's own workflows pin
/// (`uses: actions/<name>@<sha> # v7.0.1` or `@v7`), the newest of each.
fn repository_action_majors() -> IndexMap<String, u32> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.github/workflows");
    let mut majors: IndexMap<String, u32> = IndexMap::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        if !path
            .extension()
            .is_some_and(|ext| ext == "yml" || ext == "yaml")
        {
            continue;
        }
        for line in std::fs::read_to_string(&path).unwrap().lines() {
            let Some((_, uses)) = line.split_once("uses: actions/") else {
                continue;
            };
            let (action, rest) = uses.split_once('@').unwrap();
            let (reference, comment) = rest.split_once('#').unwrap_or((rest, ""));
            let version = [reference, comment]
                .iter()
                .find_map(|text| text.trim().strip_prefix('v'));
            let major = version
                .and_then(|text| text.split(|c: char| !c.is_ascii_digit()).next())
                .and_then(|digits| digits.parse::<u32>().ok());
            if let Some(major) = major {
                let newest = majors.entry(action.to_owned()).or_insert(major);
                *newest = (*newest).max(major);
            }
        }
    }
    majors
}

/// Majors the generated workflow must pin at least, for actions this
/// repository's own workflows do not use: both still ran on Node 20 before.
const FIXED_MINIMUMS: [(&str, u32); 2] = [("upload-pages-artifact", 5), ("deploy-pages", 5)];

/// The generated GitHub workflow pins no `actions/*` major older than the one
/// this repository's own workflows pin for the same action, nor older than
/// [`FIXED_MINIMUMS`], so a generated pipeline does not run on a runtime
/// GitHub is retiring (Node 20).
#[test]
fn generated_actions_are_not_older_than_the_repositorys_own() {
    let mut minimums = repository_action_majors();
    for (action, major) in FIXED_MINIMUMS {
        let entry = minimums.entry(action.to_owned()).or_insert(major);
        *entry = (*entry).max(major);
    }
    let inputs: toml::Table = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/ci/github-default.toml"),
    )
    .unwrap()
    .parse()
    .unwrap();
    let mut options = options(&inputs);
    options.explorer_pages = true;
    let written = render(&options).unwrap();
    let mut seen = 0;
    let mut stale = Vec::new();
    for line in written.lines() {
        let Some((_, uses)) = line.split_once("uses: actions/") else {
            continue;
        };
        let Some((action, version)) = uses.trim().split_once('@') else {
            continue;
        };
        let Some(newest) = minimums.get(action) else {
            continue;
        };
        let Ok(major) = version.trim_start_matches('v').parse::<u32>() else {
            continue;
        };
        seen += 1;
        if major < *newest {
            stale.push(format!("actions/{action}@v{major} (needs v{newest})"));
        }
    }
    assert!(
        stale.is_empty(),
        "the generated workflow pins older actions than this repository does: {}.\n\
         Bump them in crates/opentide-compile/src/ci/templates/github.yml.j2, regenerate \
         crates/opentide-compile/tests/ci/*.yml (OPENTIDE_CI_RENDERED=<dir> cargo test -p \
         opentide-compile --test setup_ci, then copy the files) and review the CLI snapshots \
         (INSTA_UPDATE=always cargo test -p opentide-cli --test cli_snapshots).",
        stale.join(", ")
    );
    assert!(seen >= 5, "only {seen} actions compared:\n{written}");
}

/// Every `opentide deploy` line a generated pipeline runs, outside the
/// user-owned region (whose lines are the user's own, kept as written).
fn generated_deploy_lines(rendered: &str) -> Vec<String> {
    let mut inside = false;
    let mut lines = Vec::new();
    for line in rendered.lines() {
        if line.contains(opentide_compile::ci::USER_BEGIN) {
            inside = true;
        } else if line.contains(opentide_compile::ci::USER_END) {
            inside = false;
        } else if !inside && let Some(at) = line.find("opentide deploy ") {
            lines.push(line[at..].trim_end().to_owned());
        }
    }
    lines
}

/// The production job retires the rules whose file the push deleted (#1713):
/// its RELEASE preview and deploy pass `--prune`, and no other deploy line
/// does (`--prune` without RELEASE is a usage error), on every provider and
/// every variant `setup ci` writes: staging on or off, `--app-token`,
/// variable groups, a user-owned region holding a deploy of the user's own.
#[test]
fn only_the_release_deploys_prune() {
    for case in cases() {
        let name = case.file_stem().unwrap().to_string_lossy().into_owned();
        let inputs: toml::Table = std::fs::read_to_string(&case).unwrap().parse().unwrap();
        let mut options = options(&inputs);
        for region in [
            None,
            Some("  # opentide deploy --strategy PREVIEW --file r.yaml".to_owned()),
        ] {
            options.user_region.clone_from(&region);
            let rendered = render(&options).unwrap();
            let lines = generated_deploy_lines(&rendered);
            let release: Vec<&String> = lines
                .iter()
                .filter(|line| line.contains("--strategy RELEASE"))
                .collect();
            assert_eq!(
                release.len(),
                2,
                "{name}: the preview and the deploy: {lines:#?}"
            );
            for line in &lines {
                let releases = line.contains("--strategy RELEASE");
                assert_eq!(
                    line.contains("--prune"),
                    releases,
                    "{name}: `--prune` exactly on RELEASE deploys: {line}"
                );
                assert!(
                    !line.contains("--uuid") && !line.contains("--file") && !line.contains("--all"),
                    "{name}: a generated deploy reads the push's changed and deleted files: {line}"
                );
            }
            if region.is_some() {
                assert!(rendered.contains("# opentide deploy --strategy PREVIEW --file r.yaml"));
            }
        }
    }
}

/// `--no-prune` (#1713): no line of the pipeline passes `--prune`, the
/// header records the flag, and [`opentide_compile::ci::no_prune`] reads it
/// back; a pruning pipeline records nothing.
#[test]
fn no_prune_writes_no_prune_and_records_it() {
    for case in cases() {
        let name = case.file_stem().unwrap().to_string_lossy().into_owned();
        let inputs: toml::Table = std::fs::read_to_string(&case).unwrap().parse().unwrap();
        let mut options = options(&inputs);
        let pruning = render(&options).unwrap();
        assert!(!opentide_compile::ci::no_prune(&pruning), "{name}");
        options.prune = false;
        let warning = render(&options).unwrap();
        assert!(!warning.contains("--prune "), "{name}: {warning}");
        assert!(!warning.contains("--prune\n"), "{name}: {warning}");
        assert!(opentide_compile::ci::no_prune(&warning), "{name}");
        assert!(
            warning.lines().next().unwrap().ends_with(" --no-prune`"),
            "{name}"
        );
        let lines = generated_deploy_lines(&warning);
        assert_eq!(
            lines
                .iter()
                .filter(|line| line.contains("--strategy RELEASE"))
                .count(),
            2,
            "{name}"
        );
    }
}

/// The inflight record folders the fold edits and the staging job publishes.
const RECORD_FOLDERS: [&str; 3] = [
    ".opentide/inflight/deployment",
    ".opentide/inflight/sysdig-falco",
    ".opentide/inflight/splunk-macros",
];

/// Every folder of deployment state the production write-back must publish
/// (deployment-state 1.16, 1.19 and 1.37): the shards, the Sysdig Falco
/// definitions' state, the Splunk search macros' state and the applied
/// exclusions.
const STATE_FOLDERS: [&str; 4] = [
    ".opentide/states/deployment",
    ".opentide/states/sysdig-falco",
    ".opentide/states/splunk-macros",
    ".opentide/states/exclusions",
];

/// Each pipeline with a production write-back overlays, stages and, on a
/// terminal failure, prints every state folder and every inflight record
/// folder: a folder left out would lose what the deploy recorded in it
/// (#3554), or what the fold changed in a record (#4444).
#[test]
fn the_production_write_back_covers_every_state_folder() {
    let listed = STATE_FOLDERS.join(" ");
    let full = format!("{listed} {}", RECORD_FOLDERS.join(" "));
    let mut checked = 0;
    for case in cases() {
        let name = case.file_stem().unwrap().to_string_lossy().into_owned();
        let inputs: toml::Table = std::fs::read_to_string(&case).unwrap().parse().unwrap();
        let rendered = render(&options(&inputs)).unwrap();
        if !rendered.contains("ci: record production deployment") {
            continue;
        }
        checked += 1;
        for line in [
            format!("for state_dir in {full}; do"),
            format!("if git diff --cached --quiet -- {full}; then"),
            format!("git --no-pager diff \"$state_commit^\" \"$state_commit\" -- {full} >&2"),
        ] {
            assert!(rendered.contains(&line), "{name}: no `{line}`");
        }
        // No line names some of the folders and not the others.
        for text_line in rendered.lines() {
            let named = STATE_FOLDERS
                .iter()
                .filter(|folder| text_line.contains(**folder))
                .count();
            assert!(
                named <= 1 || text_line.contains(&listed),
                "{name}: {text_line}"
            );
        }
    }
    assert!(checked >= 12, "only {checked} pipelines write back");
}
