//! The Falco definitions family (`falco::1.0`, #3493) on the command line:
//! the template `opentide new falco` writes, the filename convention
//! `lint` holds its files to, and `--type falco` in shell completion.

#![expect(
    clippy::unwrap_used,
    reason = "a test: a folder or a run that fails is a failure"
)]

#[path = "common/isolate.rs"]
mod isolate;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

/// `opentide <args>` in `cwd`, as a person's shell runs it.
fn run(cwd: &Path, args: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_opentide-cli"));
    command.args(args).current_dir(cwd);
    for (name, _) in std::env::vars_os() {
        if name.to_string_lossy().starts_with("OPENTIDE_") {
            command.env_remove(name);
        }
    }
    for name in ["CI", "GITHUB_ACTIONS", "TF_BUILD", "CLAUDECODE", "AI_AGENT"] {
        command.env_remove(name);
    }
    isolate::command(&mut command);
    command.output().unwrap()
}

fn json(cwd: &Path, args: &[&str]) -> (Option<i32>, Value) {
    let output = run(cwd, &[&["--json"][..], args].concat());
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let document = serde_json::from_str(text.trim()).unwrap_or_else(|error| {
        panic!(
            "{error}: {text} {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (output.status.code(), document)
}

/// A workspace `opentide setup` made, with no object yet.
fn workspace() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = dunce::canonicalize(dir.path()).unwrap();
    let ws = root.join("ws");
    let (code, document) = json(
        &root,
        &[
            "setup",
            "--yes",
            "--name",
            "Baseline",
            "--platform",
            "sentinel",
            "--path",
            ws.to_str().unwrap(),
        ],
    );
    assert_eq!(code, Some(0), "{document}");
    // The templates and schemas the editor and `new` read.
    let (code, document) = json(&ws, &["generate"]);
    assert_eq!(code, Some(0), "{document}");
    (dir, ws)
}

fn definitions(ws: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(ws.join("objects/falco-definitions"))
        .map(|entries| {
            entries
                .flatten()
                .map(|entry| entry.file_name().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    names.sort();
    names
}

/// The template's `items`: a commented example of a string and of a number,
/// where it once held the generator's `#- 3` for any list.
#[test]
fn the_template_shows_a_string_and_a_number_item() {
    let (_dir, ws) = workspace();
    let template =
        std::fs::read_to_string(ws.join(".opentide/templates/falco.1.0.template.yaml")).unwrap();
    assert!(
        template.contains("  #items:\n    #- gitlab-runner\n    #- 8080\n"),
        "{template}"
    );
    assert!(!template.contains("#- 3"), "{template}");

    // The object `new` writes carries the example, and is valid once the
    // list is chosen: `items` uncommented, the example's two items kept.
    let (code, document) = json(&ws, &["new", "falco", "--name", "CI runners"]);
    assert_eq!(code, Some(0), "{document}");
    assert_eq!(definitions(&ws), ["ci-runners.yaml"]);
    let path = ws.join("objects/falco-definitions/ci-runners.yaml");
    let written = std::fs::read_to_string(&path).unwrap();
    assert!(
        written.contains("    #- gitlab-runner\n    #- 8080\n"),
        "{written}"
    );
    let chosen = written
        .replace("  #list: \n", "  list: ci_runners\n")
        .replace(
            "    status: ...  # opentide:placeholder\n",
            "    status: STAGING\n",
        )
        .replace(
            "  #items:\n    #- gitlab-runner\n    #- 8080\n",
            "  items:\n    - gitlab-runner\n    - 8080\n",
        );
    assert_ne!(chosen, written, "{written}");
    std::fs::write(&path, chosen).unwrap();
    let (code, document) = json(&ws, &["validate", "--type", "falco", "--check", "schema"]);
    assert_eq!(code, Some(0), "{document}");
    // `lint` reads it too: the placeholder `description` left is its finding,
    // and the stem `new` wrote meets the convention.
    let (_, document) = json(&ws, &["lint"]);
    let found: Vec<(&str, &str)> = document["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|finding| {
            (
                finding["code"].as_str().unwrap(),
                finding["path"].as_str().unwrap(),
            )
        })
        .collect();
    assert!(
        found.contains(&("placeholder", "objects/falco-definitions/ci-runners.yaml")),
        "{found:?}"
    );
    assert!(
        found.iter().all(|(code, _)| !code.starts_with("filename")),
        "{found:?}"
    );
}

/// `lint` reads `objects/falco-definitions/` as a kind of its own:
/// `[filenames.falco-definitions]` sets the convention for it, and `new`
/// names the file by that table, not by `[filenames.rules]`.
#[test]
fn the_filename_convention_of_the_family_is_its_own() {
    let (_dir, ws) = workspace();
    let config = ws.join(".opentide/configurations/lint.toml");
    std::fs::create_dir_all(config.parent().unwrap()).unwrap();
    std::fs::write(
        &config,
        "[filenames.falco-definitions]\nstyle = \"name\"\n\n[filenames.rules]\nstyle = \"none\"\n",
    )
    .unwrap();
    let (code, document) = json(&ws, &["new", "falco", "--name", "CI runners"]);
    assert_eq!(code, Some(0), "{document}");
    assert_eq!(definitions(&ws), ["CI runners.yaml"]);
    let (code, document) = json(
        &ws,
        &[
            "lint",
            "--check",
            "filenames",
            "--file",
            "objects/falco-definitions/CI runners.yaml",
        ],
    );
    assert_eq!(code, Some(0), "{document}");

    // A pattern for the family reaches its files, and only them.
    std::fs::write(
        &config,
        "[filenames.falco-definitions]\nstyle = \"none\"\npattern = '^falco-.+$'\n",
    )
    .unwrap();
    let (_, document) = json(
        &ws,
        &[
            "lint",
            "--check",
            "filenames",
            "--file",
            "objects/falco-definitions/CI runners.yaml",
        ],
    );
    assert!(
        document.to_string().contains("filename_pattern"),
        "{document}"
    );

    // A kind lint does not know is still refused, and names the Falco one.
    std::fs::write(&config, "[filenames.falcos]\nstyle = \"name\"\n").unwrap();
    let output = run(&ws, &["--json", "lint"]);
    let shown = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(shown.contains("falco-definitions"), "{shown}");
}

/// What a fish Tab press offers for `words`: `value<TAB>help` per candidate.
fn complete(cwd: &Path, words: &[&str]) -> Vec<(String, String)> {
    let mut command = Command::new(env!("CARGO_BIN_EXE_opentide-cli"));
    command
        .current_dir(cwd)
        .arg("--")
        .args(words)
        .env("_OPENTIDE_COMPLETE", "fish");
    for name in [
        "OPENTIDE_REPO_ROOT",
        "OPENTIDE_TIDE_WORKSPACE",
        "OPENTIDE_DATA_ROOT",
        "_CLAP_COMPLETE_INDEX",
        "_CLAP_IFS",
    ] {
        command.env_remove(name);
    }
    isolate::command(&mut command);
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .map(|line| {
            let (value, help) = line.split_once('\t').unwrap_or((line, ""));
            (value.to_owned(), help.to_owned())
        })
        .collect()
}

/// `validate --type` offers the Falco definitions, with their folder, and the
/// UUIDs and files of the family; the commands that do not take them do not.
#[test]
fn completion_offers_the_falco_family_to_validate() {
    let (_dir, ws) = workspace();
    let (code, document) = json(&ws, &["new", "falco", "--name", "CI runners"]);
    assert_eq!(code, Some(0), "{document}");

    let all = complete(&ws, &["opentide", "validate", "--type", ""]);
    assert!(
        all.contains(&("falco".to_owned(), "objects/falco-definitions/".to_owned())),
        "{all:?}"
    );
    let prefixed = complete(&ws, &["opentide", "validate", "--type", "fa"]);
    assert_eq!(prefixed.len(), 1, "{prefixed:?}");

    let files = complete(
        &ws,
        &[
            "opentide",
            "validate",
            "--type",
            "falco",
            "--file",
            "objects/falco",
        ],
    );
    assert_eq!(files.len(), 1, "{files:?}");
    assert_eq!(files[0].0, "objects/falco-definitions/ci-runners.yaml");

    // `share` takes no Falco definition.
    let share = complete(&ws, &["opentide", "share", "push", "--type", ""]);
    assert!(share.iter().all(|(value, _)| value != "falco"), "{share:?}");
    assert!(!share.is_empty());
}
