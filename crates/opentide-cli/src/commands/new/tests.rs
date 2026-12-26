use super::*;
use crate::commands::result::ExitCode;

#[test]
fn a_uuid_is_the_canonical_hex_form() {
    assert!(is_uuid("00000000-0000-4000-8000-000000000000"));
    assert!(is_uuid("ABCDEF00-0000-4000-8000-000000000000"));
    assert!(!is_uuid("00000000-0000-4000-8000-00000000000"));
    assert!(!is_uuid("0000000g-0000-4000-8000-000000000000"));
    assert!(!is_uuid("not-a-uuid"));
}

#[test]
fn a_taken_stem_gets_the_uuid_prefix() {
    let dir = tempfile::tempdir().unwrap();
    let uuid = "1234abcd-0000-4000-8000-000000000000";
    let first = target_path(dir.path(), "Credential Dumping", uuid, None, "slug");
    assert_eq!(first, dir.path().join("credential-dumping.yaml"));
    std::fs::write(&first, "").unwrap();
    let second = target_path(dir.path(), "Credential Dumping", uuid, None, "slug");
    assert_eq!(second, dir.path().join("credential-dumping-1234abcd.yaml"));
    // `name` keeps the name, and a stem taken in another case is taken.
    std::fs::write(dir.path().join("my rule.yml"), "").unwrap();
    let named = target_path(dir.path(), "My Rule", uuid, None, "name");
    assert_eq!(named, dir.path().join("My Rule-1234abcd.yaml"));
}

/// `new rule --name CON` cannot write `con.yaml`: Windows takes it for the
/// console. Any style, any case, with or without an extension.
#[test]
fn a_windows_device_name_gets_an_underscore() {
    let dir = tempfile::tempdir().unwrap();
    let uuid = "1234abcd-0000-4000-8000-000000000000";
    for (name, slug, named) in [
        ("CON", "_con", "_CON"),
        ("PRN", "_prn", "_PRN"),
        ("AUX", "_aux", "_AUX"),
        ("nul", "_nul", "_nul"),
        ("Com1", "_com1", "_Com1"),
        ("LPT1", "_lpt1", "_LPT1"),
        ("con.txt", "con-txt", "_con.txt"),
    ] {
        assert_eq!(
            target_path(dir.path(), name, uuid, None, "slug"),
            dir.path().join(format!("{slug}.yaml")),
            "{name}"
        );
        assert_eq!(
            target_path(dir.path(), name, uuid, None, "name"),
            dir.path().join(format!("{named}.yaml")),
            "{name}"
        );
    }
}

#[test]
fn a_path_names_the_file_or_its_folder() {
    let dir = tempfile::tempdir().unwrap();
    let uuid = "1234abcd-0000-4000-8000-000000000000";
    let file = dir.path().join("x.yml");
    assert_eq!(
        target_path(dir.path(), "N", uuid, Some(&file), "slug"),
        file
    );
    let bare = dir.path().join("rule");
    assert_eq!(
        target_path(dir.path(), "N", uuid, Some(&bare), "slug"),
        dir.path().join("rule.yaml")
    );
    let folder = dir.path().join("sub");
    std::fs::create_dir(&folder).unwrap();
    assert_eq!(
        target_path(dir.path(), "N", uuid, Some(&folder), "slug"),
        folder.join("n.yaml")
    );
}

fn configuration(text: &str) -> NodeRef {
    opentide_schema::configuration::toml::parse(text).unwrap()
}

#[test]
fn a_signal_is_found_by_any_spelling_and_kept_as_the_catalogue_writes_it() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("o.yaml"),
        "metadata:\n  uuid: 0AAA\nobjective:\n  signals:\n    - {name: S, uuid: 0BBB}\n",
    )
    .unwrap();
    assert_eq!(
        signal_spellings(dir.path()),
        HashMap::from([("0bbb".to_owned(), "0BBB".to_owned())])
    );
    assert_eq!(
        catalogue_spellings(dir.path()),
        HashMap::from([("0aaa".to_owned(), "0AAA".to_owned())])
    );
}

/// RFC 0011: a UUID is never trimmed, so an object that writes blanks around its UUID is that
/// text, which no `--objective` or `--threat` (a UUID, checked as typed) names.
#[test]
fn a_catalogue_uuid_with_blanks_around_it_is_kept_as_written() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("o.yaml"),
        "metadata:\n  uuid: ' 0AAA '\nobjective:\n  signals:\n    - {name: S, uuid: \" 0BBB\"}\n",
    )
    .unwrap();
    assert_eq!(
        signal_spellings(dir.path()),
        HashMap::from([(" 0bbb".to_owned(), " 0BBB".to_owned())])
    );
    assert_eq!(
        catalogue_spellings(dir.path()),
        HashMap::from([(" 0aaa ".to_owned(), " 0AAA ".to_owned())])
    );
}

/// RFC 0011: only the letters of ASCII fold, so `X-\u{c9}` and `x-\u{e9}` are two UUIDs of a
/// catalogue and each is kept as it is written; a reference finds the one it spells.
#[test]
fn catalogue_uuids_that_differ_beyond_ascii_are_two_spellings() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("a.yaml"),
        "metadata:\n  uuid: X-\u{c9}\nobjective:\n  signals:\n    - {name: S, uuid: S-\u{c9}}\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("b.yaml"),
        "metadata:\n  uuid: x-\u{e9}\nobjective:\n  signals:\n    - {name: S, uuid: s-\u{e9}}\n",
    )
    .unwrap();
    assert_eq!(
        catalogue_spellings(dir.path()),
        HashMap::from([
            ("x-\u{c9}".to_owned(), "X-\u{c9}".to_owned()),
            ("x-\u{e9}".to_owned(), "x-\u{e9}".to_owned()),
        ])
    );
    assert_eq!(
        signal_spellings(dir.path()),
        HashMap::from([
            ("s-\u{c9}".to_owned(), "S-\u{c9}".to_owned()),
            ("s-\u{e9}".to_owned(), "s-\u{e9}".to_owned()),
        ])
    );
}

const CONFIGURED_UUID: &str = "11111111-2222-4333-8444-555555555555";

/// `organisation.toml` as the resolved configuration holds it.
fn organisation_file(body: &str) -> NodeRef {
    configuration(&format!("[organisation]\n{body}\n"))
}

#[test]
fn the_uuids_of_a_catalogue_are_read_from_its_object_files() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("a.yaml"), "metadata:\n  uuid: X\n").unwrap();
    std::fs::write(dir.path().join("e.yaml"), "metadata: [1]\n").unwrap();
    assert_eq!(catalogue_uuids(dir.path()), HashSet::from(["x".to_owned()]));
}

/// `setup --org` keeps `{uuid, name}` in `organisation.toml`; `new` reads it
/// (#1670, smoke B17).
#[test]
fn the_configured_organisation_is_read_trimmed_and_checked() {
    let valid = organisation_file(&format!(
        "uuid = \" {CONFIGURED_UUID} \"\nname = \" Example Corp \""
    ));
    assert_eq!(
        configured_organisation(valid.node()),
        Configured::Usable(CONFIGURED_UUID.to_owned(), "Example Corp".to_owned())
    );
    assert_eq!(
        configured_organisation(configuration("x = 1\n").node()),
        Configured::Absent
    );
    // A file `new` cannot write: what is wrong with it, in `setup`'s words
    // for the same file, and what fixes it.
    let setup = "run 'opentide setup --org \"<name>\"'";
    let replace = "replace its uuid with your organisation's UUID";
    let ok = format!("uuid = \"{CONFIGURED_UUID}\"");
    let fix = format!("fix it or {setup}");
    for (body, problems, advice) in [
        ("name = \"A\"".to_owned(), "it has no uuid", fix.clone()),
        (ok.clone(), "it has no name", fix.clone()),
        (
            format!("{ok}\nname = \"  \""),
            "its name is empty",
            fix.clone(),
        ),
        (
            format!("{ok}\nname = 7"),
            "its name is not text",
            fix.clone(),
        ),
        (format!("{ok}\nnmae = \"A\""), "it has no name", fix.clone()),
        (
            "uuid = \"u1\"\nname = \"A\"".to_owned(),
            "its uuid is not a UUID",
            replace.to_owned(),
        ),
        (
            "uuid = 7\nname = \"A\"".to_owned(),
            "its uuid is not text",
            replace.to_owned(),
        ),
        (
            "uuid = \"u1\"".to_owned(),
            "its uuid is not a UUID, it has no name",
            format!("{replace}, then {setup}"),
        ),
    ] {
        assert_eq!(
            configured_organisation(organisation_file(&body).node()),
            Configured::Unusable {
                problems: problems.to_owned(),
                advice,
            },
            "{body}"
        );
    }
}

/// The organisation comes from `organisation.toml` and nothing else: with no
/// usable file there is none, and the reason says which (#1670, smoke B17).
#[test]
fn the_organisation_is_the_configured_one_and_nothing_else() {
    let configured = organisation_file(&format!(
        "uuid = \"{CONFIGURED_UUID}\"\nname = \"Example Corp\""
    ));
    let choice = organisation_for(configured.node());
    assert_eq!(
        choice.organisation,
        Some((CONFIGURED_UUID.to_owned(), "Example Corp".to_owned()))
    );
    assert_eq!(choice.left_out, "");

    let choice = organisation_for(configuration("x = 1\n").node());
    assert_eq!(choice.organisation, None);
    assert_eq!(
        choice.left_out,
        "no organisation is configured; run 'opentide setup --org \"<name>\"'"
    );

    let choice = organisation_for(organisation_file("name = \"A\"").node());
    assert_eq!(choice.organisation, None);
    assert_eq!(
        choice.left_out,
        format!(
            "{ORGANISATION_FILE} is not usable: it has no uuid; fix it or run 'opentide setup \
             --org \"<name>\"'"
        )
    );
    assert!(
        !choice.left_out.contains("catalogue"),
        "{}",
        choice.left_out
    );
    // A uuid that is there is kept by `setup --org`, so the advice is to
    // replace it by hand, not to run `setup`.
    for body in ["uuid = \"u1\"\nname = \"A\"", "uuid = 7\nname = \"A\""] {
        let choice = organisation_for(organisation_file(body).node());
        assert_eq!(choice.organisation, None);
        assert!(
            choice
                .left_out
                .ends_with("replace its uuid with your organisation's UUID"),
            "{}",
            choice.left_out
        );
        assert!(!choice.left_out.contains("setup"), "{}", choice.left_out);
        assert!(
            !choice.left_out.contains("catalogue"),
            "{}",
            choice.left_out
        );
    }
}

#[test]
fn object_files_are_in_path_order() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join("a/b")).unwrap();
    for name in ["a.yaml", "a/b/c.yml", "a/z.yaml", "a/note.txt", "b.yml"] {
        std::fs::write(dir.path().join(name), "").unwrap();
    }
    let found: Vec<PathBuf> = object_files(dir.path())
        .into_iter()
        .map(|path| path.strip_prefix(dir.path()).unwrap().to_path_buf())
        .collect();
    let expected: Vec<PathBuf> = ["a/b/c.yml", "a/z.yaml", "a.yaml", "b.yml"]
        .iter()
        .map(PathBuf::from)
        .collect();
    assert_eq!(found, expected);
}

/// A link to a folder above it is not entered: each object is read once,
/// where following the link read it again at every level until the system
/// refused the path.
#[cfg(unix)]
#[test]
fn a_link_back_up_the_catalogue_is_not_followed() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("rules")).unwrap();
    std::fs::write(
        dir.path().join("rules/r.yaml"),
        "metadata:\n  uuid: x\n  organisation:\n    uuid: u\n    name: N\n",
    )
    .unwrap();
    std::os::unix::fs::symlink(dir.path(), dir.path().join("rules/up")).unwrap();
    assert_eq!(object_files(dir.path()), [dir.path().join("rules/r.yaml")]);
    assert_eq!(catalogue_uuids(dir.path()), HashSet::from(["x".to_owned()]));
}

/// The path `new` prints and writes has no `\\?\` prefix on Windows.
#[cfg(windows)]
#[test]
fn a_resolved_path_has_no_verbatim_prefix() {
    let dir = tempfile::tempdir().unwrap();
    let resolved = dunce_canonical(dir.path());
    assert!(resolved.is_absolute());
    assert!(
        !resolved.to_string_lossy().starts_with(r"\\?\"),
        "{}",
        resolved.display()
    );
}

#[test]
fn a_resolved_path_is_absolute_and_a_missing_one_is_kept() {
    let dir = tempfile::tempdir().unwrap();
    let resolved = dunce_canonical(dir.path());
    assert!(resolved.is_absolute());
    assert_eq!(dunce_canonical(&resolved), resolved);
    let missing = dir.path().join("missing");
    assert_eq!(dunce_canonical(&missing), missing);
}

#[test]
fn the_first_inert_status_is_where_a_block_starts() {
    let config = opentide_schema::configuration::toml::parse(
        "[deployment]\nstatuses = [{name = \"LIVE\", strategy = \"RELEASE\"}, {name = \"DRAFT\", strategy = \"inert\"}, {name = \"X\", strategy = \"INERT\"}]\n",
    )
    .unwrap();
    let typed = |node: &NodeRef| {
        opentide_compile::config::Config::from_tree(&opentide_compile::Json::from_node(node.node()))
            .unwrap()
    };
    assert_eq!(inert_status(&typed(&config)), Some("DRAFT".to_owned()));
    let none = opentide_schema::configuration::toml::parse("[deployment]\n").unwrap();
    assert_eq!(inert_status(&typed(&none)), None);
}

#[test]
fn a_workspace_root_has_its_folder_or_a_catalogue() {
    let dir = tempfile::tempdir().unwrap();
    assert!(!is_workspace_root(dir.path()));
    std::fs::create_dir(dir.path().join("objects")).unwrap();
    assert!(is_workspace_root(dir.path()));
    // Only opentide's markers count: a source file in `objects/` changes
    // nothing.
    std::fs::write(dir.path().join("objects/mod.rs"), "").unwrap();
    assert!(is_workspace_root(dir.path()));
    std::fs::create_dir(dir.path().join(".opentide")).unwrap();
    assert!(is_workspace_root(dir.path()));
}

// -- the questions at a terminal (UC-6.0d) -----------------------------------

use crate::commands::setup::wizard::tests::{Reply, Script};
use std::cell::RefCell;

/// A workspace that enables Sentinel and Splunk, in a temporary folder.
fn prompted_workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    for platform in ["sentinel", "splunk"] {
        std::fs::write(
            platforms.join(format!("{platform}.toml")),
            "[platform]\nenabled = true\n",
        )
        .unwrap();
    }
    std::fs::create_dir_all(dir.path().join("objects")).unwrap();
    dir
}

/// `new <family>` in `dir`, its questions answered by `answers`, at a
/// terminal when `can_prompt`: the report and the questions asked.
fn prompted(
    dir: &Path,
    family: &str,
    platforms: &[&str],
    answers: Vec<Reply>,
    can_prompt: bool,
) -> (Report, Vec<String>) {
    let script = RefCell::new(Script::new(answers));
    let env = Env::from_pairs([("TZ", "UTC")]);
    let interrupt = crate::app::Interrupt::default();
    let report = run(
        &NewArgs {
            family: family.into(),
            name: None,
            path: None,
            platforms: platforms.iter().map(|p| (*p).to_owned()).collect(),
            objective: None,
            threats: Vec::new(),
        },
        &Context {
            repo: Some(&dir.to_string_lossy()),
            env: &env,
            cwd: dir,
            version: "9.9.9",
            can_prompt,
            prompter: Some(&script),
            interrupt: Some(&interrupt),
        },
    );
    let asked = script.into_inner().asked;
    (report, asked)
}

fn written(report: &Report, dir: &Path) -> String {
    let data = Json::object(report.outcome.data.clone());
    let Some(Json::Str(path)) = data.get("path") else {
        panic!("no path: {:?}", report.outcome);
    };
    std::fs::read_to_string(dir.join(path)).unwrap()
}

/// At a terminal a missing name is asked for.
#[test]
fn a_missing_name_is_asked_for_at_a_terminal() {
    let dir = prompted_workspace();
    let (report, asked) = prompted(
        dir.path(),
        "threat",
        &[],
        vec![Reply::Text(Some("  Served Threat  "))],
        true,
    );
    assert_eq!(asked, ["text Threat name [] Some(\"a name\")"]);
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Success,
        "{:?}",
        report.outcome
    );
    assert!(written(&report, dir.path()).contains("name: Served Threat"));
}

/// A rule without `--platform` asks which enabled platforms get a block;
/// the blocks are the ones picked, and none when none is.
#[test]
fn a_rule_asks_for_its_platform_blocks() {
    let dir = prompted_workspace();
    let (report, asked) = prompted(
        dir.path(),
        "rule",
        &[],
        vec![Reply::Text(Some("Watch")), Reply::Checkbox(Some(vec![1]))],
        true,
    );
    assert_eq!(asked[0], "text Rule name [] Some(\"a name\")");
    assert_eq!(
        asked[1],
        "checkbox Platform blocks [\"Microsoft Sentinel\", \"Splunk Enterprise Security\"] [] required=false"
    );
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Success,
        "{:?}",
        report.outcome
    );
    let text = written(&report, dir.path());
    assert!(text.contains("  splunk:"), "{text}");
    assert!(!text.contains("  sentinel:"), "{text}");
    // `--platform` given: nothing asked.
    let (_, asked) = prompted(
        dir.path(),
        "rule",
        &["sentinel"],
        vec![Reply::Text(Some("Other"))],
        true,
    );
    assert_eq!(asked, ["text Rule name [] Some(\"a name\")"]);
}

/// The name question refuses an empty answer (`required`); one that gets
/// through anyway is an invalid name, not a missing one (#1670); Ctrl-C
/// stops the run; and nobody is asked anything away from a terminal.
#[test]
fn an_unanswered_question_stops_the_run() {
    let dir = prompted_workspace();
    let (report, _) = prompted(
        dir.path(),
        "objective",
        &[],
        vec![Reply::Text(Some("  "))],
        true,
    );
    let failure = report.outcome.failure.unwrap();
    assert_eq!(failure.code, code::USAGE_INVALID_VALUE);
    assert_eq!(failure.message, "The name cannot be empty");
    assert_eq!(failure.argument.as_deref(), Some("--name"));
    let (report, _) = prompted(dir.path(), "threat", &[], vec![Reply::CtrlC], true);
    assert_eq!(report.outcome.exit_code, ExitCode::Interrupted);
    let (report, _) = prompted(
        dir.path(),
        "rule",
        &[],
        vec![Reply::Text(Some("Watch")), Reply::CtrlC],
        true,
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Interrupted);
    assert!(
        !dir.path().join("objects/rules").exists()
            || std::fs::read_dir(dir.path().join("objects/rules"))
                .unwrap()
                .next()
                .is_none(),
        "nothing is written"
    );
    let (report, asked) = prompted(dir.path(), "threat", &[], Vec::new(), false);
    assert!(asked.is_empty());
    assert_eq!(report.outcome.failure.unwrap().code, USAGE_NEEDS_INPUT);
}

/// A rule with a block for every platform passes `validate`'s `schema` check: the pre-RC smoke
/// run found `--platform google_secops` writing a file `validate` could not parse (#1617), and
/// `--platform harfanglab` wrote a log source with neither `category` nor `service` (#4353).
#[test]
fn a_rule_with_every_platform_block_is_valid() {
    let dir = prompted_workspace();
    let every: Vec<&str> = opentide_schema::platforms::PLATFORMS
        .iter()
        .map(|platform| platform.id)
        .collect();
    let (report, _) = prompted(
        dir.path(),
        "rule",
        &every,
        vec![Reply::Text(Some("Every Platform"))],
        true,
    );
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Success,
        "{:?}",
        report.outcome
    );
    let text = written(&report, dir.path());
    for platform in &every {
        assert!(
            text.contains(&format!("\n  {platform}:\n")),
            "{platform}: {text}"
        );
    }
    let env = Env::from_pairs([("TZ", "UTC")]);
    let (_, root) =
        crate::commands::placement(Some(&dir.path().to_string_lossy()), &env, dir.path());
    let workspace = crate::commands::open_for("validate", root)
        .unwrap_or_else(|report| panic!("{:?}", report.outcome));
    let validation = workspace.validate(&opentide_workspace::validate::Options {
        check: Some(opentide_workspace::validate::Check::Schema),
        ..Default::default()
    });
    assert_eq!(validation.summary.objects, 1);
    assert_eq!(validation.summary.errors, 0, "{validation:?}\n{text}");
}

// -- what stops a run ----------------------------------------------------------

/// The options of `new <family> --name Watch`.
fn watch(family: &str) -> NewArgs {
    NewArgs {
        family: family.into(),
        name: Some("Watch".into()),
        path: None,
        platforms: Vec::new(),
        objective: None,
        threats: Vec::new(),
    }
}

/// Writes `template` and an empty schema as `family`'s latest, so a run has
/// nothing to generate.
fn stub(dir: &Path, family: &str, template: &str) {
    let id = identifiers_for_families(&[family]).pop().unwrap();
    for (folder, name, text) in [
        ("templates", template_artifact_name(&id), template),
        ("schemas", schema_artifact_name(&id), "{}"),
    ] {
        let folder = dir.join(".opentide").join(folder);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join(name), text).unwrap();
    }
}

/// [`prompted_workspace`] with a stub template for each family.
fn stubbed_workspace() -> tempfile::TempDir {
    let dir = prompted_workspace();
    for family in ["threat", "objective"] {
        stub(dir.path(), family, "name: \n");
    }
    stub(
        dir.path(),
        "rule",
        "name: \nconfigurations:\n  sentinel:\n    enabled: \n    status: \n",
    );
    dir
}

/// Leaves `family`'s template for the run to generate, so that the run has a
/// step to list.
fn remove_template(dir: &Path, family: &str) {
    let id = identifiers_for_families(&[family]).pop().unwrap();
    let templates = dir.join(".opentide/templates");
    std::fs::remove_file(templates.join(template_artifact_name(&id))).unwrap();
}

/// `new` with these options and environment in `cwd`, asking nothing.
fn unprompted(args: &NewArgs, repo: Option<&str>, pairs: &[(&str, &str)], cwd: &Path) -> Report {
    let env = Env::from_pairs(pairs.iter().copied().chain([("TZ", "UTC")]));
    run(
        args,
        &Context {
            repo,
            env: &env,
            cwd,
            version: "9.9.9",
            can_prompt: false,
            prompter: None,
            interrupt: None,
        },
    )
}

/// `new` with these options, run in `dir`.
fn in_dir(args: &NewArgs, dir: &Path) -> Report {
    unprompted(args, Some(&dir.to_string_lossy()), &[], dir)
}

/// The failure's code, argument and message, and the exit code.
fn refused(report: &Report) -> (ExitCode, &str, Option<&str>, &str) {
    let Some(failure) = report.outcome.failure.as_ref() else {
        panic!("not refused: {:?}", report.outcome);
    };
    (
        report.outcome.exit_code,
        &failure.code,
        failure.argument.as_deref(),
        &failure.message,
    )
}

/// The warnings of a run that succeeded, but for the metadata it left out.
fn warnings_of(report: &Report) -> Vec<String> {
    assert_eq!(
        report.outcome.exit_code,
        ExitCode::Success,
        "{:?}",
        report.outcome
    );
    let other = |warning: &&String| !warning.starts_with("metadata.");
    report.warnings.iter().filter(other).cloned().collect()
}

/// A terminal that cannot be read or written.
struct NoTerminal;

impl Prompter for NoTerminal {
    fn text(&mut self, _: &str, _: &str, _: Option<&str>) -> Result<String, Stop> {
        Err(Stop::Failed("the terminal is gone".into()))
    }
    fn confirm(&mut self, _: &str, default: bool) -> Result<bool, Stop> {
        Ok(default)
    }
    fn select(&mut self, _: &str, _: &[&str], default: usize) -> Result<usize, Stop> {
        Ok(default)
    }
    fn checkbox(&mut self, _: &str, _: &[&str], _: &[usize], _: bool) -> Result<Vec<usize>, Stop> {
        Ok(Vec::new())
    }
}

#[test]
fn a_question_that_cannot_be_asked_fails_the_run_with_why() {
    let dir = prompted_workspace();
    let env = Env::from_pairs([("TZ", "UTC")]);
    let prompter = RefCell::new(NoTerminal);
    let report = run(
        &NewArgs {
            name: None,
            ..watch("threat")
        },
        &Context {
            repo: Some(&dir.path().to_string_lossy()),
            env: &env,
            cwd: dir.path(),
            version: "9.9.9",
            can_prompt: true,
            prompter: Some(&prompter),
            interrupt: None,
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(report.outcome.message, "the terminal is gone");
}

#[test]
fn a_reference_that_is_not_a_uuid_is_refused_by_its_option() {
    let dir = stubbed_workspace();
    let rule = NewArgs {
        objective: Some("abc".into()),
        ..watch("rule")
    };
    assert_eq!(
        refused(&in_dir(&rule, dir.path())),
        (
            ExitCode::Usage,
            code::USAGE_INVALID_VALUE,
            Some("--objective"),
            "--objective takes a UUID, got \"abc\""
        )
    );
    let objective = NewArgs {
        threats: vec!["T1059".into()],
        ..watch("objective")
    };
    assert_eq!(
        refused(&in_dir(&objective, dir.path())),
        (
            ExitCode::Usage,
            code::USAGE_INVALID_VALUE,
            Some("--threat"),
            "--threat takes a UUID, got \"T1059\""
        )
    );
}

/// A block can only start switched off where no status is one that deploys nothing.
#[test]
fn a_rule_without_an_inert_status_is_written_disabled_and_said_so() {
    let dir = stubbed_workspace();
    std::fs::write(
        dir.path().join(".opentide/configurations/deployment.toml"),
        "[[statuses]]\nname = \"LIVE\"\nstrategy = \"RELEASE\"\n",
    )
    .unwrap();
    let rule = NewArgs {
        platforms: vec!["sentinel".into()],
        ..watch("rule")
    };
    let report = in_dir(&rule, dir.path());
    assert_eq!(
        warnings_of(&report),
        [
            "No deployment status has strategy INERT, so the new platform blocks are disabled \
             (enabled: false) and their status is a placeholder"
        ]
    );
    let text = written(&report, dir.path());
    assert!(text.contains("  sentinel:\n    enabled: false\n"), "{text}");
    // Without a block there is nothing to switch off.
    let other = NewArgs {
        name: Some("Other".into()),
        ..watch("rule")
    };
    assert!(warnings_of(&in_dir(&other, dir.path())).is_empty());
}

#[test]
fn a_relative_repository_is_read_from_the_working_directory() {
    let dir = stubbed_workspace();
    let above = dir.path().parent().unwrap();
    let name = dir.path().file_name().unwrap().to_string_lossy();
    let report = unprompted(&watch("threat"), Some(&name), &[], above);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert!(dir.path().join("objects/threats/watch.yaml").is_file());
}

#[test]
fn an_existing_file_is_never_overwritten_and_the_option_that_named_it_is_said() {
    let dir = stubbed_workspace();
    remove_template(dir.path(), "threat");
    let kept = dir.path().join("kept.yaml");
    std::fs::write(&kept, "mine\n").unwrap();
    let named = NewArgs {
        path: Some(kept.to_string_lossy().into_owned()),
        ..watch("threat")
    };
    let report = in_dir(&named, dir.path());
    assert_eq!(
        refused(&report),
        (
            ExitCode::Failure,
            PATH_EXISTS,
            Some("--path"),
            "kept.yaml already exists; new never overwrites a file"
        )
    );
    assert!(!report.steps.is_empty());
    // A file that appears after that check, as one of another run would.
    let env = Env::from_pairs([("TZ", "UTC")]);
    let cx = Context {
        repo: None,
        env: &env,
        cwd: dir.path(),
        version: "9.9.9",
        can_prompt: false,
        prompter: None,
        interrupt: None,
    };
    let report = write_object(
        "new threat",
        &kept,
        "theirs\n",
        &cx,
        dir.path(),
        &watch("threat"),
    )
    .unwrap_err();
    assert_eq!(
        refused(&report),
        (
            ExitCode::Failure,
            PATH_EXISTS,
            Some("--name"),
            "kept.yaml already exists; new never overwrites a file"
        )
    );
    assert_eq!(std::fs::read_to_string(&kept).unwrap(), "mine\n");
}

// The reasons are Unix's words.
#[cfg(unix)]
#[test]
fn a_file_that_cannot_be_written_is_named_with_why() {
    let dir = stubbed_workspace();
    // The temp folder may be a link; the message names the path from the real one.
    let root = &dunce::canonicalize(dir.path()).unwrap();
    std::fs::write(root.join("plain"), "").unwrap();
    let long = format!("{}.yaml", "a".repeat(300));
    for (path, why) in [
        // Its folder cannot be made.
        ("plain/sub/x.yaml", "Not a directory"),
        // The file cannot be opened.
        (long.as_str(), "File name too long"),
    ] {
        let args = NewArgs {
            path: Some(root.join(path).to_string_lossy().into_owned()),
            ..watch("threat")
        };
        let report = in_dir(&args, root);
        assert_eq!(
            refused(&report),
            (
                ExitCode::Failure,
                PATH_NOT_WRITABLE,
                Some("--path"),
                format!("Could not write {path}: {why}").as_str()
            )
        );
        assert_eq!(
            report.outcome.next_actions[0].command,
            "opentide explain path_not_writable"
        );
    }
    // The catalogue's own folder: no option named it.
    std::fs::write(root.join("objects/threats"), "").unwrap();
    let report = in_dir(&watch("threat"), root);
    let (_, code, argument, _) = refused(&report);
    assert_eq!((code, argument), (PATH_NOT_WRITABLE, None));
}

/// A link to nothing is a file that exists, so it is not written through.
#[cfg(unix)]
#[test]
fn a_link_at_the_destination_is_not_written_through() {
    let dir = stubbed_workspace();
    remove_template(dir.path(), "threat");
    let link = dir.path().join("link.yaml");
    std::os::unix::fs::symlink(dir.path().join("target.yaml"), &link).unwrap();
    let args = NewArgs {
        path: Some(link.to_string_lossy().into_owned()),
        ..watch("threat")
    };
    let report = in_dir(&args, dir.path());
    assert_eq!(refused(&report).1, PATH_EXISTS);
    assert!(!report.steps.is_empty());
    assert!(!dir.path().join("target.yaml").exists());
}

#[test]
fn a_template_that_cannot_be_generated_fails_as_generate_does() {
    let dir = prompted_workspace();
    std::fs::write(dir.path().join(".opentide/templates"), "").unwrap();
    let report = in_dir(&watch("threat"), dir.path());
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(
        report.outcome.data.get("phase").and_then(Json::as_str),
        Some("templates")
    );
    assert!(
        report.outcome.message.starts_with("templates: "),
        "{}",
        report.outcome.message
    );
    assert!(!report.steps.is_empty());
    assert!(!dir.path().join("objects/threats").exists());
}

#[test]
fn a_scaffold_that_cannot_be_loaded_says_why() {
    let dir = tempfile::tempdir().unwrap();
    let paths = Artifacts {
        template: dir.path().join("template.yaml"),
        schema: dir.path().join("schema.json"),
        objects: dir.path().join("objects"),
    };
    let loaded = |family: &str, filenames: Result<FilenameConfig, String>| {
        load_scaffold("new threat", family, &paths, || filenames)
    };
    let convention = || {
        parse_lint_config(None)
            .map(|lint| lint.filenames)
            .map_err(|error| error.message)
    };
    let message = |loaded: Result<Loaded, Box<Report>>| {
        let Err(report) = loaded else {
            panic!("loaded");
        };
        (report.outcome.exit_code, report.outcome.message)
    };
    assert_eq!(
        message(loaded("threat", convention())),
        (
            ExitCode::Failure,
            "the template or the schema cannot be read".to_owned()
        )
    );
    std::fs::write(&paths.schema, "{}").unwrap();
    std::fs::write(&paths.template, "name: x\n").unwrap();
    // A template that names no revision is of the family's latest.
    let Ok(of_latest) = loaded("threat", convention()) else {
        panic!("not loaded");
    };
    let latest = identifiers_for_families(&["threat"]).pop().unwrap();
    assert_eq!(of_latest.schema_id, latest.to_string());
    assert_eq!(
        message(loaded("threat", Err("lint.toml: broken".to_owned()))),
        (ExitCode::Usage, "lint.toml: broken".to_owned())
    );
    assert_eq!(
        message(loaded("plugin", convention())),
        (
            ExitCode::Failure,
            "unknown schema identifier: \"\"".to_owned()
        )
    );
}

/// One broken objective does not hide the signals of the others.
#[test]
fn a_file_that_cannot_be_read_or_parsed_is_passed_over_for_signals() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("a-broken.yaml"), "objective: [\n").unwrap();
    #[cfg(target_os = "linux")]
    std::os::unix::fs::symlink("/proc/self/mem", dir.path().join("b-unreadable.yaml")).unwrap();
    std::fs::write(
        dir.path().join("o.yaml"),
        "objective:\n  signals:\n    - {name: S, uuid: s}\n",
    )
    .unwrap();
    assert_eq!(
        signal_spellings(dir.path()),
        HashMap::from([("s".to_owned(), "s".to_owned())])
    );
}

#[test]
fn a_folder_that_cannot_be_listed_has_no_stem_taken() {
    let dir = tempfile::tempdir().unwrap();
    assert!(!stem_taken(&dir.path().join("none"), "rule"));
}

#[test]
fn a_file_outside_the_workspace_keeps_its_whole_path() {
    let dir = tempfile::tempdir().unwrap();
    let outside = dir.path().join("elsewhere/x.yaml");
    assert_eq!(
        workspace_relative(&outside, &dir.path().join("ws")),
        outside.to_string_lossy().replace('\\', "/")
    );
}
