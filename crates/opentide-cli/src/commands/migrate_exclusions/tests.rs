use super::*;

const RULE: &str = "\
name: r
metadata:
  uuid: 00000000-0000-4000-8003-000000000010
configurations:
  sentinel:
    query: T
    exclusions:
      - query: '| where Host != \"a\"'  # build
        reason: Build agent.
        tenant: fabrikam
";

const FILE: &str = "objects/rules/r.yaml";

fn workspace(files: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir_all(dir.path().join("objects/rules")).unwrap();
    for (path, text) in files {
        let path = dir.path().join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    dir
}

fn args(apply: bool) -> Args {
    Args {
        apply,
        owner: Some("soc".to_owned()),
        expire_in: Some(90),
    }
}

fn run_in(dir: &Path, args: &Args) -> Report {
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    run_on(args, Some("."), &env, dir, jiff::civil::date(2026, 12, 23))
}

fn data<'r>(report: &'r Report, key: &str) -> &'r Json {
    report.outcome.data.get(key).unwrap()
}

fn text(dir: &Path, path: &str) -> String {
    std::fs::read_to_string(dir.join(path)).unwrap()
}

#[test]
fn a_dry_run_reports_and_apply_writes() {
    let dir = workspace(&[(FILE, RULE)]);
    let report = run_in(dir.path(), &args(false));
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    assert_eq!(report.outcome.message, "Would rewrite 1 file · 1 scanned");
    assert_eq!(report.outcome_kind, Some(OutcomeKind::Plan));
    assert_eq!(data(&report, "entries"), &Json::Int(1));
    assert_eq!(data(&report, "applied"), &Json::Bool(false));
    assert_eq!(text(dir.path(), FILE), RULE);

    let report = run_in(dir.path(), &args(true));
    assert_eq!(report.outcome.message, "Rewrote 1 file · 1 scanned");
    assert_eq!(data(&report, "applied"), &Json::Bool(true));
    assert_eq!(
        data(&report, "changed_files"),
        &Json::Array(vec![Json::str(FILE)])
    );
    let written = text(dir.path(), FILE);
    assert_eq!(
        written,
        RULE.replace(
            "- query:",
            "- name: legacy-1\n        owner: soc\n        expires: 2027-03-23\n        raw:"
        )
        .replace("tenant: fabrikam", "tenants: [fabrikam]")
    );
    let again = run_in(dir.path(), &args(true));
    assert_eq!(data(&again, "changed_files"), &Json::Array(Vec::new()));
}

#[test]
fn a_missing_option_writes_nothing_and_exits_2() {
    let done = RULE.replace("tenant: fabrikam", "owner: o");
    let dir = workspace(&[(FILE, RULE), ("objects/rules/a.yaml", &done)]);
    for (owner, expire_in, missing) in [
        (None, None, vec![OWNER, EXPIRE_IN]),
        (Some("soc".to_owned()), None, vec![EXPIRE_IN]),
        (None, Some(90), vec![OWNER]),
    ] {
        let report = run_in(
            dir.path(),
            &Args {
                apply: true,
                owner,
                expire_in,
            },
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        assert_eq!(
            report.outcome.failure.as_ref().unwrap().code,
            NEEDS_HUMAN_DECISION
        );
        assert_eq!(data(&report, "missing_options"), &strings(missing));
        assert_eq!(data(&report, "applied"), &Json::Bool(false));
        assert_eq!(data(&report, "changed_files"), &Json::Array(Vec::new()));
        assert_eq!(
            data(&report, "waiting_files"),
            &strings(["objects/rules/a.yaml", FILE])
        );
        assert_eq!(text(dir.path(), FILE), RULE);
        assert_eq!(text(dir.path(), "objects/rules/a.yaml"), done);
    }
}

#[test]
fn a_file_that_cannot_be_rewritten_is_left_and_exits_1() {
    let broken = "exclusions: [unclosed\n";
    let dir = workspace(&[(FILE, RULE), ("objects/rules/b.yaml", broken)]);
    let report = run_in(dir.path(), &args(true));
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(report.outcome.failure.as_ref().unwrap().code, ISSUES_FOUND);
    assert!(report.warnings[0].starts_with("objects/rules/b.yaml: cannot parse"));
    assert_eq!(text(dir.path(), "objects/rules/b.yaml"), broken);
    assert!(text(dir.path(), FILE).contains("legacy-1"));
}

#[test]
fn a_file_without_an_old_entry_is_not_rewritten_and_a_bom_stays() {
    let clean = "configurations:\n  splunk:\n    exclusions: []\n";
    let marked = format!("\u{feff}{RULE}");
    let dir = workspace(&[("objects/rules/a.yaml", clean), (FILE, &marked)]);
    let before = dir.path().join("before.yaml");
    std::fs::hard_link(dir.path().join("objects/rules/a.yaml"), &before).unwrap();
    let report = run_in(dir.path(), &args(true));
    assert_eq!(
        data(&report, "changed_files"),
        &Json::Array(vec![Json::str(FILE)])
    );
    assert!(text(dir.path(), FILE).starts_with("\u{feff}name: r\n"));
}

#[test]
fn a_name_of_exclusions_toml_is_not_taken_and_its_max_lifetime_holds() {
    let file = "[settings]\nmax_lifetime = \"30d\"\n[[exclusions]]\nname = \"legacy-1\"\n\
                reason = \"r\"\nowner = \"o\"\nexpires = 2027-01-01\n[exclusions.conditions]\n\
                flags = [\"f\"]\n[[exclusions.match.sentinel]]\nfield = \"A\"\nis = \"b\"\n";
    let dir = workspace(&[
        (FILE, RULE),
        (".opentide/configurations/exclusions.toml", file),
    ]);
    let report = run_in(dir.path(), &args(true));
    assert_eq!(report.outcome.exit_code, ExitCode::Usage);
    assert!(report.outcome.message.contains("max_lifetime (30d)"));
    assert_eq!(text(dir.path(), FILE), RULE);
    let report = run_in(
        dir.path(),
        &Args {
            expire_in: Some(30),
            ..args(true)
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    let written = text(dir.path(), FILE);
    assert!(written.contains("name: legacy-1-2\n"), "{written}");
    assert!(written.contains("expires: 2027-01-22\n"), "{written}");
}

#[test]
fn the_options_are_checked() {
    assert_eq!(days("1d"), Ok(1));
    assert_eq!(days("365d"), Ok(365));
    for text in ["0d", "90", "-1d", "+1d", "1.5d", "d", "99999999999d"] {
        assert!(days(text).is_err(), "{text}");
    }
    assert_eq!(owner("SOC team"), Ok("SOC team".to_owned()));
    for text in ["", "  ", "a\nb"] {
        assert!(owner(text).is_err(), "{text:?}");
    }
}

/// Before 1.0 the queries were appended to the block's in list order; after it
/// entries compile in name order. With twelve, `legacy-10` must not sort
/// before `legacy-2`.
#[test]
fn twelve_migrated_entries_compile_to_the_text_they_compiled_to_before() {
    use std::fmt::Write as _;

    let mut list = String::new();
    let mut before = String::from("T");
    for n in 1..=12 {
        writeln!(
            list,
            "      - query: '| where H != \"h{n}\"'\n        reason: r"
        )
        .unwrap();
        write!(before, "\n| where H != \"h{n}\"").unwrap();
    }
    let rule = format!(
        "name: r\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000010\nconfigurations:\n  \
         sentinel:\n    query: T\n    exclusions:\n{list}"
    );
    let dir = workspace(&[(FILE, &rule)]);
    run_in(dir.path(), &args(true));
    let written = text(dir.path(), FILE);
    assert!(written.contains("name: legacy-01\n"), "{written}");
    assert!(written.contains("name: legacy-12\n"), "{written}");
    let document = opentide_compile::Rule::new(
        opentide_schema::node::load(&written)
            .unwrap()
            .root_node()
            .unwrap(),
        None,
    );
    let platform = opentide_schema::platforms::PlatformId::parse("sentinel").unwrap();
    let after = opentide_compile::exclusions::compile_written(
        "T",
        document
            .block("sentinel")
            .and_then(|block| block.get("exclusions")),
        &opentide_compile::exclusions::target(&document, platform),
        "prod",
        jiff::civil::date(2026, 12, 23),
    )
    .unwrap();
    assert_eq!(after, before);
}

#[test]
fn a_configuration_that_does_not_parse_is_the_runs_error() {
    let dir = workspace(&[
        (FILE, RULE),
        (".opentide/configurations/paths.toml", "[paths\n"),
    ]);
    let report = run_in(dir.path(), &args(true));
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    let message = &report.outcome.message;
    let file = message
        .strip_suffix(": unclosed table, expected `]`")
        .unwrap_or_else(|| panic!("{message}"));
    assert!(
        std::path::Path::new(file).ends_with(".opentide/configurations/paths.toml"),
        "{message}"
    );
    assert_eq!(text(dir.path(), FILE), RULE);
}

/// A lifetime the workspace allows can still end past the last date there is.
#[test]
fn an_expiry_past_the_last_date_is_refused() {
    let dir = workspace(&[
        (FILE, RULE),
        (
            ".opentide/configurations/exclusions.toml",
            "[settings]\nmax_lifetime = \"10000000d\"\n",
        ),
    ]);
    let report = run_in(
        dir.path(),
        &Args {
            expire_in: Some(5_000_000),
            ..args(true)
        },
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    // The reason after the flag is the date library's.
    assert!(
        report
            .outcome
            .message
            .starts_with("--exclusions-expire-in: "),
        "{}",
        report.outcome.message
    );
    assert_eq!(text(dir.path(), FILE), RULE);
}

#[test]
fn a_workspace_with_no_rule_folder_set_is_migrated_in_objects_rules() {
    let dir = workspace(&[
        (FILE, RULE),
        (
            ".opentide/configurations/paths.toml",
            "[paths.objects]\nrule = \"\"\n",
        ),
    ]);
    let report = run_in(dir.path(), &args(true));
    assert_eq!(
        data(&report, "changed_files"),
        &Json::Array(vec![Json::str(FILE)])
    );
    assert!(text(dir.path(), FILE).contains("name: legacy-1\n"));
}

#[test]
fn a_rule_that_is_not_utf8_is_named_and_the_others_are_rewritten() {
    let dir = workspace(&[(FILE, RULE)]);
    std::fs::write(
        dir.path().join("objects/rules/a.yaml"),
        b"exclusions: \xff\n",
    )
    .unwrap();
    let report = run_in(dir.path(), &args(true));
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(
        report.warnings,
        ["objects/rules/a.yaml: unreadable: not UTF-8"]
    );
    assert_eq!(data(&report, "scanned"), &Json::Int(1));
    assert!(text(dir.path(), FILE).contains("name: legacy-1\n"));
}

/// A rule whose path fits and whose temporary file's does not.
#[cfg(target_os = "linux")]
#[test]
fn a_rule_that_cannot_be_written_ends_the_run_with_its_path() {
    let dir = workspace(&[]);
    let top = std::fs::canonicalize(dir.path()).unwrap();
    let end = 4089 - "a.yaml".len();
    let mut folder = top.join("objects/rules");
    while folder.as_os_str().len() < end {
        let left = end - folder.as_os_str().len() - 1;
        folder.push("d".repeat(if left > 200 { 100 } else { left }));
    }
    std::fs::create_dir_all(&folder).unwrap();
    let rule = folder.join("a.yaml");
    std::fs::write(&rule, RULE).unwrap();
    let report = run_in(&top, &args(true));
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    let message = &report.outcome.message;
    assert!(message.starts_with(&top.display().to_string()), "not named");
    assert!(message.contains("/a.yaml: File name too long"), "no reason");
    assert_eq!(std::fs::read_to_string(&rule).unwrap(), RULE);
}
