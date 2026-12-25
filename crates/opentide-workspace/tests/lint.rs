//! `lint` over a workspace in memory (UC-2.3, #818): every rule of
//! `LINT_CODES`, `lint.toml`, `--check`, `--file`, `--changed`, `--strict`,
//! `--fix`, the JSON entry of each finding (its keys in opentide 0.23.0's order)
//! and the frame's diagnostic. The CLI's `lint` snapshots hold what
//! `lint --json` prints (opentide 0.23.0 comparison was retired in #1142).

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every configuration they parse is valid"
)]

mod lint {
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    use opentide_schema::configuration::lint::{LintConfig, parse_lint_config};
    use opentide_schema::configuration::toml;
    use opentide_workspace::lint::{
        Changed, LintCheck, LintFinding, LintOptions, LintReport, LintStatus, NextAction, Subject,
        copies::SameQuery, lint,
    };
    use opentide_workspace::{FileSystem, MemoryFs, RootOptions, Severity, Workspace};

    const ROOT: &str = "/ws";
    const U1: &str = "11111111-1111-4111-8111-111111111111";
    const U2: &str = "22222222-2222-4222-8222-222222222222";

    /// A rule with every field lint asks for: the recommended
    /// `configurations` and `response` included.
    fn rule(uuid: &str, name: &str) -> String {
        format!(
            "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.1\n  author: me\n  organisation: us\nconfigurations: {{}}\nresponse: {{}}\n"
        )
    }

    fn workspace() -> MemoryFs {
        let fs = MemoryFs::new();
        fs.create_dir("/ws/.opentide/configurations");
        for family in ["rules", "threats", "objectives"] {
            fs.create_dir(format!("/ws/objects/{family}"));
        }
        fs
    }

    fn config(text: &str) -> LintConfig {
        parse_lint_config(Some(toml::parse(text).unwrap().node())).unwrap()
    }

    fn options() -> LintOptions<'static> {
        LintOptions {
            cwd: PathBuf::from(ROOT),
            ..LintOptions::default()
        }
    }

    fn run(fs: &MemoryFs, config: &LintConfig, options: &LintOptions<'_>) -> LintReport {
        lint(fs, Some(fs), Path::new(ROOT), config, options)
    }

    fn codes(report: &LintReport) -> Vec<(&str, &str)> {
        report
            .findings
            .iter()
            .map(|finding| (finding.code(), finding.path()))
            .collect()
    }

    fn json(finding: &LintFinding) -> String {
        serde_json::to_string(finding).unwrap()
    }

    /// The finding as `lint --json` writes it.
    fn entry(finding: &LintFinding) -> serde_json::Value {
        serde_json::to_value(finding).unwrap()
    }

    /// The fields of the finding's JSON entry, sorted.
    fn keys(finding: &LintFinding) -> Vec<String> {
        let mut keys: Vec<String> = entry(finding)
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect();
        keys.sort_unstable();
        keys
    }

    #[test]
    fn a_clean_catalogue_passes_with_its_count() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a-rule.yaml", rule(U1, "A rule"));
        let report = run(&fs, &LintConfig::default(), &options());
        assert!(report.findings.is_empty(), "{:?}", codes(&report));
        assert_eq!(report.status, LintStatus::Completed);
        assert_eq!(report.message, "Catalogue lint passed");
        assert_eq!(report.exit_code, 0);
        assert_eq!(report.summary.unwrap().files, 1);
        assert_eq!(report.outcome.as_deref(), Some("1 file clean"));
        // #1614: `outcome_ok` marks a run left with notes only, not a clean one.
        assert!(!report.outcome_ok);
        assert_eq!(
            report.checks,
            [
                LintCheck::Filenames,
                LintCheck::Metadata,
                LintCheck::Recommended,
                LintCheck::Placeholders,
                LintCheck::Queries,
                LintCheck::Rules
            ]
        );
    }

    /// A workspace whose `paths.toml` sets `paths`, under `[paths.objects]`.
    fn moved(paths: &str, files: &[(&str, String)]) -> (Arc<MemoryFs>, Workspace) {
        let fs = Arc::new(MemoryFs::new());
        fs.write(
            format!("{ROOT}/.opentide/configurations/paths.toml"),
            format!("[paths.objects]\n{paths}").into_bytes(),
        );
        fs.write(
            format!("{ROOT}/.opentide/configurations/lint.toml"),
            b"[filenames.rules]\nstyle = \"name\"\n".to_vec(),
        );
        for (path, text) in files {
            fs.write(format!("{ROOT}/{path}"), text.clone().into_bytes());
        }
        let workspace = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            opentide_workspace::Options {
                roots: RootOptions {
                    repo: Some(ROOT.into()),
                    cwd: ROOT.into(),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        (fs, workspace)
    }

    /// #4650: `lint` read `objects/rules` whatever `paths.toml` said, and
    /// passed a catalogue it had not read.
    #[test]
    fn the_object_folders_are_the_ones_paths_toml_sets() {
        let (fs, workspace) = moved(
            "rule = \"detections/rules\"\n",
            &[
                ("detections/rules/other.yaml", rule(U1, "Some rule")),
                ("detections/rules/team/deep.yaml", rule(U1, "Deep")),
                ("objects/rules/ignored.yaml", rule(U1, "Not read")),
            ],
        );
        let path = Path::new(ROOT).join("detections/rules/other.yaml");
        let mismatch = ("filename_mismatch", "detections/rules/other.yaml");
        let nested = ("nested_object_file", "detections/rules/team/deep.yaml");

        let report = workspace.lint(None, &options());
        assert_eq!(codes(&report), [mismatch, nested]);
        // The folder is still the rules', so `[filenames.rules]` applies.
        assert_eq!(
            entry(&report.findings[0])["expected"],
            "detections/rules/Some rule.yaml"
        );
        assert!(
            entry(&report.findings[1])["message"]
                .as_str()
                .unwrap()
                .contains("is in a subfolder of detections/rules and"),
        );
        let one = LintOptions {
            files: vec!["detections/rules/other.yaml".into()],
            ..options()
        };
        assert_eq!(codes(&workspace.lint(None, &one)), [mismatch]);
        let elsewhere = LintOptions {
            files: vec!["objects/rules/ignored.yaml".into()],
            ..options()
        };
        assert_eq!(
            workspace.lint(None, &elsewhere).message,
            "No object file directly in objects/threats, objects/objectives, detections/rules \
             matched: objects/rules/ignored.yaml"
        );
        // The editor's.
        assert!(workspace.is_lint_candidate(&path));
        assert!(!workspace.is_lint_candidate(&Path::new(ROOT).join("objects/rules/ignored.yaml")));
        let edited = workspace.editor_lint(Some(std::slice::from_ref(&path)), None);
        assert_eq!(
            edited.iter().map(LintFinding::code).collect::<Vec<_>>(),
            ["filename_mismatch"]
        );

        let fixed = workspace.lint(
            Some(fs.as_ref()),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        assert_eq!(fixed.fixed, 1);
        assert!(fs.read(&path).is_err());
        assert!(
            fs.read(&path.with_file_name("Some rule.yaml")).is_ok(),
            "renamed in its folder"
        );
    }

    /// An object folder inside another holds objects of its own, not nested
    /// files of the outer one; a folder two kinds share is read once.
    #[test]
    fn an_object_folder_inside_another_is_its_own() {
        let (_, workspace) = moved(
            "threat = \"catalogue\"\nobjective = \"catalogue\"\nrule = \"catalogue/rules\"\n",
            &[
                ("catalogue/rules/Some rule.yaml", rule(U1, "Some rule")),
                ("catalogue/rules/team/deep.yaml", rule(U1, "Deep")),
            ],
        );
        let report = workspace.lint(None, &options());
        assert_eq!(
            codes(&report),
            [("nested_object_file", "catalogue/rules/team/deep.yaml")]
        );
        assert!(
            entry(&report.findings[0])["message"]
                .as_str()
                .unwrap()
                .contains("is in a subfolder of catalogue/rules and"),
        );
        assert_eq!(report.summary.unwrap().files, 1);
    }

    #[test]
    fn a_file_name_that_is_not_the_slug_is_a_warning_with_a_rename_step() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/rule-0001.yaml",
            rule(U1, "Sentinel KQL Rule"),
        );
        let report = run(&fs, &LintConfig::default(), &options());
        assert_eq!(
            codes(&report),
            [("filename_mismatch", "objects/rules/rule-0001.yaml")]
        );
        assert_eq!(
            json(&report.findings[0]),
            format!(
                r#"{{"check":"filenames","severity":"warning","path":"objects/rules/rule-0001.yaml","yaml_line":0,"uuid":"{U1}","expected":"objects/rules/sentinel-kql-rule.yaml","message":"Filename \"rule-0001.yaml\" does not match slugify(name)=\"sentinel-kql-rule\"","code":"filename_mismatch","field_path":[],"line":1,"column":null,"end_line":1,"end_column":null,"help":"rename it to objects/rules/sentinel-kql-rule.yaml (https://opentide.org/docs/cli/lint-rules/filename_mismatch/)","fix":null,"explain":"opentide explain filename_mismatch","group":"hygiene","level_from":"default","assumes":[]}}"#
            )
        );
        // The text for a person shows the step alone.
        assert_eq!(
            report.findings[0].diagnostic.help.as_deref(),
            Some("rename it to objects/rules/sentinel-kql-rule.yaml")
        );
        assert_eq!(report.status, LintStatus::Issues);
        let next: Vec<(&str, &str)> = report
            .next_actions
            .iter()
            .map(|next: &NextAction| (next.command.as_str(), next.reason.as_str()))
            .collect();
        assert_eq!(
            next,
            [("opentide lint --fix", "rename 1 file to match their names")]
        );
        assert_eq!(report.outcome.as_deref(), Some("1 finding in 1 file"));
    }

    /// A comment's findings follow the file `--fix` renames.
    #[test]
    fn a_comment_counts_in_a_file_that_fix_renames() {
        let fs = workspace();
        // Renamed first, with none.
        fs.write("/ws/objects/rules/a.yaml", rule(U2, "Another"));
        fs.write(
            "/ws/objects/rules/rule-0001.yaml",
            format!(
                "name: Sentinel KQL Rule\n\
                 metadata: # opentide:allow metadata_recommended -- one team\n  uuid: {U1}\n\
                 configurations: {{}} # opentide:allow recommended_fields\nresponse: {{}}\n"
            ),
        );
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        let path = "objects/rules/sentinel-kql-rule.yaml";
        assert_eq!(report.fixed, 2);
        let mut found = codes(&report);
        found.sort_unstable();
        assert_eq!(
            found,
            [
                ("allow_reason_missing", path),
                ("filename_mismatch", "objects/rules/another.yaml"),
                ("filename_mismatch", path),
            ]
        );
        let fault = report.findings.iter().find(|one| one.code() == found[0].0);
        let fault = entry(fault.unwrap());
        assert_eq!(
            (&fault["line"], &fault["yaml_line"]),
            (&4.into(), &3.into())
        );
        let allowed: Vec<(&str, &str, usize)> = report
            .allowed
            .iter()
            .map(|one| (one.finding.path(), one.reason.as_str(), one.comment_line))
            .collect();
        assert!(!allowed.is_empty());
        for one in allowed {
            assert_eq!(one, (path, "one team", 2));
        }
    }

    /// A lint that needs the declared tables may have been skipped, so its
    /// comment is not called unused; one that reads the file alone was run.
    #[test]
    fn a_comment_on_a_lint_that_may_be_skipped_is_not_unused() {
        for (code, expected) in [
            ("kql_table_not_declared", None),
            // `validate` reports it, `lint` never does.
            ("microsoft_defender_column_not_in_output", None),
            ("name_missing", Some("allow_unused")),
            ("nested_object_file", Some("allow_unused")),
        ] {
            let fs = workspace();
            fs.write(
                "/ws/objects/rules/a.yaml",
                rule(U1, "A").replacen(
                    "name: A",
                    &format!("name: A # opentide:allow {code} -- why"),
                    1,
                ),
            );
            let report = run(&fs, &LintConfig::default(), &options());
            let found: Vec<&str> = report.findings.iter().map(LintFinding::code).collect();
            assert_eq!(found, expected.into_iter().collect::<Vec<_>>(), "{code}");
        }
    }

    #[test]
    fn fix_renames_through_the_writer_and_reports_where_the_file_went() {
        let fs = workspace();
        // No organisation: its note follows the file to its new name.
        fs.write(
            "/ws/objects/rules/rule-0001.yaml",
            format!("name: Sentinel KQL Rule\nmetadata:\n  uuid: {U1}\n  author: me\n"),
        );
        // Debug output keeps its suffix.
        fs.write("/ws/objects/rules/x.debug.yaml", rule(U2, "B"));
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        assert!(fs.is_file(Path::new("/ws/objects/rules/sentinel-kql-rule.yaml")));
        assert!(!fs.is_file(Path::new("/ws/objects/rules/rule-0001.yaml")));
        assert!(fs.is_file(Path::new("/ws/objects/rules/b.debug.yaml")));
        assert_eq!(report.fixed, 2);
        assert!(report.next_actions.is_empty());
        let note = &report.findings[0];
        assert_eq!(note.code(), "metadata_recommended");
        assert_eq!(entry(note)["path"], "objects/rules/sentinel-kql-rule.yaml");
        // Read from the file at its new name: the `metadata` key's place.
        assert_eq!(entry(note)["line"], 2);
        let first = &report.findings[1];
        assert_eq!(entry(first)["fixed"], true);
        assert_eq!(entry(first)["from"], "objects/rules/rule-0001.yaml");
        assert_eq!(entry(first)["path"], "objects/rules/sentinel-kql-rule.yaml");
        // A fixed finding carries `expected`, `fixed` and `from` beside the
        // fields every finding has, and no step.
        assert_eq!(
            keys(first),
            [
                "assumes",
                "check",
                "code",
                "column",
                "end_column",
                "end_line",
                "expected",
                "explain",
                "field_path",
                "fix",
                "fixed",
                "from",
                "group",
                "help",
                "level_from",
                "line",
                "message",
                "path",
                "severity",
                "uuid",
                "yaml_line",
            ]
        );
        assert_eq!(entry(first)["help"], serde_json::Value::Null);
        assert_eq!(
            first.diagnostic.notes,
            [(
                "note".to_owned(),
                "renamed from objects/rules/rule-0001.yaml".to_owned()
            )]
        );
        assert_eq!(
            report.outcome.as_deref(),
            Some("1 note in 1 file · 2 fixed")
        );
    }

    fn text_of(fs: &MemoryFs, path: &str) -> String {
        String::from_utf8(fs.read(Path::new(path)).unwrap()).unwrap()
    }

    /// A threat that names `techniques` (a YAML list).
    fn threat(name: &str, techniques: &str) -> String {
        format!(
            "name: {name}\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\n  author: me\n  organisation: us\nthreat:\n  mitre_attack: {techniques}  # kept\n"
        )
    }

    #[test]
    fn fix_writes_the_replacement_of_a_removed_technique() {
        let fs = workspace();
        let path = "/ws/objects/threats/a.yaml";
        fs.write(path, threat("A", "[T1562.001, T0807]"));
        let before = run(&fs, &LintConfig::default(), &options());
        assert_eq!(
            codes(&before),
            [
                ("technique_removed", "objects/threats/a.yaml"),
                ("technique_removed", "objects/threats/a.yaml")
            ]
        );
        assert_eq!(
            json(&before.findings[0]),
            format!(
                r#"{{"check":"rules","severity":"advisory","path":"objects/threats/a.yaml","yaml_line":7,"uuid":"{U1}","message":"ATT&CK removed T1562.001 (Impair Defenses: Disable or Modify Tools): use T1685 (Disable or Modify Tools)","code":"technique_removed","field_path":["threat","mitre_attack","0"],"line":8,"column":18,"end_line":8,"end_column":27,"help":"replace it with T1685 (https://opentide.org/docs/cli/lint-rules/technique_removed/)","fix":{{"safe":true,"edits":[{{"line":8,"column":18,"end_line":8,"end_column":27,"replacement":"T1685"}}]}},"explain":"opentide explain technique_removed","group":"hygiene","level_from":"default","assumes":[]}}"#
            )
        );
        // The one with no replacement is not counted as fixable.
        assert_eq!(entry(&before.findings[1])["fix"], serde_json::Value::Null);
        assert_eq!(before.next_actions[0].command, "opentide lint --fix");
        assert_eq!(before.next_actions[0].reason, "replace 1 removed technique");
        assert_eq!(before.fixed, 0);

        let fix = LintOptions {
            fix: true,
            ..options()
        };
        let after = run(&fs, &LintConfig::default(), &fix);
        assert_eq!(
            text_of(&fs, path),
            threat("A", "[T1685, T0807]"),
            "every other byte is kept"
        );
        assert_eq!(after.fixed, 1);
        assert_eq!(
            after.outcome.as_deref(),
            Some("1 finding in 1 file · 1 fixed")
        );
        assert!(after.next_actions.is_empty());
        let fixed = &after.findings[0];
        assert!(fixed.is_fixed());
        let shown = entry(fixed);
        assert_eq!(shown["fixed"], true);
        assert_eq!(shown["fix"], serde_json::Value::Null);
        assert_eq!(shown["help"], serde_json::Value::Null);
        assert_eq!(shown["end_column"], 23, "the text that is there now");
        assert_eq!(
            fixed.diagnostic.notes,
            [(
                "note".to_owned(),
                "replaced T1562.001 with T1685".to_owned()
            )]
        );
        assert!(!after.findings[1].is_fixed());
        assert_eq!(entry(&after.findings[1]).get("fixed"), None);
        // Run again, it changes nothing more.
        let again = run(&fs, &LintConfig::default(), &fix);
        assert_eq!(again.fixed, 0);
        assert_eq!(again.findings.len(), 1);
    }

    #[test]
    fn fix_replaces_a_technique_and_renames_its_file_in_one_run() {
        let fs = workspace();
        fs.write("/ws/objects/threats/x.yaml", threat("A", "[T1562.001]"));
        let before = run(&fs, &LintConfig::default(), &options());
        assert_eq!(
            before.next_actions[0].reason,
            "rename 1 file to match their names, replace 1 removed technique"
        );
        let after = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        assert_eq!(after.fixed, 2);
        assert_eq!(
            text_of(&fs, "/ws/objects/threats/a.yaml"),
            threat("A", "[T1685]")
        );
        assert!(!fs.is_file(Path::new("/ws/objects/threats/x.yaml")));
        assert_eq!(after.outcome.as_deref(), Some("1 file clean · 2 fixed"));
    }

    #[test]
    fn fix_leaves_a_technique_whose_lint_is_off() {
        let fs = workspace();
        let path = "/ws/objects/threats/a.yaml";
        fs.write(path, threat("A", "[T1562.001]"));
        let fix = LintOptions {
            fix: true,
            ..options()
        };
        for off in [
            "[codes]\ntechnique_removed = \"off\"\n",
            "[rules]\nenabled = false\n",
        ] {
            let report = run(&fs, &config(off), &fix);
            assert!(report.findings.is_empty(), "{off}");
            assert_eq!(text_of(&fs, path), threat("A", "[T1562.001]"), "{off}");
        }
    }

    /// `# opentide:allow` keeps the technique, for a map of an older version.
    #[test]
    fn fix_leaves_a_technique_that_a_comment_allows() {
        let fs = workspace();
        let path = "/ws/objects/threats/a.yaml";
        let text = threat(
            "A",
            "\n    - T1562.001  # opentide:allow technique_removed -- our map is ATT&CK 18\n    - T1562.002",
        );
        fs.write(path, text.clone());
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        assert_eq!(text_of(&fs, path), text.replace("T1562.002", "T1685.001"));
        assert_eq!(report.fixed, 1);
        assert_eq!(report.summary.unwrap().allowed, 1);
        assert_eq!(codes(&report).len(), 1);
    }

    /// An aliased list is written in one place and read in two: an edit would
    /// change both, so the finding stays, and says that it was not fixed.
    #[test]
    fn fix_keeps_a_finding_it_cannot_write() {
        let fs = workspace();
        let path = "/ws/objects/threats/a.yaml";
        let text = threat("A", "&t [T1562.001]\ncopy: *t");
        fs.write(path, text.clone());
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        assert_eq!(text_of(&fs, path), text);
        assert_eq!(report.fixed, 0);
        let left = entry(&report.findings[0]);
        assert_eq!(left["fixed"], false);
        assert!(left["fix"].is_object());
        assert_eq!(
            left["help"],
            "replace it with T1685 (https://opentide.org/docs/cli/lint-rules/technique_removed/)"
        );
        // It says why, and `--fix` is not offered again.
        let why = |report: &LintReport| report.findings[0].diagnostic.notes[0].1.clone();
        assert_eq!(
            why(&report),
            "not written: opentide cannot change this text safely, so edit it by hand"
        );
        assert!(report.next_actions.is_empty());
    }

    /// Two edits of one line, and a finding after them: each is placed in the
    /// text that is there now.
    #[test]
    fn a_fix_moves_what_comes_after_it_on_its_line() {
        let fs = workspace();
        let path = "/ws/objects/threats/a.yaml";
        fs.write(path, threat("A", "[T1562.001, T1562.004, T0807]"));
        let options = LintOptions {
            fix: true,
            ..options()
        };
        let report = run(&fs, &LintConfig::default(), &options);
        let text = text_of(&fs, path);
        assert_eq!(text, threat("A", "[T1685, T1686, T0807]"));
        let shown: Vec<String> = report
            .findings
            .iter()
            .map(|finding| {
                let entry = entry(finding);
                let at = |key: &str| usize::try_from(entry[key].as_u64().unwrap()).unwrap() - 1;
                let line = text.lines().nth(at("line")).unwrap();
                assert_eq!(finding.diagnostic.column, Some(at("column") + 1));
                line.get(at("column")..at("end_column")).unwrap().to_owned()
            })
            .collect();
        assert_eq!(shown, ["T1685", "T1686", "T0807"]);
    }

    /// The editor sees one file, so it cannot say that a comment on a copy
    /// covers nothing.
    #[test]
    fn the_editor_leaves_a_comment_on_a_copy_alone() {
        let unused = |code: &str| {
            let text = rule(U1, "A").replace(
                "configurations: {}",
                &format!("configurations: {{}}  # opentide:allow {code} -- why"),
            );
            let (allowed, faults) =
                opentide_workspace::lint::levels::Levels::default().settle(None, &text, &[], false);
            assert!(allowed.is_empty());
            faults
                .iter()
                .map(|fault| fault.code.clone())
                .collect::<Vec<_>>()
        };
        assert!(unused("query_copied").is_empty());
        assert_eq!(unused("technique_removed"), ["allow_unused"]);
    }

    /// Two files with an edit at the same place: each finding is told its own.
    #[test]
    fn a_fix_is_told_to_the_finding_of_its_file() {
        let fs = workspace();
        fs.write("/ws/objects/threats/a.yaml", threat("A", "[T1562.001]"));
        let other = threat("B", "[T1562.004]").replace(U1, U2);
        fs.write("/ws/objects/threats/b.yaml", other);
        let options = LintOptions {
            fix: true,
            ..options()
        };
        let report = run(&fs, &LintConfig::default(), &options);
        let notes = report.findings.iter().map(|finding| {
            let [(_, note)] = finding.diagnostic.notes.as_slice() else {
                panic!("{:?}", finding.diagnostic.notes)
            };
            (finding.path(), note.as_str())
        });
        assert_eq!(
            notes.collect::<Vec<_>>(),
            [
                ("objects/threats/a.yaml", "replaced T1562.001 with T1685"),
                ("objects/threats/b.yaml", "replaced T1562.004 with T1686"),
            ]
        );
    }

    /// A finding on the object takes the level of an override that one of its
    /// blocks meets, whichever block it is shown at.
    #[test]
    fn a_finding_on_the_rule_is_judged_by_each_of_its_blocks() {
        let level = |elastic: &str, harfanglab: &str| {
            let fs = workspace();
            let blocks = format!(
                "configurations:\n  elastic:\n    status: {elastic}\n  harfanglab:\n    status: {harfanglab}\n    sigma: {{}}"
            );
            let text =
                rule(U1, "A").replace("configurations: {}", &blocks) + "techniques: [T1562.001]\n";
            fs.write("/ws/objects/rules/a.yaml", text);
            let config = config(
                "[[overrides]]\nname = \"live\"\nconditions = { status = [\"PRODUCTION\"] }\ncodes = { technique_removed = \"warning\" }\n",
            );
            let report = run(&fs, &config, &options());
            assert_eq!(
                codes(&report),
                [("technique_removed", "objects/rules/a.yaml")]
            );
            entry(&report.findings[0])["severity"]
                .as_str()
                .unwrap()
                .to_owned()
        };
        assert_eq!(level("DEVELOPMENT", "PRODUCTION"), "warning");
        assert_eq!(level("PRODUCTION", "DEVELOPMENT"), "warning");
        assert_eq!(level("DEVELOPMENT", "DEVELOPMENT"), "advisory");
    }

    #[test]
    fn the_editor_shows_what_the_rules_check_finds() {
        let fs = workspace();
        fs.write("/ws/objects/threats/a.yaml", threat("A", "[T1562.001]"));
        let found = opentide_workspace::lint::lint_file(
            &fs,
            Path::new(ROOT),
            &LintConfig::default(),
            Path::new("/ws/objects/threats/a.yaml"),
        );
        let found: Vec<&str> = found.iter().map(LintFinding::code).collect();
        assert_eq!(found, ["technique_removed"]);
    }

    #[test]
    fn fix_leaves_a_file_whose_name_is_taken() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/other.yaml", rule(U2, "A"));
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        // `a.yaml` holds the slug; the other object gets its UUID's prefix.
        assert_eq!(report.findings.len(), 1);
        assert_eq!(
            entry(&report.findings[0])["expected"],
            "objects/rules/a-22222222.yaml"
        );
        assert!(fs.is_file(Path::new("/ws/objects/rules/a-22222222.yaml")));
        // Now a name taken by a file lint does not read (not YAML).
        let fs = workspace();
        fs.write("/ws/objects/rules/one.yaml", rule(U1, "Two"));
        fs.write("/ws/objects/rules/two.yaml", "not: [yaml\n");
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                fix: true,
                ..options()
            },
        );
        let mismatch = report
            .findings
            .iter()
            .find(|f| f.code() == "filename_mismatch")
            .unwrap();
        assert_eq!(entry(mismatch)["fixed"], false);
        assert!(
            entry(mismatch)["message"]
                .as_str()
                .unwrap()
                .ends_with("; --fix skipped because objects/rules/two.yaml exists"),
            "{}",
            entry(mismatch)["message"]
        );
        assert!(fs.is_file(Path::new("/ws/objects/rules/one.yaml")));
        assert_eq!(report.fixed, 0);
    }

    #[test]
    fn a_file_that_does_not_parse_is_an_error_at_the_parsers_place() {
        let fs = workspace();
        fs.write("/ws/objects/rules/bad.yaml", "name: x\nlist: [a, b\n");
        fs.write("/ws/objects/rules/empty.yaml", "");
        let report = run(&fs, &LintConfig::default(), &options());
        let bad = &report.findings[0];
        assert_eq!(bad.code(), "yaml_parse");
        assert_eq!(bad.severity(), "error");
        assert!(
            entry(bad)["message"]
                .as_str()
                .unwrap()
                .starts_with("Could not parse object YAML: ")
        );
        assert!(entry(bad)["line"].is_u64() && entry(bad)["column"].is_u64());
        assert_eq!(entry(bad)["end_line"], entry(bad)["line"]);
        // #1614: the frame takes the parser's place and its notes.
        assert_eq!(
            (
                bad.diagnostic.line,
                bad.diagnostic.column,
                bad.diagnostic.end_column
            ),
            (Some(3), Some(1), Some(2))
        );
        assert_eq!(
            bad.diagnostic.notes,
            [(
                "note".to_owned(),
                "the `[` opened at line 2, column 7 is not closed".to_owned()
            )]
        );
        let empty = &report.findings[1];
        assert_eq!(
            entry(empty)["message"],
            "Could not parse object YAML: expected a mapping at the top of the file, found an empty file"
        );
        assert_eq!(entry(empty)["line"], serde_json::Value::Null);
        assert_eq!(report.summary.unwrap().errors, 2);
        assert_eq!(report.status, LintStatus::Issues);
        // Errors do not fail the run; --strict does.
        let strict = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                strict: true,
                ..options()
            },
        );
        assert_eq!(strict.status, LintStatus::Failed);
        assert_eq!(strict.exit_code, 1);
        assert_eq!(strict.failure_code, Some("issues_found"));
    }

    #[test]
    fn an_object_without_a_name_cannot_have_its_file_name_checked() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/x.yaml",
            format!("name: '  '\nmetadata:\n  uuid: {U1}\n"),
        );
        let report = run(&fs, &LintConfig::default(), &options());
        let finding = &report.findings[0];
        assert_eq!(finding.code(), "name_missing");
        assert_eq!(
            entry(finding)["message"],
            "Object has no name; cannot check filename slug"
        );
        // The `name` key is on the first line.
        assert_eq!(entry(finding)["yaml_line"], 0);
        assert_eq!(entry(finding)["line"], 1);
        assert_eq!(entry(finding)["column"], 1);
        assert_eq!(entry(finding)["end_column"], 5);
        assert_eq!(
            entry(finding)["help"],
            "add a name: the file name is derived from it (https://opentide.org/docs/cli/lint-rules/name_missing/)"
        );
    }

    #[test]
    fn recommended_metadata_is_a_note_at_the_metadata_key() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!("name: A\nmetadata:\n  uuid: {U1}\n  schema: rule::1.1\n  organisation:\n    name: us\nconfigurations: {{}}\nresponse: {{}}\n"),
        );
        // A threat's schema has no `reviewed`: it is not recommended there.
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!("name: T\nmetadata:\n  uuid: {U2}\n  schema: threat::1.0\n  author: me\n  organization: us\n"),
        );
        let config =
            config("[metadata]\nrequired = [\"author\", \"organisation\", \"reviewed\"]\n");
        let report = run(&fs, &config, &options());
        assert_eq!(
            codes(&report),
            [("metadata_recommended", "objects/rules/a.yaml")]
        );
        let finding = &report.findings[0];
        assert_eq!(
            json(finding),
            format!(
                r#"{{"check":"metadata","severity":"info","path":"objects/rules/a.yaml","yaml_line":1,"uuid":"{U1}","message":"Recommended metadata missing: author, reviewed","code":"metadata_recommended","field_path":["metadata"],"line":2,"column":1,"end_line":2,"end_column":9,"help":"add the missing keys under metadata (https://opentide.org/docs/cli/lint-rules/metadata_recommended/)","fix":null,"explain":"opentide explain metadata_recommended","group":"hygiene","level_from":"default","assumes":[]}}"#
            )
        );
        // Lint's info is a note: its frame says so, its run is not a warning.
        assert_eq!(finding.diagnostic.severity, Severity::Info);
        assert_eq!(finding.diagnostic.severity.frame_label(), "note");
        assert!(report.outcome_ok);
        assert_eq!(report.outcome.as_deref(), Some("1 note in 1 file"));
        assert_eq!(report.summary.unwrap().notes, 1);
    }

    #[test]
    fn a_rule_without_configurations_or_response_gets_a_recommended_note() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!("name: A\nmetadata:\n  uuid: {U1}\n  schema: rule::1.1\n  author: me\n  organisation: us\nresponse: null\n"),
        );
        // A threat has no recommended field; an unknown schema is validate's.
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!("name: T\nmetadata:\n  uuid: {U2}\n  schema: threat::1.0\n  author: me\n  organisation: us\n"),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            "name: B\nmetadata:\n  uuid: 33333333-3333-4333-8333-333333333333\n  schema: rule::9.9\n  author: me\n  organisation: us\n",
        );
        let report = run(&fs, &LintConfig::default(), &options());
        // `response: null` is there: only `configurations` is missing.
        assert_eq!(
            codes(&report),
            [("recommended_field_missing", "objects/rules/a.yaml")]
        );
        let finding = &report.findings[0];
        assert_eq!(finding.check, LintCheck::Recommended);
        assert_eq!(
            json(finding),
            format!(
                r#"{{"check":"recommended","severity":"info","path":"objects/rules/a.yaml","yaml_line":0,"uuid":"{U1}","message":"Recommended field missing: configurations","code":"recommended_field_missing","field_path":["configurations"],"line":1,"column":1,"end_line":1,"end_column":2,"help":"https://opentide.org/docs/cli/lint-rules/recommended_field_missing/","fix":null,"explain":"opentide explain recommended_field_missing","group":"hygiene","level_from":"default","assumes":[]}}"#
            )
        );
        assert_eq!(
            finding.diagnostic.help.as_deref(),
            Some("https://opentide.org/docs/cli/lint-rules/recommended_field_missing/")
        );
        assert_eq!(finding.diagnostic.severity, Severity::Info);
        assert_eq!(report.status, LintStatus::Issues);
        assert!(report.outcome_ok);
        // `[recommended]` turns it off, or raises it.
        let off = run(&fs, &config("[recommended]\nenabled = false\n"), &options());
        assert!(off.findings.is_empty(), "{:?}", codes(&off));
        assert!(!off.checks.contains(&LintCheck::Recommended));
        let raised = run(
            &fs,
            &config("[recommended]\nseverity = \"warning\"\n"),
            &options(),
        );
        assert_eq!(raised.findings[0].severity(), "warning");
        assert_eq!(raised.findings[0].diagnostic.severity, Severity::Warning);
        // `--check recommended` runs it alone, even when lint.toml disables it.
        let only = run(
            &fs,
            &config("[recommended]\nenabled = false\n"),
            &LintOptions {
                checks: vec![LintCheck::Recommended],
                ..options()
            },
        );
        assert_eq!(codes(&only), codes(&report));
        assert_eq!(
            LintCheck::parse("recommended"),
            Some(LintCheck::Recommended)
        );
    }

    /// The queries check's engine, standing in: one warning per code it is told of.
    struct Engine(&'static [&'static str]);

    impl opentide_workspace::lint::LintQueryCheck for Engine {
        fn check(
            &self,
            _: &Path,
            relative: &str,
            uuid: Option<&str>,
            _: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            Ok(self
                .0
                .iter()
                .map(|code| {
                    let engine =
                        opentide_workspace::Diagnostic::new(*code, Severity::Warning, "finding");
                    LintFinding::from_engine(relative, uuid, engine)
                })
                .collect())
        }
    }

    fn severities(report: &LintReport) -> Vec<(&str, &str)> {
        report
            .findings
            .iter()
            .filter(|finding| finding.check == LintCheck::Queries)
            .map(|finding| (finding.code(), finding.severity()))
            .collect()
    }

    /// The queries check standing in for a lint on the workspace: a candidate for
    /// every `# reads: <table>` of a file, in the block of its `# on:` line.
    /// `needs` is the fewest places, and `asked` the files it was asked about.
    struct Tables {
        needs: usize,
        asked: std::sync::Mutex<Vec<String>>,
    }

    impl Tables {
        fn new(needs: usize) -> Self {
            Self {
                needs,
                asked: std::sync::Mutex::default(),
            }
        }

        fn asked(&self) -> Vec<String> {
            let mut asked = std::mem::take(&mut *self.asked.lock().unwrap());
            asked.sort();
            asked
        }
    }

    impl opentide_workspace::lint::LintQueryCheck for Tables {
        fn check(
            &self,
            file: &Path,
            relative: &str,
            uuid: Option<&str>,
            text: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            self.asked.lock().unwrap().push(relative.to_owned());
            let mut platform = "sentinel";
            let mut found = Vec::new();
            for (at, line) in text.lines().enumerate() {
                if let Some(on) = line.strip_prefix("# on: ") {
                    platform = on;
                }
                let Some(table) = line.strip_prefix("# reads: ") else {
                    continue;
                };
                let mut engine = opentide_workspace::Diagnostic::new(
                    "kql_table_not_declared",
                    Severity::Warning,
                    format!("{table} is not declared"),
                )
                .file(file)
                .at(["configurations", platform, "query"]);
                engine.path = Some(relative.to_owned());
                engine.line = Some(at + 1);
                engine.column = Some(10);
                engine.end_line = Some(at + 1);
                engine.end_column = Some(10 + table.len());
                let subject = Subject {
                    key: table.to_owned(),
                    needs: self.needs,
                };
                found.push(LintFinding::from_engine(relative, uuid, engine).about(subject));
            }
            Ok(found)
        }
    }

    /// The rule `name` with a Sentinel block of `status`, that reads `tables`.
    fn reader(name: &str, status: &str, tables: &[&str]) -> String {
        let mut text = format!(
            "name: {name}\nmetadata:\n  uuid: {U1}\n  schema: rule::1.1\nconfigurations:\n  sentinel:\n    status: {status}\n  splunk:\n    status: PRODUCTION\n"
        );
        for table in tables {
            text.push_str(&format!("# reads: {table}\n"));
        }
        text
    }

    /// Three rules: `a` and `c` read `X`, `b` in development reads `X` and `Y`.
    fn readers() -> MemoryFs {
        let fs = workspace();
        for (name, status, tables) in [
            ("a", "PRODUCTION", &["X"][..]),
            ("b", "DEVELOPMENT", &["X", "Y"]),
            ("c", "PRODUCTION", &["X"]),
        ] {
            fs.write(
                format!("/ws/objects/rules/{name}.yaml"),
                reader(name, status, tables),
            );
        }
        fs
    }

    fn queries<'a>(check: &'a Tables, files: &[&str]) -> LintOptions<'a> {
        LintOptions {
            checks: vec![LintCheck::Queries],
            query_check: Some(check),
            files: files.iter().map(|&file| file.to_owned()).collect(),
            ..options()
        }
    }

    /// Each finding: what it is about, its level, where that comes from, the
    /// file it is shown in and its places.
    fn shared(report: &LintReport) -> Vec<(String, String, String, String, Vec<String>)> {
        report
            .findings
            .iter()
            .map(|finding| {
                let file = |path: &str| path.trim_start_matches("objects/rules/").to_owned();
                (
                    finding.diagnostic.subject.clone().unwrap(),
                    finding.severity().to_owned(),
                    finding.level_from.clone(),
                    file(finding.path()),
                    finding.places.iter().map(|at| file(&at.path)).collect(),
                )
            })
            .collect()
    }

    fn found(
        about: &str,
        level: &str,
        from: &str,
        shown: &str,
        places: &[&str],
    ) -> (String, String, String, String, Vec<String>) {
        (
            about.to_owned(),
            level.to_owned(),
            from.to_owned(),
            shown.to_owned(),
            places.iter().map(|&at| at.to_owned()).collect(),
        )
    }

    const DRAFTS: &str = "[[overrides]]\nname = \"drafts\"\nconditions = { status = [\"DEVELOPMENT\"] }\ncodes = { reliability = \"LEVEL\" }\n";

    #[test]
    fn a_finding_on_the_workspace_is_reported_once_with_its_places() {
        let fs = readers();
        let tables = Tables::new(1);
        let report = run(&fs, &LintConfig::default(), &queries(&tables, &[]));
        assert_eq!(
            shared(&report),
            [
                found(
                    "X",
                    "warning",
                    "default",
                    "a.yaml",
                    &["a.yaml", "b.yaml", "c.yaml"]
                ),
                found("Y", "warning", "default", "b.yaml", &["b.yaml"]),
            ]
        );
        // A whole run asks for each file once.
        assert_eq!(tables.asked().len(), 3);
        let summary = report.summary.unwrap();
        assert_eq!(
            (summary.files, summary.findings, summary.warnings),
            (3, 2, 2)
        );
        assert_eq!(
            report.findings[0].diagnostic.notes,
            [
                ("also".to_owned(), "objects/rules/b.yaml:10:10".to_owned()),
                ("also".to_owned(), "objects/rules/c.yaml:10:10".to_owned()),
            ]
        );
        let also: Vec<_> = report.findings[0]
            .diagnostic
            .also
            .iter()
            .map(|at| (at.path.as_deref(), at.line))
            .collect();
        assert_eq!(
            also,
            [
                (Some("objects/rules/b.yaml"), Some(10)),
                (Some("objects/rules/c.yaml"), Some(10))
            ]
        );
        assert_eq!(
            entry(&report.findings[1])["places"],
            serde_json::json!([{
                "path": "objects/rules/b.yaml",
                "uuid": U1,
                "platform": "sentinel",
                "field_path": ["configurations", "sentinel", "query"],
                "line": 11,
                "column": 10,
                "end_line": 11,
                "end_column": 11,
            }])
        );
        // Any other finding has no `places`.
        let engine = Engine(&["kql_table_not_declared"]);
        let options = LintOptions {
            query_check: Some(&engine),
            ..queries(&tables, &[])
        };
        let plain = run(&fs, &LintConfig::default(), &options);
        assert_eq!(plain.findings.len(), 3);
        assert!(entry(&plain.findings[0]).get("places").is_none());
    }

    #[test]
    fn each_place_is_judged_on_its_own_block_and_the_highest_level_stays() {
        let fs = readers();
        let tables = Tables::new(1);
        let shared = |level: &str| {
            let config = config(&DRAFTS.replace("LEVEL", level));
            shared(&run(&fs, &config, &queries(&tables, &[])))
        };
        let all = ["a.yaml", "b.yaml", "c.yaml"];
        // Raised in one place, the finding is raised, and is shown where it was.
        assert_eq!(
            shared("error"),
            [
                found("X", "error", "override drafts", "a.yaml", &all),
                found("Y", "error", "override drafts", "b.yaml", &["b.yaml"]),
            ]
        );
        assert_eq!(
            shared("info"),
            [
                found("X", "warning", "default", "a.yaml", &all),
                found("Y", "info", "override drafts", "b.yaml", &["b.yaml"]),
            ]
        );
        // A place that is off is left out, and the finding with the last one.
        assert_eq!(
            shared("off"),
            [found(
                "X",
                "warning",
                "default",
                "a.yaml",
                &["a.yaml", "c.yaml"]
            )]
        );
    }

    #[test]
    fn a_narrowed_run_reads_the_workspace_for_what_a_selected_file_shares() {
        let fs = readers();
        let tables = Tables::new(1);
        let all = ["a.yaml", "b.yaml", "c.yaml"];
        let report = run(&fs, &LintConfig::default(), &queries(&tables, &["c.yaml"]));
        // Shown in the selected file, with the places of the whole run. `Y` is
        // read in no selected file.
        assert_eq!(
            shared(&report),
            [found("X", "warning", "default", "c.yaml", &all)]
        );
        assert_eq!(report.summary.unwrap().files, 1);
        assert_eq!(tables.asked().len(), 3);
        // The level is the workspace's, not the selected file's alone.
        let raised = config(&DRAFTS.replace("LEVEL", "error"));
        assert_eq!(
            shared(&run(&fs, &raised, &queries(&tables, &["c.yaml"]))),
            [found("X", "error", "override drafts", "c.yaml", &all)]
        );
        // The only place of a selected file is off: the finding is not its.
        let off = config(&DRAFTS.replace("LEVEL", "off"));
        assert!(shared(&run(&fs, &off, &queries(&tables, &["b.yaml"]))).is_empty());
        // The same under `--changed`.
        let changed = LintOptions {
            changed: Some(Changed::Files {
                files: vec![PathBuf::from("/ws/objects/rules/b.yaml")],
                warning: None,
            }),
            ..queries(&tables, &[])
        };
        assert_eq!(
            shared(&run(&fs, &LintConfig::default(), &changed)),
            [
                found("X", "warning", "default", "b.yaml", &all),
                found("Y", "warning", "default", "b.yaml", &["b.yaml"]),
            ]
        );
        // A selected file that shares nothing leaves the others unread.
        fs.write("/ws/objects/rules/d.yaml", rule(U2, "d"));
        tables.asked();
        let alone = run(&fs, &LintConfig::default(), &queries(&tables, &["d.yaml"]));
        assert!(alone.findings.is_empty());
        assert_eq!(tables.asked(), ["objects/rules/d.yaml"]);
    }

    #[test]
    fn a_finding_that_needs_two_places_is_gone_with_one() {
        let fs = readers();
        let tables = Tables::new(2);
        let report = run(&fs, &LintConfig::default(), &queries(&tables, &[]));
        let all = ["a.yaml", "b.yaml", "c.yaml"];
        assert_eq!(
            shared(&report),
            [found("X", "warning", "default", "a.yaml", &all)]
        );
        // One block that is met twice is one place, and two blocks are two.
        fs.write(
            "/ws/objects/rules/d.yaml",
            reader("d", "PRODUCTION", &["Z", "Z"]),
        );
        let report = run(&fs, &LintConfig::default(), &queries(&tables, &["d.yaml"]));
        assert!(shared(&report).is_empty());
        let two = reader("d", "PRODUCTION", &["Z"]) + "# on: splunk\n# reads: Z\n";
        fs.write("/ws/objects/rules/d.yaml", two);
        let report = run(&fs, &LintConfig::default(), &queries(&tables, &["d.yaml"]));
        assert_eq!(
            shared(&report),
            [found(
                "Z",
                "warning",
                "default",
                "d.yaml",
                &["d.yaml", "d.yaml"]
            )]
        );
        let platforms: Vec<_> = report.findings[0]
            .places
            .iter()
            .map(|at| at.platform.as_deref())
            .collect();
        assert_eq!(platforms, [Some("sentinel"), Some("splunk")]);
    }

    /// The host's comparison standing in for the engines': a block of a
    /// `# runs: <platform> <what>` line, placed on the line above it. `compared` holds the files it read.
    #[derive(Default)]
    struct Copies {
        compared: std::sync::Mutex<Vec<String>>,
        checked: std::sync::Mutex<Vec<String>>,
    }

    impl opentide_workspace::lint::LintQueryCheck for Copies {
        fn check(
            &self,
            _: &Path,
            relative: &str,
            _: Option<&str>,
            _: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            self.checked.lock().unwrap().push(relative.to_owned());
            Ok(Vec::new())
        }

        fn same_queries(
            &self,
            file: &Path,
            relative: &str,
            uuid: Option<&str>,
            text: &str,
            _: &opentide_schema::node::Document,
        ) -> Vec<SameQuery> {
            self.compared.lock().unwrap().push(relative.to_owned());
            let lines = text.lines().enumerate();
            lines
                .filter_map(|(at, line)| {
                    let (platform, runs) = line.strip_prefix("# runs: ")?.split_once(' ')?;
                    let mut found = opentide_workspace::Diagnostic::new(
                        "query_copied",
                        Severity::Warning,
                        "a copy",
                    )
                    .file(file)
                    .at(["configurations", platform, "query"]);
                    found.path = Some(relative.to_owned());
                    found.line = Some(at);
                    found.column = Some(1);
                    Some(SameQuery {
                        platform: platform.to_owned(),
                        runs: runs.to_owned(),
                        finding: LintFinding::from_engine(relative, uuid, found),
                    })
                })
                .collect()
        }
    }

    /// Where the blocks of the tests deploy: `sentinel` has tenants, and its
    /// blocks go to the ones they name; `splunk` has none.
    struct Sentinel;

    impl opentide_workspace::lint::TenantReach for Sentinel {
        fn has_tenants(&self, platform: &str) -> bool {
            platform == "sentinel"
        }

        fn runs(&self, block: opentide_schema::tree::Node<'_>) -> bool {
            block.get("status").and_then(|status| status.as_str()) != Some("DISABLED")
        }

        fn tenants(&self, _: &str, block: opentide_schema::tree::Node<'_>) -> Vec<String> {
            let named = block.get("tenants").and_then(|named| named.items());
            let named = named.into_iter().flatten();
            named
                .map(|name| name.as_str().unwrap().to_owned())
                .collect()
        }
    }

    /// Writes the rules `(name, tenants, what it runs)`, each on `platform`.
    fn copied(platform: &str, rules: &[(&str, &str, &str)]) -> MemoryFs {
        let fs = workspace();
        for (name, tenants, runs) in rules {
            fs.write(
                format!("/ws/objects/rules/{name}.yaml"),
                format!(
                    "name: {name}\nmetadata:\n  uuid: {U1}\n  schema: rule::1.1\nconfigurations:\n  {platform}:\n    status: PRODUCTION\n    tenants: {tenants}\n# runs: {platform} {runs}\n"
                ),
            );
        }
        fs
    }

    /// The places of each finding of a run over `files`.
    fn copies(
        fs: &MemoryFs,
        config: &LintConfig,
        files: &[&str],
        check: &Copies,
    ) -> Vec<Vec<String>> {
        let options = LintOptions {
            checks: vec![LintCheck::Queries],
            query_check: Some(check),
            reach: Some(&Sentinel),
            files: files.iter().map(|&file| file.to_owned()).collect(),
            ..options()
        };
        run(fs, config, &options)
            .findings
            .iter()
            .map(|finding| {
                assert_eq!(finding.code(), "query_copied");
                let name = |path: &str| {
                    path.trim_start_matches("objects/rules/")
                        .trim_end_matches(".yaml")
                        .to_owned()
                };
                finding.places.iter().map(|at| name(&at.path)).collect()
            })
            .collect()
    }

    fn groups(platform: &str, rules: &[(&str, &str, &str)]) -> Vec<Vec<String>> {
        copies(
            &copied(platform, rules),
            &LintConfig::default(),
            &[],
            &Copies::default(),
        )
    }

    #[test]
    fn two_blocks_that_find_the_same_are_one_finding() {
        let rules = [
            ("a", "[x]", "Q"),
            ("b", "[x]", "R"),
            ("c", "[x]", "Q"),
            ("d", "[x]", "Q"),
        ];
        assert_eq!(groups("sentinel", &rules), [["a", "c", "d"]]);
        assert!(groups("sentinel", &rules[..2]).is_empty());
        // Two platforms never run the same query.
        let fs = copied("sentinel", &rules[..1]);
        let other = text_of(&copied("splunk", &rules[..1]), "/ws/objects/rules/a.yaml");
        fs.write("/ws/objects/rules/b.yaml", other);
        assert!(copies(&fs, &LintConfig::default(), &[], &Copies::default()).is_empty());
    }

    /// Copies are on a tenant in common: through a third one is enough, and a
    /// block that no tenant takes has none.
    #[test]
    fn copies_share_a_tenant() {
        let on = |tenants: &[&str]| {
            let names = ["a", "b", "c", "d"];
            let rules: Vec<_> = names
                .iter()
                .zip(tenants)
                .map(|(name, on)| (*name, *on, "Q"))
                .collect();
            groups("sentinel", &rules)
        };
        assert!(on(&["[x]", "[y]"]).is_empty());
        assert!(on(&["[]", "[]", "[x]"]).is_empty());
        assert_eq!(on(&["[x]", "[x, y]"]), [["a", "b"]]);
        assert_eq!(on(&["[x]", "[y]", "[y, x]"]), [["a", "b", "c"]]);
        assert_eq!(on(&["[x]", "[y]", "[x]", "[y]"]), [["a", "c"], ["b", "d"]]);
    }

    /// Without a tenant in the workspace a block is on the ones it names, or on
    /// any.
    #[test]
    fn without_tenants_a_block_is_where_it_says() {
        let on = |a: &str, b: &str| !groups("splunk", &[("a", a, "Q"), ("b", b, "Q")]).is_empty();
        assert!(on("[]", "[]"));
        assert!(on("[]", "[x]"));
        assert!(on("[x]", "[x]"));
        assert!(!on("[x]", "[y]"));
    }

    #[test]
    fn a_narrowed_run_compares_with_the_files_it_does_not_report_on() {
        let rules = [
            ("a", "[x]", "Q"),
            ("b", "[x]", "Q"),
            ("c", "[x]", "R"),
            ("d", "[x]", "R"),
        ];
        let (fs, config) = (copied("sentinel", &rules), LintConfig::default());
        let check = Copies::default();
        assert_eq!(copies(&fs, &config, &["b.yaml"], &check), [["a", "b"]]);
        // The others are compared, and their queries are not checked.
        assert_eq!(check.compared.lock().unwrap().len(), 4);
        assert_eq!(*check.checked.lock().unwrap(), ["objects/rules/b.yaml"]);
        // With nothing to compare with, they are not read.
        let plain = copied("sentinel", &[("a", "[x]", "Q")]);
        plain.write("/ws/objects/rules/b.yaml", "name: b\n");
        let check = Copies::default();
        assert!(copies(&plain, &config, &["b.yaml"], &check).is_empty());
        assert!(check.compared.lock().unwrap().is_empty());
    }

    /// A comment in one of two rules, reported on or not, ends the finding; the
    /// rest of three keep it.
    #[test]
    fn a_comment_takes_one_copy_out() {
        let allowed = |rules: &[(&str, &str, &str)], file: &[&str]| {
            let fs = copied("sentinel", rules);
            let path = "/ws/objects/rules/a.yaml";
            let text = text_of(&fs, path);
            fs.write(
                path,
                text.replace(
                    "\n# runs",
                    " # opentide:allow query_copied -- its schedule differs\n# runs",
                ),
            );
            copies(&fs, &LintConfig::default(), file, &Copies::default())
        };
        let rules = [("a", "[x]", "Q"), ("b", "[x]", "Q"), ("c", "[x]", "Q")];
        for file in [&[][..], &["b.yaml"]] {
            assert!(allowed(&rules[..2], file).is_empty(), "{file:?}");
            assert_eq!(allowed(&rules, file), [["b", "c"]], "{file:?}");
        }
    }

    /// A lint that is off compares nothing, unless a setting may turn it on for
    /// some objects.
    #[test]
    fn nothing_is_compared_where_the_lint_is_off() {
        let fs = copied("sentinel", &[("a", "[x]", "Q"), ("b", "[x]", "Q")]);
        let off = config("[codes]\nquery_copied = \"off\"\n");
        let check = Copies::default();
        assert!(copies(&fs, &off, &[], &check).is_empty());
        assert!(check.compared.lock().unwrap().is_empty());
        let some = config(
            "[codes]\nquery_copied = \"off\"\n[[overrides]]\nname = \"all\"\nconditions = { kinds = [\"rule\"] }\ncodes = { query_copied = \"error\" }\n",
        );
        assert_eq!(copies(&fs, &some, &[], &check), [["a", "b"]]);
    }

    #[test]
    fn a_frame_names_three_other_places_and_counts_the_rest() {
        let fs = workspace();
        let tables = Tables::new(1);
        let mut last = Vec::new();
        for name in ["a", "b", "c", "d", "e", "f"] {
            fs.write(
                format!("/ws/objects/rules/{name}.yaml"),
                reader(name, "PRODUCTION", &["X"]),
            );
            let report = run(&fs, &LintConfig::default(), &queries(&tables, &[]));
            let [finding] = <[_; 1]>::try_from(report.findings).unwrap();
            let notes = finding.diagnostic.notes;
            assert!(notes.iter().all(|(label, _)| label == "also"));
            last.push((notes.len(), notes.last().map(|(_, text)| text.clone())));
        }
        let at = |file: &str| Some(format!("objects/rules/{file}.yaml:10:10"));
        assert_eq!(
            last,
            [
                (0, None),
                (1, at("b")),
                (2, at("c")),
                (3, at("d")),
                (4, Some("1 more place".to_owned())),
                (4, Some("2 more places".to_owned())),
            ]
        );
    }

    /// An engine that refuses every file but `a.yaml`, which has a candidate.
    struct RefusesOthers(Tables);

    impl opentide_workspace::lint::LintQueryCheck for RefusesOthers {
        fn check(
            &self,
            file: &Path,
            relative: &str,
            uuid: Option<&str>,
            text: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            if relative.ends_with("/a.yaml") {
                return self.0.check(file, relative, uuid, text);
            }
            let gone = "no engine".to_owned();
            Err(opentide_workspace::lint::LintCheckError::EngineUnavailable(
                gone,
            ))
        }
    }

    /// The queries check reads a file before `--fix` renames it.
    #[test]
    fn a_place_in_a_file_that_fix_renames_is_at_its_new_name() {
        let fs = readers();
        fs.write(
            "/ws/objects/rules/wrong.yaml",
            reader("d", "PRODUCTION", &["X"]).replace(U1, U2),
        );
        let tables = Tables::new(1);
        let options = LintOptions {
            checks: vec![LintCheck::Filenames, LintCheck::Queries],
            fix: true,
            ..queries(&tables, &["objects/rules/wrong.yaml"])
        };
        let report = lint(
            &fs,
            Some(&fs),
            Path::new("/ws"),
            &LintConfig::default(),
            &options,
        );
        let shared = report
            .findings
            .iter()
            .find(|finding| finding.code() == "kql_table_not_declared")
            .unwrap();
        assert_eq!(shared.path(), "objects/rules/d.yaml");
        assert_eq!(
            shared.diagnostic.path.as_deref(),
            Some("objects/rules/d.yaml")
        );
        assert_eq!(
            shared.diagnostic.file_path.as_deref(),
            Some(Path::new("/ws/objects/rules/d.yaml"))
        );
        let places: Vec<&str> = shared.places.iter().map(|at| at.path.as_str()).collect();
        assert_eq!(
            places,
            ["a", "b", "c", "d"].map(|name| format!("objects/rules/{name}.yaml"))
        );
    }

    #[test]
    fn a_file_the_engine_cannot_check_is_no_file_without_the_finding() {
        let fs = readers();
        let engine = RefusesOthers(Tables::new(1));
        let options = LintOptions {
            query_check: Some(&engine),
            ..queries(&engine.0, &["a.yaml"])
        };
        let report = run(&fs, &LintConfig::default(), &options);
        assert_eq!(
            (report.exit_code, report.message.as_str()),
            (2, "no engine")
        );
        assert_eq!(report.failure_code, Some("engine_unavailable"));
    }

    /// OT-5: `[queries.codes]` sets one code's severity, wins over the check's
    /// `severity`, and `off` drops the finding; `--strict` counts the result.
    #[test]
    fn a_codes_table_sets_one_codes_severity_and_off_drops_it() {
        const ALL: &[&str] = &[
            "kql_join_summarize_before_project",
            "kql_table_not_declared",
            "kql_unknown_table",
        ];
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/.opentide/configurations/visibility.toml", "");
        let engine = Engine(ALL);
        let strict = LintOptions {
            strict: true,
            checks: vec![LintCheck::Queries],
            query_check: Some(&engine),
            ..options()
        };
        let plain = run(&fs, &LintConfig::default(), &strict);
        assert!(
            severities(&plain)
                .iter()
                .all(|(_, level)| *level == "warning")
        );
        assert_eq!(plain.exit_code, 1);
        // Downgrade the inherited warning and raise another: the rest stay.
        let tuned = run(
            &fs,
            &config(
                "[queries.codes]\nkql_join_summarize_before_project = \"info\"\nkql_unknown_table = \"error\"\n",
            ),
            &strict,
        );
        assert_eq!(
            severities(&tuned),
            [
                ("kql_join_summarize_before_project", "info"),
                ("kql_table_not_declared", "warning"),
                ("kql_unknown_table", "error"),
            ]
        );
        let downgraded = tuned
            .findings
            .iter()
            .find(|finding| finding.code() == "kql_join_summarize_before_project")
            .unwrap();
        assert_eq!(downgraded.diagnostic.severity, Severity::Info);
        assert_eq!(tuned.exit_code, 1, "the raised code still fails --strict");
        // A code's own setting wins over the check's; `off` drops it.
        let layered = run(
            &fs,
            &config(
                "[queries]\nseverity = \"error\"\n[queries.codes]\nkql_join_summarize_before_project = \"info\"\nkql_table_not_declared = \"off\"\nkql_unknown_table = \"off\"\n",
            ),
            &strict,
        );
        assert_eq!(
            severities(&layered),
            [("kql_join_summarize_before_project", "info")]
        );
        assert_eq!(layered.exit_code, 0, "only a note is left");
        assert_eq!(layered.status, LintStatus::Issues);
        // `--strict` passes once every warning is a note or off.
        let quiet = run(
            &fs,
            &config(
                "[queries.codes]\nkql_join_summarize_before_project = \"info\"\nkql_table_not_declared = \"off\"\nkql_unknown_table = \"info\"\n",
            ),
            &strict,
        );
        assert_eq!(quiet.exit_code, 0);
        assert!(quiet.outcome_ok);
    }

    /// `off` means off: `--fix` does not rename a file whose `filename_mismatch`
    /// lint.toml drops, and the report does not mention it.
    #[test]
    fn off_stops_fix_from_renaming() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/rule-0001.yaml",
            rule(U1, "Sentinel KQL Rule"),
        );
        let fix = LintOptions {
            fix: true,
            ..options()
        };
        let off = run(
            &fs,
            &config("[filenames.codes]\nfilename_mismatch = \"off\"\n"),
            &fix,
        );
        assert!(fs.is_file(Path::new("/ws/objects/rules/rule-0001.yaml")));
        assert!(!fs.is_file(Path::new("/ws/objects/rules/sentinel-kql-rule.yaml")));
        assert_eq!(off.fixed, 0);
        assert!(off.findings.iter().all(|f| f.code() != "filename_mismatch"));
        // Without the table the same run renames it.
        let on = run(&fs, &LintConfig::default(), &fix);
        assert_eq!(on.fixed, 1);
        assert!(fs.is_file(Path::new("/ws/objects/rules/sentinel-kql-rule.yaml")));
    }

    /// The catalogue `lint.toml` validates against has lint's own list,
    /// and names, for each code, the check that reports it.
    #[test]
    fn the_codes_tables_know_every_code_lint_reports_itself() {
        use opentide_schema::configuration::lint::RETIRED_CODES;
        use opentide_schema::configuration::lints::CATALOGUE;
        use opentide_workspace::lint::codes;
        // Each lint code with the check that reports it, once.
        let reporters = [
            (codes::PARSE, LintCheck::Filenames),
            (codes::NAME, LintCheck::Filenames),
            ("filename_mismatch", LintCheck::Filenames),
            (codes::FILENAME_PATTERN, LintCheck::Filenames),
            (codes::NESTED, LintCheck::Filenames),
            (codes::METADATA, LintCheck::Metadata),
            (codes::REVIEWED_BEFORE_MODIFIED, LintCheck::Metadata),
            (codes::RECOMMENDED, LintCheck::Recommended),
            (codes::PLACEHOLDER, LintCheck::Placeholders),
            (codes::TECHNIQUE_REMOVED, LintCheck::Rules),
            (codes::ALLOW_REASON_MISSING, LintCheck::Rules),
            (codes::ALLOW_CODE_UNKNOWN, LintCheck::Rules),
            (codes::ALLOW_UNUSED, LintCheck::Rules),
        ];
        let mut listed: Vec<&str> = opentide_workspace::lint::LINT_CODES.to_vec();
        let mut mapped: Vec<&str> = CATALOGUE
            .lints
            .values()
            .filter(|lint| lint.is_reported() && lint.check != "queries")
            .map(|lint| lint.code.as_str())
            .collect();
        listed.sort_unstable();
        mapped.sort_unstable();
        assert_eq!(mapped, listed, "the catalogue and LINT_CODES differ");
        let mut covered: Vec<&str> = reporters.iter().map(|(code, _)| *code).collect();
        covered.sort_unstable();
        assert_eq!(covered, listed, "a lint code has no reporter in this test");
        for (code, check) in reporters {
            assert_eq!(
                opentide_schema::configuration::lint::check_of_code(code),
                Some(check.name()),
                "{code} is reported by the {} check",
                check.name()
            );
        }
        for (retired, _) in RETIRED_CODES {
            assert!(!listed.contains(&retired));
        }
    }

    /// A retired code in a `codes` table is a warning of the report, not a refusal.
    #[test]
    fn a_retired_code_is_a_warning_of_the_report() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let report = run(
            &fs,
            &config("[filenames.codes]\nfilename_slug = \"off\"\n"),
            &options(),
        );
        assert_eq!(report.warnings.len(), 1, "{:?}", report.warnings);
        assert!(report.warnings[0].contains("\"filename_slug\" is retired"));
        assert!(report.warnings[0].contains("filename_mismatch"));
    }

    /// A query check that refuses to run, as an engine that does not load.
    struct Unavailable;

    impl opentide_workspace::lint::LintQueryCheck for Unavailable {
        fn check(
            &self,
            _: &Path,
            _: &str,
            _: Option<&str>,
            _: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            Err(opentide_workspace::lint::LintCheckError::EngineUnavailable(
                "engine unavailable".to_owned(),
            ))
        }
    }

    /// The warning about a retired code is on the refused runs too: an engine
    /// that does not load, and a `--file` that selects nothing.
    #[test]
    fn a_retired_codes_warning_is_on_a_refused_run_too() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let retired = config("[filenames.codes]\nfilename_slug = \"off\"\n");
        let engine = run(
            &fs,
            &retired,
            &LintOptions {
                checks: vec![LintCheck::Queries],
                query_check: Some(&Unavailable),
                ..options()
            },
        );
        assert_eq!(engine.failure_code, Some("engine_unavailable"));
        assert_eq!(engine.warnings.len(), 1, "{:?}", engine.warnings);
        let unmatched = run(
            &fs,
            &retired,
            &LintOptions {
                files: vec!["objects/rules/missing.yaml".to_owned()],
                ..options()
            },
        );
        assert_eq!(unmatched.exit_code, 1);
        assert_eq!(unmatched.warnings.len(), 1, "{:?}", unmatched.warnings);
    }

    /// The codes lint reports itself take the table of their check, and a
    /// table does not touch the check's other codes.
    #[test]
    fn a_codes_table_covers_the_codes_lint_reports_itself() {
        let fs = workspace();
        fs.write("/ws/objects/rules/misnamed.yaml", rule(U1, "Another rule"));
        fs.write(
            "/ws/objects/rules/a-rule.yaml",
            format!("name: A rule\nmetadata:\n  uuid: {U2}\n  schema: rule::1.1\n"),
        );
        let base = run(&fs, &LintConfig::default(), &options());
        assert!(
            base.findings
                .iter()
                .any(|f| f.code() == "filename_mismatch" && f.severity() == "warning")
        );
        let tuned = run(
            &fs,
            &config(
                "[filenames.codes]\nfilename_mismatch = \"error\"\n[metadata.codes]\nmetadata_recommended = \"off\"\n[recommended.codes]\nrecommended_field_missing = \"warning\"\n",
            ),
            &options(),
        );
        for finding in &tuned.findings {
            match finding.code() {
                "filename_mismatch" => assert_eq!(finding.severity(), "error"),
                "recommended_field_missing" => assert_eq!(finding.severity(), "warning"),
                "metadata_recommended" => panic!("`off` left {:?}", json(finding)),
                _ => {}
            }
        }
        assert!(
            tuned
                .findings
                .iter()
                .any(|f| f.code() == "filename_mismatch")
        );
        assert!(
            tuned
                .findings
                .iter()
                .any(|f| f.code() == "recommended_field_missing")
        );
        assert_eq!(
            tuned.findings.len() + 1,
            base.findings.len(),
            "only metadata dropped"
        );
        // `lint --file`'s editor path (`lint_file`) applies it too.
        let editor = opentide_workspace::lint::lint_file(
            &fs,
            Path::new(ROOT),
            &config("[metadata.codes]\nmetadata_recommended = \"off\"\n"),
            Path::new("/ws/objects/rules/a-rule.yaml"),
        );
        assert!(editor.iter().all(|f| f.code() != "metadata_recommended"));
    }

    #[test]
    fn strict_fails_on_errors_and_warnings_but_never_on_notes() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a-rule.yaml",
            format!("name: A rule\nmetadata:\n  uuid: {U1}\n  schema: rule::1.1\n"),
        );
        let strict = LintOptions {
            strict: true,
            ..options()
        };
        let notes = run(&fs, &LintConfig::default(), &strict);
        assert_eq!(notes.summary.unwrap().notes, 3, "{:?}", codes(&notes));
        assert_eq!(notes.status, LintStatus::Issues);
        assert_eq!(notes.exit_code, 0);
        assert!(notes.outcome_ok);
        // lint.toml raises a check to gate on it.
        let gated = run(
            &fs,
            &config("[metadata]\nseverity = \"warning\"\n"),
            &strict,
        );
        assert_eq!(gated.status, LintStatus::Failed);
        assert_eq!(gated.exit_code, 1);
        assert_eq!(gated.failure_code, Some("issues_found"));
        // A warning fails it whatever the notes.
        fs.write("/ws/objects/rules/misnamed.yaml", rule(U2, "Another rule"));
        assert_eq!(
            run(&fs, &LintConfig::default(), &strict).status,
            LintStatus::Failed
        );
    }

    #[test]
    fn blank_or_empty_metadata_counts_as_missing() {
        let fs = workspace();
        for (file, uuid, author) in [
            ("blank", U1, "\"  \""),
            ("list", U2, "[]"),
            ("map", "33333333-3333-4333-8333-333333333333", "{}"),
        ] {
            fs.write(
                format!("/ws/objects/rules/{file}.yaml"),
                format!(
                    "name: {file}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.1\n  author: {author}\n  organisation: us\nconfigurations: {{}}\nresponse: {{}}\n"
                ),
            );
        }
        // A filled-in author is not reported.
        fs.write(
            "/ws/objects/rules/kept.yaml",
            rule("44444444-4444-4444-8444-444444444444", "kept"),
        );
        let report = run(&fs, &LintConfig::default(), &options());
        let mut reported: Vec<(&str, &str, &str)> = report
            .findings
            .iter()
            .map(|finding| {
                (
                    finding.code(),
                    finding.path(),
                    finding.entry.message.as_str(),
                )
            })
            .collect();
        reported.sort_unstable();
        assert_eq!(
            reported,
            [
                (
                    "metadata_recommended",
                    "objects/rules/blank.yaml",
                    "Recommended metadata missing: author"
                ),
                (
                    "metadata_recommended",
                    "objects/rules/list.yaml",
                    "Recommended metadata missing: author"
                ),
                (
                    "metadata_recommended",
                    "objects/rules/map.yaml",
                    "Recommended metadata missing: author"
                ),
            ]
        );
    }

    #[test]
    fn an_organisation_is_text_or_a_mapping_with_a_name() {
        let fs = workspace();
        // #1614: a mapping counts only with a `name`; either spelling.
        for (file, uuid, organisation) in [
            ("named", U1, "organisation: {name: us}"),
            ("unnamed", U2, "organisation: {id: 7}"),
            (
                "spelled",
                "33333333-3333-4333-8333-333333333333",
                "organization: us",
            ),
        ] {
            fs.write(
                format!("/ws/objects/rules/{file}.yaml"),
                format!(
                    "name: {file}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.1\n  author: me\n  {organisation}\nconfigurations: {{}}\nresponse: {{}}\n"
                ),
            );
        }
        let report = run(&fs, &LintConfig::default(), &options());
        assert_eq!(
            codes(&report),
            [("metadata_recommended", "objects/rules/unnamed.yaml")]
        );
        assert_eq!(
            report.findings[0].entry.message,
            "Recommended metadata missing: organisation"
        );
    }

    #[test]
    fn a_placeholder_points_at_its_value() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "name: A\nmetadata:\n  uuid: {U1}\n  author: Your Name  # opentide:placeholder\n  organisation: us\ndescription: |  # opentide:placeholder\n  text\nsurface:\n  - x\n  - Y  # opentide:placeholder\n"
            ),
        );
        let report = run(&fs, &LintConfig::default(), &options());
        let marked: Vec<(String, u64, u64, u64)> = report
            .findings
            .iter()
            .filter(|f| f.code() == "placeholder")
            .map(|f| {
                (
                    entry(f)["message"].as_str().unwrap().to_owned(),
                    entry(f)["line"].as_u64().unwrap(),
                    entry(f)["column"].as_u64().unwrap(),
                    entry(f)["end_column"].as_u64().unwrap(),
                )
            })
            .collect();
        assert_eq!(
            marked,
            [
                (
                    "author holds a placeholder value written by opentide new".to_owned(),
                    4,
                    11,
                    20
                ),
                (
                    "description holds a placeholder value written by opentide new".to_owned(),
                    6,
                    1,
                    12
                ),
                (
                    "surface[1] holds a placeholder value written by opentide new".to_owned(),
                    10,
                    5,
                    6
                ),
            ]
        );
        // #1614: a compact sequence, its items at their key's own indent,
        // is labelled after that key too, at the top level and nested.
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "name: A\nmetadata:\n  uuid: {U1}\n  tags:\n  - a\n  - b  # opentide:placeholder\nsurface:\n- x\n- Y  # opentide:placeholder\n"
            ),
        );
        let compact = run(&fs, &LintConfig::default(), &options());
        let messages: Vec<String> = compact
            .findings
            .iter()
            .filter(|f| f.code() == "placeholder")
            .map(|f| entry(f)["message"].as_str().unwrap().to_owned())
            .collect();
        assert_eq!(
            messages,
            [
                "tags[1] holds a placeholder value written by opentide new",
                "surface[1] holds a placeholder value written by opentide new",
            ]
        );
        // Every field a finding has, and none of a file name finding's.
        assert_eq!(
            keys(&report.findings[0]),
            [
                "assumes",
                "check",
                "code",
                "column",
                "end_column",
                "end_line",
                "explain",
                "field_path",
                "fix",
                "group",
                "help",
                "level_from",
                "line",
                "message",
                "path",
                "severity",
                "uuid",
                "yaml_line",
            ]
        );
    }

    #[test]
    fn a_file_in_a_subfolder_is_reported_once() {
        let fs = workspace();
        fs.write("/ws/objects/rules/team/r.yaml", rule(U1, "R"));
        let report = run(&fs, &LintConfig::default(), &options());
        assert_eq!(
            codes(&report),
            [("nested_object_file", "objects/rules/team/r.yaml")]
        );
        assert!(entry(&report.findings[0])["message"]
            .as_str()
            .unwrap()
            .starts_with("objects/rules/team/r.yaml is in a subfolder of objects/rules and is not an object instance"));
        assert_eq!(report.summary.unwrap().files, 0);
    }

    /// A rule with a block for two platforms, and a comment in Sentinel's.
    fn two_blocks(comment: &str) -> String {
        rule(U1, "Two").replacen(
            "configurations: {}",
            &format!(
                "configurations:\n  splunk:\n    status: PRODUCTION\n  sentinel:\n    \
                 query: a # opentide:allow {comment}"
            ),
            1,
        )
    }

    /// The level that counts is the one of the block the comment is in.
    #[test]
    fn a_comment_on_a_lint_that_is_off_in_its_block_is_not_unused() {
        for (platform, unused) in [("splunk", 1), ("sentinel", 0)] {
            let fs = workspace();
            let code = "kql_unscoped_search";
            fs.write(
                "/ws/objects/rules/two.yaml",
                two_blocks(&format!("{code} -- why")),
            );
            let config = config(&format!(
                "[[overrides]]\nname = \"quiet\"\nconditions = {{ platforms = [\"{platform}\"] }}\n\
                 codes = {{ {code} = \"off\" }}\n"
            ));
            let report = run(&fs, &config, &options());
            let found = codes(&report);
            let count = found.iter().filter(|one| one.0 == "allow_unused").count();
            assert_eq!(count, unused, "{platform}: {found:?}");
        }
    }

    /// What the comments of an object do to the findings a host shows on it.
    #[test]
    fn the_editors_findings_are_settled_as_lints() {
        use opentide_workspace::lint::levels::{Levels, Shown};

        let settled = |toml: &str, comment: &str, shown: &[Shown<'_>], rejected: bool| {
            let fs = workspace();
            fs.write("/ws/.opentide/configurations/lint.toml", toml);
            let roots = RootOptions {
                repo: Some(PathBuf::from(ROOT)),
                cwd: PathBuf::from(ROOT),
                ..RootOptions::default()
            };
            let workspace =
                Workspace::open(Arc::new(fs), opentide_workspace::Options { roots }).unwrap();
            let levels = Levels::of_configuration(&workspace);
            let (allowed, faults) = levels.settle(None, &two_blocks(comment), shown, rejected);
            let faults: Vec<String> = faults.into_iter().map(|one| one.code).collect();
            (allowed, faults)
        };
        // The line of the comment.
        let text = two_blocks("x");
        let line = text
            .lines()
            .position(|line| line.contains("opentide:allow"))
            .unwrap()
            + 1;
        let shown = |code: &'static str, error: bool| Shown {
            code,
            field_path: &[],
            line,
            error,
        };
        let code = "kql_unscoped_search";
        let one = [shown(code, false)];
        let why = "kql_unscoped_search -- why";
        let none: Vec<String> = Vec::new();
        assert_eq!(settled("", why, &one, false), (vec![true], none.clone()));
        // `validate`'s error, and a code that is no lint's.
        assert_eq!(
            settled("", why, &[shown(code, true)], false),
            (vec![false], none.clone())
        );
        let other = [shown("invalid_ref", false), one[0]];
        assert_eq!(
            settled("", why, &other, false),
            (vec![false, true], none.clone())
        );
        // A finding about a comment is allowed by none.
        let missing = [shown("allow_code_unknown", false)];
        let answer = settled("", "allow_code_unknown -- why", &missing, false);
        assert_eq!(answer, (vec![false], none.clone()));
        // Nothing there.
        let unused = vec!["allow_unused".to_owned()];
        assert_eq!(settled("", why, &[], false), (vec![], unused.clone()));
        assert_eq!(settled("", why, &[], true), (vec![], none.clone()));
        for off in [
            "[queries]\nenabled = false\n",
            "[rules]\nenabled = false\n",
            "[codes]\nallow_unused = \"off\"\n",
        ] {
            assert_eq!(
                settled(off, why, &[], false),
                (vec![], none.clone()),
                "{off}"
            );
        }
        // A lint the editor does not show, one that it does, and one about comments.
        for (code, expected) in [
            ("name_missing", &none),
            ("filename_mismatch", &unused),
            ("allow_reason_missing", &unused),
        ] {
            let (_, faults) = settled("", &format!("{code} -- why"), &[], false);
            assert_eq!(&faults, expected, "{code}");
        }
    }

    /// Only its place is looked at: a comment on another lint is not unused.
    #[test]
    fn a_comment_allows_a_file_in_a_subfolder() {
        let fs = workspace();
        let text = rule(U1, "R");
        let path = "objects/rules/team/r.yaml";
        fs.write(
            "/ws/objects/rules/team/r.yaml",
            format!("# opentide:allow nested_object_file, name_missing -- kept here\n{text}"),
        );
        let report = run(&fs, &LintConfig::default(), &options());
        assert_eq!(codes(&report), []);
        assert_eq!(report.allowed.len(), 1);
        assert_eq!(report.allowed[0].finding.path(), path);
        assert_eq!(report.allowed[0].finding.code(), "nested_object_file");
        assert_eq!(report.allowed[0].comment_line, 1);
        // On the first line of the object, where the finding is. Its UUID is
        // no object's.
        let nested = entry(&report.allowed[0].finding);
        assert_eq!(nested["line"], 2);
        assert_eq!(nested["uuid"], serde_json::Value::Null);

        // The check that looks for it did not run.
        let checks = vec![LintCheck::Rules];
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                checks,
                ..options()
            },
        );
        assert_eq!(codes(&report), []);
        assert_eq!(report.allowed.len(), 0);
    }

    #[test]
    fn lint_toml_sets_styles_patterns_severities_and_checks() {
        let fs = workspace();
        fs.write("/ws/objects/rules/Rule One.yaml", rule(U1, "Rule One"));
        fs.write("/ws/objects/threats/t.yaml", rule(U2, "T 2"));
        let config = config(
            "[filenames]\nstyle = \"slug\"\nseverity = \"error\"\n[filenames.rules]\nstyle = \"name\"\npattern = \"R-.*\"\n[metadata]\nenabled = false\n",
        );
        let report = run(&fs, &config, &options());
        assert_eq!(
            report
                .findings
                .iter()
                .map(|f| (f.code(), f.severity(), f.path()))
                .collect::<Vec<_>>(),
            // Threats come first: lint reads threats, objectives, rules.
            [
                ("filename_mismatch", "error", "objects/threats/t.yaml"),
                ("filename_pattern", "error", "objects/rules/Rule One.yaml"),
            ]
        );
        assert_eq!(
            entry(&report.findings[1])["help"],
            "rename the file so its name matches the pattern R-.* (https://opentide.org/docs/cli/lint-rules/filename_pattern/)"
        );
        assert_eq!(report.findings[1].diagnostic.severity, Severity::Error);
        assert!(!report.checks.contains(&LintCheck::Metadata));
        // `--check` runs a check the file disables.
        let named = run(
            &fs,
            &config,
            &LintOptions {
                checks: vec![LintCheck::Metadata],
                ..options()
            },
        );
        assert_eq!(named.checks, [LintCheck::Metadata]);
        assert!(named.findings.is_empty());
    }

    #[test]
    fn a_file_is_also_read_from_the_working_directory() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/b.yaml", rule(U2, "A"));
        // Another `b.yaml`, which a bare name would also match.
        fs.write(
            "/ws/objects/threats/b.yaml",
            "name: T\nmetadata:\n  uuid: 33333333-3333-4333-8333-333333333333\n  schema: threat::1.0\n  author: me\n  organisation: us\n",
        );
        // #1614: run from `objects/rules`, `--file ./b.yaml` is a path (not a
        // bare name, which any folder's `b.yaml` would match): it names the
        // file there, from the working directory, not from the workspace.
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                files: vec!["./b.yaml".to_owned()],
                cwd: PathBuf::from("/ws/objects/rules"),
                ..options()
            },
        );
        assert_eq!(report.scope, Some("selected"), "{:?}", report.message);
        assert!(report.unmatched.is_empty(), "{:?}", report.unmatched);
        assert_eq!(
            codes(&report),
            [("filename_mismatch", "objects/rules/b.yaml")]
        );
        assert_eq!(report.summary.unwrap().files, 1);
    }

    #[test]
    fn a_narrowed_run_outside_a_workspace_offers_no_setup() {
        // #1614: no `objects/` and no `.opentide/`: a full run offers
        // `opentide setup`, a `--changed` run with nothing changed does not.
        let fs = MemoryFs::new();
        fs.create_dir("/ws/notes");
        let full = run(&fs, &LintConfig::default(), &options());
        assert_eq!(
            full.next_actions
                .iter()
                .map(|action| action.command.as_str())
                .collect::<Vec<_>>(),
            ["opentide setup"]
        );
        let changed = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                changed: Some(Changed::Files {
                    files: Vec::new(),
                    warning: None,
                }),
                ..options()
            },
        );
        assert_eq!(changed.scope, Some("changed"));
        assert!(
            changed.next_actions.is_empty(),
            "{:?}",
            changed.next_actions
        );
    }

    #[test]
    fn the_options_show_every_field_but_the_query_check_itself() {
        let options = LintOptions {
            checks: vec![LintCheck::Metadata],
            strict: true,
            files: vec!["a.yaml".to_owned()],
            ..options()
        };
        // #1614: `Debug` names each option; the query check only by whether
        // it is set.
        let shown = format!("{options:?}");
        assert!(shown.starts_with("LintOptions { "), "{shown}");
        for field in [
            "checks: [Metadata]",
            "strict: true",
            "files: [\"a.yaml\"]",
            "cwd: \"/ws\"",
            "query_check: false",
        ] {
            assert!(shown.contains(field), "{field} in {shown}");
        }
    }

    #[test]
    fn the_outcome_counts_each_severity_when_there_are_several() {
        let fs = workspace();
        // A file name that is not the slug (a warning) and no
        // `configurations` (a note).
        fs.write(
            "/ws/objects/rules/x.yaml",
            format!("name: A\nmetadata:\n  uuid: {U1}\n  schema: rule::1.1\n  author: me\n  organisation: us\nresponse: {{}}\n"),
        );
        let report = run(&fs, &LintConfig::default(), &options());
        // #1614: two kinds are each counted; nothing fixed is not shown.
        assert_eq!(
            report.outcome.as_deref(),
            Some("2 findings in 1 file · 1 warning, 1 note")
        );
        assert!(!report.outcome_ok);
    }

    /// The queries check's engine, standing in: one code, as a warning and as a note.
    struct Both(&'static str);

    impl opentide_workspace::lint::LintQueryCheck for Both {
        fn check(
            &self,
            _: &Path,
            relative: &str,
            uuid: Option<&str>,
            _: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            let found = [Severity::Warning, Severity::Info].map(|severity| {
                let engine = opentide_workspace::Diagnostic::new(self.0, severity, "finding");
                LintFinding::from_engine(relative, uuid, engine)
            });
            Ok(found.into())
        }
    }

    /// What the engine reports as a note is the lint's note case: its level is the
    /// case's, and the outcome counts each level by its name.
    #[test]
    fn a_note_of_the_engine_has_the_level_of_the_note_case() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let run = |code: &'static str, lint_toml: &str| {
            let engine = Both(code);
            let options = LintOptions {
                checks: vec![LintCheck::Queries],
                query_check: Some(&engine),
                ..options()
            };
            run(&fs, &config(lint_toml), &options)
        };
        let report = run("lucene_bare_term", "");
        let mut levels: Vec<&str> = report.findings.iter().map(LintFinding::severity).collect();
        levels.sort_unstable();
        assert_eq!(levels, ["info", "warning"]);
        // A lint without a note case has one level, whatever the engine said.
        let report = run(
            "kql_unscoped_search",
            "[codes]\nkql_unscoped_search = \"advisory\"\n",
        );
        assert_eq!(report.outcome.as_deref(), Some("2 findings in 1 file"));
    }

    /// The outcome counts advisories, one or several.
    #[test]
    fn the_outcome_names_advisories_in_the_plural() {
        let outcome = |codes: &'static [&'static str]| {
            let fs = workspace();
            fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
            let engine = Engine(codes);
            let options = LintOptions {
                checks: vec![LintCheck::Queries],
                query_check: Some(&engine),
                ..options()
            };
            let lint_toml = "[codes]\nkql_unscoped_search = \"advisory\"\nkql_table_not_declared = \"advisory\"\n\
                             kql_join_summarize_before_project = \"warning\"\n";
            run(&fs, &config(lint_toml), &options).outcome.unwrap()
        };
        assert_eq!(
            outcome(&["kql_unscoped_search", "kql_join_summarize_before_project"]),
            "2 findings in 1 file · 1 warning, 1 advisory"
        );
        assert_eq!(
            outcome(&[
                "kql_unscoped_search",
                "kql_table_not_declared",
                "kql_join_summarize_before_project"
            ]),
            "3 findings in 1 file · 1 warning, 2 advisories"
        );
    }

    /// A field path names a platform only under `configurations`.
    #[test]
    fn the_platform_of_a_finding_is_its_blocks() {
        use opentide_workspace::lint::levels::block_platform;
        let path = |keys: &[&str]| keys.iter().map(|key| (*key).to_owned()).collect::<Vec<_>>();
        for (keys, platform) in [
            (&["configurations", "splunk", "query"][..], Some("splunk")),
            (&["configurations", "splunk"], Some("splunk")),
            (&["configurations"], None),
            (&["metadata", "tlp"], None),
            (&[], None),
        ] {
            assert_eq!(block_platform(&path(keys)), platform, "{keys:?}");
        }
    }

    /// Only a condition on the priority makes a rule's levels follow another file.
    #[test]
    fn levels_follow_objectives_where_a_condition_reads_the_priority() {
        use opentide_workspace::lint::levels::Levels;
        for (condition, follows) in [
            ("objective_priority = [\"High\"]", true),
            ("severity = [\"High\"]", false),
        ] {
            let fs = workspace();
            fs.write(
                "/ws/.opentide/configurations/lint.toml",
                format!("[[overrides]]\nname = \"it\"\nconditions = {{ {condition} }}\ncodes = {{ performance = \"off\" }}\n"),
            );
            let workspace = Workspace::open(
                Arc::new(fs) as Arc<dyn FileSystem>,
                opentide_workspace::Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from(ROOT)),
                        cwd: PathBuf::from(ROOT),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap();
            let levels = Levels::of_configuration(&workspace);
            assert_eq!(levels.follows_objectives(), follows, "{condition}");
        }
        assert!(!Levels::default().follows_objectives());
    }

    #[test]
    fn names_taken_by_the_uuid_prefix_take_a_counter() {
        let fs = workspace();
        // #1614: four objects of one name whose UUIDs share their first
        // eight characters.
        for (file, uuid) in [
            ("w", "11111111-1111-4111-8111-111111111111"),
            ("x", "11111111-2222-4222-8222-222222222222"),
            ("y", "11111111-3333-4333-8333-333333333333"),
            ("z", "11111111-4444-4444-8444-444444444444"),
        ] {
            fs.write(format!("/ws/objects/rules/{file}.yaml"), rule(uuid, "A"));
        }
        let report = run(&fs, &LintConfig::default(), &options());
        let mut expected: Vec<String> = report
            .findings
            .iter()
            .map(|finding| entry(finding)["expected"].as_str().unwrap().to_owned())
            .collect();
        expected.sort();
        assert_eq!(
            expected,
            [
                "objects/rules/a-11111111-1.yaml",
                "objects/rules/a-11111111-2.yaml",
                "objects/rules/a-11111111.yaml",
                "objects/rules/a.yaml",
            ]
        );
    }

    /// #2844: three files of one name and one UUID prefix. `--fix` renames two
    /// of them to the collision names; the next run keeps those names instead of
    /// handing them out again in the order the files now sort in.
    #[test]
    fn a_file_on_its_collision_name_keeps_it_and_fix_converges() {
        let fs = workspace();
        let uuid = "11111111-1111-4111-8111-111111111111";
        for file in ["a", "a-1", "a-2"] {
            fs.write(format!("/ws/objects/rules/{file}.yaml"), rule(uuid, "A"));
        }
        let fixing = LintOptions {
            fix: true,
            ..options()
        };
        let first = run(&fs, &LintConfig::default(), &fixing);
        assert_eq!(first.fixed, 2, "{:?}", codes(&first));
        let second = run(&fs, &LintConfig::default(), &fixing);
        assert!(
            second.findings.is_empty(),
            "a second run still finds {:?}",
            codes(&second)
        );
        assert_eq!(second.fixed, 0);
    }

    /// A file is on its collision name only when what follows `{stem}-{uuid[:8]}-` is a counter:
    /// an empty or a non-numeric rest is another name, and the file is renamed.
    #[test]
    fn a_file_is_on_its_collision_name_only_with_a_counter_after_it() {
        for (file, in_place) in [
            ("a-11111111", true),
            ("a-11111111-2", true),
            ("a-11111111-", false),
            ("a-11111111-x", false),
            ("a-11111111-2x", false),
        ] {
            let fs = workspace();
            // The first object holds `a`; the second wants `a-11111111`.
            fs.write("/ws/objects/rules/a.yaml", rule(U2, "A"));
            fs.write(format!("/ws/objects/rules/{file}.yaml"), rule(U1, "A"));
            let report = run(&fs, &LintConfig::default(), &options());
            let found: Vec<String> = report
                .findings
                .iter()
                .map(|finding| entry(finding)["expected"].as_str().unwrap().to_owned())
                .collect();
            if in_place {
                assert!(found.is_empty(), "{file}: {found:?}");
            } else {
                assert_eq!(found, ["objects/rules/a-11111111.yaml"], "{file}");
            }
        }
    }

    #[test]
    fn file_narrows_every_check_but_stems_still_collide() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/b.yaml", rule(U2, "A"));
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                files: vec!["objects/rules/b.yaml".to_owned()],
                ..options()
            },
        );
        assert_eq!(report.scope, Some("selected"));
        assert_eq!(
            codes(&report),
            [("filename_mismatch", "objects/rules/b.yaml")]
        );
        assert_eq!(
            entry(&report.findings[0])["expected"],
            "objects/rules/a-22222222.yaml"
        );
        assert_eq!(report.summary.unwrap().files, 1);
        assert_eq!(
            report.next_actions[0].command,
            "opentide lint --fix --file objects/rules/b.yaml"
        );
        // A target that selects nothing fails the run and is named.
        let missing = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                files: vec!["objects/rules/none.yaml".to_owned()],
                ..options()
            },
        );
        assert_eq!(missing.exit_code, 1);
        assert_eq!(missing.unmatched, ["objects/rules/none.yaml"]);
        assert_eq!(
            missing.message,
            "No object file directly in objects/threats, objects/objectives, objects/rules matched: objects/rules/none.yaml"
        );
        assert!(missing.summary.is_none());
        let payload = missing.payload();
        assert_eq!(
            payload.keys().copied().collect::<Vec<_>>(),
            [
                "path",
                "checks",
                "findings",
                "count",
                "fixed",
                "allowed",
                "skipped",
                "unmatched"
            ]
        );
    }

    #[test]
    fn stems_that_differ_only_in_case_collide_in_one_folder() {
        const U3: &str = "33333333-3333-4333-8333-333333333333";
        const U4: &str = "44444444-4444-4444-8444-444444444444";
        let fs = workspace();
        fs.write("/ws/objects/rules/Rule One.yaml", rule(U1, "Rule One"));
        fs.write("/ws/objects/rules/x.yaml", rule(U2, "RULE ONE"));
        // Lowercase, not casefold: `ß` and `ss` are two names.
        fs.write("/ws/objects/rules/Straße.yaml", rule(U3, "Straße"));
        fs.write("/ws/objects/rules/y.yaml", rule(U4, "STRASSE"));
        let config = config("[filenames]\nstyle = \"name\"\n");
        let report = run(&fs, &config, &options());
        let mut expected: Vec<(&str, &str)> = report
            .findings
            .iter()
            .filter(|finding| finding.code() == "filename_mismatch")
            .map(|finding| (finding.path(), finding.entry.expected.as_deref().unwrap()))
            .collect();
        expected.sort_unstable();
        assert_eq!(
            expected,
            [
                (
                    "objects/rules/x.yaml",
                    "objects/rules/RULE ONE-22222222.yaml"
                ),
                ("objects/rules/y.yaml", "objects/rules/STRASSE.yaml"),
            ]
        );
    }

    /// #1957: a NUL in a `--file` value once emptied the quoted flags, and
    /// the rename step fell back to a bare `opentide lint --fix`, which
    /// renames every file in the workspace. The step keeps the scope.
    #[test]
    fn the_rename_step_keeps_a_file_flag_that_holds_a_nul() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/é\0😀.yaml",
            rule(U1, "Sentinel KQL Rule"),
        );
        fs.write("/ws/objects/rules/other.yaml", rule(U2, "Other Rule"));
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                files: vec!["objects/rules/é\0😀.yaml".to_owned()],
                ..options()
            },
        );
        assert_eq!(report.scope, Some("selected"));
        assert_eq!(
            codes(&report),
            [("filename_mismatch", "objects/rules/é\0😀.yaml")]
        );
        let commands: Vec<&str> = report
            .next_actions
            .iter()
            .map(|next| next.command.as_str())
            .collect();
        assert_eq!(
            commands,
            [r#"opentide lint --fix --file "objects/rules/é\0😀.yaml""#]
        );
    }

    #[test]
    fn changed_narrows_to_the_hosts_diff_and_refuses_with_file() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/x.yaml", rule(U2, "B"));
        let report = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                changed: Some(Changed::Files {
                    files: vec![PathBuf::from("/ws/objects/rules/a.yaml")],
                    warning: None,
                }),
                ..options()
            },
        );
        assert_eq!(report.scope, Some("changed"));
        assert!(report.findings.is_empty());
        assert_eq!(report.summary.unwrap().files, 1);
        // #1614: a narrowed run that linted a file says so, not that there
        // was nothing to lint.
        assert_eq!(report.outcome.as_deref(), Some("1 file clean"));
        let nothing = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                changed: Some(Changed::Files {
                    files: Vec::new(),
                    warning: Some("no commit yet".to_owned()),
                }),
                ..options()
            },
        );
        assert_eq!(
            nothing.outcome.as_deref(),
            Some("No changed object file to lint")
        );
        assert_eq!(nothing.warnings, ["no commit yet"]);
        // #1614: nothing to lint in a workspace is not a missing workspace.
        assert!(
            nothing.next_actions.is_empty(),
            "{:?}",
            nothing.next_actions
        );
        let failed = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                changed: Some(Changed::Failed {
                    message: "--changed needs a git checkout".to_owned(),
                    exit_code: 1,
                }),
                ..options()
            },
        );
        assert_eq!((failed.exit_code, failed.failure_code), (1, None));
        let both = run(
            &fs,
            &LintConfig::default(),
            &LintOptions {
                changed: Some(Changed::Failed {
                    message: String::new(),
                    exit_code: 1,
                }),
                files: vec!["a.yaml".to_owned()],
                ..options()
            },
        );
        assert_eq!(both.exit_code, 2);
        assert_eq!(both.failure_code, Some("usage_error"));
        assert_eq!(both.message, "--changed cannot be combined with --file");
    }

    /// #1614: `lint_file` reads a relative path against the workspace root,
    /// never against the process's working directory. The path below names
    /// the file from the working directory (as `../` up to `/`, then the
    /// root), and names nothing from the root, which is deeper than the
    /// working directory.
    #[cfg(unix)]
    #[test]
    fn lint_file_reads_a_relative_path_against_the_root() {
        use opentide_workspace::OsFs;
        use opentide_workspace::lint::lint_file;
        let cwd = std::env::current_dir().unwrap();
        let up = cwd.components().count().saturating_sub(1);
        let dir = tempfile::tempdir().unwrap();
        let mut root = dir.path().to_path_buf();
        // Deeper than the working directory, so `up` steps stay inside it.
        for _ in 0..=up {
            root.push("d");
        }
        std::fs::create_dir_all(root.join("objects/rules")).unwrap();
        std::fs::write(root.join("objects/rules/wrong-name.yaml"), rule(U1, "A")).unwrap();
        let file_codes = |file: &Path| -> Vec<String> {
            lint_file(&OsFs, &root, &LintConfig::default(), file)
                .iter()
                .map(|finding| finding.code().to_owned())
                .collect()
        };
        // From the root: the file, with its name finding.
        assert_eq!(
            file_codes(Path::new("objects/rules/wrong-name.yaml")),
            ["filename_mismatch"]
        );
        // From the working directory only: nothing.
        let from_cwd = Path::new(&"../".repeat(up))
            .join(root.strip_prefix("/").unwrap())
            .join("objects/rules/wrong-name.yaml");
        assert_eq!(
            std::fs::canonicalize(&from_cwd).unwrap(),
            std::fs::canonicalize(root.join("objects/rules/wrong-name.yaml")).unwrap()
        );
        assert!(file_codes(&from_cwd).is_empty(), "{from_cwd:?}");
    }

    #[test]
    fn one_file_gets_the_editors_file_name_and_metadata_findings() {
        use opentide_workspace::lint::lint_file;
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        // Shares A's name: expected with its UUID's prefix; no organisation.
        fs.write(
            "/ws/objects/rules/a-v2.yaml",
            format!("name: A\nmetadata:\n  uuid: {U2}\n  author: me\n"),
        );
        fs.write("/ws/objects/rules/team/n.yaml", rule(U2, "N"));
        let found = lint_file(
            &fs,
            Path::new(ROOT),
            &LintConfig::default(),
            Path::new("/ws/objects/rules/a-v2.yaml"),
        );
        assert_eq!(
            found
                .iter()
                .map(|f| (f.code(), f.entry.expected.as_deref().unwrap_or("")))
                .collect::<Vec<_>>(),
            [
                ("metadata_recommended", ""),
                ("filename_mismatch", "objects/rules/a-22222222.yaml"),
            ]
        );
        assert_eq!(found[0].diagnostic.severity, Severity::Info);
        // A rule without `response`: the editor shows lint's note, as
        // `opentide lint` reports it (language-server #250).
        fs.write(
            "/ws/objects/rules/b.yaml",
            "name: B\nmetadata:\n  uuid: 33333333-3333-4333-8333-333333333333\n  schema: rule::1.1\n  author: me\n  organisation: us\nconfigurations: {}\n",
        );
        let recommended = lint_file(
            &fs,
            Path::new(ROOT),
            &LintConfig::default(),
            Path::new("/ws/objects/rules/b.yaml"),
        );
        assert_eq!(
            recommended
                .iter()
                .map(LintFinding::code)
                .collect::<Vec<_>>(),
            ["recommended_field_missing"]
        );
        assert_eq!(recommended[0].diagnostic.severity, Severity::Info);
        assert_eq!(recommended[0].diagnostic.field_path, ["response"]);
        assert!(
            lint_file(
                &fs,
                Path::new(ROOT),
                &config("[recommended]\nenabled = false\n"),
                Path::new("/ws/objects/rules/b.yaml"),
            )
            .is_empty()
        );
        assert!(
            lint_file(
                &fs,
                Path::new(ROOT),
                &LintConfig::default(),
                Path::new("/ws/objects/rules/a.yaml")
            )
            .is_empty()
        );
        // Not an object file: nothing; the checks lint.toml disables: nothing.
        assert!(
            lint_file(
                &fs,
                Path::new(ROOT),
                &LintConfig::default(),
                Path::new("/ws/objects/rules/team/n.yaml")
            )
            .is_empty()
        );
        let off = config("[filenames]\nenabled = false\n[metadata]\nenabled = false\n");
        assert!(
            lint_file(
                &fs,
                Path::new(ROOT),
                &off,
                Path::new("/ws/objects/rules/a-v2.yaml")
            )
            .is_empty()
        );
    }

    /// The workspace of [`readers`] with these files in its configuration folder.
    fn configured(files: &[(&str, &str)]) -> Workspace {
        let fs = Arc::new(readers());
        for (path, text) in files {
            fs.write(format!("/ws/.opentide/configurations/{path}"), *text);
        }
        let roots = RootOptions {
            repo: Some(ROOT.into()),
            cwd: ROOT.into(),
            ..RootOptions::default()
        };
        Workspace::open(fs, opentide_workspace::Options { roots }).unwrap()
    }

    /// `--plan` knows it too, and has one row for the lint, not one for each case.
    #[test]
    fn a_plan_has_an_unknown_table_at_the_level_the_workspace_gives_it() {
        let row = |files: &[(&str, &str)]| {
            let file = Path::new("/ws/objects/rules/a.yaml");
            let plan = configured(files).lint_plan(&LintConfig::default(), file, None);
            let plan = plan.unwrap();
            let lints = plan.blocks[0].lints.iter();
            lints
                .filter(|lint| lint.code == "kql_unknown_table")
                .map(|lint| (lint.level, lint.from.clone()))
                .collect::<Vec<_>>()
        };
        let none = "default: the workspace has no visibility.toml".to_owned();
        assert_eq!(row(&[]), [("info", none)]);
        assert_eq!(
            row(&[("visibility.toml", "")]),
            [("warning", "default".to_owned())]
        );
    }

    /// The levels a host asks for know whether the workspace has a
    /// `visibility.toml`, or are told that it supplies one.
    #[test]
    fn an_unknown_table_is_a_note_for_a_host_until_there_is_a_visibility_toml() {
        use opentide_workspace::lint::Levels;
        let level = |levels: &Levels| {
            let found = levels.level_of(None, "kql_unknown_table", false, &[], None);
            found.unwrap().level.name()
        };
        let levels = |files: &[(&str, &str)]| Levels::of_configuration(&configured(files));
        let settings = ("lint.toml", "[codes]\nkql_unknown_table = \"advisory\"\n");
        assert_eq!(level(&levels(&[])), "info");
        assert_eq!(level(&levels(&[("visibility.toml", "")])), "warning");
        assert_eq!(level(&levels(&[settings])), "advisory");
        assert_eq!(level(&levels(&[]).supplied(true)), "warning");
        assert_eq!(level(&levels(&[]).supplied(false)), "info");
        // Supplying none takes nothing from a workspace that has one, and
        // supplying one leaves the settings.
        let has = levels(&[("visibility.toml", "")]);
        assert_eq!(level(&has.supplied(false)), "warning");
        assert_eq!(level(&levels(&[settings]).supplied(true)), "advisory");
    }

    /// The language server's lint (#926): `lint_file`'s findings on the
    /// files it names, or on every object file, in one run that reads the
    /// objects from the workspace's own parse.
    #[test]
    fn the_editor_lint_reads_the_workspace_s_parse() {
        use opentide_workspace::lint::lint_file;
        let fs = Arc::new(workspace());
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write(
            "/ws/objects/rules/a-v2.yaml",
            format!("name: A\nmetadata:\n  uuid: {U2}\n  author: me\n"),
        );
        let workspace = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            opentide_workspace::Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from(ROOT)),
                    cwd: PathBuf::from(ROOT),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        let v2 = PathBuf::from("/ws/objects/rules/a-v2.yaml");
        let shown = |found: &[LintFinding]| {
            found
                .iter()
                .map(|f| (f.code().to_owned(), f.path().to_owned()))
                .collect::<Vec<_>>()
        };
        let on_disk = lint_file(fs.as_ref(), Path::new(ROOT), &LintConfig::default(), &v2);
        let expected = vec![
            (
                "metadata_recommended".to_owned(),
                "objects/rules/a-v2.yaml".to_owned(),
            ),
            (
                "filename_mismatch".to_owned(),
                "objects/rules/a-v2.yaml".to_owned(),
            ),
        ];
        assert_eq!(shown(&on_disk), expected);
        assert_eq!(
            shown(&workspace.editor_lint(Some(std::slice::from_ref(&v2)), None)),
            expected
        );
        assert_eq!(
            shown(&workspace.lint_file(&LintConfig::default(), &v2, None)),
            expected
        );
        // A run over every file places its findings in the parse's text: no
        // object file is read again, not even one with a finding (#4816).
        fs.reset_reads();
        let every = workspace.editor_lint(None, None);
        assert_eq!(shown(&every), expected);
        assert!(
            every.iter().any(|found| found.diagnostic.line.is_some()),
            "{every:?}"
        );
        let objects: Vec<PathBuf> = fs
            .reads()
            .into_keys()
            .filter(|path| path.starts_with("/ws/objects"))
            .collect();
        assert!(objects.is_empty(), "read again: {objects:?}");
        assert!(workspace.editor_lint(Some(&[]), None).is_empty());
        // The file fixed on disk, the workspace not told: lint reads it
        // from the disk, the editor's from the workspace's parse.
        fs.write("/ws/objects/rules/a-v2.yaml", rule(U2, "A v2"));
        assert!(lint_file(fs.as_ref(), Path::new(ROOT), &LintConfig::default(), &v2).is_empty());
        assert_eq!(shown(&workspace.editor_lint(Some(&[v2]), None)), expected);
    }

    #[test]
    fn no_workspace_points_at_setup() {
        let fs = MemoryFs::new();
        fs.create_dir("/ws");
        let report = run(&fs, &LintConfig::default(), &options());
        assert_eq!(
            report.outcome.as_deref(),
            Some("Catalogue lint passed, but found no object files under ./")
        );
        assert_eq!(report.next_actions[0].command, "opentide setup");
    }

    #[test]
    fn the_workspace_reads_its_lint_toml_and_refuses_one_it_cannot_use() {
        let fs = Arc::new(workspace());
        fs.write("/ws/objects/rules/r.yaml", rule(U1, "Other"));
        fs.write(
            "/ws/.opentide/configurations/lint.toml",
            "[filenames]\nstyle = \"none\"\n",
        );
        let open = |fs: &Arc<MemoryFs>| {
            Workspace::open(
                Arc::clone(fs) as Arc<dyn FileSystem>,
                opentide_workspace::Options {
                    roots: RootOptions {
                        repo: Some(PathBuf::from(ROOT)),
                        cwd: PathBuf::from(ROOT),
                        ..RootOptions::default()
                    },
                },
            )
            .unwrap()
        };
        let report = open(&fs).lint(None, &options());
        assert!(report.findings.is_empty(), "{:?}", codes(&report));
        fs.write(
            "/ws/.opentide/configurations/lint.toml",
            "[filenames]\nstyle = \"camel\"\n",
        );
        let refused = open(&fs).lint(None, &options());
        assert_eq!(refused.exit_code, 2);
        assert!(
            refused.message.contains("style must be one of"),
            "{}",
            refused.message
        );
    }

    /// A queries finding names its rule: the SARIF result's
    /// `logicalLocations` (and every other report) read the diagnostic's
    /// `object_uuid`, as 0.28.1's does.
    #[test]
    fn an_engine_finding_carries_its_rules_uuid() {
        let engine = opentide_workspace::Diagnostic::new(
            "kql_unknown_table",
            Severity::Warning,
            "unknown table",
        );
        let finding = LintFinding::from_engine("objects/rules/r.yaml", Some(U1), engine.clone());
        assert_eq!(finding.diagnostic.object_uuid, U1);
        assert_eq!(entry(&finding)["uuid"], serde_json::json!(U1));
        let without = LintFinding::from_engine("objects/rules/r.yaml", None, engine);
        assert_eq!(without.diagnostic.object_uuid, "");
    }

    /// The queries check's calls: each file's text, and whether lint handed
    /// the check its parse (`check_parsed`) or left it to parse (`check`).
    #[derive(Default)]
    struct Counting {
        calls: std::sync::Mutex<Vec<(String, bool)>>,
    }

    impl opentide_workspace::lint::LintQueryCheck for Counting {
        fn check(
            &self,
            _: &Path,
            relative: &str,
            _: Option<&str>,
            _: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            self.calls
                .lock()
                .unwrap()
                .push((relative.to_owned(), false));
            Ok(Vec::new())
        }

        fn check_parsed(
            &self,
            _: &Path,
            relative: &str,
            _: Option<&str>,
            text: &str,
            document: &opentide_schema::node::Document,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            assert_eq!(document.source(), text, "the parse is the text's");
            self.calls.lock().unwrap().push((relative.to_owned(), true));
            Ok(Vec::new())
        }
    }

    /// #1233: lint parses each object file once. The queries check gets the
    /// tree lint read the file into, through [`lint`] and through
    /// [`Workspace::lint`] (which reads the files as `lint` does); a file
    /// that does not parse is not checked. [`Workspace::lint_just_opened`]
    /// hands it the workspace's own parse, and [`Workspace::lint`] reads what
    /// changed since the workspace was opened.
    #[test]
    fn the_queries_check_reads_the_parse_lint_made() {
        let fs = Arc::new(workspace());
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/b.yaml", rule(U2, "B"));
        fs.write("/ws/objects/rules/c.yaml", "name: [unclosed\n");
        let check = Counting::default();
        let options = LintOptions {
            checks: vec![LintCheck::Queries],
            query_check: Some(&check),
            ..options()
        };
        let sorted = |check: &Counting| {
            let mut calls = std::mem::take(&mut *check.calls.lock().unwrap());
            calls.sort();
            calls
        };
        let expected = [
            ("objects/rules/a.yaml".to_owned(), true),
            ("objects/rules/b.yaml".to_owned(), true),
        ];
        run(&fs, &LintConfig::default(), &options);
        assert_eq!(sorted(&check), expected);
        let workspace = Workspace::open(
            Arc::clone(&fs) as Arc<dyn FileSystem>,
            opentide_workspace::Options {
                roots: RootOptions {
                    repo: Some(PathBuf::from(ROOT)),
                    cwd: PathBuf::from(ROOT),
                    ..RootOptions::default()
                },
            },
        )
        .unwrap();
        workspace.lint(None, &options);
        assert_eq!(sorted(&check), expected);
        // A second read of the disk would find this file broken, and not
        // hand it to the check.
        fs.write("/ws/objects/rules/a.yaml", "name: [unclosed\n");
        workspace.lint_just_opened(None, &options);
        assert_eq!(sorted(&check), expected);
        workspace.lint(None, &options);
        assert_ne!(sorted(&check), expected);
    }

    /// A rule whose `metadata` also holds `extra` (lines under `metadata:`).
    fn dated_rule(extra: &str) -> String {
        rule(U1, "Dated").replace("  author: me\n", &format!("  author: me\n{extra}"))
    }

    fn reviewed_findings(extra: &str, lint_toml: &str) -> Vec<LintFinding> {
        let fs = workspace();
        fs.write("/ws/objects/rules/dated.yaml", dated_rule(extra));
        run(&fs, &config(lint_toml), &options())
            .findings
            .into_iter()
            .filter(|finding| finding.code() == "reviewed_before_modified")
            .collect()
    }

    #[test]
    fn reviewed_before_modified_warns_under_the_metadata_check() {
        let found = reviewed_findings("  modified: 2026-11-20\n  reviewed: 2026-09-01\n", "");
        assert_eq!(found.len(), 1);
        let entry = serde_json::to_value(&found[0]).unwrap();
        assert_eq!(entry["check"], "metadata");
        assert_eq!(entry["severity"], "warning");
        assert_eq!(entry["path"], "objects/rules/dated.yaml");
        assert_eq!(
            entry["message"],
            "metadata.reviewed (2026-09-01) is before metadata.modified (2026-11-20)"
        );
        assert_eq!(
            entry["field_path"],
            serde_json::json!(["metadata", "reviewed"])
        );
        // A datetime counts by its day, as written.
        let found = reviewed_findings(
            "  modified: 2026-11-20 08:00:00\n  reviewed: 2026-11-19T23:00:00Z\n",
            "",
        );
        assert_eq!(found.len(), 1);
    }

    #[test]
    fn reviewed_on_or_after_modified_is_not_reported() {
        for extra in [
            "  modified: 2026-11-20\n  reviewed: 2026-11-20\n",
            "  modified: 2026-11-20\n  reviewed: 2026-12-01\n",
            "  modified: 2026-11-20T15:00:00Z\n  reviewed: 2026-11-20\n",
        ] {
            assert!(reviewed_findings(extra, "").is_empty(), "{extra}");
        }
    }

    #[test]
    fn reviewed_before_modified_skips_a_missing_or_invalid_date() {
        for extra in [
            "  modified: 2026-11-20\n",
            "  reviewed: 2026-09-01\n",
            "  modified: 2026-11-20\n  reviewed: soon\n",
            "  modified: 2026-13-45\n  reviewed: 2026-09-01\n",
            "  modified: 2026-11-20\n  reviewed: 2026-09-01T10:00:00\n",
        ] {
            assert!(reviewed_findings(extra, "").is_empty(), "{extra}");
        }
    }

    #[test]
    fn reviewed_before_modified_follows_lint_toml() {
        let extra = "  modified: 2026-11-20\n  reviewed: 2026-09-01\n";
        let off = "[metadata.codes]\nreviewed_before_modified = \"off\"\n";
        assert!(reviewed_findings(extra, off).is_empty());
        let info = "[metadata.codes]\nreviewed_before_modified = \"error\"\n";
        assert_eq!(reviewed_findings(extra, info)[0].severity(), "error");
        let check = "[metadata]\nseverity = \"info\"\n";
        assert_eq!(reviewed_findings(extra, check)[0].severity(), "info");
        // `required = []` stops the key demands, not this comparison.
        assert_eq!(
            reviewed_findings(extra, "[metadata]\nrequired = []\n").len(),
            1
        );
        assert!(reviewed_findings(extra, "[metadata]\nenabled = false\n").is_empty());
    }

    #[test]
    fn reviewed_before_modified_needs_a_schema_with_reviewed() {
        let extra = "  modified: 2026-11-20\n  reviewed: 2026-09-01\n";
        let fs = workspace();
        // rule::1.0 has no `reviewed`: the schema check refuses the key, lint
        // does not compare it.
        fs.write(
            "/ws/objects/rules/old.yaml",
            dated_rule(extra).replace("rule::1.1", "rule::1.0"),
        );
        let report = run(&fs, &LintConfig::default(), &options());
        assert!(
            report
                .findings
                .iter()
                .all(|f| f.code() != "reviewed_before_modified"),
            "{:?}",
            codes(&report)
        );
    }

    #[test]
    fn the_editor_shows_reviewed_before_modified_at_the_configured_severity() {
        use opentide_workspace::lint::lint_file;
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/dated.yaml",
            dated_rule("  modified: 2026-11-20\n  reviewed: 2026-09-01\n"),
        );
        let path = Path::new("/ws/objects/rules/dated.yaml");
        let found = lint_file(&fs, Path::new(ROOT), &LintConfig::default(), path);
        let finding = found
            .iter()
            .find(|f| f.code() == "reviewed_before_modified")
            .unwrap();
        assert_eq!(finding.diagnostic.severity, Severity::Warning);
        let off = config("[metadata.codes]\nreviewed_before_modified = \"off\"\n");
        assert!(
            lint_file(&fs, Path::new(ROOT), &off, path)
                .iter()
                .all(|f| f.code() != "reviewed_before_modified")
        );
    }

    /// The queries check of a query file, standing in: one warning naming
    /// the file as it is shown and the first line of its text.
    struct Searches;

    impl opentide_workspace::lint::LintQueryCheck for Searches {
        fn check(
            &self,
            _: &Path,
            _: &str,
            _: Option<&str>,
            _: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            Ok(Vec::new())
        }

        fn check_query_file(
            &self,
            _: &Path,
            relative: &str,
            text: &str,
        ) -> Result<Vec<LintFinding>, opentide_workspace::lint::LintCheckError> {
            let message = text.lines().next().unwrap_or_default().to_owned();
            let engine = opentide_workspace::Diagnostic::new(
                "datadog_lowercase_operator",
                Severity::Warning,
                message,
            );
            Ok(vec![LintFinding::from_engine(relative, None, engine)])
        }
    }

    /// #3416: a query file `--file` names (`query_files`) is the queries
    /// check's alone. Named on its own, no object file is read; each is counted
    /// as a file linted, shown relative to the workspace (or as typed outside
    /// it), and its findings take `lint.toml`'s severities and `--strict` as an
    /// object's do. A byte-order mark is not the query's.
    #[test]
    fn a_query_file_is_the_queries_checks_alone() {
        let fs = workspace();
        // Missing metadata: a finding of the object, were it read.
        fs.write("/ws/objects/rules/a.yaml", "name: A\n");
        fs.write("/ws/hunts/a.datadog", "\u{feff}service:web and x\n");
        fs.write("/elsewhere/b.datadog", "service:db and y\n");
        let searches = Searches;
        let named = LintOptions {
            query_files: vec![
                "hunts/a.datadog".to_owned(),
                "../elsewhere/b.datadog".to_owned(),
            ],
            query_check: Some(&searches),
            ..options()
        };
        let report = run(&fs, &config(""), &named);
        let found: Vec<(&str, &str, &str)> = report
            .findings
            .iter()
            .map(|finding| {
                (
                    finding.code(),
                    finding.path(),
                    finding.entry.message.as_str(),
                )
            })
            .collect();
        assert_eq!(
            found,
            [
                (
                    "datadog_lowercase_operator",
                    "hunts/a.datadog",
                    "service:web and x"
                ),
                (
                    "datadog_lowercase_operator",
                    "../elsewhere/b.datadog",
                    "service:db and y"
                ),
            ]
        );
        assert_eq!(report.status, LintStatus::Issues);
        assert_eq!(report.exit_code, 0);
        assert_eq!(report.summary.unwrap().files, 2);
        assert_eq!(report.summary.unwrap().warnings, 2);
        assert_eq!(report.scope, Some("selected"));
        assert_eq!(report.outcome.as_deref(), Some("2 findings in 2 files"));
        // `lint.toml` sets the code's severity, and --strict fails on it.
        let raised = run(
            &fs,
            &config("[queries.codes]\ndatadog_lowercase_operator = \"error\"\n"),
            &named,
        );
        assert_eq!(
            severities(&raised),
            [("datadog_lowercase_operator", "error"); 2]
        );
        let strict = run(
            &fs,
            &config(""),
            &LintOptions {
                strict: true,
                ..named
            },
        );
        assert_eq!(strict.status, LintStatus::Failed);
        assert_eq!(strict.exit_code, 1);
        // With an object file: both are linted, the object's findings first.
        let both = run(
            &fs,
            &config(""),
            &LintOptions {
                files: vec!["objects/rules/a.yaml".to_owned()],
                query_files: vec!["hunts/a.datadog".to_owned()],
                query_check: Some(&searches),
                ..options()
            },
        );
        assert_eq!(both.summary.unwrap().files, 2);
        assert!(
            both.findings
                .iter()
                .any(|f| f.path() == "objects/rules/a.yaml")
        );
        assert_eq!(
            both.findings.last().map(LintFinding::path),
            Some("hunts/a.datadog")
        );
        // Without the queries check the file still counts, with no finding.
        let unchecked = run(
            &fs,
            &config(""),
            &LintOptions {
                query_files: vec!["hunts/a.datadog".to_owned()],
                checks: vec![LintCheck::Metadata],
                query_check: Some(&searches),
                ..options()
            },
        );
        assert!(unchecked.findings.is_empty());
        assert_eq!(unchecked.summary.unwrap().files, 1);
        assert_eq!(unchecked.outcome.as_deref(), Some("1 file clean"));
    }

    /// #3416: a query file that cannot be read, or is not UTF-8, refuses the
    /// run (exit 1) and is named in `unmatched`; `--changed` refuses one as it
    /// refuses any `--file`.
    #[test]
    fn a_query_file_that_cannot_be_read_refuses_the_run() {
        let fs = workspace();
        fs.write("/ws/a.datadog", "service:web\n");
        fs.write("/ws/latin.datadog", b"caf\xe9\n".to_vec());
        let searches = Searches;
        let report = run(
            &fs,
            &config(""),
            &LintOptions {
                query_files: vec![
                    "a.datadog".to_owned(),
                    "gone.datadog".to_owned(),
                    "latin.datadog".to_owned(),
                ],
                query_check: Some(&searches),
                ..options()
            },
        );
        assert_eq!(report.status, LintStatus::Failed);
        assert_eq!(report.exit_code, 1);
        assert!(report.findings.is_empty());
        assert_eq!(report.unmatched, ["gone.datadog", "latin.datadog"]);
        assert!(
            report
                .message
                .starts_with("Cannot read the query file gone.datadog: "),
            "{}",
            report.message
        );
        assert!(
            report
                .message
                .ends_with("; latin.datadog: it is not UTF-8 text"),
            "{}",
            report.message
        );
        assert!(report.summary.is_none());
        let changed = run(
            &fs,
            &config(""),
            &LintOptions {
                query_files: vec!["a.datadog".to_owned()],
                changed: Some(Changed::Files {
                    files: Vec::new(),
                    warning: None,
                }),
                ..options()
            },
        );
        assert_eq!(changed.exit_code, 2);
        assert_eq!(changed.message, "--changed cannot be combined with --file");
    }

    /// #3416: a queries check that reads no query file (the trait's default)
    /// refuses a run that names one, as an engine that is not there does,
    /// rather than pass the file unread.
    #[test]
    fn a_queries_check_that_reads_no_query_file_refuses_one() {
        let fs = workspace();
        fs.write("/ws/a.datadog", "service:web\n");
        let engine = Engine(&["kql_unknown_table"]);
        let report = run(
            &fs,
            &config(""),
            &LintOptions {
                query_files: vec!["a.datadog".to_owned()],
                query_check: Some(&engine),
                ..options()
            },
        );
        assert_eq!(report.status, LintStatus::Failed);
        assert_eq!(report.exit_code, 2);
        assert_eq!(report.failure_code, Some("engine_unavailable"));
        assert_eq!(
            report.message,
            "The queries check cannot read the query file a.datadog"
        );
        assert!(report.findings.is_empty());
    }
}
