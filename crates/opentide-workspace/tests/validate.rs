//! `validate` over a workspace in memory: each check's findings, their
//! places and steps, the scope options, the verdict and the counts. The
//! CLI's `validate` snapshots hold what `validate --json` prints (opentide 0.23.0
//! comparison, `cargo xtask validate diff`, was retired in #1142).

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace they open resolves"
)]

mod validate {
    use std::path::{Path, PathBuf};
    use std::sync::{Arc, Mutex};

    use opentide_workspace::diagnostic::ContextValue;
    use opentide_workspace::validate::objects::merge_reference_findings;
    use opentide_workspace::validate::{
        BaseRevision, Check, Committed, Options, QueriesMode, QueryCheck, QueryFindings,
        QueryObject, Selection, Validation,
    };
    use opentide_workspace::{Diagnostic, FileSystem, MemoryFs, RootOptions, Severity, Workspace};

    const ROOT: &str = "/ws";
    const U1: &str = "11111111-1111-4111-8111-111111111111";
    const U2: &str = "22222222-2222-4222-8222-222222222222";
    const U3: &str = "33333333-3333-4333-8333-333333333333";

    fn open(fs: &Arc<MemoryFs>) -> Workspace {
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
    }

    fn workspace() -> Arc<MemoryFs> {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.create_dir("/ws/objects/rules");
        fs.create_dir("/ws/objects/threats");
        fs.create_dir("/ws/objects/objectives");
        fs
    }

    fn rule(uuid: &str, name: &str) -> String {
        format!("name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.1\n")
    }

    fn run(fs: &Arc<MemoryFs>, options: &Options<'_>) -> Validation {
        open(fs).validate(options)
    }

    fn all(validation: &Validation) -> Vec<&Diagnostic> {
        validation
            .report
            .issues
            .iter()
            .chain(&validation.report.warnings)
            .collect()
    }

    fn with_code<'v>(validation: &'v Validation, code: &str) -> Vec<&'v Diagnostic> {
        all(validation)
            .into_iter()
            .filter(|d| d.code == code)
            .collect()
    }

    fn status(validation: &Validation, check: Check) -> &'static str {
        validation
            .checks
            .iter()
            .find(|(c, _)| *c == check)
            .map(|(_, s)| *s)
            .unwrap()
    }

    #[test]
    fn a_uuid_written_twice_is_one_duplicate_on_the_later_file_naming_the_first() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/b.yaml", rule(U1, "B"));
        fs.write("/ws/objects/rules/c.yaml", rule(U2, "C"));
        let validation = run(&fs, &Options::default());
        let duplicates = with_code(&validation, "duplicate_id");
        assert_eq!(duplicates.len(), 1);
        let duplicate = duplicates[0];
        assert_eq!(
            duplicate.message,
            format!("Duplicated ID {U1} on \"B\" @ b.yaml; already used by \"A\" @ a.yaml")
        );
        assert_eq!(
            duplicate.file_path.as_deref(),
            Some(PathBuf::from("/ws/objects/rules/b.yaml").as_path())
        );
        assert_eq!(duplicate.path.as_deref(), Some("objects/rules/b.yaml"));
        assert_eq!((duplicate.line, duplicate.column), (Some(3), Some(9)));
        assert_eq!(duplicate.end_column, Some(9 + U1.len()));
        assert_eq!(
            duplicate.notes,
            [("also".to_owned(), "objects/rules/a.yaml:3:9".to_owned())]
        );
        // `original.file_path` is the native path string (`\ws\objects\...`
        // on Windows), so it is compared as a path; the rest of the context,
        // key order included, is compared as the serialised text.
        let context = serde_json::to_string(&duplicate.context).unwrap();
        let parsed: serde_json::Value = serde_json::from_str(&context).unwrap();
        let original_path = parsed["original"]["file_path"].as_str().unwrap();
        assert_eq!(
            Path::new(original_path),
            Path::new("/ws/objects/rules/a.yaml")
        );
        let encoded_path = serde_json::to_string(original_path).unwrap();
        assert_eq!(
            context.replacen(&encoded_path, r#""<a.yaml>""#, 1),
            format!(
                r#"{{"value":"{U1}","original":{{"name":"A","file_name":"a.yaml","file_path":"<a.yaml>","field_path":["metadata","uuid"]}}}}"#
            )
        );
        assert_eq!(status(&validation, Check::IdUniqueness), "failed");
        assert_eq!(status(&validation, Check::UuidFormat), "passed");
        assert!(validation.failed);
    }

    #[test]
    fn signals_share_the_uuid_space_of_objects() {
        let fs = workspace();
        let objective = |uuid: &str| {
            format!(
                "name: O\nmetadata:\n  uuid: {uuid}\n  schema: objective::1.0\nobjective:\n  signals:\n    - uuid: {U2}\n      name: S\n"
            )
        };
        fs.write("/ws/objects/objectives/a.yaml", objective(U1));
        fs.write(
            "/ws/objects/objectives/b.yaml",
            objective("33333333-3333-4333-8333-333333333333"),
        );
        let validation = run(&fs, &Options::default());
        let duplicates = with_code(&validation, "duplicate_id");
        assert_eq!(duplicates.len(), 1);
        assert_eq!(duplicates[0].object_type, "signal");
        assert_eq!(
            duplicates[0].field_path,
            ["objective", "signals", "0", "uuid"]
        );
    }

    #[test]
    fn every_file_with_an_invalid_uuid_is_reported_kg_04() {
        let fs = workspace();
        for (file, name) in [("a", "A"), ("b", "B"), ("c", "C")] {
            fs.write(
                format!("/ws/objects/rules/{file}.yaml"),
                rule("bad-1", name),
            );
        }
        let validation = run(&fs, &Options::default());
        let invalid = with_code(&validation, "invalid_uuid");
        let mut files: Vec<&str> = invalid.iter().filter_map(|d| d.path.as_deref()).collect();
        files.sort_unstable();
        assert_eq!(
            files,
            [
                "objects/rules/a.yaml",
                "objects/rules/b.yaml",
                "objects/rules/c.yaml"
            ]
        );
        assert!(
            invalid
                .iter()
                .all(|d| d.message == "UUID \"bad-1\" is not a valid UUID")
        );
        assert!(invalid.iter().all(|d| {
            d.help
                .as_deref()
                .is_some_and(|h| h.starts_with("replace it with a UUID v4"))
        }));
        assert_eq!(with_code(&validation, "duplicate_id").len(), 2);
    }

    /// The uuids `uuid-format` flags among `cases`, each written in the file `make` writes.
    fn flagged_uuids(
        directory: &str,
        make: fn(&str, &str) -> String,
        cases: &[(&str, &str, bool)],
    ) -> (Vec<String>, Vec<String>, Vec<String>) {
        let fs = workspace();
        for (file, uuid, _) in cases {
            fs.write(
                format!("/ws/objects/{directory}/{file}.yaml"),
                make(uuid, file),
            );
        }
        let validation = run(&fs, &Options::default());
        let found = with_code(&validation, "invalid_uuid");
        let mut flagged: Vec<String> = found.iter().map(|d| d.object_uuid.clone()).collect();
        flagged.sort();
        let mut expected: Vec<String> = cases
            .iter()
            .filter(|(_, _, invalid)| *invalid)
            .map(|(_, uuid, _)| uuid.trim_matches('\'').to_owned())
            .collect();
        expected.sort();
        let messages = found.iter().map(|d| d.message.clone()).collect();
        (flagged, expected, messages)
    }

    fn threat(uuid: &str, name: &str) -> String {
        format!(
            "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: threat::1.0\nthreat:\n  surface:\n    - Windows\n"
        )
    }

    /// Every object but a rule takes a version 4 UUID alone, written `8-4-4-4-12`.
    #[test]
    fn uuid_format_takes_only_canonical_version_4_outside_rules() {
        let cases = [
            ("a", "11111111-1111-1111-8111-111111111111", true),
            ("b", "'{11111111-1111-4111-8111-111111111112}'", true),
            ("c", "'11111111111141118111111111111113'", true),
            ("d", "AAAAAAAA-1111-4111-8111-111111111114", false),
            ("e", "11111111-1111-8111-8111-111111111115", true),
        ];
        let (flagged, expected, messages) = flagged_uuids("threats", threat, &cases);
        assert_eq!(flagged, expected);
        assert!(
            messages
                .iter()
                .all(|m| m.ends_with("is not a valid UUIDv4"))
        );
    }

    /// #4225: a rule keeps the id it was imported with, a UUID of any version from 1 to 8
    /// (HarfangLab ships Sigma rules with version 1 UUIDs), but not the nil or the max UUID, and
    /// always written `8-4-4-4-12`.
    #[test]
    fn a_rule_takes_a_uuid_of_any_version_from_1_to_8() {
        let cases = [
            ("a", "6ba7b810-9dad-11d1-80b4-00c04fd430c8", false),
            ("b", "6FA459EA-EE8A-3CA4-894E-DB77E160355E", false),
            ("c", "11111111-1111-4111-8111-111111111113", false),
            ("d", "886313e1-3b8a-5372-9b90-0c9aee199e5d", false),
            ("e", "320c3d4d-cc00-875b-8ec9-32d5f69181c0", false),
            ("k", "000003e8-a9e2-21f0-8b00-325096b39f47", false),
            ("l", "1ec9414c-232a-6b00-b3c8-9e6bdeced846", false),
            ("m", "017f22e2-79b0-7cc3-98c4-dc0c0c07398f", false),
            ("f", "320c3d4d-cc00-975b-8ec9-32d5f69181c6", true),
            ("g", "'00000000-0000-0000-0000-000000000000'", true),
            ("h", "ffffffff-ffff-ffff-ffff-ffffffffffff", true),
            ("i", "'{6ba7b810-9dad-11d1-80b4-00c04fd430c9}'", true),
            ("j", "'6ba7b8109dad11d180b400c04fd430ca'", true),
        ];
        let (flagged, expected, messages) = flagged_uuids("rules", rule, &cases);
        assert_eq!(flagged, expected);
        assert_eq!(messages.len(), 5);
        assert!(messages.iter().all(|m| m.ends_with("is not a valid UUID")));
        // An objective keeps the version 4 rule.
        let objective = |uuid: &str, name: &str| {
            format!(
                "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: objective::1.0\nobjective:\n  \
                 signals:\n    - uuid: 11111111-1111-4111-8111-1111111111aa\n      name: S\n"
            )
        };
        let (flagged, expected, messages) = flagged_uuids(
            "objectives",
            objective,
            &[
                ("v1", "6ba7b810-9dad-11d1-80b4-00c04fd430c8", true),
                ("v7", "017f22e2-79b0-7cc3-98c4-dc0c0c07398f", true),
                ("v4", "11111111-1111-4111-8111-1111111111ab", false),
            ],
        );
        assert_eq!(flagged, expected);
        assert!(
            messages
                .iter()
                .all(|m| m.ends_with("is not a valid UUIDv4"))
        );
    }

    #[test]
    fn a_scope_that_selects_nothing_says_so() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let selection = Selection {
            uuids: vec![U2.to_owned()],
            ..Selection::default()
        };
        let validation = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        let found = with_code(&validation, "scope_no_match");
        assert_eq!(found.len(), 1);
        assert_eq!(
            found[0].message,
            "No objects matched the validation scope (check --file, --uuid, --type)"
        );
        assert_eq!(validation.report.stats.objects_checked, 0);

        let selection = Selection {
            files: vec!["objects/rules/a.yaml".to_owned(), "nope.yaml".to_owned()],
            ..Selection::default()
        };
        let validation = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        let found = with_code(&validation, "scope_no_match");
        assert_eq!(found.len(), 1);
        assert_eq!(
            found[0].message,
            "--file \"nope.yaml\" matched no object, so it was not validated"
        );
        assert_eq!(validation.report.stats.objects_checked, 1);
        assert_eq!(status(&validation, Check::Schema), "failed");
    }

    #[test]
    fn a_root_composition_on_an_objective_gets_its_own_help() {
        let fs = workspace();
        let composition = "composition:\n  strategy: synergetic\n  description: compose\n";
        let nested = "  composition:\n    strategy: synergetic\n    description: compose\n";
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!(
                "name: O\nmetadata:\n  uuid: {U1}\n  schema: objective::1.0\n{composition}objective:\n{nested}"
            ),
        );
        let validation = run(&fs, &Options::default());
        let found: Vec<_> = with_code(&validation, "schema_validation")
            .into_iter()
            .filter(|d| d.field_path == ["composition"])
            .collect();
        assert_eq!(found.len(), 1, "{:?}", all(&validation));
        // The root `composition` is recognised by the finding's kind, not by
        // the words it is reported in.
        assert_eq!(found[0].kind, Some(opentide_schema::ErrorKind::UnknownKey));
        let help = found[0].help.as_deref().unwrap_or_default();
        assert!(
            help.starts_with("move it under `objective:`, or delete the root copy"),
            "{help}"
        );
        assert!(found[0].fix.is_none());
    }

    /// #1950: annotate words a missing key's header from the finding's kind
    /// (`ErrorKind::Missing`), not from the message's text.
    #[test]
    fn a_missing_key_is_worded_from_the_schemas_message() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!("metadata:\n  uuid: {U1}\n  schema: rule::1.1\n"),
        );
        let validation = run(&fs, &Options::default());
        let found: Vec<_> = with_code(&validation, "schema_validation")
            .into_iter()
            .filter(|d| d.field_path == ["name"])
            .collect();
        assert_eq!(found.len(), 1, "{:?}", all(&validation));
        assert_eq!(found[0].kind, Some(opentide_schema::ErrorKind::Missing));
        assert_eq!(
            found[0].headline.as_deref(),
            Some("missing required field \"name\"")
        );
    }

    #[test]
    fn a_file_that_does_not_exist_is_file_not_found() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        // Alone: no scope_no_match beside it.
        for files in [
            vec!["does/not/exist.yaml".to_owned()],
            vec![
                "objects/rules/a.yaml".to_owned(),
                "does/not/exist.yaml".to_owned(),
            ],
        ] {
            let selection = Selection {
                files,
                ..Selection::default()
            };
            let validation = run(
                &fs,
                &Options {
                    selection: Some(&selection),
                    ..Options::default()
                },
            );
            let found = with_code(&validation, "file_not_found");
            assert_eq!(found.len(), 1);
            assert_eq!(
                found[0].message,
                "--file \"does/not/exist.yaml\" does not exist, so it was not validated"
            );
            assert!(with_code(&validation, "scope_no_match").is_empty());
            assert_eq!(status(&validation, Check::Schema), "failed");
            assert_eq!(status(&validation, Check::UuidFormat), "failed");
            assert_eq!(status(&validation, Check::Queries), "failed");
        }
        // An existing path that is no object stays scope_no_match.
        fs.write("/ws/notes.txt", "x");
        let selection = Selection {
            files: vec!["notes.txt".to_owned()],
            ..Selection::default()
        };
        let validation = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        assert_eq!(with_code(&validation, "scope_no_match").len(), 1);
        assert!(with_code(&validation, "file_not_found").is_empty());
    }

    #[test]
    fn nested_files_are_warnings_that_strict_counts() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/team/b.yaml", rule(U2, "B"));
        let validation = run(
            &fs,
            &Options {
                check: Some(Check::IdUniqueness),
                ..Options::default()
            },
        );
        let nested = with_code(&validation, "nested_object_file");
        assert_eq!(nested.len(), 1);
        assert_eq!(nested[0].severity, Severity::Warning);
        assert!(nested[0].message.starts_with(
            "objects/rules/team/b.yaml is in a subfolder of objects/rules and is not an object instance"
        ));
        assert!(!validation.failed);
        assert!(validation.warned);
        let strict = run(
            &fs,
            &Options {
                check: Some(Check::IdUniqueness),
                strict: true,
                ..Options::default()
            },
        );
        assert!(strict.failed);
        assert_eq!(strict.exit_code(), 1);
        // A run narrowed by --uuid alone does not warn about other files.
        let selection = Selection {
            uuids: vec![U1.to_owned()],
            ..Selection::default()
        };
        let narrow = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        assert!(with_code(&narrow, "nested_object_file").is_empty());
    }

    /// #1614: a nested file is warned about in a run narrowed to its type,
    /// or to it by `--file`; not in one narrowed to another file.
    #[test]
    fn a_nested_file_is_warned_about_in_a_run_that_selects_it() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/team/b.yaml", rule(U2, "B"));
        let nested = |selection: &Selection| {
            paths_of(&narrowed(&fs, None, selection), "nested_object_file").len()
        };
        assert_eq!(nested(&types(&["rule"])), 1);
        assert_eq!(nested(&types(&["threat"])), 0);
        assert_eq!(nested(&files(&["objects/rules/team/b.yaml"])), 1);
        assert_eq!(nested(&files(&["objects/rules/a.yaml"])), 0);
    }

    /// #1614: a file that does not load is the `schema` check's finding,
    /// and the `queries` check's; the checks that read no file (`uuid-format`,
    /// `id-uniqueness`) do not report it.
    #[test]
    fn a_file_that_does_not_load_is_reported_by_the_checks_that_read_files() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/broken.yaml", "name: [\n");
        let check = stub();
        let parse_errors = |check_asked: Check| {
            let validation = run(
                &fs,
                &Options {
                    check: Some(check_asked),
                    queries: QueriesMode::Error,
                    query_check: Some(&check),
                    ..Options::default()
                },
            );
            paths_of(&validation, "yaml_parse").len()
        };
        assert_eq!(parse_errors(Check::Schema), 1);
        assert_eq!(parse_errors(Check::Queries), 1);
        assert_eq!(parse_errors(Check::UuidFormat), 0);
        assert_eq!(parse_errors(Check::IdUniqueness), 0);
    }

    /// #1614: a `--file` that matches no object is reported only by a check
    /// that reads objects: `id-uniqueness` reads the UUIDs of every file.
    #[test]
    fn a_file_that_matches_no_object_is_reported_only_by_an_object_check() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/README.md", "# not an object\n");
        let selection = files(&["objects/rules/a.yaml", "README.md"]);
        let unmatched = |check: Check| {
            let validation = narrowed(&fs, Some(check), &selection);
            with_code(&validation, "scope_no_match")
                .iter()
                .chain(&with_code(&validation, "file_not_found"))
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            unmatched(Check::Schema),
            ["--file \"README.md\" matched no object, so it was not validated"]
        );
        assert!(unmatched(Check::IdUniqueness).is_empty());
    }

    #[test]
    fn a_disabled_platforms_block_warns_without_failing_strict() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  splunk:\n    status: X\n",
                rule(U1, "A")
            ),
        );
        let validation = run(
            &fs,
            &Options {
                strict: true,
                ..Options::default()
            },
        );
        let warnings = with_code(&validation, "platform_not_enabled");
        assert_eq!(warnings.len(), 1);
        let warning = warnings[0];
        assert_eq!(warning.field_path, ["configurations", "splunk"]);
        assert_eq!(
            warning.help.as_deref(),
            Some("enable splunk with 'opentide setup platforms --splunk'")
        );
        assert_eq!(
            (warning.line, warning.column, warning.end_column),
            (Some(6), Some(3), Some(9))
        );
        assert_eq!(warning.yaml_line, Some(6));
        assert!(
            !validation.warned,
            "platform_not_enabled is exempt from --strict"
        );
    }

    /// #1884: an account mapped by name alone is a warning, and `--strict`
    /// fails on it as on any other warning (microsoft-defender-1.0 1.6,
    /// #3500); only `platform_not_enabled` is exempt.
    #[test]
    fn a_defender_asset_without_a_strong_identifier_warns_and_fails_strict() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  microsoft_defender:\n    status: X\n    query: Q\n    \
                 schedule:\n      frequency: 1H\n    entities:\n      accounts:\n        - \
                 name: AccountName\n",
                rule(U1, "A")
            ),
        );
        let validation = run(
            &fs,
            &Options {
                strict: true,
                ..Options::default()
            },
        );
        let warnings = with_code(&validation, "microsoft_defender_impacted_asset_identifier");
        assert_eq!(warnings.len(), 1, "{:?}", all(&validation));
        assert_eq!(warnings[0].severity, Severity::Warning);
        assert_eq!(
            warnings[0].field_path,
            [
                "configurations",
                "microsoft_defender",
                "entities",
                "accounts",
                "0"
            ]
        );
        assert!(
            validation.warned,
            "microsoft_defender_impacted_asset_identifier fails --strict"
        );
        assert!(
            !opentide_workspace::validate::STRICT_EXEMPT_WARNINGS
                .contains(&"microsoft_defender_impacted_asset_identifier")
        );
    }

    /// #3500: the limits Graph enforces on an alert are errors at the keys
    /// they are on, with or without `--strict`, and fail the run.
    #[test]
    fn defender_alert_limits_are_errors_that_fail_validation() {
        for strict in [false, true] {
            let fs = workspace();
            let details = (1..=21)
                .map(|n| format!("        Detail{n}: Column{n}\n"))
                .collect::<Vec<_>>()
                .concat();
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  microsoft_defender:\n    status: X\n    query: Q\n    \
                     schedule:\n      frequency: 1H\n    entities:\n      hosts:\n        - \
                     device_id: DeviceId\n    alert:\n      title: '{{{{A}}}} {{{{B}}}} {{{{C}}}} \
                     {{{{D}}}}'\n      custom_details:\n{details}",
                    rule(U1, "A")
                ),
            );
            let validation = run(
                &fs,
                &Options {
                    strict,
                    ..Options::default()
                },
            );
            let path = |error: &Diagnostic| error.field_path.join(".");
            let details = with_code(&validation, "microsoft_defender_custom_details_limit");
            assert_eq!(details.len(), 1, "{:?}", all(&validation));
            assert_eq!(details[0].severity, Severity::Error);
            assert_eq!(
                path(details[0]),
                "configurations.microsoft_defender.alert.custom_details"
            );
            let columns = with_code(&validation, "microsoft_defender_placeholder_limit");
            assert_eq!(columns.len(), 1, "{:?}", all(&validation));
            assert_eq!(columns[0].severity, Severity::Error);
            assert_eq!(
                path(columns[0]),
                "configurations.microsoft_defender.alert.title"
            );
            assert!(validation.failed, "{:?}", all(&validation));
        }
    }

    /// #4689: a frequency Splunk refuses fails the schema check, and one that
    /// does not run evenly is a warning that fails nothing, both at the key.
    #[test]
    fn splunk_frequencies_fail_or_warn_at_the_key() {
        let cases = [
            (
                "frequency: 90m",
                Some(("splunk_frequency", Severity::Error)),
            ),
            (
                "frequency: hourly",
                Some(("splunk_frequency", Severity::Error)),
            ),
            (
                "frequency: 45m",
                Some(("splunk_frequency_uneven", Severity::Warning)),
            ),
            ("frequency: 30m", None),
            ("frequency: 90m, cron: '0 */2 * * *'", None),
        ];
        for (schedule, expected) in cases {
            let fs = workspace();
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  splunk:\n    status: X\n    query: index=main\n    \
                     scheduling:\n      schedule: {{{schedule}}}\n",
                    rule(U1, "A")
                ),
            );
            let validation = run(&fs, &Options::default());
            let found: Vec<(String, String, Severity)> = all(&validation)
                .into_iter()
                .filter(|d| d.code.starts_with("splunk_"))
                .map(|d| (d.code.clone(), d.field_path.join("."), d.severity))
                .collect();
            let expected: Vec<(String, String, Severity)> = expected
                .into_iter()
                .map(|(code, severity)| {
                    let path = "configurations.splunk.scheduling.schedule.frequency";
                    (code.to_owned(), path.to_owned(), severity)
                })
                .collect();
            assert_eq!(found, expected, "{schedule}");
            if expected.iter().any(|found| found.2 == Severity::Error) {
                assert_eq!(status(&validation, Check::Schema), "failed", "{schedule}");
            }
        }
    }

    /// Microsoft's limits on a Sentinel rule (#4693): each is an error at its
    /// key that fails the `schema` check, both at once.
    #[test]
    fn sentinel_limits_fail_the_schema_check() {
        let block = |mappings: usize, details: usize| {
            let mut text = String::from(
                "configurations:\n  sentinel:\n    status: X\n    query: SecurityEvent\n    \
                 scheduling:\n      nrt: true\n    alert:\n      title: T\n      \
                 custom_details:\n",
            );
            for index in 0..details {
                text.push_str(&format!("        - {{key: K{index}, column: Computer}}\n"));
            }
            text.push_str("    entities:\n");
            for _ in 0..mappings {
                text.push_str(
                    "      - entity: Host\n        mappings:\n          - {identifier: HostName, column: Computer}\n",
                );
            }
            text
        };
        for (mappings, details, expected) in [
            (10, 20, vec![]),
            (
                11,
                21,
                vec![
                    (
                        "sentinel_custom_details_limit",
                        "configurations.sentinel.alert.custom_details",
                    ),
                    (
                        "sentinel_entity_mapping_limit",
                        "configurations.sentinel.entities",
                    ),
                ],
            ),
        ] {
            let fs = workspace();
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!("{}{}", rule(U1, "A"), block(mappings, details)),
            );
            let validation = run(&fs, &Options::default());
            let found: Vec<(String, String)> = all(&validation)
                .into_iter()
                .filter(|d| d.code.starts_with("sentinel_"))
                .map(|d| (d.code.clone(), d.field_path.join(".")))
                .collect();
            let expected: Vec<(String, String)> = expected
                .into_iter()
                .map(|(code, path)| (code.to_owned(), path.to_owned()))
                .collect();
            assert_eq!(found, expected);
            if !expected.is_empty() {
                assert_eq!(status(&validation, Check::Schema), "failed");
            }
        }
    }

    /// Sentinel's documented scheduled-rule bounds (#1916): frequency and
    /// lookback each 5 minutes to 14 days, the lookback at least the
    /// frequency. Each is an error at its key that fails the `schema` check;
    /// a near-real-time rule is not judged.
    #[test]
    fn sentinel_schedule_bounds_fail_the_schema_check() {
        let block = |scheduling: &str| {
            format!(
                "configurations:\n  sentinel:\n    status: X\n    query: SecurityEvent\n    \
                 scheduling:\n{scheduling}    alert:\n      title: T\n"
            )
        };
        let cases = [
            (
                "      frequency: 1m\n      lookback: 1h\n",
                vec![("sentinel_frequency", "frequency")],
            ),
            (
                "      frequency: PT1H\n      lookback: 15d\n",
                vec![("sentinel_lookback", "lookback")],
            ),
            (
                "      frequency: 2h\n      lookback: PT1H\n",
                vec![("sentinel_lookback", "lookback")],
            ),
            (
                "      frequency: 4m\n      lookback: 4m\n",
                vec![
                    ("sentinel_frequency", "frequency"),
                    ("sentinel_lookback", "lookback"),
                ],
            ),
            ("      frequency: 5m\n      lookback: P14D\n", vec![]),
            ("      nrt: true\n      frequency: 1m\n", vec![]),
        ];
        for (scheduling, expected) in cases {
            let fs = workspace();
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!("{}{}", rule(U1, "A"), block(scheduling)),
            );
            let validation = run(&fs, &Options::default());
            let found: Vec<(String, String)> = all(&validation)
                .into_iter()
                .filter(|d| d.code.starts_with("sentinel_"))
                .map(|d| (d.code.clone(), d.field_path.join(".")))
                .collect();
            let expected: Vec<(String, String)> = expected
                .iter()
                .map(|(code, key)| {
                    (
                        (*code).to_owned(),
                        format!("configurations.sentinel.scheduling.{key}"),
                    )
                })
                .collect();
            assert_eq!(found, expected, "{scheduling}");
            if !expected.is_empty() {
                assert_eq!(status(&validation, Check::Schema), "failed", "{scheduling}");
                assert!(
                    with_code(&validation, &expected[0].0)
                        .iter()
                        .all(|d| d.severity == Severity::Error),
                    "{scheduling}"
                );
            }
        }
    }

    #[test]
    fn google_secops_advisories_warn_and_shared_rule_names_fail() {
        let fs = workspace();
        let block = |name: &str| {
            format!(
                "configurations:\n  google_secops:\n    enabled: true\n    name: {name}\n    \
                 status: X\n    events: $e.metadata.event_type = \"X\"\n    condition: \
                 $e\n"
            )
        };
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!("{}{}", rule(U1, "A"), block("shared_name")),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            format!("{}{}", rule(U2, "B"), block("SHARED_name")),
        );
        let validation = run(&fs, &Options::default());
        let advised = with_code(&validation, "google_secops_risk_score_missing");
        assert_eq!(advised.len(), 2);
        assert_eq!(advised[0].severity, Severity::Warning);
        assert_eq!(advised[0].field_path, ["configurations", "google_secops"]);
        let duplicates = with_code(&validation, "google_secops_name_duplicate");
        assert_eq!(duplicates.len(), 2);
        assert_eq!(duplicates[0].severity, Severity::Error);
        assert!(
            duplicates
                .iter()
                .any(|d| d.object_uuid == U1 && d.message.contains(U2)),
            "{duplicates:?}"
        );
        assert!(duplicates.iter().all(|d| d.yaml_line.is_some()));
    }

    #[test]
    fn bitdefender_yara_signatures_and_advisories() {
        let fs = workspace();
        let block = |signature: &str| {
            format!(
                "response:\n  alert_severity: Critical\nconfigurations:\n  bitdefender:\n    \
                 enabled: true\n    schema: platform::bitdefender::1.0\n    status: STAGING\n    \
                 yara:\n      signature: {signature}\n"
            )
        };
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!("{}{}", rule(U1, "A"), block("\"  \"")),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            format!(
                "{}description: &sig |\n  rule A {{ condition: true }}\n{}",
                rule(U2, "B"),
                block("*sig")
            ),
        );
        let validation = run(&fs, &Options::default());
        let empty = with_code(&validation, "yara_empty_signature");
        assert_eq!(empty.len(), 1, "{empty:?}");
        assert_eq!(empty[0].object_uuid, U1);
        assert_eq!(
            empty[0].field_path,
            ["configurations", "bitdefender", "yara", "signature"]
        );
        let aliased = with_code(&validation, "yara_signature_alias");
        assert_eq!(aliased.len(), 1, "{aliased:?}");
        assert_eq!(aliased[0].object_uuid, U2);
        assert_eq!(aliased[0].severity, Severity::Error);
        assert_eq!(
            aliased[0].message,
            "configurations.bitdefender.yara.signature is a YAML alias; write the YARA \
             signature out in the block"
        );
        // On the anchor's line, as opentide 0.23.0's reader places an alias.
        let anchor = rule(U2, "B").lines().count();
        assert_eq!(aliased[0].yaml_line, Some(anchor));
        // The aliased text, `&sig |`, as opentide 0.23.0 spans it.
        assert_eq!(
            (aliased[0].line, aliased[0].column, aliased[0].end_column),
            (Some(anchor + 1), Some(14), Some(20))
        );
        let collapsed = with_code(&validation, "bitdefender_severity_collapsed");
        assert_eq!(collapsed.len(), 2, "{collapsed:?}");
        assert!(collapsed.iter().all(|d| d.severity == Severity::Warning));
    }

    /// #3359: the aliased signature is placed on its anchor's line when the
    /// file's lines end in a lone `\r` or `\r\n`, as when they end in `\n`.
    #[test]
    fn a_yara_alias_on_lines_ending_in_cr_is_placed_on_its_anchor() {
        let text = format!(
            "{}description: &sig |\n  rule A {{ condition: true }}\nresponse:\n  alert_severity: \
             Critical\nconfigurations:\n  bitdefender:\n    enabled: true\n    schema: \
             platform::bitdefender::1.0\n    status: STAGING\n    yara:\n      signature: *sig\n",
            rule(U2, "B"),
        );
        let place = |text: &str| {
            let fs = workspace();
            fs.write("/ws/objects/rules/b.yaml", text.to_owned());
            let validation = run(&fs, &Options::default());
            let aliased = with_code(&validation, "yara_signature_alias");
            assert_eq!(aliased.len(), 1, "{aliased:?}");
            (
                aliased[0].yaml_line,
                aliased[0].line,
                aliased[0].column,
                aliased[0].end_column,
            )
        };
        let want = place(&text);
        assert!(want.1.is_some() && want.3.is_some(), "{want:?}");
        for break_ in ["\r", "\r\n"] {
            assert_eq!(place(&text.replace('\n', break_)), want, "{break_:?}");
        }
    }

    #[test]
    fn a_google_secops_section_written_as_an_alias_is_an_error() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  google_secops:\n    status: X\n    meta:\n      note: &c \
                 \"$e\"\n    events: $e.metadata.event_type = \"X\"\n    outcome: \
                 $risk_score = 1\n    condition: *c\n",
                rule(U1, "A")
            ),
        );
        let validation = run(&fs, &Options::default());
        let aliased = with_code(&validation, "yaral_section_alias");
        assert_eq!(aliased.len(), 1, "{aliased:?}");
        let issue = aliased[0];
        assert_eq!(issue.severity, Severity::Error);
        assert_eq!(
            issue.field_path,
            ["configurations", "google_secops", "condition"]
        );
        assert_eq!(
            issue.help.as_deref(),
            Some("Write the condition text under configurations.google_secops.condition")
        );
        // Placed where the alias's anchor is, as opentide 0.28.1 places it.
        assert_eq!(issue.yaml_line, Some(8));
    }

    #[test]
    fn a_misspelled_enabled_key_is_named() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/platforms/splunk.toml",
            "[platform]\nenabeld = true\n",
        );
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  splunk:\n    status: X\n",
                rule(U1, "A")
            ),
        );
        let validation = run(&fs, &Options::default());
        let warning = with_code(&validation, "platform_not_enabled")[0].clone();
        assert_eq!(
            warning.message,
            "this block will not deploy: .opentide/configurations/platforms/splunk.toml sets \
             \"enabeld\" in [platform], not 'enabled', so splunk is disabled; rename the key to \
             'enabled'"
        );
        assert_eq!(warning.help.as_deref(), Some("rename the key to 'enabled'"));
    }

    #[test]
    fn vendor_ids_on_a_rule_and_broken_shards_are_errors() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sentinel_one:\n    rule_id: 12\n",
                rule(U1, "A")
            ),
        );
        fs.write(
            format!("/ws/.opentide/states/deployment/{U2}.json"),
            "{\"schema\": \"deployment.state::1.0\"}",
        );
        let validation = run(&fs, &Options::default());
        let external = with_code(&validation, "external_id_in_rule");
        assert_eq!(external.len(), 1);
        assert_eq!(
            external[0].field_path,
            ["configurations", "sentinel_one", "rule_id"]
        );
        assert!(
            external[0]
                .help
                .as_deref()
                .is_some_and(|h| h.starts_with("Run 'opentide deploy migrate-state'"))
        );
        // The legacy key is not also a schema error.
        assert!(
            with_code(&validation, "schema_validation").iter().all(|d| d
                .field_path
                .last()
                .map(String::as_str)
                != Some("rule_id"))
        );
        let shards = with_code(&validation, "deployment_state_shape");
        assert_eq!(shards.len(), 1);
        assert_eq!(
            shards[0].path.as_deref(),
            Some(format!(".opentide/states/deployment/{U2}.json").as_str())
        );
        assert!(shards[0].message.ends_with("has no string object_uuid"));
    }

    /// #913 (0.26.0): a legacy `rule_id::<tenant>` key whose id is text, on
    /// blocks whose models refuse unknown keys (Sysdig) and accept them as
    /// legacy keys (SentinelOne), is `external_id_in_rule`, and nothing reads
    /// the tenant in its name as a vocabulary or schema version: opentide 0.23.0
    /// (0.23.0) crashed with `invalid literal for int() with base 10`.
    #[test]
    fn a_legacy_tenant_key_with_a_text_id_is_external_id_in_rule() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sysdig:\n    status: X\n    condition: proc.name = bash\n    \
                 rule_id::prod: '12'\n",
                rule(U1, "A")
            ),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            format!(
                "{}configurations:\n  sentinel_one:\n    status: X\n    rule_id::soc: 9f2c\n",
                rule(U2, "B")
            ),
        );
        let validation = run(&fs, &Options::default());
        let mut paths: Vec<Vec<String>> = with_code(&validation, "external_id_in_rule")
            .iter()
            .map(|finding| finding.field_path.clone())
            .collect();
        paths.sort();
        assert_eq!(
            paths,
            [
                ["configurations", "sentinel_one", "rule_id::soc"],
                ["configurations", "sysdig", "rule_id::prod"],
            ]
        );
        // Not also a schema error, nor a vocabulary one.
        for code in ["schema_validation", "vocab_unknown", "internal"] {
            assert!(
                with_code(&validation, code).iter().all(|finding| !finding
                    .field_path
                    .iter()
                    .any(|key| key.starts_with("rule_id"))),
                "{code}"
            );
        }
    }

    #[test]
    fn configuration_findings_belong_to_the_configuration_check() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/deployment.toml",
            "colour = 1\n",
        );
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let validation = run(
            &fs,
            &Options {
                check: Some(Check::Configuration),
                ..Options::default()
            },
        );
        let unknown = with_code(&validation, "unknown_key");
        assert_eq!(unknown.len(), 1);
        assert_eq!(unknown[0].object_type, "configuration");
        assert_eq!(unknown[0].message, "deployment.toml.colour: unknown key");
        assert_eq!(validation.checks, [(Check::Configuration, "failed")]);
        // #1659: the finding names the file and the key's place in it.
        assert_eq!(
            unknown[0].path.as_deref(),
            Some(".opentide/configurations/deployment.toml")
        );
        assert_eq!(
            (unknown[0].line, unknown[0].column),
            (Some(1), Some(1)),
            "{:?}",
            unknown[0]
        );
        assert_eq!(validation.summary.files, 1);
    }

    /// sysdig-falco 1.0 rev. 3 (#3560): what the reader of the `[[macros]]`
    /// and `[[lists]]` of `platforms/sysdig.toml` finds wrong is a
    /// configuration finding on that file, at the value, against the Sysdig
    /// tenants of the same file.
    #[test]
    fn the_falco_entries_are_checked_by_the_configuration_check() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let check = |falco: &str| {
            fs.write(
                "/ws/.opentide/configurations/platforms/sysdig.toml",
                format!("enabled = true\n[[tenants]]\nname = \"eu3\"\n{falco}"),
            );
            run(
                &fs,
                &Options {
                    check: Some(Check::Configuration),
                    ..Options::default()
                },
            )
        };
        let good = check("[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n");
        assert!(with_code(&good, "sysdig_falco_tenant").is_empty());
        assert!(with_code(&good, "sysdig_falco_config").is_empty());
        let bad = check("[[lists]]\nname = \"l\"\ntenants = [\"us2\"]\nitems = [\"x\"]\n");
        let found = with_code(&bad, "sysdig_falco_tenant");
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(
            found[0].path.as_deref(),
            Some(".opentide/configurations/platforms/sysdig.toml")
        );
        assert_eq!(bad.checks, [(Check::Configuration, "failed")]);
        // It points at the tenant `us2`, on line 6 of `sysdig.toml`.
        assert_eq!(found[0].line, Some(6), "{:?}", found[0]);
        assert_eq!(found[0].column, Some(12), "{:?}", found[0]);
        assert_eq!(found[0].end_line, Some(6));
        assert_eq!(found[0].end_column, Some(17));
        // A fault in an entry is the reader's, once: not the model's too.
        let shape =
            check("[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\nbogus = 1\n");
        assert_eq!(with_code(&shape, "sysdig_falco_config").len(), 1);
        assert!(
            shape
                .report
                .issues
                .iter()
                .all(|d| d.code != "unknown_key" || !d.message.contains("lists")),
            "{:?}",
            shape.report.issues
        );
    }

    /// #3560: a workspace that still has 1.3.0's
    /// `platforms/sysdig-falco.toml` fails the configuration check at the
    /// start of that file, whatever it holds: it is never read, not even as
    /// TOML, so no other command stops on it.
    #[test]
    fn the_moved_falco_file_is_refused_by_the_configuration_check() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            "enabled = true\n[[tenants]]\nname = \"eu3\"\n",
        );
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig-falco.toml",
            "[[lists\nnot toml at all",
        );
        let found = run(
            &fs,
            &Options {
                check: Some(Check::Configuration),
                ..Options::default()
            },
        );
        assert_eq!(found.checks, [(Check::Configuration, "failed")]);
        let moved = with_code(&found, "sysdig_falco_file_moved");
        assert_eq!(moved.len(), 1, "{:?}", found.report.issues);
        assert_eq!(
            moved[0].path.as_deref(),
            Some(".opentide/configurations/platforms/sysdig-falco.toml")
        );
        assert_eq!((moved[0].line, moved[0].column), (Some(1), Some(1)));
        assert!(
            moved[0]
                .message
                .contains("move its `[[macros]]` and `[[lists]]` into `platforms/sysdig.toml`"),
            "{}",
            moved[0].message
        );
        assert!(with_code(&found, "config_parse").is_empty());
    }

    fn backtest_run(fs: &Arc<MemoryFs>, today: jiff::civil::Date, check: Check) -> Validation {
        run(
            fs,
            &Options {
                check: Some(check),
                today: Some(today),
                ..Options::default()
            },
        )
    }

    const BACKTEST_FILE: &str = "/ws/.opentide/configurations/backtest.toml";
    const BACKTEST_SHOWN: &str = ".opentide/configurations/backtest.toml";

    /// backtest.toml (#3634): its file-local findings are configuration
    /// findings on that file, at the key, with the code and severity the spec
    /// names, against an injected today.
    #[test]
    fn backtest_toml_is_checked_by_the_configuration_check() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let today = jiff::civil::date(2026, 12, 13);
        fs.write(BACKTEST_FILE, "[budget]\nbreach = \"error\"\n");
        let clean = backtest_run(&fs, today, Check::Configuration);
        assert_eq!(clean.checks, [(Check::Configuration, "passed")]);
        assert!(all(&clean).iter().all(|d| !d.code.starts_with("backtest_")));

        fs.write(
            BACKTEST_FILE,
            "[budget]\nbreach = \"error\"\nalerts_per_day = 5\n",
        );
        let unknown = backtest_run(&fs, today, Check::Configuration);
        let found = with_code(&unknown, "backtest_unknown_key");
        assert_eq!(found.len(), 1, "{:?}", unknown.report);
        assert_eq!(found[0].severity, Severity::Error);
        assert_eq!(found[0].object_type, "configuration");
        assert_eq!(found[0].path.as_deref(), Some(BACKTEST_SHOWN));
        assert_eq!(found[0].field_path, ["budget", "alerts_per_day"]);
        assert_eq!(
            (found[0].line, found[0].column),
            (Some(3), Some(18)),
            "{:?}",
            found[0]
        );
        assert_eq!(unknown.checks, [(Check::Configuration, "failed")]);
    }

    #[test]
    fn an_expired_exception_warns_and_a_far_one_fails_against_the_injected_today() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let exception = |expires: &str| {
            format!(
                "[[exceptions]]\nname = \"DET-1\"\nrule = \"{U1}\"\nbreach = \"off\"\n\
                 reason = \"r\"\nowner = \"o\"\nexpires = {expires}\n"
            )
        };
        fs.write(BACKTEST_FILE, exception("2026-12-12"));
        let expired = backtest_run(&fs, jiff::civil::date(2026, 12, 13), Check::Configuration);
        let warning = expired
            .report
            .warnings
            .iter()
            .filter(|d| d.code == "backtest_exception_expired")
            .collect::<Vec<_>>();
        assert_eq!(warning.len(), 1, "{:?}", expired.report);
        assert_eq!(warning[0].severity, Severity::Warning);
        assert_eq!(warning[0].path.as_deref(), Some(BACKTEST_SHOWN));
        assert_eq!(warning[0].line, Some(7), "{:?}", warning[0]);
        assert_eq!(expired.checks, [(Check::Configuration, "passed")]);
        // The day it expires it still applies.
        let on_the_day = backtest_run(&fs, jiff::civil::date(2026, 12, 12), Check::Configuration);
        assert!(with_code(&on_the_day, "backtest_exception_expired").is_empty());

        fs.write(BACKTEST_FILE, exception("2028-01-01"));
        let far = backtest_run(&fs, jiff::civil::date(2026, 12, 13), Check::Configuration);
        let found = with_code(&far, "backtest_exception_too_long");
        assert_eq!(found.len(), 1, "{:?}", far.report);
        assert_eq!(found[0].severity, Severity::Error);
        assert_eq!(far.checks, [(Check::Configuration, "failed")]);
    }

    /// A `backtest.toml` that is not TOML is the check's finding
    /// (`backtest_invalid_value`), never a configuration every command stops
    /// on: the workspace still opens, as with `sharing.toml`.
    #[test]
    fn a_backtest_toml_that_is_not_toml_stops_no_other_check() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write(BACKTEST_FILE, "[budget\nbreach = ");
        let today = jiff::civil::date(2026, 12, 13);
        let found = backtest_run(&fs, today, Check::Configuration);
        let invalid = with_code(&found, "backtest_invalid_value");
        assert_eq!(invalid.len(), 1, "{:?}", found.report);
        assert_eq!(invalid[0].path.as_deref(), Some(BACKTEST_SHOWN));
        assert!(with_code(&found, "config_parse").is_empty());
        assert_eq!(found.checks, [(Check::Configuration, "failed")]);
        let other = backtest_run(&fs, today, Check::IdUniqueness);
        assert_eq!(other.checks, [(Check::IdUniqueness, "passed")]);
        // A file that is not UTF-8 is read lossily, as `sharing.toml` is.
        fs.write(BACKTEST_FILE, vec![0xff_u8, 0xfe, b'\n']);
        let bytes = backtest_run(&fs, today, Check::Configuration);
        assert_eq!(with_code(&bytes, "backtest_invalid_value").len(), 1);
    }

    #[test]
    fn the_backtest_check_is_the_configuration_checks_and_a_narrowed_run_skips_it() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write(BACKTEST_FILE, "[budget]\nalerts_per_day = 5\n");
        let today = jiff::civil::date(2026, 12, 13);
        let other = backtest_run(&fs, today, Check::SharingConfig);
        assert!(with_code(&other, "backtest_unknown_key").is_empty());
        let default = run(
            &fs,
            &Options {
                today: Some(today),
                ..Options::default()
            },
        );
        assert_eq!(with_code(&default, "backtest_unknown_key").len(), 1);
    }

    #[test]
    fn sharing_toml_is_checked_only_when_asked() {
        let fs = workspace();
        fs.write("/ws/.opentide/configurations/sharing.toml", "[[misp]\n");
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let asked = run(
            &fs,
            &Options {
                check: Some(Check::SharingConfig),
                ..Options::default()
            },
        );
        let parse = with_code(&asked, "config_parse");
        assert_eq!(parse.len(), 1, "{:?}", asked.report);
        assert!(
            parse[0]
                .message
                .starts_with("Could not read sharing.toml: ")
        );
        assert_eq!(parse[0].object_type, "");
        assert_eq!(asked.checks, [(Check::SharingConfig, "failed")]);
        let default = run(&fs, &Options::default());
        assert!(with_code(&default, "config_parse").is_empty());
    }

    #[test]
    fn a_value_written_before_stages_suggests_its_scoped_form_and_the_migration() {
        // B18 (smoke test): a pre-0.14 `surface: [Windows]` was only
        // "not a surface value", with no route to `migrate vocab-scope`.
        let fs = workspace();
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!("name: T\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\nthreat:\n  surface:\n    - Windows\n"),
        );
        let validation = run(&fs, &Options::default());
        let unknown = with_code(&validation, "vocab_unknown");
        let finding = unknown
            .iter()
            .find(|d| d.value() == Some("Windows"))
            .unwrap_or_else(|| panic!("{:?}", validation.report.issues));
        assert_eq!(finding.suggestion.as_deref(), Some("OS::Windows"));
        assert_eq!(
            finding.help.as_deref(),
            Some("did you mean \"OS::Windows\"?")
        );
        assert!(
            finding.notes.iter().any(|(label, text)| label == "note"
                && text.contains("opentide migrate vocab-scope --apply")),
            "{:?}",
            finding.notes
        );
        assert!(finding.fix.is_some(), "validate --fix offers it");
    }

    /// One threat of `schema` that chains to another with `relation`: the chaining relation
    /// findings, errors as `(message, suggestion)` and warnings as `(code, message, suggestion)`.
    #[allow(clippy::type_complexity)]
    fn chained(
        schema: &str,
        relation: &str,
    ) -> (
        Vec<(String, Option<String>)>,
        Vec<(String, String, Option<String>)>,
    ) {
        let fs = workspace();
        fs.write(
            "/ws/objects/threats/b.yaml",
            format!("name: B\nmetadata:\n  uuid: {U2}\n  schema: {schema}\nthreat:\n  cve: [CVE-2024-3400]\n"),
        );
        fs.write(
            "/ws/objects/threats/a.yaml",
            format!(
                "name: A\nmetadata:\n  uuid: {U1}\n  schema: {schema}\nthreat:\n  chaining:\n    \
                 - vector: {U2}\n      relation: {relation}\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let errors = with_code(&validation, "chaining_relation_unknown")
            .into_iter()
            .map(|d| (d.message.clone(), d.suggestion.clone()))
            .collect();
        let warnings = validation
            .report
            .warnings
            .iter()
            .filter(|d| d.code.starts_with("chaining_relation"))
            .map(|d| (d.code.clone(), d.message.clone(), d.suggestion.clone()))
            .collect();
        (errors, warnings)
    }

    #[test]
    fn chaining_relations_are_written_with_their_stage_and_the_bare_relation_is_accepted() {
        // RFC 0009: `<stage>::<relation>` is canonical (`sequence::precedes`), the bare relation
        // a shorthand that stays accepted (#4073), on both schema revisions.
        for schema in ["threat::1.0", "threat::1.1"] {
            for relation in [
                "succeeds",
                "implemented",
                "implements",
                "enabled",
                "enabling",
                "synergize",
                "sequence::succeeds",
                "atomicity::implemented",
                "atomicity::implements",
                "support::enabled",
                "support::enabling",
                "support::synergize",
            ] {
                assert_eq!(
                    chained(schema, relation),
                    (vec![], vec![]),
                    "{schema} {relation}"
                );
            }
        }
        for relation in ["precedes", "sequence::precedes"] {
            assert_eq!(
                chained("threat::1.1", relation),
                (vec![], vec![]),
                "{relation}"
            );
        }
    }

    #[test]
    fn a_chaining_suggestion_is_the_scoped_relation() {
        let unknown = |relation: &str| chained("threat::1.1", relation).0;
        let scoped = |written: &str, suggestion: &str| {
            (
                format!("Unknown chaining relation \"{written}\""),
                Some(suggestion.to_owned()),
            )
        };
        // A typo of a bare relation, and of a scoped one.
        assert_eq!(
            unknown("succeds"),
            [scoped("succeds", "sequence::succeeds")]
        );
        assert_eq!(
            unknown("sequence::succeds"),
            [scoped("sequence::succeds", "sequence::succeeds")]
        );
        assert_eq!(unknown("enabeld"), [scoped("enabeld", "support::enabled")]);
        // A relation of another stage is no relation: the error names its own.
        assert_eq!(
            unknown("support::precedes"),
            [scoped("support::precedes", "sequence::precedes")]
        );
        let bogus = unknown("bogus::precedes");
        assert_eq!(bogus.len(), 1);
        assert_eq!(bogus[0].1.as_deref(), Some("sequence::precedes"));
    }

    #[test]
    fn preceeds_is_a_deprecated_relation_on_threat_1_0() {
        // `chaining_relations::1.0` has the misspelling, so `threat::1.0` accepts it, scoped and
        // bare, with a warning that names `sequence::precedes`.
        for relation in ["preceeds", "sequence::preceeds"] {
            let (errors, warnings) = chained("threat::1.0", relation);
            assert_eq!(errors, [], "{relation}");
            assert_eq!(
                warnings,
                [(
                    "chaining_relation_deprecated".to_owned(),
                    format!(
                        "Chaining relation \"{relation}\" is a misspelling and is deprecated; \
                         write \"sequence::precedes\""
                    ),
                    Some("sequence::precedes".to_owned())
                )],
                "{relation}"
            );
        }
        // The warning is the finding of the file: it fails `--strict`, not a plain run.
        let fs = workspace();
        fs.write(
            "/ws/objects/threats/a.yaml",
            format!(
                "name: A\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\nthreat:\n  chaining:\n    \
                 - vector: {U2}\n      relation: sequence::preceeds\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let warning = validation
            .report
            .warnings
            .iter()
            .find(|d| d.code == "chaining_relation_deprecated")
            .unwrap_or_else(|| panic!("{:?}", validation.report.warnings));
        assert_eq!(warning.severity, Severity::Warning);
        assert_eq!(warning.object_uuid, U1);
        assert_eq!(
            warning.field_path,
            ["threat", "chaining", "0", "relation"].map(str::to_owned)
        );
        assert!(warning.yaml_line.is_some());
    }

    #[test]
    fn preceeds_is_unknown_on_threat_1_1_and_precedes_is_unknown_on_threat_1_0() {
        // `chaining_relations::2.0` removes `preceeds`: the error names the replacement.
        for relation in ["preceeds", "sequence::preceeds"] {
            let (errors, warnings) = chained("threat::1.1", relation);
            assert_eq!(warnings, [], "{relation}");
            assert_eq!(errors.len(), 1, "{relation}: {errors:?}");
            assert!(
                errors[0]
                    .0
                    .starts_with(&format!("Unknown chaining relation \"{relation}\"")),
                "{}",
                errors[0].0
            );
            assert_eq!(
                errors[0].1.as_deref(),
                Some("sequence::precedes"),
                "{relation}"
            );
        }
        // The stage stays as written, even a wrong one: the error is the stage's.
        let (errors, _) = chained("threat::1.1", "support::preceeds");
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].1.as_deref(), Some("sequence::precedes"));
        // `precedes` is a relation of `chaining_relations::2.0`: `threat::1.0` does not have it,
        // and does not suggest the misspelling.
        for relation in ["precedes", "sequence::precedes"] {
            let (errors, warnings) = chained("threat::1.0", relation);
            assert_eq!(warnings, [], "{relation}");
            assert_eq!(errors.len(), 1, "{relation}: {errors:?}");
            assert!(
                errors[0].0.contains("chaining_relations::1.0"),
                "{}",
                errors[0].0
            );
            assert!(errors[0].0.contains("threat::1.1"), "{}", errors[0].0);
            assert_eq!(errors[0].1, None, "{relation}");
        }
        // A document that names no revision is read as the newest.
        let (errors, _) = chained("threat::9.9", "preceeds");
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].1.as_deref(), Some("sequence::precedes"));
    }

    #[test]
    fn a_chaining_link_holds_vector_and_relation_and_never_itself() {
        // B15 (smoke test): a link with `vectr:`/`relaton:` and a link to
        // the threat itself passed `validate`. A `description`, which
        // 0.28.x reads, still passes; another key is a warning.
        let fs = workspace();
        fs.write(
            "/ws/objects/threats/b.yaml",
            format!("name: B\nmetadata:\n  uuid: {U2}\n  schema: threat::1.0\nthreat:\n  cve: [CVE-2024-3400]\n"),
        );
        fs.write(
            "/ws/objects/threats/a.yaml",
            format!(
                "name: A\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\nthreat:\n  chaining:\n    \
                 - vector: {U1}\n      relation: sequence::precedes\n    \
                 - vectr: {U2}\n      relaton: sequence::precedes\n    \
                 - vector: {U2}\n    \
                 - vector: {U2}\n      relation: sequence::precedes\n      description: then this\n    \
                 - vector: {U2}\n      relation: sequence::precedes\n      weight: high\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let found: Vec<(String, Severity, String)> = with_code(&validation, "schema_validation")
            .into_iter()
            .filter(|d| d.field_path.get(1).map(String::as_str) == Some("chaining"))
            .map(|d| (d.field_path.join("."), d.severity, d.message.clone()))
            .collect();
        let row = |path: &str, severity: Severity, message: &str| {
            (path.to_owned(), severity, message.to_owned())
        };
        assert_eq!(
            found,
            [
                row(
                    "threat.chaining.0.vector",
                    Severity::Error,
                    "the threat chains to itself; `vector` names another threat"
                ),
                row(
                    "threat.chaining.1.vectr",
                    Severity::Error,
                    "unknown key \"vectr\"; did you mean `vector`? A link has \
                     `vector` and `relation`"
                ),
                row(
                    "threat.chaining.1.relaton",
                    Severity::Error,
                    "unknown key \"relaton\"; did you mean `relation`? A link \
                     has `vector` and `relation`"
                ),
                row(
                    "threat.chaining.2",
                    Severity::Warning,
                    "a link needs `vector` and `relation`; `relation` is missing"
                ),
                row(
                    "threat.chaining.4.weight",
                    Severity::Warning,
                    "opentide does not read the key \"weight\"; a link has \
                     `vector`, `relation` and an optional `description`"
                ),
            ],
            "{:?}",
            validation.report.issues
        );
    }

    #[test]
    fn a_value_the_model_does_not_take_names_what_to_write() {
        // An enum, a literal or a union error and CrowdStrike's `trigger`
        // say what the field takes, in the help and in `--json`'s
        // `context.expected`, spelt as YAML (`false`, not Python's `False`).
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  crowdstrike:\n    status: X\n    details:\n      trigger: sometimes\n  \
                 sentinel_one:\n    status: X\n    response:\n      treat_as_threat: maybe\n",
                rule(U1, "A")
            ),
        );
        let validation = run(&fs, &Options::default());
        let at = |path: &str| -> (Option<String>, Option<String>) {
            let finding = with_code(&validation, "schema_validation")
                .into_iter()
                .find(|d| d.field_path.join(".") == path)
                .unwrap_or_else(|| panic!("{path}: {:?}", validation.report.issues));
            (
                finding.help.clone(),
                finding
                    .context
                    .get("expected")
                    .and_then(ContextValue::as_str)
                    .map(str::to_owned),
            )
        };
        let expect =
            |help: &str, expected: &str| (Some(help.to_owned()), Some(expected.to_owned()));
        assert_eq!(
            at("configurations.crowdstrike.details.trigger"),
            expect("write verbose or summary", "verbose or summary")
        );
        assert_eq!(
            at("configurations.sentinel_one.response.treat_as_threat"),
            expect(
                "write false, \"Malicious\" or \"Suspicious\"",
                "false, \"Malicious\" or \"Suspicious\""
            )
        );
    }

    #[test]
    fn an_unknown_reference_names_the_listing_and_a_dangling_detection_model_too() {
        let fs = workspace();
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!("name: O\nmetadata:\n  uuid: {U1}\n  schema: objective::1.0\nobjective:\n  threats:\n    - {U2}\n"),
        );
        let validation = run(&fs, &Options::default());
        let refs = with_code(&validation, "invalid_ref");
        assert_eq!(refs.len(), 1, "{refs:?}");
        assert_eq!(refs[0].message, format!("Unknown threat reference {U2:?}"));
        assert_eq!(
            refs[0].help.as_deref(),
            Some("opentide info threats lists the ones that exist")
        );
        assert_eq!(refs[0].label.as_deref(), Some("no object has this id"));
        assert_eq!((refs[0].line, refs[0].column), (Some(7), Some(7)));
        assert!(
            with_code(&validation, "vocab_unknown").is_empty(),
            "one finding per cause"
        );
    }

    /// The `malapi` vocabulary is removed (#1753). No model field took its
    /// values, so a rule that names Windows APIs it listed validates as before:
    /// no error, no warning, and no finding that names the vocabulary.
    /// #1614: an unknown reference that is a near miss of a threat's name
    /// suggests that threat, by its UUID, and names it: the threats are
    /// told apart by name, and only threats are candidates.
    #[test]
    fn a_reference_that_misspells_a_threats_name_suggests_that_threat() {
        let fs = workspace();
        let threat = |uuid: &str, name: &str| {
            format!(
                "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: threat::1.0\nthreat: {{}}\n"
            )
        };
        fs.write("/ws/objects/threats/a.yaml", threat(U1, "Phishing Mail"));
        fs.write("/ws/objects/threats/b.yaml", threat(U2, "Ransomware Note"));
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!(
                "name: Phishing Mails\nmetadata:\n  uuid: {U3}\n  schema: objective::1.0\n\
                 objective:\n  threats:\n    - Phishing Mai\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let refs = with_code(&validation, "invalid_ref");
        assert_eq!(refs.len(), 1, "{refs:?}");
        assert_eq!(
            refs[0].message,
            format!(
                "Unknown threat reference \"Phishing Mai\" — did you mean \"Phishing Mail\" ({U1})?"
            )
        );
        assert_eq!(refs[0].suggestion.as_deref(), Some(U1));
    }

    /// #1614: a rule's `response.responders` takes the `[[responders]]`
    /// names of `deployment.toml`, and a near miss suggests one.
    #[test]
    fn a_responder_is_one_the_deployment_configuration_names() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/deployment.toml",
            "[[responders]]\nname = \"SOC Tier 1\"\n\n[[responders]]\nname = \"CERT\"\n",
        );
        let with_responder =
            |responder: &str| format!("{}response:\n  responders: {responder}\n", rule(U1, "A"));
        fs.write("/ws/objects/rules/a.yaml", with_responder("SOC Tier 2"));
        let validation = run(&fs, &Options::default());
        let unknown = with_code(&validation, "config_enum_unknown");
        assert_eq!(unknown.len(), 1, "{:#?}", all(&validation));
        assert_eq!(unknown[0].field_path, ["response", "responders"]);
        assert_eq!(unknown[0].suggestion.as_deref(), Some("SOC Tier 1"));
        assert_eq!(
            unknown[0].context.get("allowed"),
            Some(&ContextValue::from(vec![
                "SOC Tier 1".to_owned(),
                "CERT".to_owned()
            ]))
        );
        fs.write("/ws/objects/rules/a.yaml", with_responder("CERT"));
        let named = run(&fs, &Options::default());
        assert!(with_code(&named, "config_enum_unknown").is_empty());
    }

    #[test]
    fn a_rule_that_names_former_malapi_apis_still_validates() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/platforms/splunk.toml",
            "[platform]\nenabled = true\n",
        );
        let text = splunk_rule(U1).replace(
            "  A rule.",
            "  VirtualAllocEx, WriteProcessMemory and CreateRemoteThread into another process.",
        );
        fs.write("/ws/objects/rules/a.yaml", text);
        let validation = run(&fs, &Options::default());
        let found = all(&validation);
        assert!(found.is_empty(), "{found:#?}");
        assert_eq!(status(&validation, Check::Schema), "passed");
    }

    /// The `[[macros]]` of `platforms/splunk.toml` are checked against its
    /// tenants, each finding at its place in the file.
    #[test]
    fn a_splunk_macro_on_an_unknown_tenant_is_reported_at_its_place() {
        let fs = workspace();
        let file = ".opentide/configurations/platforms/splunk.toml";
        let text = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n\
                    [tenants.setup]\nurl = \"https://s\"\napp = \"search\"\n\n[[macros]]\n\
                    name = \"corp_a\"\ndefinition = \"index=a\"\ndescription = \"Why.\"\n\
                    tenants = [\"prod\", \"dr\"]\n";
        fs.write(format!("/ws/{file}"), text);
        let validation = run(&fs, &Options::default());
        let found = with_code(&validation, "splunk_macro_tenant");
        assert_eq!(found.len(), 1, "{:#?}", all(&validation));
        assert_eq!(
            found[0].file_path.as_deref(),
            Some(Path::new("/ws").join(file).as_path())
        );
        assert_eq!(found[0].path.as_deref(), Some(file));
        assert_eq!(
            (
                found[0].line,
                found[0].column,
                found[0].end_line,
                found[0].end_column
            ),
            (Some(14), Some(20), Some(14), Some(24))
        );
    }

    /// A rule whose only error is a platform block's constraint code (a
    /// finding its model reports under its own code, not
    /// `schema_validation`) fails the `schema` check, which runs the models
    /// (#1893): a run with `ok: false` never shows every check passed.
    #[test]
    fn a_platform_constraint_code_alone_fails_the_schema_check() {
        let fixture = |path: &str| {
            std::fs::read_to_string(
                Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../../tests/fixtures")
                    .join(path),
            )
            .unwrap()
        };
        let cases = [
            (
                "microsoft_defender/microsoft-defender.yaml",
                "      severity: High\n",
                "      severity: Severe\n",
                "microsoft_defender_severity",
            ),
            (
                "graylog/rule-graylog-aggregation-1.0.yaml",
                "    streams: sysmon\n",
                "    streams: sysmon\n    priority: Severe\n",
                "graylog_priority",
            ),
        ];
        let only = |fs: &Arc<MemoryFs>, code: &str, label: &str| {
            let validation = run(fs, &Options::default());
            let codes: std::collections::BTreeSet<&str> = validation
                .report
                .issues
                .iter()
                .map(|issue| issue.code.as_str())
                .collect();
            assert_eq!(codes, [code].into(), "{label}");
            assert!(validation.failed, "{label}");
            assert_eq!(status(&validation, Check::Schema), "failed", "{label}");
        };
        for (path, find, replace, code) in cases {
            let text = fixture(path);
            assert_eq!(text.matches(find).count(), 1, "{path}");
            let fs = workspace();
            fs.write("/ws/objects/rules/a.yaml", text.replace(find, replace));
            only(&fs, code, path);
        }
        // Two enabled Exabeam blocks that resolve to one name: the run's
        // check on the workspace, not a model's, and the `schema` check's.
        let text = fixture("exabeam/rule-exabeam-threshold-1.0.yaml");
        let uuid = "00000000-0000-4000-8003-000000000071";
        assert_eq!(text.matches(uuid).count(), 1);
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", text.replace(uuid, U1));
        fs.write("/ws/objects/rules/b.yaml", text.replace(uuid, U2));
        only(&fs, "exabeam_name_duplicate", "exabeam");
    }

    #[test]
    fn a_vocabulary_typo_has_a_safe_fix_only_when_it_is_the_same_word() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!("name: A\nmetadata:\n  uuid: {U1}\n  schema: rule::1.1\n  tlp: AMBER\n"),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            format!("name: B\nmetadata:\n  uuid: {U2}\n  schema: rule::1.1\n  tlp: ambr\n"),
        );
        let validation = run(&fs, &Options::default());
        let typos = with_code(&validation, "vocab_unknown");
        assert_eq!(typos.len(), 2);
        let fix = |file: &str| {
            typos
                .iter()
                .find(|d| d.path.as_deref() == Some(file))
                .and_then(|d| d.fix.clone())
                .unwrap()
        };
        assert!(fix("objects/rules/a.yaml").safe);
        assert_eq!(fix("objects/rules/a.yaml").edits[0].replacement, "amber");
        assert!(!fix("objects/rules/b.yaml").safe);
        assert_eq!(validation.summary.fixable, 1);
        assert_eq!(typos[0].context["vocab"].as_str(), Some("tlp::1.0"));
    }

    #[test]
    fn errors_are_sorted_and_the_summary_counts_files() {
        let fs = workspace();
        fs.write("/ws/objects/rules/b.yaml", rule("bad-b", "B"));
        fs.write("/ws/objects/rules/a.yaml", rule("bad-a", "A"));
        fs.write("/ws/objects/rules/team/c.yaml", rule(U1, "C"));
        let validation = run(
            &fs,
            &Options {
                check: Some(Check::UuidFormat),
                ..Options::default()
            },
        );
        let paths: Vec<&str> = validation
            .report
            .issues
            .iter()
            .filter_map(|d| d.path.as_deref())
            .collect();
        assert_eq!(paths, ["objects/rules/a.yaml", "objects/rules/b.yaml"]);
        assert_eq!(validation.summary.errors, 2);
        assert_eq!(validation.summary.files, 2);
        assert_eq!(validation.summary.warning_files, 1);
        assert_eq!(validation.summary.objects, 2);
        assert_eq!(validation.checks, [(Check::UuidFormat, "failed")]);
    }

    #[test]
    fn a_file_that_is_not_yaml_is_placed_and_helped() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", "name: [A\n");
        fs.write("/ws/objects/rules/b.yaml", "- a list\n");
        let validation = run(&fs, &Options::default());
        let parse = with_code(&validation, "yaml_parse");
        assert_eq!(parse.len(), 2);
        let list = parse
            .iter()
            .find(|d| d.path.as_deref() == Some("objects/rules/b.yaml"))
            .unwrap();
        assert_eq!(
            (list.line, list.column, list.end_column),
            (Some(1), Some(1), Some(9))
        );
        assert_eq!(list.help, None, "the frame's own help note says it");
        let broken = parse
            .iter()
            .find(|d| d.path.as_deref() == Some("objects/rules/a.yaml"))
            .unwrap();
        assert!(broken.line.is_some());
        assert!(
            broken
                .help
                .as_deref()
                .is_some_and(|h| h.starts_with("look at the indentation"))
        );
    }

    #[test]
    fn a_tab_indenting_a_line_is_helped_to_spaces() {
        // B9: saphyr's "while scanning a plain scalar, found a tab" is a tab
        // in the indentation columns; CRLF files the same.
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", "name: A\n\tindent: tab\n");
        fs.write("/ws/objects/rules/b.yaml", "name: B\r\n\tindent: tab\r\n");
        let validation = run(&fs, &Options::default());
        let parse = with_code(&validation, "yaml_parse");
        assert_eq!(parse.len(), 2, "{parse:?}");
        for finding in parse {
            assert!(
                finding
                    .message
                    .contains("while scanning a plain scalar, found a tab"),
                "{finding:?}"
            );
            assert_eq!((finding.line, finding.column), (Some(2), Some(1)));
            assert_eq!(
                finding.help.as_deref(),
                Some("indent with spaces: YAML does not allow a tab in indentation"),
                "{finding:?}"
            );
        }
    }

    #[test]
    fn a_file_that_does_not_load_is_helped_by_why_it_did_not() {
        // The help follows the kind of failure (a repeated key, a tab, an empty
        // file, bytes that are not UTF-8), not the words the failure is reported in.
        let fs = workspace();
        fs.write("/ws/objects/rules/dup.yaml", "name: A\nname: B\n");
        fs.write("/ws/objects/rules/tab.yaml", "name: A\n\tindent: tab\n");
        fs.write("/ws/objects/rules/quoted.yaml", "a:\n  b: \"x\n\ty\"\n");
        fs.write("/ws/objects/rules/empty.yaml", "# nothing yet\n");
        fs.write("/ws/objects/rules/list.yaml", "- a\n- b\n");
        fs.write("/ws/objects/rules/broken.yaml", "name: [A\n");
        fs.write("/ws/objects/rules/latin.yaml", b"name: caf\xe9\n".to_vec());
        let validation = run(&fs, &Options::default());
        let helps: std::collections::BTreeMap<String, Option<String>> =
            with_code(&validation, "yaml_parse")
                .into_iter()
                .map(|finding| {
                    let path = finding.path.clone().unwrap_or_default();
                    let note = finding
                        .notes
                        .iter()
                        .find(|(kind, _)| kind == "help")
                        .map(|(_, text)| text.clone());
                    (path, finding.help.clone().or(note))
                })
                .collect();
        let spaces = "indent with spaces: YAML does not allow a tab in indentation";
        let general = "look at the indentation, a missing ':' or an unclosed quote at or just before this position";
        let help = |name: &str| helps[&format!("objects/rules/{name}.yaml")].as_deref();
        assert_eq!(
            help("dup"),
            Some("keep one of the two: a mapping holds each key once")
        );
        assert_eq!(help("tab"), Some(spaces));
        assert_eq!(help("quoted"), Some(spaces));
        assert_eq!(
            help("empty"),
            Some("fill it in from a template with opentide new, or delete it")
        );
        assert_eq!(
            help("list"),
            Some("an object file is one mapping of keys such as name, metadata and description")
        );
        assert_eq!(help("broken"), Some(general));
        assert_eq!(
            help("latin"),
            Some("re-save it as UTF-8; most editors offer the encoding under Save As")
        );
    }

    fn narrowed(fs: &Arc<MemoryFs>, check: Option<Check>, selection: &Selection) -> Validation {
        run(
            fs,
            &Options {
                check,
                selection: Some(selection),
                ..Options::default()
            },
        )
    }

    fn uuids(values: &[&str]) -> Selection {
        Selection {
            uuids: values.iter().map(|v| (*v).to_owned()).collect(),
            ..Selection::default()
        }
    }

    fn files(values: &[&str]) -> Selection {
        Selection {
            files: values.iter().map(|v| (*v).to_owned()).collect(),
            ..Selection::default()
        }
    }

    fn types(values: &[&str]) -> Selection {
        Selection {
            types: values.iter().map(|v| (*v).to_owned()).collect(),
            ..Selection::default()
        }
    }

    fn paths_of<'v>(validation: &'v Validation, code: &str) -> Vec<&'v str> {
        let mut paths: Vec<&str> = with_code(validation, code)
            .iter()
            .filter_map(|d| d.path.as_deref())
            .collect();
        paths.sort_unstable();
        paths
    }

    /// A filesystem that counts the paths it resolves.
    struct CountingFs {
        inner: Arc<MemoryFs>,
        resolved: std::sync::atomic::AtomicUsize,
    }

    impl FileSystem for CountingFs {
        fn read(&self, path: &Path) -> std::io::Result<Vec<u8>> {
            self.inner.read(path)
        }

        fn kind(&self, path: &Path) -> std::io::Result<opentide_workspace::fs::EntryKind> {
            self.inner.kind(path)
        }

        fn read_dir(&self, path: &Path) -> std::io::Result<Vec<opentide_workspace::fs::DirEntry>> {
            self.inner.read_dir(path)
        }

        fn resolve(&self, path: &Path) -> PathBuf {
            self.resolved
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            self.inner.resolve(path)
        }
    }

    /// `--file` on one object of a large workspace (the language server
    /// checks the open documents this way) resolves the target and the
    /// object folders, not every object's path: resolving each component of
    /// each path cost more than checking the object (#821).
    #[test]
    fn a_file_selection_resolves_folders_not_every_object() {
        let memory = workspace();
        for i in 0..200 {
            let uuid = format!("{i:08x}-1111-4111-8111-111111111111");
            memory.write(format!("/ws/objects/rules/r{i:03}.yaml"), rule(&uuid, "R"));
        }
        let fs = Arc::new(CountingFs {
            inner: Arc::clone(&memory),
            resolved: std::sync::atomic::AtomicUsize::new(0),
        });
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
        fs.resolved.store(0, std::sync::atomic::Ordering::SeqCst);
        let validation = workspace.validate(&Options {
            selection: Some(&files(&["objects/rules/r007.yaml"])),
            ..Options::default()
        });
        assert_eq!(validation.summary.objects, 1);
        assert!(with_code(&validation, "scope_no_match").is_empty());
        let resolved = fs.resolved.load(std::sync::atomic::Ordering::SeqCst);
        assert!(
            resolved < 20,
            "{resolved} paths resolved to select one file of 200"
        );
    }

    /// An object file that is a symbolic link is selected by its own path
    /// and by its target's, as `fs.resolve` resolves them.
    #[cfg(unix)]
    #[test]
    fn a_file_selection_selects_a_linked_object_by_link_or_target() {
        let dir =
            std::env::temp_dir().join(format!("opentide-ws-scope-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("objects/rules")).unwrap();
        std::fs::create_dir_all(dir.join("shared")).unwrap();
        std::fs::write(dir.join("shared/x.yaml"), rule(U1, "Linked")).unwrap();
        std::fs::write(dir.join("objects/rules/plain.yaml"), rule(U2, "Plain")).unwrap();
        std::os::unix::fs::symlink(
            dir.join("shared/x.yaml"),
            dir.join("objects/rules/link.yaml"),
        )
        .unwrap();
        let workspace = Workspace::open_os(Some(dir.clone())).unwrap();
        let selected = |target: &str| {
            let validation = workspace.validate(&Options {
                check: Some(Check::UuidFormat),
                selection: Some(&files(&[target])),
                ..Options::default()
            });
            (
                validation.summary.objects,
                with_code(&validation, "scope_no_match").len(),
                with_code(&validation, "file_not_found").len(),
            )
        };
        let target = dir.join("shared/x.yaml").display().to_string();
        let link = dir.join("objects/rules/link.yaml").display().to_string();
        assert_eq!(selected(&target), (1, 0, 0));
        assert_eq!(selected(&link), (1, 0, 0));
        assert_eq!(selected("objects/rules/plain.yaml"), (1, 0, 0));
        assert_eq!(selected("objects/rules/none.yaml"), (0, 0, 1));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_narrowed_run_reports_the_duplicates_it_selects() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/b.yaml", rule(U1, "B"));
        fs.write("/ws/objects/rules/c.yaml", rule(U2, "C"));
        fs.write("/ws/objects/rules/d.yaml", rule(U2, "D"));
        fs.write("/ws/objects/rules/e.yaml", rule(U3, "E"));
        let check = Some(Check::IdUniqueness);
        // --uuid: the duplicates of that UUID only.
        let by_uuid = narrowed(&fs, check, &uuids(&[U1]));
        assert_eq!(paths_of(&by_uuid, "duplicate_id"), ["objects/rules/b.yaml"]);
        // --file: the later file, or the first one it repeats.
        let later = narrowed(&fs, check, &files(&["objects/rules/d.yaml"]));
        assert_eq!(paths_of(&later, "duplicate_id"), ["objects/rules/d.yaml"]);
        let first = narrowed(&fs, check, &files(&["objects/rules/a.yaml"]));
        assert_eq!(paths_of(&first, "duplicate_id"), ["objects/rules/b.yaml"]);
        // A file that repeats nothing selects no duplicate.
        let other = narrowed(&fs, check, &files(&["objects/rules/e.yaml"]));
        assert!(with_code(&other, "duplicate_id").is_empty());
        let other = narrowed(&fs, check, &uuids(&[U3]));
        assert!(with_code(&other, "duplicate_id").is_empty());
        // --type alone names no target: every duplicate.
        let by_type = narrowed(&fs, check, &types(&["rule"]));
        assert_eq!(
            paths_of(&by_type, "duplicate_id"),
            ["objects/rules/b.yaml", "objects/rules/d.yaml"]
        );
    }

    #[test]
    fn a_narrowed_run_reports_the_invalid_uuids_of_the_files_it_selects_kg_04() {
        let fs = workspace();
        for (file, name) in [("a", "A"), ("b", "B"), ("c", "C")] {
            fs.write(
                format!("/ws/objects/rules/{file}.yaml"),
                rule("bad-1", name),
            );
        }
        fs.write("/ws/objects/threats/t.yaml", rule("bad-1", "T"));
        let check = Some(Check::UuidFormat);
        for file in ["a", "b", "c"] {
            let path = format!("objects/rules/{file}.yaml");
            let one = narrowed(&fs, check, &files(&[path.as_str()]));
            assert_eq!(
                paths_of(&one, "invalid_uuid"),
                [path.as_str()],
                "--file {path}"
            );
        }
        let threats = narrowed(&fs, check, &types(&["threat"]));
        assert!(
            paths_of(&threats, "invalid_uuid")
                .iter()
                .all(|path| !path.starts_with("objects/rules/")),
            "--type threat: {:?}",
            paths_of(&threats, "invalid_uuid")
        );
        let rules = narrowed(&fs, check, &types(&["rule"]));
        assert_eq!(
            paths_of(&rules, "invalid_uuid"),
            [
                "objects/rules/a.yaml",
                "objects/rules/b.yaml",
                "objects/rules/c.yaml"
            ]
        );
    }

    #[test]
    fn a_parse_error_outside_the_selected_types_is_not_reported() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", "name: [A\n");
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!("name: T\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\n"),
        );
        let threats = narrowed(&fs, None, &types(&["threat"]));
        assert!(
            with_code(&threats, "yaml_parse").is_empty(),
            "{:?}",
            threats.report
        );
        let rules = narrowed(&fs, None, &types(&["rule"]));
        assert_eq!(paths_of(&rules, "yaml_parse"), ["objects/rules/a.yaml"]);
    }

    #[test]
    fn a_scope_that_selects_nothing_fails_the_object_check_that_ran() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let validation = narrowed(&fs, Some(Check::UuidFormat), &uuids(&[U2]));
        assert_eq!(with_code(&validation, "scope_no_match").len(), 1);
        assert_eq!(validation.report.issues.len(), 1, "{:?}", validation.report);
        assert_eq!(validation.checks, [(Check::UuidFormat, "failed")]);
        // The object itself passes the check.
        let selected = narrowed(&fs, Some(Check::UuidFormat), &uuids(&[U1]));
        assert_eq!(selected.checks, [(Check::UuidFormat, "passed")]);
    }

    #[test]
    fn a_narrowed_run_reports_the_configuration_only_when_it_is_the_check_asked() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/deployment.toml",
            "colour = 1\n",
        );
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let selection = uuids(&[U1]);
        let asked = narrowed(&fs, Some(Check::Configuration), &selection);
        assert_eq!(with_code(&asked, "unknown_key").len(), 1);
        assert_eq!(asked.checks, [(Check::Configuration, "failed")]);
        let default = narrowed(&fs, None, &selection);
        assert!(
            all(&default)
                .iter()
                .all(|d| d.object_type != "configuration"),
            "{:?}",
            default.report
        );
        assert!(default.checks.contains(&(Check::Configuration, "passed")));
    }

    #[test]
    fn errors_of_one_file_follow_its_lines() {
        let fs = workspace();
        // `tlp` sorts before `uuid` by field, but is written after it.
        fs.write(
            "/ws/objects/rules/a.yaml",
            "name: A\nmetadata:\n  uuid: bad-a\n  schema: rule::1.1\n  tlp: ambr\n",
        );
        let validation = run(&fs, &Options::default());
        let codes: Vec<&str> = validation
            .report
            .issues
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        let position = |code: &str| codes.iter().position(|c| *c == code).unwrap();
        assert!(
            position("invalid_uuid") < position("vocab_unknown"),
            "{codes:?}"
        );
        let lines: Vec<i64> = validation
            .report
            .issues
            .iter()
            .map(|d| d.yaml_line.map_or(-1, |l| i64::try_from(l).unwrap()))
            .collect();
        assert!(lines.windows(2).all(|w| w[0] <= w[1]), "{lines:?}");
    }

    fn finding(code: &str, value: &str, suggestion: Option<&str>) -> Diagnostic {
        Diagnostic::error(code, format!("{code} {value}"))
            .object(U1, "objective")
            .at(["objective", "threats", "0"])
            .with("value", value)
            .suggest(suggestion.map(str::to_owned))
    }

    #[test]
    fn a_reference_absorbs_the_vocabulary_finding_on_its_value_and_its_suggestion() {
        let merged = merge_reference_findings(vec![
            finding("vocab_unknown", U2, Some(U3)),
            finding("invalid_ref", U2, None),
            finding("vocab_unknown", "other", Some("x")),
        ]);
        let shown: Vec<(&str, Option<&str>, Option<&str>)> = merged
            .iter()
            .map(|d| (d.code.as_str(), d.value(), d.suggestion.as_deref()))
            .collect();
        assert_eq!(
            shown,
            [
                ("invalid_ref", Some(U2), Some(U3)),
                ("vocab_unknown", Some("other"), Some("x"))
            ]
        );
        // A reference's own suggestion stays.
        let merged = merge_reference_findings(vec![
            finding("invalid_ref", U2, Some(U1)),
            finding("vocab_unknown", U2, Some(U3)),
        ]);
        assert_eq!(merged.len(), 1);
        assert_eq!(merged[0].suggestion.as_deref(), Some(U1));
        // Without a reference finding, nothing changes.
        let alone = vec![finding("vocab_unknown", U2, Some(U3))];
        assert_eq!(merge_reference_findings(alone.clone()), alone);
    }

    #[test]
    fn a_vocabulary_list_of_the_wrong_shape_is_reported_once() {
        let fs = workspace();
        let packed = "Elevation of privilege; Repudiation";
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!(
                "name: T\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\nthreat:\n  leverage: [Repudiation, '{packed}']\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let on_value: Vec<&Diagnostic> = all(&validation)
            .into_iter()
            .filter(|d| d.field_path == ["threat", "leverage", "1"])
            .collect();
        assert_eq!(on_value.len(), 1, "{on_value:?}");
        assert_eq!(on_value[0].code, "schema_validation");
        assert!(
            on_value[0]
                .message
                .contains("packs several vocabulary names"),
            "{}",
            on_value[0].message
        );
        assert!(
            with_code(&validation, "vocab_unknown").is_empty(),
            "{:?}",
            with_code(&validation, "vocab_unknown")
        );
    }

    /// #1614: a packed value near one vocabulary name stays the model's
    /// shape finding: it is not turned into a typo of that name.
    #[test]
    fn a_packed_value_near_a_vocabulary_name_is_a_shape_finding() {
        let fs = workspace();
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!(
                "name: T\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\nthreat:\n  leverage: \
                 ['Spoofin; x']\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let on_value: Vec<(&str, Option<&str>)> = all(&validation)
            .into_iter()
            .filter(|d| d.field_path == ["threat", "leverage", "0"])
            .map(|d| (d.code.as_str(), d.suggestion.as_deref()))
            .collect();
        assert_eq!(on_value, [("schema_validation", None)]);
    }

    /// #1614: a reference field the model rejects is an unknown reference
    /// to the value written, which the finding carries.
    #[test]
    fn a_reference_field_the_model_rejects_carries_its_value() {
        let fs = workspace();
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!(
                "name: O\nmetadata:\n  uuid: {U1}\n  schema: objective::1.0\nobjective:\n  \
                 threats: x, y\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let refs = with_code(&validation, "invalid_ref");
        assert_eq!(refs.len(), 1, "{refs:?}");
        assert_eq!(refs[0].field_path, ["objective", "threats"]);
        assert_eq!(refs[0].value(), Some("x, y"));
    }

    /// #1614: a chaining link's `vector` names a threat that exists, or it
    /// is an unknown reference at that link.
    #[test]
    fn a_chaining_vector_names_a_threat_that_exists() {
        let fs = workspace();
        fs.write(
            "/ws/objects/threats/b.yaml",
            format!("name: B\nmetadata:\n  uuid: {U2}\n  schema: threat::1.0\nthreat: {{}}\n"),
        );
        fs.write(
            "/ws/objects/threats/a.yaml",
            format!(
                "name: A\nmetadata:\n  uuid: {U1}\n  schema: threat::1.0\nthreat:\n  chaining:\n    \
                 - vector: {U2}\n      relation: leads_to\n    - vector: {U3}\n      relation: \
                 leads_to\n"
            ),
        );
        let validation = run(&fs, &Options::default());
        let refs: Vec<(&[String], Option<&str>)> = with_code(&validation, "invalid_ref")
            .into_iter()
            .map(|d| (d.field_path.as_slice(), d.value()))
            .collect();
        assert_eq!(
            refs,
            [(
                &["threat", "chaining", "1", "vector"].map(str::to_owned)[..],
                Some(U3)
            )]
        );
    }

    /// #1614: a platform block's `status` outside `[[statuses]]` is one
    /// finding on that block.
    #[test]
    fn a_platform_status_outside_the_configured_ones_is_one_finding() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/deployment.toml",
            "[[statuses]]\nname = \"LIVE\"\nstrategy = \"release\"\n\n[[statuses]]\nname = \
             \"STAGING\"\nstrategy = \"release\"\n",
        );
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  splunk:\n    status: STAGIN\n  sentinel:\n    status: LIVE\n",
                rule(U1, "A")
            ),
        );
        let validation = run(&fs, &Options::default());
        let unknown: Vec<(&[String], Option<&str>, Option<&str>)> =
            with_code(&validation, "config_enum_unknown")
                .into_iter()
                .map(|d| (d.field_path.as_slice(), d.value(), d.suggestion.as_deref()))
                .collect();
        assert_eq!(
            unknown,
            [(
                &["configurations", "splunk", "status"].map(str::to_owned)[..],
                Some("STAGIN"),
                Some("STAGING")
            )]
        );
    }

    #[test]
    fn a_broken_shard_is_reported_once_and_only_for_the_rule_selected() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/b.yaml", rule(U2, "B"));
        fs.write(
            format!("/ws/.opentide/states/deployment/{U1}.json"),
            "{\"schema\": \"deployment.state::1.0\"}",
        );
        let full = run(&fs, &Options::default());
        assert_eq!(with_code(&full, "deployment_state_shape").len(), 1);
        let own = narrowed(&fs, None, &uuids(&[U1]));
        assert_eq!(with_code(&own, "deployment_state_shape").len(), 1);
        let other = narrowed(&fs, None, &uuids(&[U2]));
        assert!(with_code(&other, "deployment_state_shape").is_empty());
    }

    /// #1938: `validate`'s `states` check reads a shard's name as `deploy`
    /// does. `deploy` refuses a rule whose shard sits beside another file
    /// naming the same rule (`{<32 hex digits>}.json`, `uuid:<uuid>.json`);
    /// `validate` used to read those names with `Uuid::try_parse`, which
    /// refuses them, so it passed the rule `deploy` then refused.
    #[test]
    fn a_shard_named_in_another_uuid_spelling_is_the_mismatch_deploy_reports() {
        let compact = U1.replace('-', "");
        for variant in [format!("{{{compact}}}"), format!("uuid:{U1}")] {
            let fs = workspace();
            fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
            fs.write(
                format!("/ws/.opentide/states/deployment/{U1}.json"),
                format!(
                    r#"{{"schema":"deployment.state::1.0","object_uuid":"{U1}","platforms":{{}}}}"#
                ),
            );
            fs.write(
                format!("/ws/.opentide/states/deployment/{variant}.json"),
                format!(
                    r#"{{"schema":"deployment.state::1.0","object_uuid":"{U1}","platforms":{{}}}}"#
                ),
            );
            // The rule's own check, as `validate --file` and the editor run it.
            let own = narrowed(&fs, None, &uuids(&[U1]));
            let mismatches = with_code(&own, "deployment_state_uuid_mismatch");
            assert_eq!(mismatches.len(), 1, "{variant}: {mismatches:?}");
            assert!(
                mismatches[0].message.contains(&format!(
                    "holds {variant}.json for rule {U1}; the only valid name is {U1}.json"
                )),
                "{}",
                mismatches[0].message
            );
            // A full run names both files as one rule's.
            let full = run(&fs, &Options::default());
            assert!(
                with_code(&full, "deployment_state_uuid_mismatch")
                    .iter()
                    .any(|d| d.message.contains(&format!("all name rule {U1}"))),
                "{variant}: {:?}",
                with_code(&full, "deployment_state_uuid_mismatch")
            );
        }
    }

    /// `Workspace::rule_shard_findings` is what `validate --file` files on
    /// each selected rule for its own shard, placed the same way: the editor
    /// adds it to an open rule when it keeps a full run's findings (#1750).
    #[test]
    fn rule_shard_findings_are_what_validate_file_files_on_the_rule() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        fs.write("/ws/objects/rules/b.yaml", rule(U2, "B"));
        fs.write(format!("/ws/.opentide/states/deployment/{U1}.json"), "[]");
        let narrowed = narrowed(&fs, None, &files(&["/ws/objects/rules/a.yaml"]));
        let want: Vec<&Diagnostic> = all(&narrowed)
            .into_iter()
            .filter(|d| d.code.starts_with("deployment_state_"))
            .collect();
        assert_eq!(want.len(), 1, "{want:?}");
        assert_eq!(
            want[0].file_path.as_deref(),
            Some(Path::new("/ws/objects/rules/a.yaml"))
        );
        let ws = open(&fs);
        let got = ws.rule_shard_findings(&[
            PathBuf::from("/ws/objects/rules/a.yaml"),
            PathBuf::from("/ws/objects/rules/b.yaml"),
        ]);
        assert_eq!(got.iter().collect::<Vec<_>>(), want);
        assert!(
            ws.rule_shard_findings(&[PathBuf::from("/ws/objects/rules/b.yaml")])
                .is_empty()
        );
    }

    /// A query analysis that reports one finding per object at
    /// `configurations.splunk.query`, and records how it was called.
    struct StubQueries {
        calls: Mutex<Vec<(Vec<String>, bool)>>,
    }

    impl QueryCheck for StubQueries {
        fn check(
            &self,
            _ws: &Workspace,
            objects: Vec<QueryObject>,
            as_warnings: bool,
        ) -> QueryFindings {
            self.calls.lock().unwrap().push((
                objects.iter().map(|o| o.uuid.clone()).collect(),
                as_warnings,
            ));
            let mut found = QueryFindings {
                queries: objects.len(),
                ..QueryFindings::default()
            };
            for object in objects {
                let make = |field: &[&str]| {
                    let severity = if as_warnings {
                        Diagnostic::warning("kql_syntax", "bad query")
                    } else {
                        Diagnostic::error("kql_syntax", "bad query")
                    };
                    severity
                        .object(&object.uuid, &object.family)
                        .file(&object.path)
                        .at(field.iter().copied())
                        .with("source", "engine")
                };
                let finding = make(&["configurations", "splunk", "query"]);
                if as_warnings {
                    found.warnings.push(finding);
                } else {
                    found.errors.push(finding);
                }
            }
            found
        }
    }

    fn stub() -> StubQueries {
        StubQueries {
            calls: Mutex::new(Vec::new()),
        }
    }

    fn with_queries(fs: &Arc<MemoryFs>, queries: QueriesMode, check: &StubQueries) -> Validation {
        run(
            fs,
            &Options {
                queries,
                query_check: Some(check),
                ..Options::default()
            },
        )
    }

    fn engine_paths(items: &[Diagnostic]) -> Vec<&Path> {
        items
            .iter()
            .filter(|d| d.code == "kql_syntax")
            .filter_map(|d| d.file_path.as_deref())
            .collect()
    }

    fn engine_findings(validation: &Validation) -> (Vec<&Path>, Vec<&Path>) {
        (
            engine_paths(&validation.report.issues),
            engine_paths(&validation.report.warnings),
        )
    }

    #[test]
    fn the_query_check_reports_the_engine_findings_once_and_as_asked() {
        let fs = workspace();
        // a.yaml's query is the schema's to reject (a number); b.yaml's is the engine's.
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  splunk:\n    query: 5\n",
                rule(U1, "A")
            ),
        );
        fs.write("/ws/objects/rules/b.yaml", rule(U2, "B"));
        let a = Path::new("/ws/objects/rules/a.yaml");
        let b = Path::new("/ws/objects/rules/b.yaml");

        let check = stub();
        let errors = with_queries(&fs, QueriesMode::Error, &check);
        let mut called = check.calls.lock().unwrap().clone();
        called[0].0.sort();
        assert_eq!(called, [(vec![U1.to_owned(), U2.to_owned()], false)]);
        assert!(
            errors
                .report
                .issues
                .iter()
                .any(|d| d.file_path.as_deref() == Some(a)
                    && d.field_path == ["configurations", "splunk", "query"]
                    && d.code != "kql_syntax"),
            "the schema rejects a.yaml's query: {:?}",
            errors.report.issues
        );
        assert_eq!(engine_findings(&errors), (vec![b], vec![]));
        assert_eq!(errors.report.stats.queries_checked, Some(2));
        assert_eq!(errors.summary.queries, Some(2));
        assert!(errors.checks.contains(&(Check::Queries, "failed")));
        assert!(errors.failed);

        let check = stub();
        let warned = with_queries(&fs, QueriesMode::Warn, &check);
        assert!(check.calls.lock().unwrap()[0].1, "asked for warnings");
        assert_eq!(engine_findings(&warned), (vec![], vec![b]));
        assert!(warned.checks.contains(&(Check::Queries, "passed")));
        assert!(warned.warned);

        let check = stub();
        let off = with_queries(&fs, QueriesMode::Off, &check);
        assert!(check.calls.lock().unwrap().is_empty());
        assert!(off.checks.iter().all(|(c, _)| *c != Check::Queries));
        assert_eq!(off.report.stats.queries_checked, None);
    }

    /// A queries check that takes `pause` before it answers.
    struct Slow {
        pause: std::time::Duration,
    }

    impl QueryCheck for Slow {
        fn check(&self, _ws: &Workspace, objects: Vec<QueryObject>, _: bool) -> QueryFindings {
            std::thread::sleep(self.pause);
            QueryFindings {
                queries: objects.len(),
                ..QueryFindings::default()
            }
        }
    }

    /// #1614: `wall_ms` is the run's own clock, from before the checks to
    /// after the queries check: at least the time the queries check took,
    /// at most the time the caller waited.
    #[test]
    fn the_wall_time_spans_the_run() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", rule(U1, "A"));
        let pause = std::time::Duration::from_millis(30);
        let started = std::time::Instant::now();
        let validation = run(
            &fs,
            &Options {
                queries: QueriesMode::Error,
                query_check: Some(&Slow { pause }),
                ..Options::default()
            },
        );
        let waited = started.elapsed().as_secs_f64() * 1_000.0;
        let wall = validation.report.stats.wall_ms;
        assert!(
            (30.0..=waited + 0.01).contains(&wall),
            "{wall} ms, waited {waited} ms"
        );
    }

    /// #1614: only a schema finding on the query itself stands for the
    /// engine's: one on another key of the same block leaves the engine's
    /// finding on the query reported.
    #[test]
    fn a_schema_finding_beside_the_query_keeps_the_engines() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/b.yaml",
            format!(
                "{}configurations:\n  splunk:\n    enabled: true\n    query: index=main\n    \
                 status: 5\n",
                rule(U2, "B")
            ),
        );
        let validation = with_queries(&fs, QueriesMode::Error, &stub());
        let status = with_code(&validation, "schema_validation")
            .into_iter()
            .filter(|d| d.field_path == ["configurations", "splunk", "status"])
            .count();
        assert_eq!(status, 1);
        assert_eq!(
            engine_findings(&validation),
            (vec![Path::new("/ws/objects/rules/b.yaml")], vec![])
        );
    }

    /// Records what the queries check saw: whether the workspace still held
    /// its index, and each object's text.
    struct Watching {
        seen: Mutex<Vec<(bool, Vec<String>)>>,
        inner: StubQueries,
    }

    impl QueryCheck for Watching {
        fn check(
            &self,
            ws: &Workspace,
            objects: Vec<QueryObject>,
            as_warnings: bool,
        ) -> QueryFindings {
            // The document is the one the other checks read (#4806).
            assert!(
                ws.index().is_empty()
                    || objects.iter().all(|o| {
                        let indexed = ws.index().object(&o.family, &o.uuid).unwrap();
                        Arc::ptr_eq(&indexed.document, &o.document)
                    })
            );
            self.seen.lock().unwrap().push((
                ws.index().is_empty(),
                objects
                    .iter()
                    .map(|o| o.document.source().to_owned())
                    .collect(),
            ));
            self.inner.check(ws, objects, as_warnings)
        }
    }

    /// The command line's run frees the index before the queries check
    /// (#1071) and reports what the library's run reports, finding for
    /// finding: the queries read the same documents, and every finding is placed
    /// as before, from a document kept for it or from its file.
    #[test]
    fn a_releasing_run_frees_the_index_before_the_queries_and_reports_the_same() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  splunk:\n    query: 5\n",
                rule(U1, "A")
            ),
        );
        fs.write("/ws/objects/rules/b.yaml", rule(U2, "B"));
        fs.write("/ws/objects/rules/c.yaml", rule("not-a-uuid", "C"));
        fs.write("/ws/objects/rules/d.yaml", "name: [unclosed\n");
        let watching = || Watching {
            seen: Mutex::new(Vec::new()),
            inner: stub(),
        };
        let shown = |validation: &Validation| {
            format!(
                "{:?} {:?} {:?} {:?} {} {}",
                validation.report.issues,
                validation.report.warnings,
                validation.checks,
                validation.summary,
                validation.failed,
                validation.warned
            )
        };
        for queries in [QueriesMode::Error, QueriesMode::Warn] {
            let kept = watching();
            let options = Options {
                queries,
                query_check: Some(&kept),
                ..Options::default()
            };
            let library = open(&fs).validate(&options);
            let released = watching();
            let options = Options {
                query_check: Some(&released),
                ..options
            };
            let mut ws = open(&fs);
            let command_line = ws.validate_releasing(&options);
            assert_eq!(shown(&command_line), shown(&library));
            assert!(!library.report.issues.is_empty(), "findings to place");
            let kept = kept.seen.into_inner().unwrap();
            let released = released.seen.into_inner().unwrap();
            assert!(!kept[0].0, "the library's run keeps its index");
            assert!(released[0].0, "the index is released before the queries");
            assert_eq!(released[0].1, kept[0].1, "the same texts");
            assert!(ws.index().is_empty());
            // Nothing worked out from the released objects is read again: a
            // run on the released workspace sees no object.
            let again = ws.validate(&Options::default());
            assert_eq!(again.summary.objects, 0, "{:?}", again.report.issues);
            assert!(
                again
                    .report
                    .issues
                    .iter()
                    .all(|issue| issue.code != "duplicate_id")
            );
        }
    }
    mod cve {
        use super::*;
        use opentide_workspace::validate::{CveCheck, CveLookup, cve_identifiers, cve_non_strings};

        /// Answers from a table, as the CLI's lookup would.
        struct Table(Mutex<Vec<String>>);

        impl CveCheck for Table {
            fn canonical(&self, text: &str) -> String {
                text.trim().to_uppercase()
            }

            fn lookup(&self, threat: &str, id: &str) -> CveLookup {
                self.0.lock().unwrap().push(format!("{threat} {id}"));
                match id {
                    "CVE-2024-1" => CveLookup::Found,
                    "CVE-2024-2" => CveLookup::NotFound,
                    _ => CveLookup::Unavailable("down".to_owned()),
                }
            }
        }

        fn threat(uuid: &str, cve: &str) -> String {
            format!(
                "name: T\nmetadata:\n  uuid: {uuid}\n  schema: threat::1.0\nthreat:\n  cve: {cve}\n"
            )
        }

        #[test]
        fn unknown_references_are_errors_and_unreachable_ones_warnings() {
            let fs = workspace();
            fs.write(
                "/ws/objects/threats/a.yaml",
                threat(U1, "[cve-2024-1, CVE-2024-2, x, ' cve-2024-2', 7]"),
            );
            fs.write("/ws/objects/threats/b.yaml", threat(U2, "null"));
            let table = Table(Mutex::new(Vec::new()));
            let validation = run(
                &fs,
                &Options {
                    check: Some(Check::Cve),
                    cve_check: Some(&table),
                    ..Options::default()
                },
            );
            assert_eq!(
                *table.0.lock().unwrap(),
                [
                    format!("{U1} CVE-2024-1"),
                    format!("{U1} CVE-2024-2"),
                    format!("{U1} X")
                ]
            );
            let invalid = with_code(&validation, "invalid_cve");
            assert_eq!(invalid.len(), 1);
            assert_eq!(
                invalid[0].message,
                "Invalid CVE references: 7 (integer, not a string), CVE-2024-2"
            );
            assert_eq!(invalid[0].field_path, ["threat", "cve"]);
            let unchecked = with_code(&validation, "cve_lookup_unavailable");
            assert_eq!(
                unchecked[0].message,
                "Could not check CVE references on Vulnerability-Lookup: X (down)"
            );
            assert_eq!(unchecked[0].severity, Severity::Warning);
            assert_eq!(status(&validation, Check::Cve), "failed");
            // Without a lookup the check reports nothing.
            let quiet = run(
                &fs,
                &Options {
                    check: Some(Check::Cve),
                    ..Options::default()
                },
            );
            assert!(with_code(&quiet, "invalid_cve").is_empty());
        }

        #[test]
        fn identifiers_are_the_fields_strings() {
            let canonical = |text: &str| text.trim().to_owned();
            let doc = opentide_schema::node::load(
                "a: CVE-1\nb: [1, true, null, CVE-1, CVE-1]\nc: 5\nd: ' '\n",
            )
            .unwrap();
            let root = doc.root_node().unwrap();
            let get = |key: &str| root.get(key);
            assert_eq!(cve_identifiers(get("a"), &canonical), ["CVE-1"]);
            assert_eq!(cve_identifiers(get("b"), &canonical), ["CVE-1"]);
            assert_eq!(
                cve_non_strings(get("b")),
                [
                    "1 (integer, not a string)",
                    "true (boolean, not a string)",
                    "null (null, not a string)"
                ]
            );
            assert!(cve_identifiers(get("c"), &canonical).is_empty());
            assert_eq!(cve_non_strings(get("c")), ["5 (integer, not a string)"]);
            assert!(cve_non_strings(get("a")).is_empty());
            assert!(cve_identifiers(get("d"), &canonical).is_empty());
            assert!(cve_identifiers(None, &canonical).is_empty());
        }
    }

    /// A plugin's block check (UC-4.5): it claims `acme`, flags `severity`.
    struct AcmeBlocks;

    impl opentide_workspace::validate::PlatformConfigurations for AcmeBlocks {
        fn platforms(&self) -> Vec<String> {
            vec!["acme".to_owned(), "sentinel".to_owned()]
        }

        fn check(
            &self,
            platform: &str,
            block: &serde_json::Value,
        ) -> Vec<opentide_workspace::validate::PlatformFinding> {
            assert_eq!(platform, "acme");
            let mut found = Vec::new();
            if !block["severity"].is_i64() {
                found.push(opentide_workspace::validate::PlatformFinding::new(
                    vec!["severity".to_owned()],
                    "expected an integer",
                    false,
                ));
            }
            if block.get("note").is_some() {
                found.push(opentide_workspace::validate::PlatformFinding::new(
                    vec!["note".to_owned()],
                    "note is deprecated",
                    true,
                ));
            }
            found
        }
    }

    #[test]
    fn a_plugin_block_is_checked_by_the_plugin_not_refused_as_an_extra_key() {
        let fs = workspace();
        let text = format!(
            "{}configurations:\n  acme:\n    severity: high\n    note: x\n",
            rule(U1, "A")
        );
        fs.write("/ws/objects/rules/a.yaml", text);
        let place =
            |path: &[&str]| -> Vec<String> { path.iter().map(|part| (*part).to_owned()).collect() };
        let without = run(&fs, &Options::default());
        assert!(
            without
                .report
                .issues
                .iter()
                .any(|d| d.field_path == place(&["configurations", "acme"])),
            "an unknown platform's block is an extra key without a plugin"
        );
        let extra = without
            .report
            .issues
            .iter()
            .find(|d| d.field_path == place(&["configurations", "acme"]))
            .expect("the unknown block is reported");
        // The frame points at the key because the finding says it is about
        // a key, not because of its wording.
        assert_eq!(extra.kind, Some(opentide_schema::ErrorKind::UnknownKey));
        let with = run(
            &fs,
            &Options {
                platform_configurations: Some(&AcmeBlocks),
                ..Options::default()
            },
        );
        assert!(
            !with
                .report
                .issues
                .iter()
                .any(|d| d.field_path == place(&["configurations", "acme"]))
        );
        let severity = with
            .report
            .issues
            .iter()
            .find(|d| d.field_path == place(&["configurations", "acme", "severity"]))
            .unwrap();
        assert_eq!(severity.code, "schema_validation");
        assert_eq!(severity.message, "acme: expected an integer");
        assert_eq!(severity.object_uuid, U1);
        assert_eq!(severity.line, Some(7));
        let note = with
            .report
            .warnings
            .iter()
            .find(|d| d.field_path == place(&["configurations", "acme", "note"]))
            .unwrap();
        assert_eq!(note.message, "acme: note is deprecated");
    }

    /// A plugin's check owns only the blocks of the platforms it names that
    /// are not built in: a built-in block (`AcmeBlocks` names `sentinel` too)
    /// and a block of a platform nobody owns keep the schema's findings, and
    /// the plugin is not asked about either (`AcmeBlocks::check` asserts it
    /// is only asked about `acme`).
    #[test]
    fn a_plugin_is_not_asked_about_a_built_in_or_an_unowned_block() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sentinel:\n    bogus_key: 1\n  zzz:\n    severity: 1\n",
                rule(U1, "A")
            ),
        );
        let without = run(&fs, &Options::default());
        let with = run(
            &fs,
            &Options {
                platform_configurations: Some(&AcmeBlocks),
                ..Options::default()
            },
        );
        assert!(
            without
                .report
                .issues
                .iter()
                .any(|d| d.field_path.first().map(String::as_str) == Some("configurations")),
            "the blocks do have findings of their own"
        );
        let own = |v: &Validation| -> Vec<(String, Vec<String>, String)> {
            v.report
                .issues
                .iter()
                .map(|d| (d.code.clone(), d.field_path.clone(), d.message.clone()))
                .collect()
        };
        assert_eq!(own(&with), own(&without));
    }

    /// Making way for a plugin's findings removes only the schema's finding
    /// on that block, in that rule's file: another finding of the same file
    /// stays, and so does the same block's finding in another rule's file
    /// that the plugin has not been asked about yet.
    #[test]
    fn a_plugin_block_replaces_only_its_own_blocks_schema_finding() {
        let fs = workspace();
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}bogus_top_level_key: 1\nconfigurations:\n  acme:\n    severity: 1\n",
                rule(U1, "A")
            ),
        );
        let without = run(&fs, &Options::default());
        let with = run(
            &fs,
            &Options {
                platform_configurations: Some(&AcmeBlocks),
                ..Options::default()
            },
        );
        let at = |v: &Validation, first: &str| {
            v.report
                .issues
                .iter()
                .filter(|d| d.field_path.first().map(String::as_str) == Some(first))
                .count()
        };
        assert_eq!(at(&without, "bogus_top_level_key"), 1, "{without:?}");
        assert_eq!(
            at(&with, "bogus_top_level_key"),
            1,
            "the other finding stays"
        );
        assert_eq!(at(&without, "configurations"), 1);
        assert_eq!(
            at(&with, "configurations"),
            0,
            "the plugin's block check replaces it"
        );
    }

    /// `validate` never stops, whatever hooks its options carry: a `stop`
    /// that always says stop, with a memo, still gives the whole report (only
    /// `validate_resumable` honours them), and leaves the memo untouched.
    #[test]
    fn validate_ignores_the_stop_and_memo_it_is_given() {
        use opentide_workspace::validate::ObjectMemo;
        let fs = workspace();
        // More objects than a batch (`stop` is asked between batches), the
        // first two sharing a UUID so that the report has a finding.
        let cores = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
        for n in 0..(32.max(4 * cores) * 2 + 2) {
            let uuid = if n < 2 {
                U1.to_owned()
            } else {
                format!("00000000-0000-4000-8000-{n:012}")
            };
            fs.write(
                format!("/ws/objects/rules/r{n}.yaml"),
                rule(&uuid, &format!("R{n}")),
            );
        }
        let plain = run(&fs, &Options::default());
        assert!(!with_code(&plain, "duplicate_id").is_empty());
        let memo = ObjectMemo::default();
        let stop = || true;
        let options = Options {
            memo: Some(&memo),
            stop: Some(&stop),
            ..Options::default()
        };
        let ws = open(&fs);
        let hooked = ws.validate(&options);
        assert_eq!(hooked.report.issues.len(), plain.report.issues.len());
        assert_eq!(hooked.exit_code(), plain.exit_code());
        assert!(
            ws.validate_resumable(&options).is_none(),
            "the hook does stop a run that is allowed to"
        );
    }

    /// A rule with one platform block, `block` indented under it.
    fn rule_with(uuid: &str, name: &str, platform: &str, block: &str) -> String {
        format!(
            "{}configurations:\n  {platform}:\n{block}",
            rule(uuid, name)
        )
    }

    /// The rules each finding of `code` is on.
    fn on(validation: &Validation, code: &str) -> Vec<String> {
        let mut uuids: Vec<String> = with_code(validation, code)
            .iter()
            .map(|d| d.object_uuid.clone())
            .collect();
        uuids.sort();
        uuids
    }

    /// Each finding of `code` is in its own rule's file: `files[uuid]`.
    fn in_own_file(validation: &Validation, code: &str, files: &[(&str, &str)]) {
        for finding in with_code(validation, code) {
            let (_, file) = files
                .iter()
                .find(|(uuid, _)| *uuid == finding.object_uuid)
                .unwrap();
            assert_eq!(
                finding.file_path.as_deref(),
                Some(Path::new(file)),
                "{code} on {}",
                finding.object_uuid
            );
        }
    }

    const FILES: [(&str, &str); 3] = [
        (U1, "/ws/objects/rules/a.yaml"),
        (U2, "/ws/objects/rules/b.yaml"),
        (U3, "/ws/objects/rules/c.yaml"),
    ];

    fn only(uuid: &str) -> Selection {
        Selection {
            uuids: vec![uuid.to_owned()],
            ..Selection::default()
        }
    }

    // Cross-rule checks, held here and not only by the CLI's snapshots (the
    // mutation experiment of #844 found them unheld by this crate's tests).

    #[test]
    fn two_graylog_blocks_with_one_title_are_a_duplicate_on_each_rule_in_scope() {
        let fs = workspace();
        let block =
            |title: &str, enabled: bool| format!("    enabled: {enabled}\n    name: {title}\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "graylog", &block("Same", true)),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "graylog", &block("Same", true)),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "C", "graylog", &block("Other", true)),
        );
        let validation = run(&fs, &Options::default());
        assert_eq!(on(&validation, "graylog_title_duplicate"), [U1, U2]);
        in_own_file(&validation, "graylog_title_duplicate", &FILES);
        let finding = with_code(&validation, "graylog_title_duplicate")
            .into_iter()
            .find(|d| d.object_uuid == U1)
            .unwrap();
        assert!(finding.message.contains(U2), "{}", finding.message);
        assert!(!finding.message.contains(U3), "{}", finding.message);
        // In scope alone, a rule is still compared with every rule.
        let selection = only(U2);
        let alone = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        assert_eq!(on(&alone, "graylog_title_duplicate"), [U2]);
        // A disabled block has no title to clash with.
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "graylog", &block("Same", false)),
        );
        assert!(on(&run(&fs, &Options::default()), "graylog_title_duplicate").is_empty());
    }

    #[test]
    fn graylog_durations_past_the_deployable_bound_fail_validate() {
        // #2005: their milliseconds saturated at `i64::MAX`, `validate` passed
        // them and deploy wrote `9223372036854775807` into the payload.
        let fs = workspace();
        let block = |every: &str, grace: &str| {
            format!(
                "    enabled: true\n    status: STAGING\n    query: 'message:\"é\"'\n    \
                 schedule:\n      every: {every}\n    grace_period: {grace}\n"
            )
        };
        let over = "9223372036854776s";
        let max = "9223372036854775s";
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "graylog", &block(over, "0s")),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "graylog", &block("5m", &("9".repeat(40) + "s"))),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "C", "graylog", &block(max, max)),
        );
        let validation = run(&fs, &Options::default());
        let mut found: Vec<(&str, &str, String)> = all(&validation)
            .into_iter()
            .filter(|d| d.message.contains("longer than a rule can be deployed"))
            .map(|d| {
                (
                    d.object_uuid.as_str(),
                    d.code.as_str(),
                    d.field_path.join("."),
                )
            })
            .collect();
        found.sort();
        assert_eq!(
            found,
            [
                (
                    U1,
                    "graylog_schedule",
                    "configurations.graylog.schedule.every".to_owned()
                ),
                (
                    U2,
                    "schema_validation",
                    "configurations.graylog.grace_period".to_owned()
                ),
            ],
            "{:?}",
            all(&validation)
        );
        assert_eq!(status(&validation, Check::Schema), "failed");
    }

    #[test]
    fn two_exabeam_blocks_with_one_name_are_a_duplicate_whatever_its_case() {
        let fs = workspace();
        let block =
            |name: &str, enabled: bool| format!("    enabled: {enabled}\n    name: {name}\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "exabeam", &block("Same", true)),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "exabeam", &block("SAME", true)),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "C", "exabeam", &block("Other", true)),
        );
        let validation = run(&fs, &Options::default());
        assert_eq!(on(&validation, "exabeam_name_duplicate"), [U1, U2]);
        in_own_file(&validation, "exabeam_name_duplicate", &FILES);
        let finding = with_code(&validation, "exabeam_name_duplicate")[0];
        assert_eq!(
            finding.field_path,
            ["configurations", "exabeam", "name"].map(str::to_owned)
        );
        let selection = only(U1);
        let alone = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        assert_eq!(on(&alone, "exabeam_name_duplicate"), [U1]);
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "exabeam", &block("SAME", false)),
        );
        assert!(on(&run(&fs, &Options::default()), "exabeam_name_duplicate").is_empty());
    }

    /// A Datadog signals query's `rules` name other rules of the workspace
    /// that have a `datadog` block: an unknown UUID, a rule with no such
    /// block, and the rule itself are `datadog_rule_reference` errors on the
    /// item; a rule with a block is not.
    #[test]
    fn datadog_rules_name_other_rules_with_a_datadog_block() {
        const UNKNOWN: &str = "44444444-4444-4444-8444-444444444444";
        let fs = workspace();
        let signals = |rules: &[&str]| {
            format!(
                "    status: PRODUCTION\n    queries:\n      - name: seen\n        \
                 from: signals\n        rules: [{}]\n        query: \"*\"\n    \
                 detection:\n      window: 1h\n    cases:\n      - condition: seen > 0\n",
                rules.join(", ")
            )
        };
        let logs = "    status: PRODUCTION\n    queries:\n      - name: seen\n        \
                    query: \"@evt.name:login\"\n    detection:\n      window: 1h\n    \
                    cases:\n      - condition: seen > 0\n";
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "datadog", &signals(&[U2, U3, UNKNOWN, U1])),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "datadog", logs),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "C", "exabeam", "    enabled: true\n    name: C\n"),
        );
        let validation = run(&fs, &Options::default());
        let mut found: Vec<(String, String)> = with_code(&validation, "datadog_rule_reference")
            .iter()
            .map(|d| (d.field_path.join("."), d.message.clone()))
            .collect();
        found.sort();
        let at = |item: usize| format!("configurations.datadog.queries.0.rules.{item}");
        assert_eq!(found.len(), 3, "{found:?}");
        assert_eq!(found[0].0, at(1));
        assert!(
            found[0].1.contains("has no datadog block"),
            "{}",
            found[0].1
        );
        assert_eq!(found[1].0, at(2));
        assert!(found[1].1.contains("names no rule"), "{}", found[1].1);
        assert_eq!(found[2].0, at(3));
        assert!(found[2].1.contains("is this rule"), "{}", found[2].1);
        for finding in with_code(&validation, "datadog_rule_reference") {
            assert_eq!(finding.object_uuid, U1);
            assert!(finding.yaml_line.is_some());
        }
        assert_eq!(status(&validation, Check::Schema), "failed");
        // Every name resolving, nothing is reported.
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "datadog", &signals(&[U2])),
        );
        let clean = run(&fs, &Options::default());
        assert!(with_code(&clean, "datadog_rule_reference").is_empty());
    }

    /// #2317: a rule file that a later file with its UUID displaced has the
    /// Exabeam finding a run over every object files on it (the UUID's first
    /// file) when the run is narrowed to it, as a run narrowed to the file
    /// that displaced it does.
    #[test]
    fn a_displaced_rule_file_has_the_exabeam_finding_a_full_run_gives_it() {
        let fs = workspace();
        let block = |name: &str| format!("    enabled: true\n    name: {name}\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "exabeam", &block("Same")),
        );
        // `b.yaml` is the first file of U2, and `c.yaml` displaces it.
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "exabeam", &block("Same")),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U2, "C", "exabeam", &block("Other")),
        );
        let full = run(&fs, &Options::default());
        assert_eq!(on(&full, "exabeam_name_duplicate"), [U1, U2]);
        let narrowed = |file: &str| {
            let selection = Selection {
                files: vec![file.to_owned()],
                ..Selection::default()
            };
            let found = run(
                &fs,
                &Options {
                    selection: Some(&selection),
                    ..Options::default()
                },
            );
            with_code(&found, "exabeam_name_duplicate")
                .iter()
                .map(|d| (d.object_uuid.clone(), d.file_path.clone()))
                .collect::<Vec<_>>()
        };
        let on_b = (
            U2.to_owned(),
            Some(Path::new("/ws/objects/rules/b.yaml").to_owned()),
        );
        assert_eq!(
            narrowed("/ws/objects/rules/b.yaml"),
            std::slice::from_ref(&on_b)
        );
        assert_eq!(narrowed("/ws/objects/rules/c.yaml"), [on_b]);
    }

    #[test]
    fn an_elastic_lookback_past_the_deployable_bound_fails_validate() {
        // #1982: its seconds saturated, `validate` passed it and deploy wrote
        // `now-340282366920938463463374607431768211455s`.
        let fs = workspace();
        let block = |lookback: &str| {
            format!(
                "    status: STAGING\n    type: query\n    query: 'process.name: \"é\"'\n    \
                 scheduling:\n      interval: 5m\n      lookback: {lookback}\n"
            )
        };
        let huge = "9".repeat(40) + "s";
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "elastic", &block(&huge)),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "elastic", &block("9223372036854775807s")),
        );
        let validation = run(&fs, &Options::default());
        let found: Vec<(&str, &str)> = all(&validation)
            .into_iter()
            .filter(|d| d.message.contains("longer than a rule can be deployed"))
            .map(|d| (d.object_uuid.as_str(), d.code.as_str()))
            .collect();
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, U1);
        assert_eq!(status(&validation, Check::Schema), "failed");
    }

    #[test]
    fn exabeam_names_that_are_one_under_full_case_folding_are_a_duplicate() {
        // Deploy matches names under full case folding (`exabeam_name_conflict`):
        // `ﬁ` folds to `fi` and `ß` to `ss`, which lowercasing leaves apart.
        let fs = workspace();
        let block = |name: &str| format!("    enabled: true\n    name: {name}\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "exabeam", &block("ﬁle Access")),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "exabeam", &block("file access")),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "C", "exabeam", &block("Straße")),
        );
        let validation = run(&fs, &Options::default());
        assert_eq!(on(&validation, "exabeam_name_duplicate"), [U1, U2]);
        let finding = with_code(&validation, "exabeam_name_duplicate")[0];
        assert_eq!(
            finding.context.get("value").and_then(|v| v.as_str()),
            Some("ﬁle Access")
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "exabeam", &block("STRASSE")),
        );
        assert_eq!(
            on(&run(&fs, &Options::default()), "exabeam_name_duplicate"),
            [U2, U3]
        );
    }

    /// #3619: a Carbon Black Cloud block that still sets `report` fails with
    /// its own code, at the key, with the step that removes it; the model's
    /// unknown-key error is not reported beside it. Another platform's
    /// `report` key is that platform's business.
    #[test]
    fn a_carbon_black_block_that_sets_report_is_carbon_black_report_removed() {
        let fs = workspace();
        let block =
            |extra: &str| format!("    status: STAGING\n    query: process_name:cmd.exe\n{extra}");
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(
                U1,
                "A",
                "carbon_black_cloud",
                &block("    report: Partagé 😀\n"),
            ),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "carbon_black_cloud", &block("    report:\n")),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "C", "carbon_black_cloud", &block("")),
        );
        let validation = run(&fs, &Options::default());
        assert_eq!(on(&validation, "carbon_black_report_removed"), [U1, U2]);
        in_own_file(&validation, "carbon_black_report_removed", &FILES);
        let finding = with_code(&validation, "carbon_black_report_removed")[0];
        assert_eq!(finding.severity, Severity::Error);
        assert_eq!(
            finding.field_path,
            ["configurations", "carbon_black_cloud", "report"]
        );
        assert_eq!(
            finding.message,
            "report was removed from the Carbon Black Cloud block: each rule deploys as its own \
             report, titled with its name, and holds its IOC alone"
        );
        assert_eq!(
            finding.suggestion.as_deref(),
            Some("Run 'opentide migrate carbon-black-report --apply', or delete the key")
        );
        assert!(
            with_code(&validation, "schema_validation").iter().all(|d| d
                .field_path
                .last()
                .map(String::as_str)
                != Some("report")),
            "{:?}",
            with_code(&validation, "schema_validation")
        );
        assert!(validation.failed);
        // A block that is not a mapping has no key to remove.
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "carbon_black_cloud", "    - report\n"),
        );
        assert_eq!(
            on(
                &run(&fs, &Options::default()),
                "carbon_black_report_removed"
            ),
            [U2]
        );
        // A `[[modifiers]]` entry that writes it fails the configuration
        // check with the same code, at the modifier's key.
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "carbon_black_cloud", &block("")),
        );
        fs.write(
            "/ws/.opentide/configurations/platforms/carbon_black_cloud.toml",
            "[platform]\nenabled = true\n\n[[modifiers]]\nconditions = { default = true }\n\
             prefix = { report = \"[Staging] \" }\n",
        );
        let configured = run(&fs, &Options::default());
        let found = with_code(&configured, "carbon_black_report_removed");
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(
            found[0].field_path.iter().rev().take(2).collect::<Vec<_>>(),
            ["report", "prefix"]
        );
        assert!(configured.failed);
    }

    /// #3619: two rules of one name collide in one watchlist on a tenant both
    /// reach, on each rule's block, whatever their statuses; another
    /// watchlist, a tenant only one reaches, or another name is no collision.
    #[test]
    fn two_carbon_black_rules_that_land_in_one_report_collide() {
        let fs = workspace();
        let block = |status: &str, extra: &str| {
            format!("    status: {status}\n    query: process_name:cmd.exe\n{extra}")
        };
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "Same", "carbon_black_cloud", &block("STAGING", "")),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(
                U2,
                " Same ",
                "carbon_black_cloud",
                &block("DISABLED", "    watchlist: opentide\n"),
            ),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(
                U3,
                "Same",
                "carbon_black_cloud",
                &block("STAGING", "    watchlist: elsewhere\n"),
            ),
        );
        fs.write(
            "/ws/.opentide/configurations/platforms/carbon_black_cloud.toml",
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n\n[tenants.setup]\n\
             watchlist = \"opentide\"\n",
        );
        let validation = run(&fs, &Options::default());
        assert_eq!(on(&validation, "carbon_black_report_collision"), [U1, U2]);
        in_own_file(&validation, "carbon_black_report_collision", &FILES);
        let finding = with_code(&validation, "carbon_black_report_collision")
            .into_iter()
            .find(|d| d.object_uuid == U1)
            .unwrap();
        assert_eq!(finding.severity, Severity::Error);
        assert_eq!(finding.field_path, ["configurations", "carbon_black_cloud"]);
        assert_eq!(
            finding.message,
            format!(
                "Carbon Black Cloud rule(s) {U2} also deploy to the report \"Same\" in the \
                 watchlist \"opentide\" of the tenant \"prod\": each rule is its own report, \
                 titled with its name"
            )
        );
        assert_eq!(
            finding.context.get("value").and_then(|v| v.as_str()),
            Some("Same")
        );
        assert!(validation.failed);
        // In scope alone, a rule is still compared with every rule.
        let selection = only(U2);
        let alone = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        assert_eq!(on(&alone, "carbon_black_report_collision"), [U2]);
        // The tenant's watchlist is another: the rules land apart.
        fs.write(
            "/ws/.opentide/configurations/platforms/carbon_black_cloud.toml",
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n\n[tenants.setup]\n\
             watchlist = \"elsewhere\"\n",
        );
        assert_eq!(
            on(
                &run(&fs, &Options::default()),
                "carbon_black_report_collision"
            ),
            [U1, U3]
        );
        // A modifier that sends every block to one watchlist on `prod` puts
        // the three rules in one report.
        fs.write(
            "/ws/.opentide/configurations/platforms/carbon_black_cloud.toml",
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n\n[tenants.setup]\n\
             watchlist = \"elsewhere\"\n\n[[modifiers]]\nconditions = { tenants = [\"prod\"] }\n\
             set = { watchlist = \"one\" }\n",
        );
        assert_eq!(
            on(
                &run(&fs, &Options::default()),
                "carbon_black_report_collision"
            ),
            [U1, U2, U3]
        );
        // Renamed: no collision for it.
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "Other", "carbon_black_cloud", &block("STAGING", "")),
        );
        assert_eq!(
            on(
                &run(&fs, &Options::default()),
                "carbon_black_report_collision"
            ),
            [U2, U3]
        );
    }

    const SHARED: &str = "carbon_black_tenant_watchlist_shared";
    const CONSOLE: &str = "https://defense.example";

    /// `platforms/carbon_black_cloud.toml` with a tenant per `(name, url,
    /// org_key, watchlist)`.
    fn carbon_black_tenants(fs: &Arc<MemoryFs>, tenants: &[(&str, &str, &str, &str)]) {
        let tenants: Vec<String> = tenants
            .iter()
            .map(|(name, url, org_key, watchlist)| {
                format!(
                    "\n[[tenants]]\nname = \"{name}\"\n\n[tenants.setup]\nurl = \"{url}\"\n\
                     org_key = \"{org_key}\"\nwatchlist = \"{watchlist}\"\n"
                )
            })
            .collect();
        fs.write(
            "/ws/.opentide/configurations/platforms/carbon_black_cloud.toml",
            format!("[platform]\nenabled = true\n{}", tenants.concat()),
        );
    }

    /// A workspace with rule `a` (its block ending in `extra`), which reaches
    /// every tenant, and rule `b`, limited to `prod`, so it reaches no pair.
    fn two_carbon_black_rules(extra: &str) -> Arc<MemoryFs> {
        let fs = workspace();
        for (uuid, file, name, extra) in [
            (U1, "a", "A", extra),
            (U2, "b", "B", "    tenants: [prod]\n"),
        ] {
            let block = format!("    status: STAGING\n    query: process_name:cmd.exe\n{extra}");
            fs.write(
                format!("/ws/objects/rules/{file}.yaml"),
                rule_with(uuid, name, "carbon_black_cloud", &block),
            );
        }
        fs
    }

    /// `carbon_black_tenant_watchlist_shared`: two tenants of one organization
    /// (one console `url`, scheme and host in any case, and one `org_key`)
    /// on which a block resolves to one watchlist fail the rule, once.
    #[test]
    fn a_carbon_black_block_on_one_watchlist_of_two_tenants_of_one_organization_fails() {
        let fs = two_carbon_black_rules("");
        carbon_black_tenants(
            &fs,
            &[
                ("prod", CONSOLE, "K", "opentide"),
                ("stage", "HTTPS://Defense.Example/", "K", "opentide"),
                ("test", CONSOLE, "K", "opentide"),
            ],
        );
        let validation = run(&fs, &Options::default());
        // Three pairs, one finding: the first pair.
        assert_eq!(on(&validation, SHARED), [U1]);
        in_own_file(&validation, SHARED, &FILES);
        let finding = with_code(&validation, SHARED)[0];
        assert_eq!(finding.severity, Severity::Error);
        assert_eq!(finding.field_path, ["configurations", "carbon_black_cloud"]);
        assert!(finding.yaml_line.is_some());
        assert!(
            finding.message.starts_with(
                "the Carbon Black Cloud block deploys to the watchlist \"opentide\" on the \
                 tenants \"prod\" and \"stage\", which are one organization"
            ),
            "{}",
            finding.message
        );
        assert!(finding.suggestion.is_some());
        assert_eq!(
            finding.context.get("value").and_then(|v| v.as_str()),
            Some("opentide")
        );
        assert_eq!(status(&validation, Check::Schema), "failed");
        assert!(validation.failed);
    }

    /// Two tenants `validate` cannot tell are one organization, or whose
    /// watchlists differ, share no report; the block's `watchlist` makes one.
    #[test]
    fn a_carbon_black_block_is_refused_only_for_one_organization_and_one_watchlist() {
        let fs = two_carbon_black_rules("");
        let found = || on(&run(&fs, &Options::default()), SHARED);

        // Another organization, another console, or another watchlist.
        for (url, org_key, watchlist) in [
            (CONSOLE, "L", "opentide"),
            ("https://other.example", "K", "opentide"),
            (CONSOLE, "K", "staging"),
        ] {
            carbon_black_tenants(
                &fs,
                &[
                    ("prod", CONSOLE, "K", "opentide"),
                    ("stage", url, org_key, watchlist),
                ],
            );
            assert!(found().is_empty(), "{url} {org_key} {watchlist}");
        }

        // A variable is its text: one name is one value, two names may differ.
        carbon_black_tenants(
            &fs,
            &[
                ("prod", "$CBC_URL", "$CBC_ORG", "opentide"),
                ("stage", "$CBC_URL", "$CBC_ORG", "opentide"),
            ],
        );
        assert_eq!(found(), [U1]);
        carbon_black_tenants(
            &fs,
            &[
                ("prod", "$CBC_URL", "$CBC_ORG", "opentide"),
                ("stage", "$CBC_STAGING_URL", "$CBC_ORG", "opentide"),
            ],
        );
        assert!(found().is_empty());

        // Without a `url` and an `org_key` as text, a tenant is of no
        // organization validate can tell.
        fs.write(
            "/ws/.opentide/configurations/platforms/carbon_black_cloud.toml",
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n\n[tenants.setup]\n\
             watchlist = \"opentide\"\n\n[[tenants]]\nname = \"stage\"\n\n[tenants.setup]\n\
             watchlist = \"opentide\"\n",
        );
        assert!(found().is_empty());

        // The block's watchlist is both tenants'.
        let fs = two_carbon_black_rules("    watchlist: one\n");
        carbon_black_tenants(
            &fs,
            &[
                ("prod", CONSOLE, "K", "opentide"),
                ("stage", CONSOLE, "K", "staging"),
            ],
        );
        let validation = run(&fs, &Options::default());
        assert_eq!(on(&validation, SHARED), [U1]);
        let message = &with_code(&validation, SHARED)[0].message;
        for named in ["\"one\"", "\"prod\"", "\"stage\""] {
            assert!(message.contains(named), "{named}: {message}");
        }
    }

    #[test]
    fn two_google_secops_blocks_with_one_rule_name_are_a_duplicate() {
        let fs = workspace();
        let block =
            |name: &str, enabled: bool| format!("    enabled: {enabled}\n    name: {name}\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "A", "google_secops", &block("same_rule", true)),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "google_secops", &block("same_rule", true)),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "C", "google_secops", &block("other_rule", true)),
        );
        let validation = run(&fs, &Options::default());
        assert_eq!(on(&validation, "google_secops_name_duplicate"), [U1, U2]);
        in_own_file(&validation, "google_secops_name_duplicate", &FILES);
        let selection = only(U1);
        let alone = run(
            &fs,
            &Options {
                selection: Some(&selection),
                ..Options::default()
            },
        );
        assert_eq!(on(&alone, "google_secops_name_duplicate"), [U1]);
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "B", "google_secops", &block("same_rule", false)),
        );
        assert!(
            on(
                &run(&fs, &Options::default()),
                "google_secops_name_duplicate"
            )
            .is_empty()
        );
    }

    #[test]
    fn two_harfanglab_rules_of_one_kind_and_name_warn_on_the_later() {
        const U4: &str = "44444444-4444-4444-8444-444444444444";
        let fs = workspace();
        let sigma = "    enabled: true\n    sigma: {}\n";
        let yara = "    enabled: true\n    yara: {}\n";
        fs.write(
            "/ws/objects/rules/a.yaml",
            rule_with(U1, "Shell", "harfanglab", sigma),
        );
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "Shell", "harfanglab", sigma),
        );
        fs.write(
            "/ws/objects/rules/c.yaml",
            rule_with(U3, "Shell", "harfanglab", yara),
        );
        fs.write(
            "/ws/objects/rules/d.yaml",
            rule_with(U4, "shell", "harfanglab", sigma),
        );
        let validation = run(&fs, &Options::default());
        let code = "harfanglab_rule_name_duplicate";
        assert_eq!(on(&validation, code), [U2]);
        in_own_file(&validation, code, &FILES);
        let finding = with_code(&validation, code)[0];
        assert_eq!(finding.severity, Severity::Warning);
        assert_eq!(finding.field_path, ["name"]);
        assert!(
            finding.message.contains("objects/rules/a.yaml"),
            "{}",
            finding.message
        );
        assert!(!finding.message.contains("/ws/"), "{}", finding.message);
        // A run scoped to the later rule reports it; one scoped to the
        // earlier reports nothing.
        let later = only(U2);
        let scoped = |selection: &Selection| {
            run(
                &fs,
                &Options {
                    selection: Some(selection),
                    ..Options::default()
                },
            )
        };
        assert_eq!(on(&scoped(&later), code), [U2]);
        assert!(on(&scoped(&only(U1)), code).is_empty());
        fs.write(
            "/ws/objects/rules/b.yaml",
            rule_with(U2, "Shell 2", "harfanglab", sigma),
        );
        assert!(on(&run(&fs, &Options::default()), code).is_empty());
    }

    #[test]
    fn every_check_is_named_as_check_takes_it_and_parsed_back() {
        for check in Check::ALL {
            assert!(!check.name().is_empty());
            assert_eq!(Check::parse(check.name()), Some(check));
        }
        assert_eq!(Check::parse("schema"), Some(Check::Schema));
        assert_eq!(Check::parse("id-uniqueness"), Some(Check::IdUniqueness));
        assert_eq!(Check::parse("nonsense"), None);
    }

    #[test]
    fn the_exit_code_and_the_checks_document_follow_the_run() {
        let fs = workspace();
        fs.write("/ws/objects/rules/a.yaml", splunk_rule(U1));
        let clean = run(&fs, &Options::default());
        assert!(!clean.failed, "{:#?}", all(&clean));
        assert_eq!(clean.exit_code(), 0);
        fs.write("/ws/objects/rules/b.yaml", rule(U1, "B"));
        let failed = run(&fs, &Options::default());
        assert!(failed.failed);
        assert_eq!(failed.exit_code(), 1);
        let checks = failed.checks_json();
        for (check, status) in &failed.checks {
            assert_eq!(
                checks[check.name()],
                serde_json::json!({"check": check.name(), "status": status})
            );
        }
        assert_eq!(checks["id-uniqueness"]["status"], "failed");
    }

    /// A stand-in compiler: Splunk refuses every rule, once at the block and
    /// once at a key the block does not have.
    struct Refuses;

    impl opentide_workspace::validate::CompileCheck for Refuses {
        fn check(
            &self,
            _ws: &Workspace,
            rules: &[opentide_workspace::validate::CompileRule<'_>],
            enabled: &std::collections::BTreeSet<String>,
        ) -> Vec<Vec<opentide_workspace::validate::CompileFailure>> {
            assert!(
                enabled.contains("splunk"),
                "the test enables splunk: {enabled:?}"
            );
            let failure =
                |code: &str, field_path: &[&str]| opentide_workspace::validate::CompileFailure {
                    platform: "splunk".to_owned(),
                    code: code.to_owned(),
                    message: format!("{code} here"),
                    hint: None,
                    field_path: field_path.iter().map(|part| (*part).to_owned()).collect(),
                };
            rules
                .iter()
                .map(|_| {
                    vec![
                        failure("compile_empty_block", &[]),
                        failure(
                            "compile_missing_field",
                            &["configurations", "splunk", "cron_schedule"],
                        ),
                        failure(
                            "compile_invalid_value",
                            &["configurations", "splunk", "query"],
                        ),
                    ]
                })
                .collect()
        }
    }

    /// A rule that validates cleanly, with an enabled Splunk block: the
    /// corpus's Splunk rule (`rule::1.0`), as `uuid`, without its detection
    /// model (not in this workspace). It needs the rule schema and the
    /// bundled vocabulary to accept it; if one stops doing so, the tests
    /// that use it say so first (`assert!(!clean.failed, ..)`).
    fn splunk_rule(uuid: &str) -> String {
        format!(
            "name: Splunk SPL Rule
metadata:
  uuid: {uuid}
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
description: |
  A rule.
status: STAGING
severity: High
techniques:
  - T1059
response:
  alert_severity: High
configurations:
  splunk:
    enabled: true
    name: Splunk SPL Rule
    status: STAGING
    query: index=main | head 1
"
        )
    }

    /// The line, from 0, of the first line of `text` that is `line`.
    fn line_of(text: &str, line: &str) -> usize {
        text.lines().position(|l| l == line).unwrap()
    }

    #[test]
    fn a_compiler_s_refusal_is_on_the_rule_at_the_deepest_key_it_has() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/platforms/splunk.toml",
            "[platform]\nenabled = true\n",
        );
        let text = splunk_rule(U1);
        fs.write("/ws/objects/rules/a.yaml", text.clone());
        let validation = run(
            &fs,
            &Options {
                compile_check: Some(&Refuses),
                drift_policy: None,
                ..Options::default()
            },
        );
        let empty = with_code(&validation, "compile_empty_block");
        assert_eq!(empty.len(), 1, "{:#?}", all(&validation));
        assert_eq!(empty[0].object_uuid, U1);
        assert_eq!(empty[0].field_path, ["configurations", "splunk"]);
        assert_eq!(
            empty[0].file_path.as_deref(),
            Some(Path::new("/ws/objects/rules/a.yaml"))
        );
        let block = line_of(&text, "  splunk:");
        assert_eq!(empty[0].yaml_line, Some(block));
        // `cron_schedule` is not in the block: the finding is on the block's key.
        let missing = with_code(&validation, "compile_missing_field");
        assert_eq!(missing.len(), 1);
        assert_eq!(
            missing[0].field_path,
            ["configurations", "splunk", "cron_schedule"]
        );
        assert_eq!(missing[0].yaml_line, Some(block));
        // A key the block has is the finding's own line.
        let invalid = with_code(&validation, "compile_invalid_value");
        assert_eq!(invalid.len(), 1);
        assert_eq!(
            invalid[0].yaml_line,
            Some(line_of(&text, "    query: index=main | head 1"))
        );
        assert!(validation.failed);
    }

    /// #1614: the compilers run only after the `schema` check: a run of
    /// `uuid-format` alone compiles nothing, as it reads no platform.
    #[test]
    fn a_run_without_the_schema_check_compiles_nothing() {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/platforms/splunk.toml",
            "[platform]\nenabled = true\n",
        );
        fs.write("/ws/objects/rules/a.yaml", splunk_rule(U1));
        let compiled = |check: Option<Check>| {
            let validation = run(
                &fs,
                &Options {
                    check,
                    compile_check: Some(&Refuses),
                    drift_policy: None,
                    ..Options::default()
                },
            );
            all(&validation)
                .iter()
                .filter(|d| d.code.starts_with("compile_"))
                .count()
        };
        assert_eq!(compiled(None), 3);
        assert_eq!(compiled(Some(Check::Schema)), 3);
        assert_eq!(compiled(Some(Check::UuidFormat)), 0);
    }

    /// *run* on a rayon pool of *threads*: what a resumable run checks between
    /// two asks of `stop` is [`batch_len`] of that pool, not of the host.
    ///
    /// [`batch_len`]: opentide_workspace::validate::batch_len
    fn on_threads<T: Send>(threads: usize, run: impl FnOnce() -> T + Send) -> T {
        rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap()
            .install(run)
    }

    /// A pool's batch is 32 objects up to 8 threads and 4 per thread above:
    /// the host's core count changes how often a run is asked to stop.
    #[test]
    fn a_batch_is_32_objects_or_4_per_thread() {
        use opentide_workspace::validate::batch_len;
        let lens: Vec<usize> = [1, 8, 9, 20]
            .into_iter()
            .map(|threads| on_threads(threads, batch_len))
            .collect();
        assert_eq!(lens, [32, 32, 36, 80]);
    }

    /// A run that stops at every Nth ask and is resumed to the end reports
    /// what `validate` does, for any N; a call is never asked before its first
    /// batch, so each makes progress. It holds on one thread and on 20, past
    /// the 18 where a fixed workspace stopped too few times (#3914): the
    /// workspace is sized in batches, so each run is asked as often whatever
    /// the host's cores. More threads would each reserve a malloc arena of
    /// 64 MiB against CI's 2 GiB address-space cap.
    #[test]
    fn a_run_that_stops_and_goes_on_equals_one_that_does_not() {
        for threads in [1, 20] {
            on_threads(threads, || stops_and_goes_on(threads));
        }
    }

    fn stops_and_goes_on(threads: usize) {
        use opentide_workspace::validate::{ObjectMemo, batch_len};
        use std::cell::Cell;

        let fs = workspace();
        // Four whole batches and part of a fifth of objects with a UUID of
        // their own: a file that shares one is checked apart, in no batch.
        // 150 files on one thread.
        let batched = 4 * batch_len() + 8;
        let (mut i, mut own) = (0, 0);
        while own < batched {
            // Every 10th shares the first's UUID, every 7th has no name.
            let uuid = if i % 10 == 0 {
                U1.to_string()
            } else {
                format!("11111111-1111-4111-8111-{i:012}")
            };
            if i % 10 != 0 || i == 0 {
                own += 1;
            }
            let text = if i % 7 == 0 {
                format!("metadata:\n  uuid: {uuid}\n  schema: rule::1.1\n")
            } else {
                rule(&uuid, &format!("Rule {i}"))
            };
            fs.write(format!("/ws/objects/rules/rule-{i:04}.yaml"), text);
            i += 1;
        }
        let workspace = open(&fs);
        let expected = workspace.validate(&Options::default());
        assert!(!expected.report.issues.is_empty());
        for nth in [1_usize, 2, 3] {
            let memo = ObjectMemo::default();
            let asked = Cell::new(0_usize);
            let stop = || {
                asked.set(asked.get() + 1);
                asked.get().is_multiple_of(nth)
            };
            let mut attempts = 0;
            let resumed = loop {
                attempts += 1;
                assert!(
                    attempts < 100,
                    "{threads} threads, every {nth}: it never finishes"
                );
                let options = Options {
                    memo: Some(&memo),
                    stop: Some(&stop),
                    ..Options::default()
                };
                if let Some(done) = workspace.validate_resumable(&options) {
                    break done;
                }
            };
            let case = format!("{threads} threads, every {nth}");
            // Four asks a pass, one before each batch but the first of a call.
            assert_eq!(attempts, 1 + 4 / nth, "{case}: attempts");
            assert_eq!(resumed.report.issues, expected.report.issues, "{case}");
            assert_eq!(resumed.report.warnings, expected.report.warnings, "{case}");
            assert_eq!(resumed.failed, expected.failed, "{case}");
            assert_eq!(resumed.summary.objects, expected.summary.objects, "{case}");
        }
    }

    /// A workspace whose Sysdig tenant `eu3` lists `listed` and whose
    /// snapshot holds `policies`.
    fn sysdig_workspace(policies: &str, listed: &str) -> Arc<MemoryFs> {
        let fs = workspace();
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            format!(
                "[platform]\nenabled = true\n\n[[tenants]]\nname = \"eu3\"\n[tenants.setup]\n\
                 url = \"https://x.example\"\napi_token = \"$T\"\n{listed}"
            ),
        );
        let folder = "/ws/.opentide/catalogs/sysdig/eu3";
        fs.write(
            format!("{folder}/meta.json"),
            r#"{"taken": "t", "tenant": "eu3", "url": "https://x.example"}"#,
        );
        fs.write(format!("{folder}/policies.json"), policies);
        for file in ["rules", "macros", "lists"] {
            fs.write(format!("{folder}/{file}.json"), "[]");
        }
        fs
    }

    const LISTED: &str = "\n[[tenants.setup.policies]]\nid = 1\nname = \"Runtime\"\n\
         [[tenants.setup.policies]]\nid = 2\n[[tenants.setup.policies]]\nid = 3\n\
         [[tenants.setup.policies]]\nid = 4\n";
    const POLICIES: &str = r#"[
      {"enabled": true, "id": 1, "managed": false, "name": "Renamed", "type": "falco"},
      {"enabled": true, "id": 2, "managed": true, "name": "Managed", "type": "falco"},
      {"enabled": false, "id": 3, "managed": false, "name": "Quiet", "type": "falco"}
    ]"#;

    /// sysdig-1.1, Tenant policy checks: each policy a tenant lists is checked
    /// once against its snapshot, whatever the rules; the finding comes with
    /// the field it is at.
    #[test]
    fn a_tenants_listed_policies_are_checked_once_from_its_snapshot() {
        let fs = sysdig_workspace(POLICIES, LISTED);
        let validation = run(
            &fs,
            &Options {
                check: Some(Check::Configuration),
                ..Options::default()
            },
        );
        let mut found: Vec<(String, Severity, String)> = all(&validation)
            .into_iter()
            .filter(|d| d.code.starts_with("sysdig_policy_"))
            .map(|d| (d.code.clone(), d.severity, d.field_path.join(".")))
            .collect();
        found.sort();
        let at = |entry: usize, key: &str| format!("tenants.0.setup.policies.{entry}.{key}");
        let expected = |code: &str, severity, path| (code.to_owned(), severity, path);
        assert_eq!(
            found,
            [
                expected("sysdig_policy_disabled", Severity::Warning, at(2, "id")),
                expected("sysdig_policy_managed", Severity::Error, at(1, "id")),
                expected("sysdig_policy_missing", Severity::Warning, at(3, "id")),
                expected("sysdig_policy_renamed", Severity::Warning, at(0, "name")),
            ]
        );
        let managed = with_code(&validation, "sysdig_policy_managed");
        assert!(managed[0].message.contains("`eu3`") && managed[0].message.contains("policy 2"));
        assert_eq!(
            managed[0].file_path.as_deref(),
            Some(Path::new(
                "/ws/.opentide/configurations/platforms/sysdig.toml"
            ))
        );
        // A tenant without a snapshot is not checked, nor one that lists none.
        fs.write("/ws/.opentide/catalogs/sysdig/eu3/meta.json", "{}");
        let other = sysdig_workspace(POLICIES, "");
        let none = run(
            &other,
            &Options {
                check: Some(Check::Configuration),
                ..Options::default()
            },
        );
        assert!(
            all(&none)
                .iter()
                .all(|d| !d.code.starts_with("sysdig_policy_"))
        );
    }

    /// The policy types of each tenant's snapshot: id to type, by tenant; a
    /// tenant without a snapshot is left out.
    #[test]
    fn the_snapshots_policy_types_are_each_tenants_by_id() {
        let fs = sysdig_workspace(
            r#"[{"enabled": true, "id": 5, "managed": false, "name": "a", "type": "okta"}]"#,
            "",
        );
        let types = opentide_workspace::catalogs::sysdig::policy_types(&*fs, Path::new(ROOT));
        assert_eq!(types.len(), 1);
        assert_eq!(types["eu3"].get(&5).map(String::as_str), Some("okta"));
        let bare = workspace();
        assert!(
            opentide_workspace::catalogs::sysdig::policy_types(&*bare, Path::new(ROOT)).is_empty()
        );
    }

    /// A workspace whose HarfangLab tenant `t` has the source keys `setup`, and whose rules are
    /// `rules`: each a name, a status and its block's kind.
    fn harfanglab_workspace(setup: &str, rules: &[(&str, &str, &str)]) -> Arc<MemoryFs> {
        let fs = workspace();
        fs.create_dir("/ws/.opentide/configurations/platforms");
        fs.write(
            "/ws/.opentide/configurations/platforms/harfanglab.toml",
            format!(
                "[platform]\nenabled = true\n\n[[tenants]]\nname = \"t\"\n[tenants.setup]\n\
                 url = \"https://hl.example/\"\napi_token = \"$T\"\n{setup}"
            ),
        );
        for (index, (name, status, kind)) in rules.iter().enumerate() {
            let block = match *kind {
                "sigma" => {
                    "    sigma:\n      logsource:\n        category: process_creation\n      \
                     selections:\n        - name: s\n          field: Image\n          \
                     value: x.exe\n      condition: s\n"
                }
                "null-sigma" => {
                    "    sigma:\n    yara:\n      signature: 'rule r { condition: true }'\n"
                }
                _ => "    yara:\n      signature: 'rule r { condition: true }'\n",
            };
            fs.write(
                format!("/ws/objects/rules/r{index}.yaml"),
                format!(
                    "{}configurations:\n  harfanglab:\n    status: {status}\n{block}",
                    rule(&format!("00000000-0000-4000-8000-{index:012}"), name)
                ),
            );
        }
        fs
    }

    /// The `missing_field` findings of the HarfangLab tenant's source keys: the field each is at
    /// and its message.
    fn source_findings(fs: &Arc<MemoryFs>) -> Vec<(String, String)> {
        let validation = run(
            fs,
            &Options {
                check: Some(Check::Configuration),
                ..Options::default()
            },
        );
        all(&validation)
            .into_iter()
            .filter(|d| d.code == "missing_field" && d.field_path.join(".").contains("source"))
            .map(|d| {
                assert_eq!(d.severity, Severity::Error, "{d:?}");
                (d.field_path.join("."), d.message.clone())
            })
            .collect()
    }

    /// harfanglab-1.0 1.22 (#4371): a tenant with a source of one kind only, while a rule deploys
    /// the other kind, is `missing_field` at that kind's key, naming the rules.
    #[test]
    fn a_tenant_without_the_source_of_a_kind_its_rules_deploy_is_an_error() {
        let rules = [
            ("Sigma one", "STAGING", "sigma"),
            ("YARA one", "PRODUCTION", "yara"),
            ("Sigma two", "DISABLED", "sigma"),
        ];
        let fs = harfanglab_workspace("yara_source_id = \"y\"\n", &rules);
        let found = source_findings(&fs);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, "tenants.0.setup.sigma_source_id");
        assert!(
            found[0].1.contains("tenant `t` sets no Sigma source")
                && found[0].1.contains("2 rules")
                && found[0].1.contains("`Sigma one`, `Sigma two`")
                && found[0].1.contains("Set `sigma_source_id`")
                && !found[0].1.contains("YARA one"),
            "{found:?}"
        );
        let finding = with_code(
            &run(
                &fs,
                &Options {
                    check: Some(Check::Configuration),
                    ..Options::default()
                },
            ),
            "missing_field",
        )
        .into_iter()
        .find(|d| {
            d.field_path
                .last()
                .is_some_and(|key| key == "sigma_source_id")
        })
        .cloned()
        .unwrap();
        assert_eq!(
            finding.file_path.as_deref(),
            Some(Path::new(
                "/ws/.opentide/configurations/platforms/harfanglab.toml"
            ))
        );
        assert_eq!(
            finding.context.get("tenant"),
            Some(&ContextValue::from("t"))
        );

        // The other way round: the YARA key, naming the one YARA rule.
        let fs = harfanglab_workspace("sigma_source_id = \"s\"\n", &rules);
        let found = source_findings(&fs);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, "tenants.0.setup.yara_source_id");
        assert!(
            found[0].1.contains("sets no YARA source")
                && found[0]
                    .1
                    .contains("1 rule deploys to it as YARA: `YARA one`")
                && found[0].1.contains("`YARA one`")
                && found[0].1.contains("Set `yara_source_id`"),
            "{found:?}"
        );
    }

    /// What does not count (#4371): the kind's own key, the deprecated `source_id` (a blank one
    /// is unset), a rule being deleted or inert, and a tenant with no source at all, which the
    /// configuration reports once on its own.
    #[test]
    fn a_tenant_whose_rules_have_their_source_is_left_alone() {
        let sigma = |status: &'static str| [("Sigma one", status, "sigma")];
        for (setup, rules, expected) in [
            ("sigma_source_id = \"s\"\n", sigma("STAGING"), 0),
            (
                "yara_source_id = \"y\"\nsource_id = \"x\"\n",
                sigma("STAGING"),
                0,
            ),
            (
                "yara_source_id = \"y\"\nsource_id = \"  \"\n",
                sigma("STAGING"),
                1,
            ),
            (
                "yara_source_id = \"y\"\nsigma_source_id = \" \"\n",
                sigma("STAGING"),
                1,
            ),
            ("yara_source_id = \"y\"\n", sigma("REMOVED"), 0),
            ("yara_source_id = \"y\"\n", sigma("DESIGN"), 0),
            ("yara_source_id = \"y\"\n", sigma("PRODUCTION"), 1),
        ] {
            let fs = harfanglab_workspace(setup, &rules);
            let found = source_findings(&fs);
            assert_eq!(found.len(), expected, "{setup} {rules:?}: {found:?}");
            assert!(
                found
                    .iter()
                    .all(|(at, _)| at == "tenants.0.setup.sigma_source_id"),
                "{found:?}"
            );
        }
        // No source at all: one finding, the configuration's, not one per kind.
        let fs = harfanglab_workspace(
            "",
            &[
                ("Sigma one", "STAGING", "sigma"),
                ("YARA one", "STAGING", "yara"),
            ],
        );
        let found = source_findings(&fs);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].1.contains("sets no source"), "{found:?}");
        // A workspace with no HarfangLab rule reports nothing for a one-kind tenant.
        let fs = harfanglab_workspace("yara_source_id = \"y\"\n", &[]);
        assert!(source_findings(&fs).is_empty());
    }

    /// More than five rules: the first five are named, then how many more.
    #[test]
    fn a_long_list_of_rules_is_cut_after_five() {
        let names: Vec<String> = (1..=7).map(|n| format!("Sigma {n}")).collect();
        let rules: Vec<(&str, &str, &str)> = names
            .iter()
            .map(|name| (name.as_str(), "STAGING", "sigma"))
            .collect();
        let fs = harfanglab_workspace("yara_source_id = \"y\"\n", &rules);
        let found = source_findings(&fs);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].1.contains("7 rules")
                && found[0]
                    .1
                    .contains("`Sigma 1`, `Sigma 2`, `Sigma 3`, `Sigma 4`, `Sigma 5`, and 2 more.")
                && !found[0].1.contains("Sigma 6"),
            "{found:?}"
        );
    }

    /// A `sigma` key with no value beside a `yara` block is a YARA rule, as compile reads it:
    /// it needs the YARA source, never the Sigma one.
    #[test]
    fn a_null_sigma_key_beside_yara_is_a_yara_rule() {
        let rules = [("Null sigma", "STAGING", "null-sigma")];
        let fs = harfanglab_workspace("sigma_source_id = \"s\"\n", &rules);
        let found = source_findings(&fs);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, "tenants.0.setup.yara_source_id");
        assert!(found[0].1.contains("`Null sigma`"), "{found:?}");
        let fs = harfanglab_workspace("yara_source_id = \"y\"\n", &rules);
        assert!(source_findings(&fs).is_empty());
    }

    /// Each tenant is judged on its own setup, at its own index; a tenant that accepts only
    /// `RELEASE` still counts for a `PREVIEW` rule, since its status changes over its life.
    #[test]
    fn each_tenant_is_judged_on_its_own_sources() {
        let rules = [("Sigma one", "STAGING", "sigma")];
        let fs = harfanglab_workspace(
            "sigma_source_id = \"s\"\n\n[[tenants]]\nname = \"u\"\nstrategies = [\"RELEASE\"]\n\
             [tenants.setup]\nurl = \"https://hl2.example/\"\napi_token = \"$T\"\n\
             yara_source_id = \"y\"\n",
            &rules,
        );
        let found = source_findings(&fs);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, "tenants.1.setup.sigma_source_id");
        assert!(
            found[0].1.contains("tenant `u` sets no Sigma source"),
            "{found:?}"
        );
    }

    /// A rule whose `platform` block holds `entries`, on a workspace whose
    /// Sentinel file configures the tenant `prod`.
    fn excluding(platform: &str, entries: &str) -> Arc<MemoryFs> {
        let fs = workspace();
        fs.write(
            format!("/ws/.opentide/configurations/platforms/{platform}.toml"),
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n",
        );
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  {platform}:\n    status: X\n    query: T\n    \
                 exclusions:\n{entries}",
                rule(U1, "A")
            ),
        );
        fs
    }

    /// One entry, `name`, with `extra` keys beside the required ones.
    fn entry(name: &str, extra: &str) -> String {
        format!(
            "      - name: {name}\n        reason: r\n        owner: o\n        \
             match: [{{field: A, is: b}}]\n{extra}"
        )
    }

    /// Strict validation on a pinned day.
    fn on_pinned_day(fs: &Arc<MemoryFs>) -> Validation {
        run(
            fs,
            &Options {
                strict: true,
                today: Some(jiff::civil::date(2026, 6, 1)),
                ..Options::default()
            },
        )
    }

    fn exclusion_codes(validation: &Validation) -> Vec<(&str, Severity, String)> {
        all(validation)
            .into_iter()
            .filter(|d| d.code.starts_with("exclusion_"))
            .map(|d| (d.code.as_str(), d.severity, d.field_path.join(".")))
            .collect()
    }

    /// RFC 0025: what the block, the configuration and the date show of an
    /// entry, each at its key.
    #[test]
    fn exclusion_findings_name_their_entry_and_key() {
        const AT: &str = "configurations.sentinel.exclusions";
        for (entries, code, key) in [
            (
                [entry("a", ""), entry("a", "")].concat(),
                "exclusion_duplicate",
                "1.name",
            ),
            (
                entry(
                    "a",
                    "        tenants: [prdo]\n        expires: 2026-12-01\n",
                ),
                "exclusion_unknown_tenant",
                "0.tenants",
            ),
            (
                entry("a", "        tenant: prdo\n        expires: 2026-12-01\n"),
                "exclusion_invalid",
                "0.tenant",
            ),
            (
                entry("a", "        tenants: [prod]\n"),
                "exclusion_missing_expiry",
                "0",
            ),
            (
                "      - name: a\n        reason: r\n        owner: o\n        \
                 raw: \"| where A\"\n        let: {L: [1]}\n"
                    .to_owned(),
                "exclusion_let",
                "0.let",
            ),
        ] {
            let validation = on_pinned_day(&excluding("sentinel", &entries));
            assert_eq!(
                exclusion_codes(&validation),
                [(code, Severity::Error, format!("{AT}.{key}"))],
                "{entries}"
            );
        }
    }

    /// With no base to compare, every entry is held to `max_lifetime` by the
    /// run's date, and only as a warning.
    #[test]
    fn with_no_base_a_lifetime_is_a_warning_on_the_runs_date() {
        const AT: &str = "configurations.sentinel.exclusions.0.expires";
        // 365 days after the run's date is the last that is allowed.
        let last = entry("a", "        expires: 2027-06-01\n");
        assert_eq!(
            exclusion_codes(&on_pinned_day(&excluding("sentinel", &last))),
            []
        );
        let beyond = entry("a", "        expires: 2027-06-02\n");
        assert_eq!(
            exclusion_codes(&on_pinned_day(&excluding("sentinel", &beyond))),
            [("exclusion_lifetime", Severity::Warning, AT.to_owned())]
        );
    }

    /// An entry of `exclusions.toml` for rule `U1`, matching `is`.
    fn shared(name: &str, expires: &str, is: &str) -> String {
        format!(
            "[[exclusions]]\nname = \"{name}\"\nreason = \"r\"\nowner = \"o\"\n\
             expires = {expires}\n[exclusions.conditions]\nrules = [\"{U1}\"]\n\
             [[exclusions.match.sentinel]]\nfield = \"A\"\nis = \"{is}\"\n"
        )
    }

    /// A base whose head commit is of 2020-01-01: the rule with `a` (expires
    /// 2999-01-01), `b` (2999-01-02) and `w` (2999-01-01), at a path the rule
    /// has moved from, and an `exclusions.toml` with `shared` and `wide`
    /// (both 2999-01-01).
    #[derive(Debug)]
    struct Old;

    impl BaseRevision for Old {
        fn head_date(&self) -> jiff::civil::Date {
            jiff::civil::date(2020, 1, 1)
        }

        fn file(&self, path: &Path) -> Committed {
            if !path.ends_with("exclusions.toml") {
                return Committed::Absent;
            }
            // Laid out and ordered unlike the workspace's: only what each
            // entry says is compared.
            let text = [
                shared("wide", "2999-01-01", "b"),
                shared("shared", "2999-01-01", "b"),
            ]
            .join("\n# base\n\n");
            Committed::Text(text)
        }

        fn holding(&self, _: &str) -> Vec<String> {
            let entries = [
                entry("a", "        expires: 2999-01-01\n"),
                entry("b", "        expires: 2999-01-02\n"),
                entry("w", "        expires: 2999-01-01\n"),
            ]
            .concat();
            vec![format!(
                "{}configurations:\n  sentinel:\n    exclusions:\n{entries}",
                rule(U1, "A")
            )]
        }
    }

    fn old_base(_: &Path) -> Option<Box<dyn BaseRevision>> {
        Some(Box::new(Old))
    }

    /// Only the `expires` of an entry that is added or changed against the base
    /// is checked, against the head commit's date, as an error: a wider
    /// `match` with the same `expires` is a change.
    #[test]
    fn only_an_added_or_changed_lifetime_is_checked_against_the_head_date() {
        let entries = [
            // Unchanged: not checked again, however far.
            entry("a", "        expires: 2999-01-01\n"),
            // Changed.
            entry("b", "        expires: 2999-01-03\n"),
            // Added: within a year of the run's date, not of the head's.
            entry("c", "        expires: 2021-01-01\n"),
            // Added, and within a year of the head commit.
            entry("d", "        expires: 2020-12-31\n"),
            // Changed: the same `expires`, a wider `match`.
            entry("w", "        expires: 2999-01-01\n").replace("is: b", "is: [b, c]"),
        ]
        .concat();
        let fs = excluding("sentinel", &entries);
        fs.write(
            "/ws/.opentide/configurations/exclusions.toml",
            [
                shared("shared", "2999-01-01", "b"),
                shared("wide", "2999-01-01", "c"),
                shared("new", "2999-01-01", "d"),
            ]
            .concat(),
        );
        let mut workspace = open(&fs);
        workspace.set_read_base(Some(old_base));
        let validation = workspace.validate(&Options {
            today: Some(jiff::civil::date(2020, 6, 1)),
            ..Options::default()
        });
        let found: Vec<(String, Severity)> = all(&validation)
            .into_iter()
            .filter(|d| d.code == "exclusion_lifetime")
            .map(|d| (d.message.clone(), d.severity))
            .collect();
        let expected: Vec<(String, Severity)> = [
            ("wide", "2999-01-01"),
            ("new", "2999-01-01"),
            ("b", "2999-01-03"),
            ("c", "2021-01-01"),
            ("w", "2999-01-01"),
        ]
        .into_iter()
        .map(|(name, expires)| {
            let message = format!(
                "exclusion `{name}` expires {expires}, more than 365 days after 2020-01-01"
            );
            (message, Severity::Error)
        })
        .collect();
        assert_eq!(found, expected, "{found:?}");
    }

    /// RFC 0025: a date only ever warns, and `--strict` does not fail on the
    /// warning.
    #[test]
    fn an_expiring_or_expired_exclusion_warns_without_failing_strict() {
        for (expires, code) in [
            ("2026-05-31", Some("exclusion_expired")),
            ("2026-06-01", Some("exclusion_expiring")),
            ("2026-06-15", Some("exclusion_expiring")),
            ("2026-06-16", None),
        ] {
            let entries = entry("a", &format!("        expires: {expires}\n"));
            let validation = on_pinned_day(&excluding("sentinel", &entries));
            let want: Vec<_> = code
                .into_iter()
                .map(|code| {
                    let path = "configurations.sentinel.exclusions.0.expires";
                    (code, Severity::Warning, path.to_owned())
                })
                .collect();
            assert_eq!(exclusion_codes(&validation), want, "{expires}");
            for diagnostic in &validation.report.warnings {
                if diagnostic.code.starts_with("exclusion_") {
                    assert!(
                        opentide_workspace::validate::STRICT_EXEMPT_WARNINGS
                            .contains(&diagnostic.code.as_str())
                    );
                }
            }
        }
    }

    /// An entry on a platform that compiles none would be dropped at deploy,
    /// unless it is off or past.
    #[test]
    fn a_live_exclusion_on_a_platform_without_a_compiler_is_refused() {
        let live = on_pinned_day(&excluding("bitdefender", &entry("a", "")));
        assert_eq!(
            exclusion_codes(&live),
            [(
                "exclusion_unsupported",
                Severity::Error,
                "configurations.bitdefender.exclusions.0".to_owned()
            )]
        );
        for extra in ["        enabled: false\n", "        expires: 2026-05-31\n"] {
            let validation = on_pinned_day(&excluding("bitdefender", &entry("a", extra)));
            assert!(
                all(&validation)
                    .iter()
                    .all(|d| d.code != "exclusion_unsupported"),
                "{extra}"
            );
        }
    }

    /// exclusions 1.0: what a platform cannot write fails `validate`, on the
    /// condition or the `raw`, for an entry that applies.
    #[test]
    fn what_splunk_cannot_compile_is_found_where_it_is_written() {
        const AT: &str = "configurations.splunk.exclusions.0";
        let listed = |filter: &str, extra: &str| {
            format!(
                "      - name: a\n        reason: r\n        owner: o\n        {filter}\n{extra}"
            )
        };
        for (filter, code, key) in [
            (
                "match: [{field: dest, is: b}, {field: dest, contains: 'x*'}]",
                "exclusion_operator_unsupported",
                "match.1",
            ),
            (
                "match: [{field: src_ip, cidr: '2001:db8::/32'}]",
                "exclusion_operator_unsupported",
                "match.0",
            ),
            (
                "match: [{field: 'dest) OR (1=1', is: b}]",
                "exclusion_field",
                "match.0.field",
            ),
            (
                "raw: '| stats count by dest'",
                "exclusion_not_a_filter",
                "raw",
            ),
            ("raw: 'dest=b'", "exclusion_not_a_filter", "raw"),
            ("raw: '| where ('", "exclusion_query", "raw"),
        ] {
            let validation = on_pinned_day(&excluding("splunk", &listed(filter, "")));
            assert_eq!(
                exclusion_codes(&validation),
                [(code, Severity::Error, format!("{AT}.{key}"))],
                "{filter}"
            );
        }
        for filter in [
            "match: [{field: dest, is: b}]",
            "raw: '| regex dest=\"^b\"'",
            "raw: '| search NOT dest=b | where isnotnull(dest)'",
        ] {
            let validation = on_pinned_day(&excluding("splunk", &listed(filter, "")));
            assert_eq!(exclusion_codes(&validation), [], "{filter}");
        }
        let off = listed(
            "match: [{field: dest, contains: 'x*'}]",
            "        enabled: false\n",
        );
        let validation = on_pinned_day(&excluding("splunk", &off));
        assert_eq!(exclusion_codes(&validation), []);
    }

    /// elastic-1.0, "Exclusions": what an Elastic rule cannot take depends
    /// on whether it is `esql`, and each fault is on the entry.
    #[test]
    fn what_elastic_cannot_compile_is_found_where_it_is_written() {
        const AT: &str = "configurations.elastic.exclusions.0";
        let excluding = |block: &str, filter: &str| {
            let fs = excluding(
                "elastic",
                &format!(
                    "      - name: a\n        reason: r\n        owner: o\n        {filter}\n"
                ),
            );
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  elastic:\n    status: X\n{block}    exclusions:\n      \
                     - name: a\n        reason: r\n        owner: o\n        {filter}\n",
                    rule(U1, "A")
                ),
            );
            fs
        };
        let kuery = "    type: query\n    query: 'a: b'\n";
        let esql = "    type: esql\n    query: FROM logs-*\n";
        for (block, filter, code, key) in [
            (
                kuery,
                "raw: '| where host.name == \"x\"'",
                "exclusion_operator_unsupported",
                "raw",
            ),
            (
                kuery,
                "match: [{field: host.name, is: b}, {field: message, contains: b}]",
                "exclusion_operator_unsupported",
                "match.1",
            ),
            (
                kuery,
                "match: [{field: 'a b', is: b}]",
                "exclusion_field",
                "match.0.field",
            ),
            (esql, "raw: '| LIMIT 1'", "exclusion_not_a_filter", "raw"),
            (
                esql,
                "raw: 'host.name == \"x\"'",
                "exclusion_not_a_filter",
                "raw",
            ),
            (esql, "raw: '| WHERE ('", "exclusion_query", "raw"),
        ] {
            let validation = on_pinned_day(&excluding(block, filter));
            assert_eq!(
                exclusion_codes(&validation),
                [(code, Severity::Error, format!("{AT}.{key}"))],
                "{filter}"
            );
        }
        for (block, filter) in [
            (kuery, "match: [{field: host.name, is: b}]"),
            // ES|QL compares the whole value of a text field.
            (esql, "match: [{field: host.name, is: b}]"),
            (esql, "raw: '| WHERE host.name != \"x\" | where true'"),
        ] {
            let validation = on_pinned_day(&excluding(block, filter));
            assert_eq!(exclusion_codes(&validation), [], "{filter}");
        }
        let ml = "    type: machine_learning\n";
        let validation = on_pinned_day(&excluding(ml, "match: [{field: host.name, is: b}]"));
        assert_eq!(
            exclusion_codes(&validation),
            [("exclusion_unsupported", Severity::Error, AT.to_owned())]
        );
    }

    /// Validation of a Sysdig block with one entry, whose filter is `filter`.
    fn on_sysdig(block: &str, filter: &str) -> Validation {
        let fs = excluding("sysdig", &entry("a", ""));
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sysdig:\n    status: X\n{block}    exclusions:\n      \
                     - name: a\n        reason: r\n        owner: o\n        {filter}\n",
                rule(U1, "A")
            ),
        );
        on_pinned_day(&fs)
    }

    const SYSCALL: &str = "    condition: evt.type = execve\n";
    const WINDOWS: &str = "    source: windows\n    condition: evt.type = 1\n";

    /// sysdig-1.1, "Exclusions": what a Falco exception cannot hold is found
    /// on the entry, with what to write instead where there is something.
    #[test]
    fn what_falco_cannot_compile_is_found_where_it_is_written() {
        const AT: &str = "configurations.sysdig.exclusions.0";
        let operator = "exclusion_operator_unsupported";
        for (block, filter, code, key, says) in [
            (
                SYSCALL,
                "match: [{field: proc.name, is: b}, {field: fd.sip, cidr: 10.0.0.0/8}]",
                operator,
                "match.1",
                "write `fd.snet`",
            ),
            (
                SYSCALL,
                "match: [{field: fd.snet, is: 10.0.0.1}]",
                operator,
                "match.0",
                "write `cidr`",
            ),
            (
                SYSCALL,
                "match: [{field: fd.sport, is: 65979}]",
                operator,
                "match.0",
                "from 0 to 65535",
            ),
            (
                SYSCALL,
                "match: [{field: fd.sip, is: 10.0.0}]",
                operator,
                "match.0",
                "an IP address",
            ),
            (
                SYSCALL,
                "match: [{field: proc.name, contains: É}]",
                operator,
                "match.0",
                "a to z only",
            ),
            (
                WINDOWS,
                "match: [{field: proc.name, ends_with: b}]",
                operator,
                "match.0",
                "`contains` compiles",
            ),
            (
                SYSCALL,
                "match: [{field: proc.nmae, is: b}]",
                "exclusion_field",
                "match.0",
                "the event source `syscall`",
            ),
            (
                SYSCALL,
                "match: [{field: name, is: b}]",
                "exclusion_field",
                "match.0.field",
                "not a Falco field",
            ),
            (
                SYSCALL,
                "raw: 'proc.name = b'",
                operator,
                "raw",
                "write `match`",
            ),
        ] {
            let validation = on_sysdig(block, filter);
            assert_eq!(
                exclusion_codes(&validation),
                [(code, Severity::Error, format!("{AT}.{key}"))],
                "{filter}"
            );
            let found = all(&validation);
            let message = &found.iter().find(|d| d.code == code).unwrap().message;
            assert!(message.contains(says), "{filter}: {message}");
        }
    }

    /// What Falco reads otherwise than the entry says it, each with what to
    /// write instead.
    #[test]
    fn a_value_falco_reads_otherwise_is_refused() {
        for (filter, says) in [
            ("{field: evt.type, contains: exec}", "write `is`"),
            ("{field: evt.type, is: opne}", "no event Falco knows"),
            (
                "{field: container.image.tag, is: 1.10}",
                "write it in quotes",
            ),
            ("{field: evt.buffer, is: 5}", "no text and no number"),
            ("{field: evt.rawarg.data, is: 5}", "no text and no number"),
            ("{field: thread.cpu, is: 0.5}", "0.5 on `thread.cpu`"),
            ("{field: fd.sip, is: '::ffff:10.0.0.1'}", "write `10.0.0.1`"),
        ] {
            let validation = on_sysdig(SYSCALL, &format!("match: [{filter}]"));
            let found = all(&validation);
            let refused: Vec<_> = found
                .iter()
                .filter(|d| d.code.starts_with("exclusion_"))
                .collect();
            assert_eq!(refused.len(), 1, "{filter}");
            assert_eq!(
                refused[0].code, "exclusion_operator_unsupported",
                "{filter}"
            );
            assert!(refused[0].message.contains(says), "{}", refused[0].message);
        }
    }

    /// The other side of the test above, and the one name a block's own
    /// exception cannot have beside an entry.
    #[test]
    fn what_falco_compiles_is_no_finding() {
        for (block, filter) in [
            (SYSCALL, "match: [{field: 'proc.aname[2]', starts_with: b}]"),
            (SYSCALL, "match: [{field: fd.sip, is: '::1'}]"),
            (WINDOWS, "match: [{field: proc.name, contains: b}]"),
            (SYSCALL, "match: [{field: evt.type, is: [open, Execve]}]"),
            (SYSCALL, "match: [{field: user.loginuid, is: -1}]"),
            (
                "    append_to_rule: Mine\n",
                "match: [{field: fd.sport, is: 1}]",
            ),
        ] {
            assert_eq!(exclusion_codes(&on_sysdig(block, filter)), [], "{filter}");
        }
        let taken = "    condition: evt.type = execve\n    exceptions:\n    - name: opentide_x\n      \
                     fields: [proc.name]\n      comps: ['=']\n      values: [[b]]\n";
        let codes = on_sysdig(taken, "match: [{field: proc.name, is: b}]");
        assert_eq!(
            exclusion_codes(&codes),
            [(
                "exclusion_duplicate",
                Severity::Error,
                "configurations.sysdig.exceptions".to_owned()
            )]
        );
    }

    /// The Sysdig tenants of `snapshots`, each with its `rules.json` (none
    /// when empty), then `more` of the platform file.
    fn sysdig_snapshots(fs: &MemoryFs, snapshots: &[(&str, &str)], more: &str) {
        let mut platform = String::from("[platform]\nenabled = true\n");
        for (tenant, rules) in snapshots {
            platform.push_str("\n[[tenants]]\nname = \"");
            platform.push_str(tenant);
            platform.push_str("\"\n");
            if rules.is_empty() {
                continue;
            }
            let folder = format!("/ws/.opentide/catalogs/sysdig/{tenant}");
            fs.write(
                format!("{folder}/meta.json"),
                format!(r#"{{"taken": "t", "tenant": "{tenant}", "url": "https://x.example"}}"#),
            );
            for file in ["policies", "macros", "lists"] {
                fs.write(format!("{folder}/{file}.json"), "[]");
            }
            fs.write(format!("{folder}/rules.json"), *rules);
        }
        platform.push_str(more);
        fs.write(
            "/ws/.opentide/configurations/platforms/sysdig.toml",
            platform,
        );
    }

    /// A modifier's block is held to each tenant's own source, and the
    /// finding names the tenants that refuse the entry alone.
    #[test]
    fn a_modified_tunings_finding_names_the_tenants_that_refuse_it() {
        let fs = excluding("sysdig", &entry("a", ""));
        let of = |source: &str| {
            format!(r#"[{{"ids": [1], "name": "Mine", "source": "{source}", "tunings": []}}]"#)
        };
        sysdig_snapshots(
            &fs,
            &[("eu", &of("syscall")), ("us", &of("windows"))],
            "\n[[modifiers]]\nname = \"m\"\n[modifiers.conditions]\ntenants = [\"eu\", \"us\"]\n\
             [modifiers.set]\nappend_to_rule = \"Mine\"\n",
        );
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sysdig:\n    status: X\n    append_to_rule: Terminal shell in \
                 container\n    condition: and proc.name = x\n    exclusions:\n      - name: a\n        \
                 reason: r\n        owner: o\n        match: [{{field: proc.name, is: b}}]\n",
                rule(U1, "A")
            ),
        );
        let workspace = on_pinned_day(&fs);
        let found = all(&workspace);
        let refused: Vec<_> = found
            .iter()
            .filter(|d| d.code == "exclusion_operator_unsupported")
            .collect();
        assert_eq!(refused.len(), 1, "{refused:?}");
        let message = &refused[0].message;
        assert!(message.contains("on tenant \"us\", after"), "{message}");
    }

    /// #5070: a tuning's entries compile by the source each tenant's snapshot
    /// gives the rule. The finding is of the tenants whose source refuses it,
    /// not hidden by one that takes it, whichever comes first.
    #[test]
    fn a_tunings_source_is_each_tenants_snapshots() {
        let on = |snapshots: &[(&str, &str)], filter: &str| {
            let fs = excluding("sysdig", &entry("a", ""));
            sysdig_snapshots(&fs, snapshots, "");
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  sysdig:\n    status: X\n    append_to_rule: Mine\n    \
                     exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
                     match: [{filter}]\n",
                    rule(U1, "A")
                ),
            );
            let found = on_pinned_day(&fs);
            exclusion_codes(&found)
                .into_iter()
                .map(|(code, ..)| code.to_owned())
                .collect::<Vec<_>>()
        };
        let is = "{field: proc.name, is: b}";
        let syscall = r#"[{"ids": [1], "name": "Mine", "source": "syscall", "tunings": []}]"#;
        let windows = r#"[{"ids": [1], "name": "Mine", "source": "windows", "tunings": []}]"#;
        let refused = ["exclusion_operator_unsupported"];
        assert_eq!(on(&[("eu", syscall)], is), [""; 0]);
        assert_eq!(on(&[("eu", windows)], is), refused);
        assert_eq!(on(&[("eu", syscall), ("us", windows)], is), refused);
        assert_eq!(on(&[("eu", windows), ("us", syscall)], is), refused);
        // No snapshot, one without the rule, one with a source opentide does
        // not know, and one that does not read: the source is not known.
        let other = r#"[{"ids": [1], "name": "Mine", "source": "new", "tunings": []}]"#;
        let observed = r#"[{"ids": [1], "name": "Mine", "source": "observation", "tunings": []}]"#;
        for rules in ["", "[]", other, observed, "{"] {
            assert_eq!(on(&[("eu", rules)], is), refused, "{rules}");
            let contains = "{field: proc.name, contains: b}";
            assert_eq!(on(&[("eu", rules)], contains), [""; 0], "{rules}");
        }
        // The fields are that source's too.
        let cloud = r#"[{"ids": [1], "name": "Mine", "source": "awscloudtrail", "tunings": []}]"#;
        assert_eq!(on(&[("eu", cloud)], is), ["exclusion_field"]);
        assert_eq!(on(&[("eu", cloud)], "{field: ct.user, is: b}"), [""; 0]);
    }

    /// A modifier that makes the rule a `windows` one on a tenant leaves an
    /// entry the deploy there refuses: `validate` says so on the entry.
    #[test]
    fn a_modifier_can_leave_an_entry_that_does_not_compile() {
        let on_a_modified_tenant = |filter: &str| {
            let fs = excluding("sysdig", &entry("a", ""));
            fs.write(
                "/ws/.opentide/configurations/platforms/sysdig.toml",
                "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n\n[[modifiers]]\nname = \
                 \"win\"\n[modifiers.conditions]\ntenants = [\"prod\"]\n[modifiers.set]\nsource = \
                 \"windows\"\n",
            );
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  sysdig:\n    status: X\n{SYSCALL}    exclusions:\n      \
                     - name: a\n        reason: r\n        owner: o\n        match: [{filter}]\n",
                    rule(U1, "A")
                ),
            );
            on_pinned_day(&fs)
        };
        let refused = on_a_modified_tenant("{field: proc.name, is: b}");
        let code = "exclusion_operator_unsupported";
        assert_eq!(
            exclusion_codes(&refused),
            [(
                code,
                Severity::Error,
                "configurations.sysdig.exclusions.0.match".to_owned()
            )]
        );
        let found = all(&refused);
        let message = &found.iter().find(|d| d.code == code).unwrap().message;
        assert!(message.contains("after modifier \"win\""), "{message}");
        let taken = on_a_modified_tenant("{field: proc.name, contains: b}");
        assert_eq!(exclusion_codes(&taken), []);
    }

    /// The `exclusion_*` findings of a `platform` rule whose block is `block`
    /// and holds one entry on `field`.
    fn on_field(platform: &str, block: &str, field: &str) -> Vec<(String, Severity, String)> {
        let fs = excluding(platform, "      []\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  {platform}:\n    status: X\n{block}    exclusions:\n      \
                 - name: a\n        reason: r\n        owner: o\n        \
                 match: [{{field: '{field}', is: b}}]\n",
                rule(U1, "A")
            ),
        );
        exclusion_codes(&on_pinned_day(&fs))
            .into_iter()
            .map(|(code, severity, path)| (code.to_owned(), severity, path))
            .collect()
    }

    fn unknown_at(platform: &str) -> Vec<(String, Severity, String)> {
        vec![(
            "exclusion_field_unknown".to_owned(),
            Severity::Warning,
            format!("configurations.{platform}.exclusions.0.match.0"),
        )]
    }

    /// exclusions 1.0, diagnostics: on KQL a field that is no column of the
    /// query's tables warns, and whatever opentide has no schema for does not.
    #[test]
    fn a_kql_column_no_table_has_warns() {
        for (query, field) in [
            ("SigninLogs", "NoSuchColumn"),
            ("SigninLogs", "NoSuch.property"),
            ("union SigninLogs, AuditLogs", "NoSuchColumn"),
        ] {
            let block = format!("    query: {query}\n");
            assert_eq!(
                on_field("sentinel", &block, field),
                unknown_at("sentinel"),
                "{query} {field}"
            );
        }
        assert_eq!(
            on_field(
                "microsoft_defender",
                "    query: DeviceProcessEvents\n",
                "NoSuchColumn"
            ),
            unknown_at("microsoft_defender")
        );
        for (query, field) in [
            ("SigninLogs", "UserPrincipalName"),
            ("SigninLogs", "DeviceDetail.browser"),
            // Standard and data collection rule columns.
            ("SigninLogs", "TenantId"),
            ("SigninLogs", "_ResourceId"),
            ("SigninLogs", "Extra_CF"),
            // The query makes it.
            ("SigninLogs | parse UserAgent with * \"x\" Ver", "Ver"),
            ("SigninLogs | extend Mine = UserId", "Mine"),
            // No schema.
            ("Custom_CL", "NoSuchColumn"),
            ("SigninLogs | union Custom_CL", "NoSuchColumn"),
            ("SigninLogs | join (Custom_CL) on UserId", "NoSuchColumn"),
            ("SigninLogs | evaluate bag_unpack(DeviceDetail)", "browser"),
            ("MyFunction()", "NoSuchColumn"),
            ("_Im_Dns", "NoSuchColumn"),
        ] {
            let block = format!("    query: '{query}'\n");
            assert_eq!(on_field("sentinel", &block, field), [], "{query} {field}");
        }
        // Refused already, so not warned about too.
        for (query, field, code) in [
            (
                "SigninLogs | project UserId",
                "NoSuchColumn",
                "exclusion_field",
            ),
            ("SigninLogs", "UserPrincipalNme", "exclusion_query"),
        ] {
            let block = format!("    query: {query}\n");
            let codes: Vec<String> = on_field("sentinel", &block, field)
                .into_iter()
                .map(|(code, ..)| code)
                .collect();
            assert_eq!(codes, [code], "{query} {field}");
        }
    }

    /// A column `visibility.toml` declares on a table is not unknown.
    #[test]
    fn a_declared_column_is_not_unknown() {
        let fs = excluding("sentinel", "      []\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sentinel:\n    status: X\n    query: SigninLogs\n    \
                 exclusions:\n{}",
                rule(U1, "A"),
                entry("a", "        expires: 2026-12-01\n")
            ),
        );
        let codes = |fs: &Arc<MemoryFs>| {
            exclusion_codes(&on_pinned_day(fs))
                .into_iter()
                .map(|(code, ..)| code.to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(codes(&fs), ["exclusion_field_unknown"]);
        fs.write(
            "/ws/.opentide/configurations/visibility.toml",
            "[[logsources]]\nname = \"SigninLogs\"\ndescription = \"d\"\n\
             system = \"sentinel\"\n\n[logsources.columns]\nA = { type = \"string\" }\n",
        );
        assert_eq!(codes(&fs), Vec::<String>::new());
    }

    /// The warning names the entry, the field and the schema, and is on the
    /// entry of `exclusions.toml` too.
    #[test]
    fn an_unknown_column_is_named_with_its_entry_and_schema() {
        let fs = excluding("sentinel", "      []\n");
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sentinel:\n    status: X\n    query: SigninLogs\n",
                rule(U1, "A")
            ),
        );
        fs.write(
            "/ws/.opentide/configurations/exclusions.toml",
            format!(
                "[[exclusions]]\nname = \"a\"\nreason = \"r\"\nowner = \"o\"\n\
                 expires = 2026-12-01\n[exclusions.conditions]\nrules = [\"{U1}\"]\n\
                 [[exclusions.match.sentinel]]\nfield = \"NoSuchColumn\"\nis = \"b\"\n"
            ),
        );
        let validation = on_pinned_day(&fs);
        assert_eq!(
            exclusion_codes(&validation),
            [(
                "exclusion_field_unknown",
                Severity::Warning,
                "exclusions.0.match.sentinel.0".to_owned()
            )]
        );
        let found = all(&validation);
        let warning = found
            .iter()
            .find(|d| d.code == "exclusion_field_unknown")
            .unwrap();
        for part in ["exclusion `a`", "`NoSuchColumn`", "SigninLogs", U1] {
            assert!(warning.message.contains(part), "{}", warning.message);
        }
    }

    /// The declared columns are those of the merged configuration, so the
    /// parent instance's `visibility.toml` declares them too.
    #[test]
    fn a_column_the_parent_s_visibility_declares_does_not_warn() {
        let fs = excluding("sentinel", "      []\n");
        fs.create_dir("/.opentide/configurations");
        fs.write(
            "/.opentide/configurations/visibility.toml",
            "[[logsources]]\nname = \"SigninLogs\"\ndescription = \"d\"\nsystem = \"sentinel\"\n\
             [logsources.columns]\nA = { type = \"string\" }\n",
        );
        let exclusions = |field: &str| {
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  sentinel:\n    status: X\n    query: SigninLogs\n    \
                     exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
                     match: [{{field: {field}, is: b}}]\n",
                    rule(U1, "A")
                ),
            );
            exclusion_codes(&on_pinned_day(&fs))
                .into_iter()
                .map(|(code, _, path)| (code.to_owned(), path))
                .collect::<Vec<_>>()
        };
        assert_eq!(exclusions("A"), []);
        // The declaration is what silences it.
        assert_eq!(exclusions("Zzz_no_column").len(), 1);
        fs.write(
            "/.opentide/configurations/visibility.toml",
            "logsources = []\n",
        );
        assert_eq!(exclusions("A").len(), 1);
    }

    /// A custom detection takes `TimeGenerated` on a Defender table, whose
    /// schema calls the column `Timestamp`.
    #[test]
    fn time_generated_on_a_defender_table_does_not_warn() {
        let block = "    query: DeviceProcessEvents\n";
        assert_eq!(on_field("microsoft_defender", block, "TimeGenerated"), []);
    }

    /// A run narrowed to some rules looks for unknown fields of
    /// `exclusions.toml` in those alone: reading every rule's query on each
    /// edit would be too slow.
    #[test]
    fn a_narrowed_run_reads_the_fields_of_the_selected_rules_only() {
        let fs = excluding("sentinel", "      []\n");
        for (file, uuid) in [("a", U1), ("b", U2)] {
            fs.write(
                format!("/ws/objects/rules/{file}.yaml"),
                format!(
                    "{}configurations:\n  sentinel:\n    status: X\n    query: SigninLogs\n",
                    rule(uuid, file)
                ),
            );
        }
        fs.write(
            "/ws/.opentide/configurations/exclusions.toml",
            format!(
                "[[exclusions]]\nname = \"a\"\nreason = \"r\"\nowner = \"o\"\n\
                 expires = 2026-12-01\n[exclusions.conditions]\nrules = [\"{U1}\", \"{U2}\"]\n\
                 [[exclusions.match.sentinel]]\nfield = \"NoSuchColumn\"\nis = \"b\"\n"
            ),
        );
        let named = |files: &[&str]| -> Vec<bool> {
            let selection = Selection {
                files: files.iter().map(|file| (*file).to_owned()).collect(),
                ..Selection::default()
            };
            let validation = run(
                &fs,
                &Options {
                    selection: Some(&selection),
                    today: Some(jiff::civil::date(2026, 6, 1)),
                    ..Options::default()
                },
            );
            let messages: Vec<&str> = all(&validation)
                .into_iter()
                .filter(|d| d.code == "exclusion_field_unknown")
                .map(|d| d.message.as_str())
                .collect();
            assert_eq!(messages.len(), 1, "{messages:?}");
            [U1, U2].map(|uuid| messages[0].contains(uuid)).to_vec()
        };
        assert_eq!(named(&[]), [true, true]);
        assert_eq!(named(&["objects/rules/b.yaml"]), [false, true]);
    }

    /// The other catalogues say what their language's own check says: ECS a
    /// near miss on ECS indices, Graylog, Exabeam and SentinelOne theirs.
    /// YARA-L refuses an unknown UDM field already.
    #[test]
    fn a_field_a_language_catalogue_lacks_warns() {
        let elastic =
            |index: &str| format!("    type: query\n    query: 'a: b'\n    index: [{index}]\n");
        let esql = |query: &str| format!("    type: esql\n    query: '{query}'\n");
        let graylog = "    query: 'source_ip:a'\n".to_owned();
        let exabeam = "    sequences:\n      - name: s\n        \
                       query: 'activity_type:\"authentication\"'\n"
            .to_owned();
        let sentinel_one = "    condition:\n      type: Events\n      single_event:\n        \
                            query: \"event.type = 'x'\"\n"
            .to_owned();
        for (platform, block, field) in [
            ("elastic", elastic("logs-endpoint.*"), "process.nmae"),
            ("elastic", esql("FROM logs-endpoint.*"), "process.nmae"),
            ("graylog", graylog.clone(), "soruce_ip"),
            ("exabeam", exabeam.clone(), "no_such_field"),
            ("sentinel_one", sentinel_one.clone(), "event.typ"),
        ] {
            assert_eq!(
                on_field(platform, &block, field),
                unknown_at(platform),
                "{platform} {field}"
            );
        }
        for (platform, block, field) in [
            ("elastic", elastic("logs-endpoint.*"), "process.name"),
            ("elastic", elastic("logs-endpoint.*"), "labels.nmae"),
            ("elastic", elastic("logs-endpoint.*"), "vendor.thing"),
            // Not an ECS index.
            ("elastic", elastic("winlogbeat-x"), "process.nmae"),
            (
                "elastic",
                esql("FROM logs-endpoint.* | EVAL process.nmae = 1"),
                "process.nmae",
            ),
            ("graylog", graylog, "source_ip"),
            ("exabeam", exabeam, "c_mine"),
            ("sentinel_one", sentinel_one, "event.type"),
        ] {
            assert_eq!(on_field(platform, &block, field), [], "{platform} {field}");
        }
        let udm = "    events: |\n      $e.metadata.event_type = \"USER_LOGIN\"\n    \
                   condition: $e\n";
        let codes: Vec<String> = on_field("google_secops", udm, "$e.principal.hostnme")
            .into_iter()
            .map(|(code, ..)| code)
            .collect();
        assert_eq!(codes, ["exclusion_query"]);
    }

    /// google-secops-1.0, "Exclusions": an entry is a line of `events`, so it
    /// reads one of its event variables, and the compiled section passes the
    /// YARA-L check.
    #[test]
    fn what_yaral_cannot_compile_is_found_where_it_is_written() {
        const AT: &str = "configurations.google_secops.exclusions.0";
        let written = |filter: &str| {
            let fs = excluding(
                "google_secops",
                &format!(
                    "      - name: a\n        reason: r\n        owner: o\n        {filter}\n"
                ),
            );
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  google_secops:\n    status: X\n    events: |\n      \
                     $e.metadata.event_type = \"USER_LOGIN\"\n    condition: $e\n    \
                     exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
                     {filter}\n",
                    rule(U1, "A")
                ),
            );
            fs
        };
        for (filter, code, key) in [
            (
                "match: [{field: principal.hostname, is: b}]",
                "exclusion_field",
                "match.0.field",
            ),
            (
                "match: [{field: $other.principal.hostname, is: b}]",
                "exclusion_field",
                "match",
            ),
            (
                "raw: '$e.principal.hostname = $f.target.hostname'",
                "exclusion_field",
                "raw",
            ),
            (
                "match: [{field: $e.target.port, is: 0}]",
                "exclusion_operator_unsupported",
                "match.0",
            ),
            (
                "match: [{field: $e.metadata.event_type, is: USER_LOGIN}]",
                "exclusion_query",
                "match",
            ),
            ("raw: '| where true'", "exclusion_not_a_filter", "raw"),
            (
                "raw: '$e.principal.port = 1) or ($e.principal.port = 2'",
                "exclusion_query",
                "raw",
            ),
        ] {
            let validation = on_pinned_day(&written(filter));
            assert_eq!(
                exclusion_codes(&validation),
                [(code, Severity::Error, format!("{AT}.{key}"))],
                "{filter}"
            );
        }
        for filter in [
            "match: [{field: $e.principal.hostname, is: b}]",
            "match: [{field: any $e.principal.ip, cidr: 10.0.0.0/8}]",
            "raw: '$e.principal.hostname in %scanners'",
            // A variable in a string is text.
            "match: [{field: $e.principal.hostname, contains: $f.x}]",
        ] {
            let validation = on_pinned_day(&written(filter));
            assert_eq!(exclusion_codes(&validation), [], "{filter}");
        }
    }

    /// exclusions 1.0: the same for the two Lucene dialects.
    #[test]
    fn what_lucene_cannot_compile_is_found_where_it_is_written() {
        for (platform, filter, code, key) in [
            (
                "graylog",
                "match: [{field: src, cidr: 10.0.0.0/8}]",
                "exclusion_operator_unsupported",
                "match.0",
            ),
            (
                "graylog",
                "match: [{field: message, contains: b}]",
                "exclusion_operator_unsupported",
                "match.0",
            ),
            (
                "carbon_black_cloud",
                "match: [{field: netconn_port, is: 1}, {field: device_name, is: b}]",
                "exclusion_operator_unsupported",
                "match.1",
            ),
            (
                "graylog",
                "match: [{field: 'a) OR (b', is: b}]",
                "exclusion_field",
                "match.0.field",
            ),
            (
                "carbon_black_cloud",
                "raw: '| stats'",
                "exclusion_not_a_filter",
                "raw",
            ),
            ("graylog", "raw: 'a:b) OR (c:d'", "exclusion_query", "raw"),
        ] {
            let listed =
                format!("      - name: a\n        reason: r\n        owner: o\n        {filter}\n");
            let validation = on_pinned_day(&excluding(platform, &listed));
            assert_eq!(
                exclusion_codes(&validation),
                [(
                    code,
                    Severity::Error,
                    format!("configurations.{platform}.exclusions.0.{key}")
                )],
                "{platform} {filter}"
            );
        }
    }

    /// datadog-1.0, "Exclusions": each of `queries` is compiled, and a fault
    /// is reported once.
    #[test]
    fn what_datadog_cannot_compile_is_found_once_across_its_queries() {
        for (filter, expected) in [
            (
                "match: [{field: '@usr.name', is: bob}]",
                Some(("exclusion_operator_unsupported", "match.0")),
            ),
            (
                "match: [{field: host, cidr: 10.0.0.0/8}]",
                Some(("exclusion_field", "match.0.field")),
            ),
            ("raw: 'service:('", Some(("exclusion_query", "raw"))),
            (
                "match: [{field: '@network.client.ip', cidr: 10.0.0.0/8}]",
                None,
            ),
            ("raw: '@usr.name:svc_scanner'", None),
        ] {
            let fs = workspace();
            fs.write(
                "/ws/.opentide/configurations/platforms/datadog.toml",
                "[platform]\nenabled = true\n\n[[tenants]]\nname = \"prod\"\n",
            );
            fs.write(
                "/ws/objects/rules/a.yaml",
                format!(
                    "{}configurations:\n  datadog:\n    status: X\n    queries:\n      \
                     - query: 'source:a'\n      - query: 'source:b'\n    cases:\n      \
                     - condition: 'a > 0 || b > 0'\n    exclusions:\n      \
                     - name: a\n        reason: r\n        owner: o\n        {filter}\n",
                    rule(U1, "A")
                ),
            );
            let validation = on_pinned_day(&fs);
            let expected: Vec<(&str, Severity, String)> = expected
                .into_iter()
                .map(|(code, key)| {
                    (
                        code,
                        Severity::Error,
                        format!("configurations.datadog.exclusions.0.{key}"),
                    )
                })
                .collect();
            assert_eq!(exclusion_codes(&validation), expected, "{filter}");
        }
    }

    /// The `exclusion_query` findings of a Sentinel block whose query is
    /// `query`, by field path and message.
    fn query_faults(
        query: &str,
        entries: &str,
        file: Option<&str>,
        enabled: bool,
    ) -> Vec<(String, String)> {
        let fs = workspace();
        fs.write(
            "/ws/.opentide/configurations/platforms/sentinel.toml",
            format!(
                "[platform]\nenabled = {enabled}\n\n[[tenants]]\nname = \"prod\"\n\n\
                 [[tenants]]\nname = \"dr\"\n"
            ),
        );
        if let Some(file) = file {
            fs.write("/ws/.opentide/configurations/exclusions.toml", file);
        }
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sentinel:\n    status: X\n    query: '{query}'\n{entries}",
                rule(U1, "A")
            ),
        );
        all(&on_pinned_day(&fs))
            .into_iter()
            .filter(|d| d.code == "exclusion_query")
            .map(|d| (d.field_path.join("."), d.message.clone()))
            .collect()
    }

    /// Exclusions 1.0, "Findings land on the exclusion": on the entry's
    /// `match` or `raw`, the block's query for an entry of the file, naming
    /// the tenants of the variant.
    #[test]
    fn a_fault_of_a_variant_is_on_the_exclusion_that_causes_it() {
        const AT: &str = "configurations.sentinel";
        let listed = |entry: String| format!("    exclusions:\n{entry}");
        let scoped = entry("a", "        tenants: [dr]\n        expires: 2026-12-01\n");
        // The `;` ends the statement, so any filter after it is at fault.
        let found = query_faults("T;", &listed(scoped), None, true);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, format!("{AT}.exclusions.0.match"));
        assert!(found[0].1.ends_with("(tenant dr)"), "{found:?}");
        // Not enabled: the tenants the entries name, and one none names.
        let off = query_faults("T;", &listed(entry("a", "")), None, false);
        assert_eq!(off.len(), 1, "{off:?}");
        assert!(!off[0].1.contains("(tenant"), "{off:?}");

        let file = format!(
            "[[exclusions]]\nname = \"shared\"\nreason = \"r\"\nowner = \"o\"\n\
             expires = 2027-01-01\n[exclusions.conditions]\nrules = [\"{U1}\"]\n\
             [[exclusions.match.sentinel]]\nfield = \"A\"\nis = \"b\"\n"
        );
        let found = query_faults("T;", "", Some(&file), true);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, format!("{AT}.query"));
        assert!(found[0].1.contains("exclusion `shared`"), "{found:?}");
        assert!(found[0].1.ends_with("(tenant prod, dr)"), "{found:?}");
    }

    /// The findings an editor shows on `exclusions.toml`, and what each entry
    /// reaches.
    #[test]
    fn the_exclusion_file_is_checked_against_what_it_reaches() {
        let fs = excluding("sentinel", &entry("own", ""));
        fs.write(
            "/ws/objects/rules/a.yaml",
            format!(
                "{}configurations:\n  sentinel:\n    status: X\n    query: 'T;'\n",
                rule(U1, "A")
            ),
        );
        fs.write(
            "/ws/.opentide/configurations/exclusions.toml",
            format!(
                "[[exclusions]]\nname = \"shared\"\nreason = \"r\"\nowner = \"o\"\n\
                 expires = 2999-01-01\n[exclusions.conditions]\nrules = [\"{U1}\"]\n\
                 [[exclusions.match.sentinel]]\nfield = \"A\"\nis = \"b\"\n"
            ),
        );
        let (findings, reach) = open(&fs).exclusion_file_report();
        let found: Vec<(&str, String)> = findings
            .iter()
            .filter(|d| d.code != "exclusion_lifetime")
            .map(|d| (d.code.as_str(), d.field_path.join(".")))
            .collect();
        assert_eq!(
            found,
            [("exclusion_query", "exclusions.0.match.sentinel".to_owned())]
        );
        assert_eq!(findings.last().unwrap().object_uuid, U1);
        assert_eq!((reach.len(), reach[0].rules, reach[0].tenants), (1, 1, 1));
    }
}
