//! `info catalog`'s catalogue over a loaded workspace: edges and whether
//! they name an object, signals an objective owns, platform blocks and their
//! strategies, deployment bindings, tactics in matrix order, and the
//! summary.

mod catalogue {
    use std::path::PathBuf;
    use std::sync::Arc;

    use opentide_workspace::catalogue::{Catalogue, Edge, Row, build};
    use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

    const RULE: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn options() -> Options {
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        }
    }

    #[expect(
        clippy::expect_used,
        reason = "a test helper: the workspace it writes resolves"
    )]
    fn catalogue() -> Catalogue {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.write(
            "/ws/.opentide/configurations/deployment.toml",
            "[[statuses]]\nname = \"production\"\nstrategy = \"release\"\n\n[[statuses]]\nname = \"draft\"\nstrategy = \"someday\"\n",
        );
        fs.write(
            format!("/ws/.opentide/states/deployment/{RULE}.json"),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{RULE}", "platforms": {{"sentinel_one": {{"prod": "17"}}}}}}"#
            ),
        );
        fs.write(
            "/ws/objects/threats/t1.yaml",
            "metadata:\n  uuid: t-1\nname: Threat\nthreat:\n  mitre_attack: [T1059]\n  actors: [APT1]\n  chaining:\n    - {relation: precedes, vector: t-gone}\n",
        );
        fs.write(
            "/ws/objects/objectives/o1.yaml",
            "metadata:\n  uuid: o-1\nname: Objective\nobjective:\n  threats: [t-1, t-gone]\n  signals:\n    - uuid: s-1\n      name: First\n      parent: s-none\n      data: {logsources: [winlog]}\n    - uuid: s-2\n      parent: s-1\n",
        );
        // Defines s-1 again: indexed under o-1, so no edge comes from here.
        fs.write(
            "/ws/objects/objectives/o2.yaml",
            "metadata:\n  uuid: o-2\nobjective:\n  signals:\n    - uuid: s-1\n      parent: s-2\n",
        );
        fs.write(
            "/ws/objects/rules/r1.yaml",
            format!(
                "metadata:\n  uuid: {RULE}\nname: Rule\ndetection_model: s-1\ntechniques: [T1105]\nconfigurations:\n  sentinel: {{enabled: true, status: production}}\n  splunk: {{enabled: \"yes\", status: draft}}\n  elastic: 5\n"
            ),
        );
        fs.write(
            "/ws/objects/rules/r2.yaml",
            "metadata:\n  uuid: r-2\nname: Other\ndetection_model: o-missing\n",
        );
        fs.write(
            "/ws/objects/rules/broken.yaml",
            "name: Broken\nmetadata:\n  uuid: 1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b\n  tags: [unclosed\n",
        );
        let workspace =
            Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).expect("opens");
        build(&workspace)
    }

    fn edge(
        from: &str,
        to: &str,
        kind: &str,
        field_path: &str,
        relation: Option<&str>,
        missing: bool,
    ) -> (String, String, String, String, Option<String>, bool) {
        (
            from.into(),
            to.into(),
            kind.into(),
            field_path.into(),
            relation.map(Into::into),
            missing,
        )
    }

    fn plain(edge: &Edge) -> (String, String, String, String, Option<String>, bool) {
        (
            edge.from.clone(),
            edge.to.clone(),
            edge.kind.to_owned(),
            edge.field_path.clone(),
            edge.relation.clone(),
            edge.missing,
        )
    }

    #[expect(
        clippy::expect_used,
        reason = "a test helper: it looks up objects the fixture writes"
    )]
    fn object<'c>(
        catalogue: &'c Catalogue,
        uuid: &str,
    ) -> &'c opentide_workspace::catalogue::ObjectRow {
        catalogue
            .objects
            .iter()
            .find_map(|row| match row {
                Row::Object(row) if row.uuid == uuid => Some(row.as_ref()),
                _ => None,
            })
            .expect("the object is listed")
    }

    #[test]
    fn edges_say_whether_they_name_an_object() {
        let catalogue = catalogue();
        let edges: Vec<_> = catalogue.edges.iter().map(plain).collect();
        assert_eq!(
            edges,
            [
                edge(
                    "t-1",
                    "T1059",
                    "technique",
                    "threat.mitre_attack",
                    None,
                    false
                ),
                edge(
                    "t-1",
                    "t-gone",
                    "chains",
                    "threat.chaining",
                    Some("precedes"),
                    true
                ),
                edge("o-1", "t-1", "covers", "objective.threats", None, false),
                edge("o-1", "t-gone", "covers", "objective.threats", None, true),
                edge(
                    "s-1",
                    "s-none",
                    "parent",
                    "objective.signals.0.parent",
                    None,
                    true
                ),
                edge(
                    "s-1",
                    "winlog",
                    "logsource",
                    "objective.signals.0.data.logsources",
                    None,
                    false
                ),
                edge(
                    "s-2",
                    "s-1",
                    "parent",
                    "objective.signals.1.parent",
                    None,
                    false
                ),
                edge(RULE, "T1105", "technique", "techniques", None, false),
                edge(RULE, "s-1", "implements", "detection_model", None, false),
                edge(
                    "r-2",
                    "o-missing",
                    "implements",
                    "detection_model",
                    None,
                    true
                ),
            ]
        );
        // A signal UUID o-2 defines again belongs to o-1: one row each.
        let signals: Vec<_> = catalogue
            .signals
            .iter()
            .map(|s| {
                (
                    s.uuid.as_str(),
                    s.name.as_str(),
                    s.objective.as_deref(),
                    s.parent.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            signals,
            [
                ("s-1", "First", Some("o-1"), Some("s-none")),
                ("s-2", "", Some("o-1"), Some("s-1")),
            ]
        );
    }

    #[test]
    fn rows_carry_techniques_tactics_platforms_and_bindings() {
        let catalogue = catalogue();
        let rule = object(&catalogue, RULE);
        assert_eq!(rule.techniques.own, ["T1105"]);
        assert_eq!(rule.techniques.inherited, ["T1059"]);
        // Matrix order, not alphabetical.
        assert_eq!(rule.tactics, ["execution", "command-and-control"]);
        assert_eq!(rule.actors, ["APT1"]);
        assert_eq!(rule.line, 3);
        assert_eq!(rule.path.as_deref(), Some("objects/rules/r1.yaml"));
        // `elastic: 5` is no block; `enabled: "yes"` is text, so not enabled;
        // a status mapped to no known strategy has none.
        let blocks: Vec<_> = rule
            .platforms
            .iter()
            .map(|b| {
                (
                    b.id.as_str(),
                    b.enabled,
                    b.status.as_deref(),
                    b.strategy.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            blocks,
            [
                ("sentinel", true, Some("production"), Some("RELEASE")),
                ("splunk", false, Some("draft"), None),
            ]
        );
        let bindings: Vec<_> = rule
            .deployment
            .iter()
            .map(|b| {
                (
                    b.platform.as_str(),
                    b.tenant.as_str(),
                    b.rule_id.as_str(),
                    b.deployed,
                )
            })
            .collect();
        assert_eq!(bindings, [("sentinel_one", "prod", "17", true)]);
        assert!(object(&catalogue, "r-2").deployment.is_empty());
        assert!(object(&catalogue, "r-2").platforms.is_empty());
        let objective = object(&catalogue, "o-1");
        assert_eq!(objective.techniques.inherited, ["T1059"]);
        assert_eq!(objective.actors, ["APT1"]);
        assert!(object(&catalogue, "t-1").platforms.is_empty());
    }

    #[test]
    fn families_in_order_then_load_errors_and_the_summary() {
        let catalogue = catalogue();
        let order: Vec<Option<&str>> = catalogue.objects.iter().map(Row::loaded_family).collect();
        assert_eq!(
            order,
            [
                Some("threat"),
                Some("objective"),
                Some("objective"),
                Some("rule"),
                Some("rule"),
                None,
            ]
        );
        let Some(Row::LoadError(broken)) = catalogue.objects.last() else {
            panic!("the last row is the load error");
        };
        assert_eq!(broken.name, "Broken");
        assert_eq!(
            broken.uuid.as_deref(),
            Some("1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b")
        );
        assert_eq!(broken.path.as_deref(), Some("objects/rules/broken.yaml"));
        let summary = &catalogue.summary;
        assert_eq!(
            (
                summary.objects,
                summary.threats,
                summary.objectives,
                summary.rules,
                summary.signals,
                summary.edges,
                summary.load_errors,
            ),
            (6, 1, 2, 2, 2, 10, 1)
        );
        // #1614: a row's techniques, loaded or not.
        let rule = catalogue
            .objects
            .iter()
            .find(|row| matches!(row, Row::Object(object) if object.uuid == RULE))
            .unwrap();
        assert_eq!(rule.techniques().own, ["T1105"]);
        assert_eq!(rule.techniques().inherited, ["T1059"]);
        assert!(
            catalogue
                .objects
                .last()
                .unwrap()
                .techniques()
                .own
                .is_empty()
        );
        // #1614: the load error's family, and the line its parse stopped on.
        assert_eq!(broken.family.as_deref(), Some("rule"));
        assert_eq!(broken.load_error.code, "yaml_parse");
        assert_eq!(broken.load_error.line, Some(5));
    }

    #[test]
    fn tactics_come_from_the_attack_revision_the_models_pin() {
        let fs = Arc::new(MemoryFs::new());
        // #1614: T1697 is in `att&ck` from revision 1.2, the one the models
        // pin; the catalogue's tactics read that revision.
        fs.write(
            "/ws/objects/rules/r.yaml",
            "metadata:\n  uuid: r-1\nname: Rule\ntechniques: [T1697]\n",
        );
        let workspace = Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).unwrap();
        let catalogue = build(&workspace);
        assert_eq!(object(&catalogue, "r-1").tactics, ["credential-access"]);
    }

    /// #3149: a block's status is read as the routing reads it, so the editor
    /// is not told a rule is on a strategy the deploy refuses. A number is
    /// its text; `true` and an empty list name no status (the deploy says the
    /// status is required), even where `deployment.toml` has a status of
    /// that text.
    #[test]
    fn a_block_status_is_read_as_the_routing_reads_it() {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.write(
            "/ws/.opentide/configurations/deployment.toml",
            "[[statuses]]\nname = \"1\"\nstrategy = \"release\"\n\n[[statuses]]\nname = \"true\"\nstrategy = \"release\"\n\n[[statuses]]\nname = \"[]\"\nstrategy = \"release\"\n",
        );
        fs.write(
            "/ws/objects/rules/r.yaml",
            "metadata:\n  uuid: r-1\nname: Rule\nconfigurations:\n  sentinel: {status: 1}\n  splunk: {status: true}\n  elastic: {status: []}\n  crowdstrike: {status: '1'}\n",
        );
        let workspace = Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).unwrap();
        let catalogue = build(&workspace);
        let blocks: Vec<_> = object(&catalogue, "r-1")
            .platforms
            .iter()
            .map(|b| (b.id.as_str(), b.status.as_deref(), b.strategy.as_deref()))
            .collect();
        assert_eq!(
            blocks,
            [
                ("sentinel", Some("1"), Some("RELEASE")),
                ("splunk", None, None),
                ("elastic", None, None),
                ("crowdstrike", Some("1"), Some("RELEASE")),
            ]
        );
    }

    /// A rule's bindings are found by its UUID in any ASCII case and never by one with blanks
    /// around it (RFC 0011, #4071): a quoted `uuid` that pads a canonical one is a name of its
    /// own, and no deployment state belongs to it.
    #[test]
    fn a_binding_belongs_to_the_uuid_in_any_case_and_not_to_a_padded_one() {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.write(
            format!("/ws/.opentide/states/deployment/{RULE}.json"),
            format!(
                r#"{{"schema": "deployment.state::1.0", "object_uuid": "{RULE}", "platforms": {{"sentinel_one": {{"prod": "17"}}}}}}"#
            ),
        );
        let upper = RULE.to_uppercase();
        let padded = format!(" {RULE} ");
        fs.write(
            "/ws/objects/rules/upper.yaml",
            format!("metadata:\n  uuid: {upper}\nname: Upper\n"),
        );
        fs.write(
            "/ws/objects/rules/padded.yaml",
            format!("metadata:\n  uuid: '{padded}'\nname: Padded\n"),
        );
        let workspace = Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).unwrap();
        let catalogue = build(&workspace);
        let bound = |uuid: &str| {
            object(&catalogue, uuid)
                .deployment
                .iter()
                .map(|b| b.rule_id.as_str())
                .collect::<Vec<_>>()
        };
        assert_eq!(bound(&upper), ["17"]);
        assert!(bound(&padded).is_empty());
    }

    #[test]
    fn a_threat_lists_its_own_actors() {
        // #1614: a threat is its own parent threat.
        let catalogue = catalogue();
        assert_eq!(object(&catalogue, "t-1").actors, ["APT1"]);
    }

    #[test]
    fn the_line_of_a_loaded_object_is_read_from_the_index() {
        let fs = Arc::new(MemoryFs::new());
        fs.write(
            "/ws/objects/rules/r.yaml",
            "metadata:\n  uuid: r-1\nname: Rule\n",
        );
        let workspace = Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).unwrap();
        fs.reset_reads();
        let catalogue = build(&workspace);
        // #1614: the file is not read again: its document is in the index.
        assert_eq!(object(&catalogue, "r-1").line, 3);
        assert_eq!(
            fs.reads().get(&PathBuf::from("/ws/objects/rules/r.yaml")),
            None
        );
    }

    #[test]
    fn two_families_sharing_a_uuid_take_the_line_of_the_file_it_names() {
        let fs = Arc::new(MemoryFs::new());
        fs.write(
            "/ws/objects/threats/t.yaml",
            "metadata:\n  uuid: same\nthreat: {}\nname: Threat\n",
        );
        fs.write(
            "/ws/objects/rules/r.yaml",
            "metadata:\n  uuid: same\nname: Rule\n",
        );
        let workspace = Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).unwrap();
        let catalogue = build(&workspace);
        let rows: Vec<(Option<&str>, usize)> = catalogue
            .objects
            .iter()
            .filter_map(|row| match row {
                Row::Object(row) if row.uuid == "same" => Some((row.path.as_deref(), row.line)),
                _ => None,
            })
            .collect();
        // #1614: each row's line is the line of `name` in the file the row
        // shows, though one family's document is the other file.
        assert_eq!(rows.len(), 2, "{rows:?}");
        for (path, line) in &rows {
            let expected = match path {
                Some("objects/threats/t.yaml") => 4,
                Some("objects/rules/r.yaml") => 3,
                other => panic!("{other:?}"),
            };
            assert_eq!(*line, expected, "{rows:?}");
        }
    }
}
