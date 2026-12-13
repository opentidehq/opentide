//! Technique coverage over a loaded workspace: what a rule lists, and what
//! it inherits from its objective (named directly or through a signal) and
//! that objective's threats, each once.

mod coverage {
    use std::path::PathBuf;
    use std::sync::Arc;

    use opentide_workspace::coverage::{
        RuleTechniques, inherited_techniques, rule_technique_index,
    };
    use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

    fn options() -> Options {
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        }
    }

    fn techniques(own: &[&str], inherited: &[&str]) -> RuleTechniques {
        RuleTechniques {
            own: own.iter().map(|t| (*t).to_owned()).collect(),
            inherited: inherited.iter().map(|t| (*t).to_owned()).collect(),
        }
    }

    #[test]
    fn rules_inherit_through_objectives_signals_and_threats() {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        fs.write(
            "/ws/objects/threats/t1.yaml",
            "metadata:\n  uuid: t-1\nthreat:\n  mitre_attack: [T1059, T1105]\n",
        );
        fs.write(
            "/ws/objects/threats/t2.yaml",
            "metadata:\n  uuid: t-2\nthreat:\n  mitre_attack: [T1105, T1566]\n",
        );
        // Inherits from its threats (a missing one skipped), each once.
        fs.write(
            "/ws/objects/objectives/o1.yaml",
            "metadata:\n  uuid: o-1\nobjective:\n  threats: [t-1, t-missing, t-2]\n  signals:\n    - uuid: s-1\n",
        );
        // Lists its own: its threats' are not read.
        fs.write(
            "/ws/objects/objectives/o2.yaml",
            "metadata:\n  uuid: o-2\nobjective:\n  mitre_attack: [T1003]\n  threats: [t-1]\n",
        );
        // Through a signal of o-1, listing one of the inherited itself.
        fs.write(
            "/ws/objects/rules/r1.yaml",
            "metadata:\n  uuid: r-1\ndetection_model: s-1\ntechniques: [T1105, T1027]\n",
        );
        // Names o-2 directly.
        fs.write(
            "/ws/objects/rules/r2.yaml",
            "metadata:\n  uuid: r-2\ndetection_model: o-2\n",
        );
        // Names nothing that exists.
        fs.write(
            "/ws/objects/rules/r3.yaml",
            "metadata:\n  uuid: r-3\ndetection_model: s-none\ntechniques: [T1027]\n",
        );
        let workspace =
            Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).expect("opens");
        let index = workspace.index();

        let rules = rule_technique_index(index);
        assert_eq!(
            rules["r-1"],
            techniques(&["T1105", "T1027"], &["T1059", "T1566"])
        );
        assert_eq!(rules["r-2"], techniques(&[], &["T1003"]));
        assert_eq!(rules["r-3"], techniques(&["T1027"], &[]));

        let objective = |uuid: &str| {
            index.objects["objective"][uuid]
                .root()
                .expect("the objective loads")
        };
        assert_eq!(
            inherited_techniques("objective", objective("o-1"), index),
            ["T1059", "T1105", "T1566"]
        );
        assert_eq!(
            inherited_techniques("objective", objective("o-2"), index),
            ["T1003"]
        );
        let threat = index.objects["threat"]["t-1"].root().expect("loads");
        assert!(inherited_techniques("threat", threat, index).is_empty());
    }

    // --- Indirect coverage (RFC 0011) ----------------------------------------------------------

    use opentide_workspace::coverage::{
        IndirectCoverage, IndirectReason, bound_owners, effective_signals, objective_threats,
        rule_coverage, rule_coverage_index, rules_by_signal,
    };

    fn objective_text(uuid: &str, schema: &str, threats: &str, signals: &str) -> String {
        format!(
            "metadata:\n  uuid: {uuid}\n  schema: {schema}\n\
             objective:\n  threats: {threats}\n  signals:\n{signals}"
        )
    }

    fn def(uuid: &str) -> String {
        format!("    - name: n\n      uuid: {uuid}\n")
    }

    fn bind(uuid: &str) -> String {
        format!("    - reuse: {uuid}\n")
    }

    #[expect(clippy::expect_used, reason = "a test helper: a panic fails the test")]
    fn open_with(files: &[(&str, &str)]) -> Workspace {
        let fs = Arc::new(MemoryFs::new());
        fs.create_dir("/ws/.opentide/configurations");
        for (path, text) in files {
            fs.write(format!("/ws/objects/{path}"), *text);
        }
        Workspace::open(Arc::clone(&fs) as Arc<dyn FileSystem>, options()).expect("opens")
    }

    #[expect(clippy::expect_used, reason = "a test helper: a panic fails the test")]
    fn effective(workspace: &Workspace, uuid: &str) -> Vec<String> {
        let index = workspace.index();
        effective_signals(
            index.objects["objective"][uuid].root().expect("loads"),
            index,
        )
    }

    fn indirect(objective: &str, reason: IndirectReason, via: &[&str]) -> IndirectCoverage {
        IndirectCoverage {
            objective: objective.to_owned(),
            reason,
            via: via.iter().map(|uuid| (*uuid).to_owned()).collect(),
        }
    }

    #[test]
    fn effective_signals_are_definitions_and_resolving_bindings_in_entry_order() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.0", "[]", &(def("s-1") + &def("s-2"))),
            ),
            (
                "objectives/b.yaml",
                &objective_text(
                    "o-b",
                    "objective::1.1",
                    "[]",
                    &(bind("s-2") + &def("s-3") + &bind("s-1")),
                ),
            ),
        ]);
        assert_eq!(effective(&workspace, "o-a"), ["s-1", "s-2"]);
        assert_eq!(effective(&workspace, "o-b"), ["s-2", "s-3", "s-1"]);
    }

    #[test]
    fn a_binding_that_does_not_resolve_is_left_out() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[]", &def("s-1")),
            ),
            (
                "objectives/b.yaml",
                &objective_text(
                    "o-b",
                    "objective::1.1",
                    "[]",
                    &(bind("s-missing") + &bind("s-1") + &bind("o-a")),
                ),
            ),
        ]);
        // A UUID that is no signal (nowhere, or an objective's) names nothing.
        assert_eq!(effective(&workspace, "o-b"), ["s-1"]);
        let root = workspace.index().objects["objective"]["o-b"]
            .root()
            .expect("loads");
        assert_eq!(bound_owners(root, workspace.index()), ["o-a"]);
    }

    #[test]
    fn a_binding_on_1_0_and_a_mixed_entry_are_left_out() {
        let mixed = "    - reuse: s-1\n      name: both\n";
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[]", &def("s-1")),
            ),
            (
                "objectives/old.yaml",
                &objective_text(
                    "o-old",
                    "objective::1.0",
                    "[]",
                    &(bind("s-1") + &def("s-9")),
                ),
            ),
            (
                "objectives/mixed.yaml",
                &objective_text(
                    "o-mixed",
                    "objective::1.1",
                    "[]",
                    &(mixed.to_owned() + &def("s-8")),
                ),
            ),
        ]);
        assert_eq!(effective(&workspace, "o-old"), ["s-9"]);
        assert_eq!(effective(&workspace, "o-mixed"), ["s-8"]);
        for uuid in ["o-old", "o-mixed"] {
            let root = workspace.index().objects["objective"][uuid]
                .root()
                .expect("loads");
            assert!(bound_owners(root, workspace.index()).is_empty(), "{uuid}");
        }
    }

    #[test]
    fn a_later_definition_of_a_uuid_is_not_effective_and_a_repeat_counts_once() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[]", &(def("s-1") + &def("s-1"))),
            ),
            (
                "objectives/b.yaml",
                &objective_text("o-b", "objective::1.1", "[]", &(def("s-1") + &def("s-2"))),
            ),
            (
                "objectives/c.yaml",
                &objective_text("o-c", "objective::1.1", "[]", &(bind("s-2") + &bind("s-2"))),
            ),
        ]);
        assert_eq!(effective(&workspace, "o-a"), ["s-1"]);
        // `o-b` redefines `s-1` (`o-a` has it first): not included, and `o-b` does not own it.
        assert_eq!(effective(&workspace, "o-b"), ["s-2"]);
        assert_eq!(effective(&workspace, "o-c"), ["s-2"]);
    }

    #[test]
    fn uuids_compare_without_regard_to_case_and_come_out_lower_case() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[]", &def("S-1")),
            ),
            (
                "objectives/b.yaml",
                &objective_text("o-b", "objective::1.1", "[]", &(bind("s-1") + &bind("S-1"))),
            ),
            (
                "rules/r.yaml",
                "metadata:\n  uuid: r-1\ndetection_model: O-A\n",
            ),
        ]);
        assert_eq!(effective(&workspace, "o-a"), ["s-1"]);
        assert_eq!(effective(&workspace, "o-b"), ["s-1"]);
        let coverage = rule_coverage(
            workspace.index().objects["rule"]["r-1"]
                .root()
                .expect("loads"),
            workspace.index(),
        )
        .expect("covers");
        assert_eq!(coverage.direct, "o-a");
        assert_eq!(coverage.signals, ["s-1"]);
        assert_eq!(
            coverage.indirect,
            [indirect("o-b", IndirectReason::Shares, &["s-1"])]
        );
    }

    #[test]
    fn an_owner_of_one_signal_is_owns_whatever_else_it_only_shares() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[]", &(def("s-1") + &def("s-2"))),
            ),
            (
                "objectives/b.yaml",
                &objective_text("o-b", "objective::1.1", "[]", &(def("s-3") + &bind("s-2"))),
            ),
            (
                "objectives/c.yaml",
                &objective_text("o-c", "objective::1.1", "[]", &(bind("s-2") + &bind("s-1"))),
            ),
            (
                "objectives/d.yaml",
                &objective_text("o-d", "objective::1.1", "[]", &bind("s-3")),
            ),
            // `o-e` binds `s-3` (owned by `o-b`) and `s-1`: it owns nothing `o-b` implements.
            (
                "objectives/e.yaml",
                &objective_text("o-e", "objective::1.1", "[]", &(bind("s-3") + &bind("s-1"))),
            ),
            (
                "rules/r.yaml",
                "metadata:\n  uuid: r-1\ndetection_model: o-b\n",
            ),
            (
                "rules/r2.yaml",
                "metadata:\n  uuid: r-2\ndetection_model: o-a\n",
            ),
        ]);
        let index = workspace.index();
        let rule =
            |uuid: &str| rule_coverage(index.objects["rule"][uuid].root().expect("loads"), index);
        // S(o-b) = [s-3, s-2]: `o-a` owns `s-2`; `o-c` shares it; `o-d`, `o-e` share `s-3`.
        let first = rule("r-1").expect("covers");
        assert_eq!(first.direct, "o-b");
        assert_eq!(first.scope, None);
        assert_eq!(first.signals, ["s-3", "s-2"]);
        assert_eq!(
            first.indirect,
            [
                indirect("o-a", IndirectReason::Owns, &["s-2"]),
                indirect("o-c", IndirectReason::Shares, &["s-2"]),
                indirect("o-d", IndirectReason::Shares, &["s-3"]),
                indirect("o-e", IndirectReason::Shares, &["s-3"]),
            ]
        );
        // S(o-a) = [s-1, s-2]: `o-b` shares `s-2`, `o-c` shares both (ascending via), `o-e` `s-1`.
        let second = rule("r-2").expect("covers");
        assert_eq!(
            second.indirect,
            [
                indirect("o-b", IndirectReason::Shares, &["s-2"]),
                indirect("o-c", IndirectReason::Shares, &["s-1", "s-2"]),
                indirect("o-e", IndirectReason::Shares, &["s-1"]),
            ]
        );
    }

    #[test]
    fn the_direct_objective_is_never_its_own_indirect_and_a_signal_rule_is_scoped() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[]", &(def("s-1") + &bind("s-1"))),
            ),
            (
                "objectives/b.yaml",
                &objective_text("o-b", "objective::1.1", "[]", &bind("s-1")),
            ),
            (
                "rules/r.yaml",
                "metadata:\n  uuid: r-1\ndetection_model: S-1\n",
            ),
            ("rules/none.yaml", "metadata:\n  uuid: r-2\n"),
            (
                "rules/dangling.yaml",
                "metadata:\n  uuid: r-3\ndetection_model: nowhere\n",
            ),
        ]);
        let index = workspace.index();
        let all = rule_coverage_index(index);
        // No `detection_model`, or one that names nothing: covers nothing.
        assert_eq!(all.keys().collect::<Vec<_>>(), ["r-1"]);
        let covered = &all["r-1"];
        assert_eq!(covered.direct, "o-a");
        assert_eq!(covered.scope.as_deref(), Some("s-1"));
        assert_eq!(covered.signals, ["s-1"]);
        assert_eq!(
            covered.indirect,
            [indirect("o-b", IndirectReason::Shares, &["s-1"])]
        );
        // An objective's own binding of its own signal does not make it indirect to itself.
        let own = bound_owners(
            index.objects["objective"]["o-a"].root().expect("loads"),
            index,
        );
        assert!(own.is_empty());
    }

    #[test]
    fn an_objective_that_includes_nothing_in_s_is_not_covered() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[]", &def("s-1")),
            ),
            (
                "objectives/b.yaml",
                &objective_text("o-b", "objective::1.1", "[]", &def("s-2")),
            ),
            // Binds a signal that does not resolve: includes nothing.
            (
                "objectives/c.yaml",
                &objective_text("o-c", "objective::1.1", "[]", &bind("s-gone")),
            ),
            // An objective with no signals at all.
            (
                "objectives/d.yaml",
                "metadata:\n  uuid: o-d\nobjective:\n  threats: []\n",
            ),
            (
                "rules/r.yaml",
                "metadata:\n  uuid: r-1\ndetection_model: o-a\n",
            ),
        ]);
        let index = workspace.index();
        let covered = rule_coverage(index.objects["rule"]["r-1"].root().expect("loads"), index)
            .expect("covers");
        assert!(covered.indirect.is_empty());
        assert_eq!(
            rules_by_signal(index).into_iter().collect::<Vec<_>>(),
            [
                ("s-1".to_owned(), vec!["r-1".to_owned()]),
                ("s-2".to_owned(), Vec::new()),
            ]
        );
    }

    #[test]
    fn threats_are_lower_case_ascending_once_and_may_be_absent_or_empty() {
        let workspace = open_with(&[
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[T-B, t-a, T-A, '']", &def("s-1")),
            ),
            (
                "objectives/b.yaml",
                "metadata:\n  uuid: o-b\nobjective:\n  signals: []\n",
            ),
            (
                "objectives/c.yaml",
                &objective_text("o-c", "objective::1.1", "[]", &def("s-3")),
            ),
        ]);
        let threats = |uuid: &str| {
            objective_threats(
                workspace.index().objects["objective"][uuid]
                    .root()
                    .expect("loads"),
            )
        };
        assert_eq!(threats("o-a"), ["t-a", "t-b"]);
        assert!(threats("o-b").is_empty());
        assert!(threats("o-c").is_empty());
    }

    #[test]
    fn indirect_coverage_leaves_the_techniques_on_the_direct_objective() {
        let workspace = open_with(&[
            (
                "threats/t1.yaml",
                "metadata:\n  uuid: t-1\nthreat:\n  mitre_attack: [T1059]\n",
            ),
            (
                "threats/t2.yaml",
                "metadata:\n  uuid: t-2\nthreat:\n  mitre_attack: [T1566]\n",
            ),
            (
                "objectives/a.yaml",
                &objective_text("o-a", "objective::1.1", "[t-1]", &def("s-1")),
            ),
            (
                "objectives/b.yaml",
                &objective_text("o-b", "objective::1.1", "[t-2]", &bind("s-1")),
            ),
            (
                "rules/r.yaml",
                "metadata:\n  uuid: r-1\ndetection_model: o-a\ntechniques: [T1105]\n",
            ),
        ]);
        let index = workspace.index();
        // `o-b` is covered indirectly, yet the rule inherits `o-a`'s threats' techniques only.
        assert_eq!(
            rule_coverage(index.objects["rule"]["r-1"].root().expect("loads"), index)
                .expect("covers")
                .indirect,
            [indirect("o-b", IndirectReason::Shares, &["s-1"])]
        );
        assert_eq!(
            rule_technique_index(index)["r-1"],
            techniques(&["T1105"], &["T1059"])
        );
        let objective = |uuid: &str| index.objects["objective"][uuid].root().expect("loads");
        assert_eq!(
            inherited_techniques("objective", objective("o-a"), index),
            ["T1059"]
        );
        assert_eq!(
            inherited_techniques("objective", objective("o-b"), index),
            ["T1566"]
        );
    }
}
