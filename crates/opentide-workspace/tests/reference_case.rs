//! An object reference names its object in any case (RFC 0011: every UUID comparison ignores
//! case, #4071), in every consumer of the index: `Index::object`, `find` and `canonical` (one
//! folded lookup, built once, the first claim in index order winning), the `info catalog`
//! edges, the invalidation's `affected` and `overlay`.

mod reference_case {
    use std::path::PathBuf;
    use std::sync::Arc;

    use opentide_workspace::catalogue::build;
    use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

    const THREAT: &str = "0000000a-0000-4000-8001-00000000000b";
    const OBJECTIVE: &str = "0000000c-0000-4000-8002-00000000000d";
    const RULE: &str = "0000000e-0000-4000-8003-00000000000f";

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
        reason = "a test helper: the workspace it writes opens"
    )]
    fn open(fs: &Arc<MemoryFs>) -> Workspace {
        Workspace::open(Arc::clone(fs) as Arc<dyn FileSystem>, options()).expect("opens")
    }

    /// A threat, an objective that lists it and a rule that names the objective, each reference
    /// in upper case.
    fn upper() -> Arc<MemoryFs> {
        let fs = Arc::new(MemoryFs::new());
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!("metadata:\n  uuid: {THREAT}\nname: T\nthreat:\n  mitre_attack: [T1059]\n"),
        );
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!(
                "metadata:\n  uuid: {OBJECTIVE}\nobjective:\n  threats: [{}]\n  signals:\n    - uuid: s-1\n",
                THREAT.to_uppercase()
            ),
        );
        fs.write(
            "/ws/objects/rules/r.yaml",
            format!(
                "metadata:\n  uuid: {RULE}\ndetection_model: {}\n",
                OBJECTIVE.to_uppercase()
            ),
        );
        fs
    }

    #[test]
    fn an_object_is_found_by_its_uuid_in_any_case_and_get_stays_exact() {
        let workspace = open(&upper());
        let index = workspace.index();
        let upper = OBJECTIVE.to_uppercase();
        assert_eq!(index.object("objective", &upper).unwrap().uuid, OBJECTIVE);
        assert_eq!(
            index.object("objective", OBJECTIVE).unwrap().uuid,
            OBJECTIVE
        );
        assert!(index.object("threat", &upper).is_none());
        // `get` is for a key the index holds: it is exact.
        assert!(index.get("objective", &upper).is_none());
        assert!(index.get("objective", OBJECTIVE).is_some());
        // `find` is the first family with the object, `canonical` its own UUID (a signal's too).
        assert_eq!(index.find(&THREAT.to_uppercase()).unwrap().family, "threat");
        assert_eq!(index.canonical(&upper), Some(OBJECTIVE));
        assert_eq!(index.canonical("S-1"), Some("s-1"));
        assert_eq!(index.canonical("nothing"), None);
    }

    #[test]
    fn the_first_object_in_index_order_wins_two_cases_of_one_uuid() {
        let fs = Arc::new(MemoryFs::new());
        let upper = THREAT.to_uppercase();
        fs.write(
            "/ws/objects/threats/a.yaml",
            format!("metadata:\n  uuid: {upper}\n"),
        );
        fs.write(
            "/ws/objects/threats/b.yaml",
            format!("metadata:\n  uuid: {THREAT}\n"),
        );
        let workspace = open(&fs);
        let index = workspace.index();
        // Each is found as it is written; any other case names the first in index order.
        assert_eq!(index.object("threat", &upper).unwrap().uuid, upper);
        assert_eq!(index.object("threat", THREAT).unwrap().uuid, THREAT);
        let first = index.threats().next().unwrap().uuid.clone();
        let mixed = THREAT.replacen('a', "A", 1);
        assert_eq!(index.object("threat", &mixed).unwrap().uuid, first);
    }

    #[test]
    fn a_stale_folded_position_never_answers_with_another_object() {
        // `objects` is public: an object removed from it shifts the places `folded_objects`
        // kept. The answer is still the object whose UUID folds to the asked one, or none.
        let fs = Arc::new(MemoryFs::new());
        fs.write("/ws/objects/threats/a.yaml", "metadata:\n  uuid: AAA\n");
        fs.write("/ws/objects/threats/b.yaml", "metadata:\n  uuid: bbb\n");
        fs.write("/ws/objects/threats/c.yaml", "metadata:\n  uuid: CCC\n");
        let workspace = open(&fs);
        let mut index = (**workspace.index()).clone();
        assert!(
            index
                .objects
                .get_mut("threat")
                .unwrap()
                .shift_remove("AAA")
                .is_some()
        );
        // `aaa` pointed at place 0, which is `bbb` now: it names nothing.
        assert!(index.object("threat", "aaa").is_none());
        // `ccc` pointed at place 2, which is out of range now: it is still found.
        assert_eq!(index.object("threat", "ccc").unwrap().uuid, "CCC");
        assert_eq!(index.object("threat", "BBB").unwrap().uuid, "bbb");
        // And an object put in front of the one a folded key pointed at is the first one.
        let moved = index.objects.get_mut("threat").unwrap();
        let object = moved.get("CCC").unwrap().clone();
        moved.shift_remove("CCC");
        moved.shift_insert(0, "CCC".to_owned(), object);
        assert_eq!(index.object("threat", "ccc").unwrap().uuid, "CCC");
        assert_eq!(index.object("threat", "bbb").unwrap().uuid, "bbb");
    }

    #[test]
    fn only_ascii_letters_compare_without_regard_to_case() {
        // `x-É` and `x-é` are two UUIDs: a Unicode lower-casing would join them, and would
        // change a text's length. `X-É` is `x-É`, though.
        let fs = Arc::new(MemoryFs::new());
        fs.write("/ws/objects/threats/a.yaml", "metadata:\n  uuid: x-É\n");
        fs.write(
            "/ws/objects/objectives/o.yaml",
            "metadata:\n  uuid: o-1\nobjective:\n  signals:\n    - uuid: S-É\n    - uuid: s-é\n",
        );
        let workspace = open(&fs);
        let index = workspace.index();
        assert_eq!(index.object("threat", "X-É").unwrap().uuid, "x-É");
        assert!(index.object("threat", "x-é").is_none());
        assert_eq!(index.signal("s-É").unwrap().uuid, "S-É");
        assert_eq!(index.signal("S-É").unwrap().uuid, "S-É");
        assert_eq!(index.signal("s-é").unwrap().uuid, "s-é");
        assert_eq!(index.signals.len(), 2, "{:?}", index.signals.keys());
    }

    #[test]
    fn referrers_and_the_catalogue_edges_resolve_to_the_objects_own_uuid() {
        let workspace = open(&upper());
        let index = workspace.index();
        let referrers: Vec<&str> = index
            .referrers(THREAT)
            .map(|reference| reference.from.as_str())
            .collect();
        assert_eq!(referrers, [OBJECTIVE]);
        let catalogue = build(&workspace);
        for (from, to, kind) in [
            (OBJECTIVE, THREAT, "covers"),
            (RULE, OBJECTIVE, "implements"),
        ] {
            let edge = catalogue
                .edges
                .iter()
                .find(|edge| edge.from == from && edge.kind == kind)
                .unwrap_or_else(|| panic!("no {kind} edge: {:#?}", catalogue.edges));
            assert_eq!(edge.to, to, "an edge names the object's own UUID");
            assert!(!edge.missing, "{edge:?}");
        }
    }

    #[test]
    fn an_edit_of_an_object_affects_those_whose_reference_names_it_in_another_case() {
        let fs = upper();
        let mut workspace = open(&fs);
        // The threat's file changes: the objective that lists it as `THREAT` reads it.
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!(
                "metadata:\n  uuid: {THREAT}\nname: Renamed\nthreat:\n  mitre_attack: [T1059]\n"
            ),
        );
        let done = workspace
            .invalidate(&[opentide_workspace::Change::changed(
                "/ws/objects/threats/t.yaml",
            )])
            .unwrap();
        assert!(done.affected.contains(THREAT), "{:?}", done.affected);
        assert!(done.affected.contains(OBJECTIVE), "{:?}", done.affected);
        // And the objective's, the rule that names it.
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!("metadata:\n  uuid: {OBJECTIVE}\nobjective:\n  threats: []\n  signals:\n    - uuid: s-1\n"),
        );
        let done = workspace
            .invalidate(&[opentide_workspace::Change::changed(
                "/ws/objects/objectives/o.yaml",
            )])
            .unwrap();
        assert!(done.affected.contains(RULE), "{:?}", done.affected);
        // The reference the objective dropped names the threat by its own UUID.
        assert!(done.affected.contains(THREAT), "{:?}", done.affected);
    }
}
