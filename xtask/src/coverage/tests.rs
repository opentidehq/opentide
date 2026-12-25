//! The policy, the gate, the counted lines and the added ones.

use super::added::{NewLines, judge};
use super::counted::{all_reasons, check, count, count_all, measured};
use super::fuzz::LcovFile;
use super::*;

fn member(name: &str, dir: &str) -> Member {
    Member {
        name: name.to_owned(),
        dir: PathBuf::from(dir),
        targets: Vec::new(),
    }
}

fn policy(text: &str) -> Policy {
    Policy::parse(text).unwrap()
}

fn workspace() -> Vec<Member> {
    vec![
        member("core", "/w/crates/core"),
        member("schema", "/w/crates/schema"),
    ]
}

/// A file with so many lines that ran, were excused and were missed.
fn file(path: &str, ran: u32, excused: u32, missed: u32) -> (PathBuf, Counted) {
    let counted = Counted {
        ran: (1..=ran).collect(),
        excused: (1001..=1000 + excused).collect(),
        missed: (2001..=2000 + missed).collect(),
        ..Counted::default()
    };
    (PathBuf::from(path), counted)
}

fn gated(text: &str, files: impl IntoIterator<Item = (PathBuf, Counted)>) -> Report {
    gate(&policy(text), &workspace(), &files.into_iter().collect())
}

const ROOT: &str = "/w";

#[test]
fn files_are_summed_per_member_and_each_is_held_to_its_floor() {
    let report = gated(
        "[floor]\ncore = 80",
        [
            file("/w/crates/core/src/lib.rs", 50, 0, 10),
            file("/w/crates/core/src/a.rs", 29, 1, 10),
            file("/w/crates/schema/src/lib.rs", 98, 1, 1),
        ],
    );
    assert_eq!(
        report.rows,
        [
            Row {
                krate: "core".into(),
                floor: 80,
                ghost: false,
                ran: 79,
                excused: 1,
                missed: 20
            },
            Row {
                krate: "schema".into(),
                floor: 100,
                ghost: false,
                ran: 98,
                excused: 1,
                missed: 1
            },
        ]
    );
    assert_eq!(
        report.rows[0].failure(),
        None,
        "80% exactly, the reason counted"
    );
    assert_eq!(
        report.rows[1].failure().unwrap(),
        "`schema` is below its floor of 100%: 1 of its lines neither run in a test nor say why \
         they cannot"
    );
    assert!(!report.passed());
}

#[test]
fn the_gate_compares_exactly_and_never_prints_a_miss_as_met() {
    let row = |ran, missed| Row {
        krate: "x".into(),
        floor: 80,
        ran,
        missed,
        ..Row::default()
    };
    assert!(row(79_999, 20_001).failure().is_some());
    assert!(row(80_000, 20_000).failure().is_none());
    assert_eq!(percent(79_999, 100_000), "79.99%");
    assert_eq!(percent(2, 3), "66.66%");
    assert_eq!(percent(0, 0), "n/a");
}

#[test]
fn a_member_with_no_measured_line_fails() {
    let report = gated("", [file("/w/crates/core/src/lib.rs", 1, 0, 0)]);
    assert_eq!(report.rows[0].failure(), None);
    let failure = report.rows[1].failure().unwrap();
    assert!(
        failure.starts_with("no line of `schema` was measured"),
        "{failure}"
    );
    assert!(!report.passed());
}

const GHOST: &str = "[[ghost]]\ncrate = \"schema\"\nreason = \"only Verus ghost code\"\n";

#[test]
fn a_ghost_only_crate_passes_until_a_line_of_it_is_measured() {
    let core = || file("/w/crates/core/src/lib.rs", 1, 0, 0);
    let report = gated(GHOST, [core()]);
    assert!(report.passed());
    let text = report.markdown(Path::new(ROOT));
    assert!(
        text.contains("| `schema` | 0 | 0 | 0 | 0 | n/a | 100% | pass: ghost code only |"),
        "{text}"
    );
    // Wholly run, and still a failure: it has code now.
    let report = gated(
        GHOST,
        [core(), file("/w/crates/schema/src/lib.rs", 4, 0, 0)],
    );
    let failure = report.rows[1].failure().unwrap();
    assert!(
        failure.contains("remove its `[[ghost]]` entry"),
        "{failure}"
    );
    assert!(!report.passed());
}

#[test]
fn the_report_lists_every_crate_each_failure_and_the_floors_that_can_rise() {
    let mut outside = file("/elsewhere/lib.rs", 1, 0, 0);
    outside.1.problems.push(Problem {
        path: PathBuf::from("/w/crates/core/src/lib.rs"),
        line: 7,
        message: "wrong".into(),
    });
    let report = gated(
        "[floor]\ncore = 80\nschema = 50",
        [
            file("/w/crates/core/src/lib.rs", 79, 0, 21),
            file("/w/crates/schema/src/lib.rs", 60, 1, 39),
            outside,
        ],
    );
    assert_eq!(
        report.markdown(Path::new(ROOT)),
        "## Rust line coverage per crate\n\n\
         | Crate | Lines | Run | Cannot run | Not run | Coverage | Floor | Result |\n\
         |-------|------:|----:|-----------:|--------:|---------:|------:|--------|\n\
         | `core` | 100 | 79 | 0 | 21 | 79.00% | 80% | **fail** |\n\
         | `schema` | 100 | 60 | 1 | 39 | 61.00% | 50% | pass |\n\
         | **workspace** | 200 | 139 | 1 | 60 | 70.00% | | |\n\n\
         Floors that can rise (`[floor]` of xtask/coverage.toml; at 100 the entry goes): `schema` = 60\n\n\
         error: `/elsewhere/lib.rs` is under no workspace member's directory\n\n\
         error: crates/core/src/lib.rs:7: wrong\n\n\
         error: `core` is below its floor of 80%: 21 of its lines neither run in a test nor say \
         why they cannot\n"
    );
}

#[test]
fn a_floor_rises_to_a_whole_percent_that_run_to_run_noise_does_not_reach() {
    let row = |held: u64, missed: u64, floor: u8| Row {
        ran: held,
        missed,
        floor,
        ..Row::default()
    };
    assert_eq!(row(9620, 380, 95).may_rise_to(), Some(96));
    assert_eq!(row(9619, 381, 95).may_rise_to(), None, "0.19 above 96");
    assert_eq!(row(9619, 381, 94).may_rise_to(), Some(95));
    assert_eq!(row(9999, 1, 98).may_rise_to(), Some(99));
    assert_eq!(row(5, 0, 99).may_rise_to(), Some(100));
    assert_eq!(row(5, 0, 100).may_rise_to(), None);
    assert_eq!(row(0, 5, 0).may_rise_to(), None);
    let ghost = Row {
        ghost: true,
        ..Row::default()
    };
    assert_eq!(ghost.may_rise_to(), None);
}

#[test]
fn the_missed_lines_of_one_crate_are_listed_by_file() {
    let files = [
        file("/w/crates/core/src/a.rs", 1, 1, 3),
        file("/w/crates/core/src/b.rs", 5, 0, 0),
        file("/w/crates/core/src/c.rs", 0, 0, 1),
        file("/w/crates/schema/src/lib.rs", 0, 0, 9),
    ]
    .into();
    assert_eq!(
        missed_lines("core", &workspace(), &files, Path::new(ROOT)),
        "\n## Lines of `core` that no test runs\n\n\
         - crates/core/src/a.rs: 2001-2003\n\
         - crates/core/src/c.rs: 2001\n"
    );
}

#[test]
fn a_wrong_reason_or_a_file_outside_the_workspace_fails_alone() {
    let all = || {
        [
            file("/w/crates/core/src/lib.rs", 1, 0, 0),
            file("/w/crates/schema/src/lib.rs", 1, 0, 0),
        ]
    };
    let report = gated("", all());
    assert!(report.passed());
    let text = report.markdown(Path::new(ROOT));
    assert!(text.ends_with("\nEvery crate meets its floor.\n"), "{text}");
    assert!(!text.contains("can rise"), "{text}");
    let mut wrong = all();
    wrong[0].1.problems.push(Problem {
        path: PathBuf::new(),
        line: 1,
        message: String::new(),
    });
    assert!(!gated("", wrong).passed());
    let outside = file("/x/lib.rs", 1, 0, 0);
    assert!(!gated("", all().into_iter().chain([outside])).passed());
}

#[test]
fn a_nested_member_takes_its_own_files() {
    let members = [
        member("xtask", "/w/xtask"),
        member("xtask-verus", "/w/xtask/verus"),
    ];
    let name = |path: &str| member_of(&members, Path::new(path)).map(|m| m.name.as_str());
    assert_eq!(name("/w/xtask/src/a.rs"), Some("xtask"));
    assert_eq!(name("/w/xtask/verus/src/a.rs"), Some("xtask-verus"));
    assert_eq!(name("/w/other/a.rs"), None);
}

#[test]
fn the_policy_refuses_what_it_cannot_hold() {
    let errors = |text: &str| {
        check_policy(&policy(text), &workspace())
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
    };
    let none: [&str; 0] = [];
    assert_eq!(
        errors("[floor]\ncore = 99\n[reasons]\ncore = 1\npython = 2"),
        none
    );
    assert_eq!(
        errors("[floor]\ncore = 100\ngone = 5"),
        [
            "`core` has a floor of 100%: a crate without one is held to 100%, so remove it",
            "`[floor]` names `gone`, which is not a workspace member it can hold: remove the entry",
        ]
    );
    assert_eq!(
        errors("[reasons]\ngone = 5"),
        ["`[reasons]` names `gone`, which is not a workspace member it can hold: remove the entry"]
    );
    let ghost = |krate: &str| format!("[[ghost]]\ncrate = \"{krate}\"\nreason = \"r\"\n");
    assert_eq!(
        errors(&format!("[floor]\ncore = 5\n{}{}{}", ghost("core"), ghost("core"), ghost("gone"))),
        [
            "`core` is declared ghost-only and also has a floor: remove one of the two",
            "the policy declares `core` ghost-only more than once",
            "`core` is declared ghost-only and also has a floor: remove one of the two",
            "`[[ghost]]` names `gone`, which is not a workspace member it can hold: remove the entry"
                .replace("[[ghost]]", "[ghost]")
                .as_str(),
        ]
    );
    assert_eq!(
        errors("[fuzz]\nratchet = 100\n[fuzz.floor]\ncore = 100"),
        none
    );
    assert_eq!(
        errors("[fuzz]\nratchet = 101\n[fuzz.floor]\ncore = 101\nopentide-fuzz = 1"),
        [
            "`[fuzz]` `ratchet` is 101: a ratchet or a floor is 0 to 100 points",
            "`[fuzz]` `core` is 101: a ratchet or a floor is 0 to 100 points",
            "`[fuzz.floor]` names `opentide-fuzz`, which is not a workspace member it can hold: \
             remove the entry",
        ]
    );
    assert!(
        Policy::parse("default_lines = 80").is_err(),
        "an unknown key"
    );
}

#[test]
fn cargo_metadata_and_the_llvm_cov_export_are_read() {
    let members = members(
        r#"{"packages":[{"id":"b 1","name":"b","manifest_path":"/w/b/Cargo.toml"},
            {"id":"a 1","name":"a","manifest_path":"/w/a/Cargo.toml","targets":[
                {"kind":["lib"],"src_path":"/w/a/src/lib.rs"},
                {"kind":["test"],"src_path":"/w/a/src/../it.rs"}]},
            {"id":"dep 1","name":"dep","manifest_path":"/r/dep/Cargo.toml"}],
            "workspace_members":["b 1","a 1"]}"#,
    )
    .unwrap();
    let mut a = member("a", "/w/a");
    a.targets = [("/w/a/src/lib.rs", false), ("/w/a/it.rs", true)]
        .map(|(path, test)| Target {
            path: path.into(),
            test,
        })
        .into();
    assert_eq!(members, [a, member("b", "/w/b")]);
    let files = files(
        r#"{"data":[{"files":[{"filename":"/w/a/src/lib.rs",
            "summary":{"lines":{"count":9,"covered":7,"percent":77.7}}}]}]}"#,
    )
    .unwrap();
    assert_eq!(
        files,
        [FileLines {
            path: "/w/a/src/lib.rs".into(),
            count: 9,
            covered: 7
        }]
    );
}

/// `text`, its lines marked `+` as run and `-` as not run, sorted.
fn counted(text: &str) -> Counted {
    let mut lines = BTreeMap::new();
    let mut source = String::new();
    for (line, text) in (1..).zip(text.lines()) {
        let (mark, code) = text.split_at_checked(1).unwrap_or((" ", ""));
        match mark {
            "+" => _ = lines.insert(line, 3),
            "-" => _ = lines.insert(line, 0),
            _ => {}
        }
        source.push_str(code);
        source.push('\n');
    }
    count(Path::new("/w/crates/core/src/lib.rs"), &source, &lines).unwrap()
}

fn messages(counted: &Counted) -> Vec<(u32, &str)> {
    counted
        .problems
        .iter()
        .map(|problem| (problem.line, problem.message.as_str()))
        .collect()
}

#[test]
fn a_measured_line_ran_was_missed_or_is_excused_and_one_without_code_does_not_count() {
    let got = counted(
        "\
+fn f(x: u8) -> u8 {
+    match x {
+        0 => 1,
         // uncovered(unreachable): the caller refuses all but 0
         // and 1 before it calls
-        2 => {
-            g(
-                1,
-            )
-        }
-        _ => 3,
-    }
-}
 #[cfg(test)]
 mod tests {
-    fn helper() {}
 }
",
    );
    assert_eq!(got.ran, [1, 2, 3].into());
    assert_eq!(got.excused, [6, 7, 8].into());
    assert_eq!(got.missed, [11].into());
    assert_eq!(messages(&got), []);
}

#[test]
fn a_reason_may_stand_above_a_block_whose_condition_runs() {
    let got = counted(
        "\
+fn f() {
     // uncovered(machine): the disk has to be full
+    if broken() {
-        stop();
     }
+    g();
+}
",
    );
    assert_eq!((got.excused, got.missed.len()), ([4].into(), 0));
    assert_eq!(got.problems, []);
}

#[test]
fn a_reason_excuses_the_middle_of_a_statement_whose_ends_run_and_none_in_a_string() {
    let got = counted(
        "\
+fn f() {
     // uncovered(machine): the disk has to be full
+    g(|| {
-        stop();
+    }, x);
+    let text = \"
+    // uncovered(machine): the disk has to be full
+    \";
+}
",
    );
    assert_eq!(got.excused, [4].into());
    assert_eq!(messages(&got), []);
}

#[test]
fn a_reason_that_excuses_nothing_or_a_line_that_runs_is_wrong() {
    let got = counted(
        "\
+fn f() {
     // uncovered(machine): the disk has to be full
+    g();
     // uncovered(machine): the disk has to be full
+    if a {
+        g();
-        h();
     }
     // uncovered(machine): the disk has to be full
-    if a {
         // uncovered(machine): the disk has to be full
-        h();
     }
     // uncovered(machine): the disk has to be full
+}
 #[cfg(test)]
 mod tests {
     // uncovered(machine): the disk has to be full
-    fn helper() {}
 }
",
    );
    assert_eq!(
        messages(&got),
        [
            (2, "the code below this reason runs: remove the reason"),
            (
                4,
                "line 6, which this reason excuses, runs: put the reason above the lines that \
                 cannot, or remove it"
            ),
            (11, "a reason above already excuses this code: remove one"),
            (14, "this reason stands above no code"),
            (18, "test code is not counted, and needs no reason"),
        ]
    );
    assert_eq!(got.missed, [7].into(), "a wrong reason excuses nothing");
}

#[test]
fn a_reason_on_code_this_machine_does_not_compile_is_not_judged() {
    let got = counted(
        "\
+fn f() {}
 // uncovered(process-ends): the process is replaced here
 #[cfg(windows)]
 fn g() {}
",
    );
    assert_eq!((got.problems, got.excused.len()), (vec![], 0));
}

/// A workspace on disk with the crates `core` and `schema` and the Python package.
struct Tree(tempfile::TempDir);

impl Tree {
    fn new(files: &[(&str, &str)]) -> Self {
        let tree = Self(tempfile::tempdir().unwrap());
        for folder in ["crates/core/src", "crates/schema/src", "src/opentide"] {
            std::fs::create_dir_all(tree.path(folder)).unwrap();
        }
        for (path, text) in files {
            let path = tree.path(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        tree
    }

    fn path(&self, path: &str) -> PathBuf {
        self.0.path().join(path)
    }

    fn members(&self) -> Vec<Member> {
        ["core", "schema"]
            .map(|name| Member {
                name: name.to_owned(),
                dir: self.path("crates").join(name),
                targets: Vec::new(),
            })
            .into()
    }
}

#[test]
fn reasons_are_counted_per_crate_and_held_to_the_budget_exactly() {
    let good = "fn f() {\n    // uncovered(unreachable): the caller checks it first\n    g();\n}\n";
    let tree = Tree::new(&[
        ("crates/core/src/lib.rs", good),
        ("crates/core/src/a/b.rs", good),
        ("crates/core/target/built.rs", good),
        (
            "crates/schema/src/lib.rs",
            "const A: &str = \"\n// uncovered(x): y\n\";\n",
        ),
        (
            "crates/schema/src/bad.rs",
            "// Uncovered: no cause\nfn f() {}\n",
        ),
        ("crates/schema/notes.txt", good),
        (
            "src/opentide/__init__.py",
            "# uncovered(machine): the disk is full here\nx = 1\n",
        ),
    ]);
    let found = all_reasons(&tree.members(), &tree.path("src/opentide")).unwrap();
    assert_eq!(
        found.counts,
        [("core".to_owned(), 2), ("python".to_owned(), 1)].into()
    );
    let root = tree.0.path();
    let checked = check(&found, &[("core".to_owned(), 1)].into(), root);
    assert_eq!(
        checked.summary,
        "3 reasons why code cannot run (1 machine, 2 unreachable)"
    );
    let [bad, core, python] = checked.errors.as_slice() else {
        panic!("{:?}", checked.errors);
    };
    assert!(bad.starts_with("crates/schema/src/bad.rs:1: "), "{bad}");
    assert!(core.starts_with("core: 2 reasons"), "{core}");
    assert!(core.contains("[reasons] of xtask/coverage.toml"), "{core}");
    assert!(python.starts_with("python: 1 reasons"), "{python}");
    let budget = [("core".to_owned(), 2), ("python".to_owned(), 1)].into();
    assert_eq!(check(&found, &budget, root).errors, [bad.as_str()]);
}

#[test]
fn counts_of_several_reports_add_up_and_move_to_this_workspace() {
    let tree = Tree::new(&[
        (
            "a.info",
            "SF:/there/crates/core/src/lib.rs\nDA:1,0\nDA:2,1\nend_of_record\n",
        ),
        (
            "b.info",
            "SF:/there/crates/core/src/lib.rs\nDA:1,2\nend_of_record\n\
             SF:/there/crates/schema/../core/src/lib.rs\nDA:3,0\nend_of_record\n",
        ),
        ("empty.info", ""),
    ]);
    let read = |names: &[&str], there: Option<&Path>| {
        let reports: Vec<PathBuf> = names.iter().map(|name| tree.path(name)).collect();
        measured(&reports, there, Path::new(ROOT))
    };
    let got = read(&["a.info", "b.info"], Some(Path::new("/there"))).unwrap();
    let lines = &got[Path::new("/w/crates/core/src/lib.rs")].lines;
    assert_eq!(*lines, [(1, 2), (2, 1), (3, 0)].into());
    assert_eq!(got.len(), 1, "one file under two names");
    let same = read(&["a.info"], None).unwrap();
    assert!(same.contains_key(Path::new("/there/crates/core/src/lib.rs")));
    let error = read(&["a.info", "empty.info"], None)
        .unwrap_err()
        .to_string();
    assert!(error.ends_with("empty.info holds no counts"), "{error}");
}

#[test]
fn files_of_test_code_are_left_out_however_they_are_declared() {
    // The root has declarations only, so no run counts a line of it.
    let tree = Tree::new(&[
        (
            "crates/core/src/lib.rs",
            "#[cfg(test)]\nmod checks;\nmod kept;\n#[cfg(test)]\n#[path = \"../../schema/src/shared.rs\"]\nmod shared;\n#[cfg(windows)]\nmod os;\n",
        ),
        ("crates/core/src/checks.rs", "mod deep;\nfn t() {}\n"),
        ("crates/core/src/checks/deep.rs", "fn t() {}\n"),
        ("crates/core/src/checks/orphan.rs", "fn f() {}\n"),
        ("crates/core/src/kept.rs", "fn f() {}\n"),
        ("crates/core/src/os.rs", "fn f() {}\n"),
        ("crates/core/src/it.rs", "mod helper;\nfn t() {}\n"),
        ("crates/core/src/helper.rs", "fn t() {}\n"),
        ("crates/core/src/bin/tool.rs", "mod part;\n"),
        ("crates/core/src/bin/part.rs", "fn f() {}\n"),
        (
            "crates/core/tests/it.rs",
            "#[path = \"../src/only.rs\"]\nmod only;\n",
        ),
        ("crates/core/src/only.rs", "fn t() {}\n"),
        ("crates/core/tests/broken.rs", "fn ("),
        ("crates/schema/src/lib.rs", "mod shared;\n"),
        ("crates/schema/src/shared.rs", "fn f() {}\n"),
    ]);
    let mut members = tree.members();
    members[0].targets = [("it", true), ("bin/tool", false)]
        .map(|(name, test)| Target {
            path: tree.path(&format!("crates/core/src/{name}.rs")),
            test,
        })
        .into();
    let tests = ["checks", "checks/deep", "it", "helper", "only"];
    let code = ["kept", "checks/orphan", "bin/part"];
    let lcov = tests
        .iter()
        .chain(&code)
        .map(|name| tree.path(&format!("crates/core/src/{name}.rs")))
        .chain([tree.path("crates/schema/src/shared.rs")])
        .map(|path| {
            let lines = [(1, 0), (2, 0)].into();
            (path, LcovFile { lines })
        })
        .collect();
    let files = count_all(&members, &lcov).unwrap();
    let mut expected: Vec<PathBuf> = code
        .iter()
        .map(|name| tree.path(&format!("crates/core/src/{name}.rs")))
        .chain([tree.path("crates/schema/src/shared.rs")])
        .collect();
    expected.sort();
    assert_eq!(files.counted.keys().cloned().collect::<Vec<_>>(), expected);
    for name in tests {
        let path = tree.path(&format!("crates/core/src/{name}.rs"));
        assert!(files.is_test(&members, &path), "{name}");
    }
    assert!(files.has_counts(&tree.path("crates/core/src/kept.rs")));
    assert!(files.has_counts(&tree.path("crates/core/src/checks/orphan.rs")));
    for name in ["os", "lib", "nowhere"] {
        let path = tree.path(&format!("crates/core/src/{name}.rs"));
        assert!(!files.has_counts(&path), "{name}");
        assert!(!files.is_test(&members, &path), "{name}");
    }
}

#[test]
fn counts_of_a_file_that_is_not_here_are_an_error() {
    let tree = Tree::new(&[]);
    let measured = [(tree.path("crates/core/src/gone.rs"), LcovFile::default())].into();
    let error = count_all(&tree.members(), &measured).unwrap_err();
    assert!(
        format!("{error:#}").contains("another checkout"),
        "{error:#}"
    );

    // One that no run measured may declare another a test: it is not passed over.
    let unread = tree.path("crates/core/src/lib.rs");
    std::fs::write(&unread, b"\xff").unwrap();
    let error = count_all(&tree.members(), &BTreeMap::new()).unwrap_err();
    assert!(
        format!("{error:#}").contains(&*unread.to_string_lossy()),
        "{error:#}"
    );
}

#[test]
fn each_added_line_is_judged_and_a_changed_crate_without_counts_fails() {
    let code = "fn f() {\n    a();\n    // uncovered(machine): the disk has to be full\n    b();\n    c();\n}\n";
    let tree = Tree::new(&[
        ("crates/core/src/lib.rs", code),
        ("crates/core/src/types.rs", "struct A;\n"),
        ("crates/core/build.rs", "fn main() {}\n"),
        ("crates/core/tests/it.rs", "fn t() {}\n"),
        ("crates/schema/src/lib.rs", "fn f() {}\n"),
    ]);
    let mut lines: BTreeMap<u32, u64> = [(1, 1), (2, 1), (4, 0), (5, 0)].into();
    let file = |lines: &BTreeMap<u32, u64>| LcovFile {
        lines: lines.clone(),
    };
    let lib = tree.path("crates/core/src/lib.rs");
    let count = |lines: &BTreeMap<u32, u64>| {
        count_all(&tree.members(), &[(lib.clone(), file(lines))].into()).unwrap()
    };
    let added = |paths: &[(&str, &[u32])]| {
        paths
            .iter()
            .map(|(path, lines)| (tree.path(path), lines.iter().copied().collect()))
            .collect::<BTreeMap<PathBuf, BTreeSet<u32>>>()
    };
    let none = BTreeSet::new();
    let files = count(&lines);
    let all = [1, 2, 3, 4, 5, 6];
    let got = judge(
        &tree.members(),
        &none,
        &added(&[
            ("crates/core/src/lib.rs", &all),
            ("crates/core/src/types.rs", &[1]),
            ("crates/core/build.rs", &[1]),
            ("crates/core/tests/it.rs", &[1]),
            ("scripts/x.rs", &[1]),
            // Only lines removed.
            ("crates/schema/src/lib.rs", &[]),
        ]),
        &files,
    );
    assert_eq!(
        got,
        NewLines {
            ran: 2,
            excused: 1,
            missed: [(lib.clone(), [5].into())].into(),
            silent: [tree.path("crates/core/src/types.rs")].into(),
            ..NewLines::default()
        }
    );
    assert!(!got.passed());
    let text = got.text(tree.0.path());
    assert!(
        text.starts_with(
            "coverage new: 4 added lines of code: 2 ran in a test, 1 have a reason, 1 have \
             neither\n\
             note: no line of crates/core/src/types.rs was measured: it has no function, or none \
             compiled here\n\
             error: crates/core/src/lib.rs: no test runs line 5\n\
             Test each line, or delete it."
        ),
        "{text}"
    );

    // An old line that no test runs is the floor's to hold.
    let old = judge(
        &tree.members(),
        &none,
        &added(&[("crates/core/src/lib.rs", &[2])]),
        &files,
    );
    assert!(old.passed(), "{old:?}");

    let schema = added(&[("crates/schema/src/lib.rs", &[1])]);
    let got = judge(&tree.members(), &none, &schema, &files);
    assert_eq!(got.unmeasured, ["schema".to_owned()].into());
    assert!(!got.passed());
    let text = got.text(tree.0.path());
    assert!(
        text.contains("error: `schema` changed, and the counts"),
        "{text}"
    );
    assert!(judge(&tree.members(), &["schema"].into(), &schema, &files).passed());

    // A reason goes stale when a test starts to run its line, whatever the change adds.
    lines.insert(4, 1);
    let stale = judge(&tree.members(), &none, &BTreeMap::new(), &count(&lines));
    assert!(!stale.passed());
    let text = stale.text(tree.0.path());
    assert!(
        text.contains("error: crates/core/src/lib.rs:3: the code below this reason runs"),
        "{text}"
    );
}
