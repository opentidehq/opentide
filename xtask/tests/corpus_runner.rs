//! The corpus runner's pass/fail guards, driven through this checkout's command
//! line on a small base workspace. Each test fails if its guard in
//! `xtask/src/corpus/cli.rs` is removed. Unix only: CI runs `corpus` on Linux.
#![cfg(unix)]

#[cfg(test)]
mod runner {

    use std::path::Path;
    use xtask::corpus::cli::run;

    const CATALOGUE: &str = r#"
[base]
seed = 1
threats = 6
objectives = 6
rules = 36
layout = "explicit"
"#;

    struct Lab {
        dir: tempfile::TempDir,
    }

    impl Lab {
        fn new(name: &str) -> Self {
            let dir = tempfile::Builder::new()
                .prefix(&format!("xtask-corpus-runner-{name}-"))
                .tempdir()
                .unwrap();
            Self { dir }
        }

        fn path(&self, name: &str) -> String {
            self.dir.path().join(name).to_string_lossy().into_owned()
        }

        fn write(&self, name: &str, text: &str) {
            std::fs::write(self.dir.path().join(name), text).unwrap();
        }

        fn catalogue(&self, kinds: &str) -> String {
            let text = format!("{CATALOGUE}{kinds}");
            self.write("faults.toml", &text);
            self.path("faults.toml")
        }

        fn faults(&self, kinds: &str) -> anyhow::Result<u8> {
            let catalogue = self.catalogue(kinds);
            let args = [
                "faults",
                "--check",
                "--catalogue",
                &catalogue,
                "--jobs",
                "1",
                "--keep",
                &self.path("scratch"),
                "--report",
                &self.path("report.json"),
            ];
            run(&args.map(str::to_string))
        }
    }

    const EXPECTS_UUID: &str = r#"
[[kind]]
id = "expects-uuid"
codes = ["invalid_uuid"]
severity = "error"
target = { family = "rule" }
per_target = false
ops = [{ op = "set", path = "metadata.uuid", value = "bad-{n}" }]
"#;

    /// A kind that expects no finding, with `target` and `ops`.
    fn silent(target: &str, ops: &str) -> String {
        format!(
            "[[kind]]\nid = \"silent\"\ncodes = []\nseverity = \"error\"\n\
             target = {{ {target} }}\ngap = \"KG-00\"\nops = [{{ {ops} }}]\n"
        )
    }

    #[test]
    fn a_kind_whose_codes_differ_fails_the_run() {
        let lab = Lab::new("mismatch");
        assert_eq!(lab.faults(EXPECTS_UUID).unwrap(), 0, "the control passes");
        let lab = Lab::new("mismatch2");
        let other = EXPECTS_UUID.replace("[\"invalid_uuid\"]", "[\"schema_validation\"]");
        assert_eq!(lab.faults(&other).unwrap(), 1);
    }

    #[test]
    fn a_known_failure_fails_the_run_once_it_passes() {
        let known = "[[known_failure]]\nkind = \"expects-uuid\"\nreason = \"a defect\"\n";
        let other = EXPECTS_UUID.replace("[\"invalid_uuid\"]", "[\"schema_validation\"]");
        let lab = Lab::new("known");
        assert_eq!(lab.faults(&format!("{other}{known}")).unwrap(), 0);
        let report = std::fs::read_to_string(lab.path("report.json")).unwrap();
        let report: serde_json::Value = serde_json::from_str(&report).unwrap();
        assert_eq!(report[0]["id"], "expects-uuid");
        assert_eq!(report[0]["known_failure"], "a defect");
        assert_eq!(report[0]["reported"]["invalid_uuid"], 5);
        let lab = Lab::new("known-stale");
        assert_eq!(lab.faults(&format!("{EXPECTS_UUID}{known}")).unwrap(), 1);
    }

    /// Lint's info notes on the clean base (this one has seven) are in every
    /// lint run, on a renamed file too: never the kind's.
    #[test]
    fn a_note_on_the_base_is_not_the_kinds() {
        let lab = Lab::new("notes");
        let renamed = r#"
[[kind]]
id = "renamed"
codes = ["filename_mismatch"]
severity = "warning"
command = ["lint"]
target = { family = "rule", platform = "microsoft_defender" }
ops = [{ op = "rename", to = "{dir}renamed-{n}.yaml" }]
"#;
        assert_eq!(lab.faults(renamed).unwrap(), 0);
    }

    #[test]
    fn a_base_with_a_finding_is_an_error() {
        let lab = Lab::new("dirty-base");
        let kind = format!("{EXPECTS_UUID}command = [\"validate\", \"--file\", \"nope.yaml\"]\n");
        let error = lab.faults(&kind).unwrap_err();
        assert!(format!("{error:#}").contains("clean base"), "{error:#}");
    }

    #[test]
    fn a_silent_kind_must_have_checked_everything() {
        let rule = "family = \"rule\"";
        let lab = Lab::new("silent-ok");
        let same = silent(rule, "op = \"append_text\", text = \"# a comment\\n\"");
        assert_eq!(lab.faults(&same).unwrap(), 0, "the control passes");
        let lab = Lab::new("silent-failed");
        let visibility = ".opentide/configurations/visibility.toml";
        let stopped = silent(
            &format!("family = \"config\", path = \"{visibility}\""),
            "op = \"write\", text = \"not toml [\"",
        );
        assert_eq!(
            lab.faults(&stopped).unwrap(),
            2,
            "a failed run is no silence"
        );
        let lab = Lab::new("silent-short");
        let unread = silent(rule, "op = \"rename\", to = \"{dir}{stem}.txt\"");
        assert_eq!(
            lab.faults(&unread).unwrap(),
            2,
            "an object left unchecked is no silence"
        );
    }

    #[test]
    fn clean_fails_on_a_finding_and_on_nothing_checked() {
        let lab = Lab::new("clean");
        let repo = lab.path("repo");
        let generate = [
            "generate",
            "--seed",
            "1",
            "--threats",
            "2",
            "--objectives",
            "2",
            "--rules",
            "9",
            "--out",
            &repo,
        ];
        assert_eq!(run(&generate.map(str::to_string)).unwrap(), 0);
        let clean = |repo: &str| run(&["clean", "--repo", repo].map(str::to_string)).unwrap();
        assert_eq!(clean(&repo), 0, "lint's info notes on two rules pass");
        let threats = Path::new(&repo).join("objects/threats");
        let threat = std::fs::read_dir(&threats)
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        // One that `validate` alone reports: `lint` still passes.
        let text = std::fs::read_to_string(&threat).unwrap();
        let uuid = text
            .lines()
            .find(|l| l.trim().starts_with("uuid:"))
            .unwrap();
        std::fs::write(&threat, text.replacen(uuid, "  uuid: bad", 1)).unwrap();
        assert_eq!(clean(&repo), 1, "one command's finding is enough");
        std::fs::write(&threat, "name: [unclosed é\n").unwrap();
        assert_eq!(clean(&repo), 1, "a file that does not parse is a finding");
        let empty = lab.path("empty");
        std::fs::create_dir_all(Path::new(&empty).join(".opentide/configurations")).unwrap();
        assert_eq!(clean(&empty), 1, "a run that checked nothing is no pass");
    }

    #[test]
    fn coverage_check_fails_on_a_missing_code() {
        let lab = Lab::new("coverage");
        lab.catalogue(EXPECTS_UUID);
        let codes = |extra: &str| {
            format!(
                "out_of_scope = []\n\n[groups]\nvalidation = [\"invalid_uuid\"{extra}]\n\
             lint = []\nconfiguration = []\nquery = []\ncompile = []\n"
            )
        };
        let coverage = |mode: &str| {
            let args = ["coverage", mode, "--dir", &lab.path("")];
            run(&args.map(str::to_string)).unwrap()
        };
        lab.write("codes.toml", &codes(""));
        assert_eq!(coverage("--write"), 0);
        assert_eq!(coverage("--check"), 0, "the control passes");
        lab.write("codes.toml", &codes(", \"yaml_parse\""));
        assert_eq!(coverage("--write"), 1, "yaml_parse has no kind");
        assert_eq!(coverage("--check"), 1);
        assert!(Path::new(&lab.path("COVERAGE.md")).exists());
        // A problem fails it too: a code declared unreachable that a kind produces.
        lab.write("codes.toml", &codes(""));
        lab.catalogue(&format!(
            "{EXPECTS_UUID}[[unreachable]]\ncode = \"invalid_uuid\"\nreason = \"none\"\n"
        ));
        assert_eq!(coverage("--write"), 1, "invalid_uuid has a kind");
        assert_eq!(coverage("--check"), 1);
    }

    #[test]
    fn generate_writes_once_and_faults_out_writes_the_manifest() {
        let lab = Lab::new("generate");
        let out = lab.path("ws");
        let args = [
            "generate",
            "--seed",
            "3",
            "--threats",
            "4",
            "--objectives",
            "4",
            "--rules",
            "9",
            "--out",
            &out,
        ];
        assert_eq!(run(&args.map(str::to_string)).unwrap(), 0);
        assert!(
            Path::new(&out)
                .join(".opentide/configurations/paths.toml")
                .exists()
        );
        let again = run(&args.map(str::to_string)).unwrap_err();
        assert!(format!("{again:#}").contains("not empty"), "{again:#}");
        let catalogue = lab.catalogue(EXPECTS_UUID);
        let faults = lab.path("faults");
        let args = ["faults", "--out", &faults, "--catalogue", &catalogue];
        assert_eq!(run(&args.map(str::to_string)).unwrap(), 0);
        let manifest: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(lab.path("faults.faults.json")).unwrap())
                .unwrap();
        assert_eq!(manifest["kinds"][0]["id"], "expects-uuid");
        assert_eq!(manifest["kinds"][0]["files"].as_array().unwrap().len(), 1);
        assert!(
            run(&args.map(str::to_string)).is_err(),
            "the manifest is never overwritten"
        );
    }

    #[test]
    fn usage_errors() {
        let fails = |args: &[&str]| {
            let args: Vec<String> = args.iter().map(|a| (*a).to_string()).collect();
            run(&args).is_err()
        };
        assert!(fails(&[]));
        assert!(fails(&["nope"]));
        assert!(fails(&["generate", "--seed", "x"]));
        assert!(fails(&["generate", "--seed", "1", "--scale", "0"]));
        assert!(fails(&["generate", "--seed", "1", "--rules", "-1"]));
        assert!(
            fails(&["generate", "--seed", "1"]),
            "no --out and no --digest"
        );
        assert!(fails(&["generate", "--seed"]), "a flag without its value");
        assert!(fails(&["faults"]), "needs --check or --out");
        assert!(fails(&["faults", "--check", "--only", "no-such-kind"]));
        assert!(fails(&["clean"]), "no --repo");
        assert!(fails(&["coverage", "--bogus"]));
        assert_eq!(run(&["help".to_string()]).unwrap(), 0);
    }
}
