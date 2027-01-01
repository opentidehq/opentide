//! #5410: a rule that another workspace of the repository deploys to the same
//! backend is not pruned.

use super::*;

const OTHER: &str = "00000000-0000-4000-8113-000000000003";

fn block() -> &'static str {
    "  sentinel_one:\n    status: DESIGN\n"
}

fn moved_rule() -> String {
    rule("Moved rule", GONE, block())
}

/// A SentinelOne workspace in `top/at` with the tenant `lab` of *setup* and
/// one rule of its own, `uuid`.
fn add(top: &Path, at: &str, setup: &str, uuid: &str) {
    let name = format!("{uuid}.yaml");
    let one = workspace(
        "sentinel_one",
        setup,
        &[(&name, rule("Own rule", uuid, block()))],
    );
    copy(one.path(), &top.join(at));
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_dir() {
            copy(&entry.path(), &to.join(entry.file_name()));
        } else {
            std::fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
        }
    }
}

/// Two workspaces of one repository, in the folders *a* and *b*, with the
/// tenant setups given. `b` has deployed `GONE`, whose file is now in `a`
/// alone. *change* is made before it is all committed.
fn moved(
    (a, a_setup): (&str, &str),
    (b, b_setup): (&str, &str),
    change: impl FnOnce(&Path),
) -> tempfile::TempDir {
    let top = tempfile::tempdir().unwrap();
    add(top.path(), a, a_setup, KEPT);
    add(top.path(), b, b_setup, OTHER);
    std::fs::write(
        top.path().join(a).join("objects/rules/moved.yaml"),
        moved_rule(),
    )
    .unwrap();
    record(&top.path().join(b), "sentinel_one", GONE, "42");
    change(&top.path().join(a));
    committed(top.path());
    top
}

/// [`moved`] from `b/` to `a/`.
fn a_and_b(a_setup: &str, change: impl FnOnce(&Path)) -> tempfile::TempDir {
    moved(("a", a_setup), ("b", S1_SETUP), change)
}

/// What `deploy --all --strategy RELEASE --prune` in *ws* sends to delete,
/// and what it says.
fn pruned_all(ws: &Path) -> (Vec<String>, Vec<String>) {
    let (registry, recorder) = recorder("sentinel_one", Vec::new());
    let mut args = release("sentinel_one", true);
    args.all = true;
    let (sent, stderr) = deploy(ws, &args, &registry);
    assert_eq!(sent.result.exit, ExitCode::Success, "{stderr}");
    let seen = recorder.seen.lock().unwrap();
    let deleted = (seen.iter())
        .filter(|seen| seen.operation == Operation::Delete)
        .map(|seen| seen.rule_id.clone())
        .collect();
    (deleted, warnings(&sent))
}

fn shard(ws: &Path) -> Option<String> {
    std::fs::read_to_string(ws.join(format!(".opentide/states/deployment/{GONE}.json"))).ok()
}

/// The one warning of a run that keeps `GONE` back, from *start* on.
fn assert_kept(ws: &Path, said: &str) {
    let before = shard(ws);
    let (deleted, warnings) = pruned_all(ws);
    assert_eq!(deleted, Vec::<String>::new(), "{warnings:?}");
    assert_eq!(shard(ws), before);
    let expected = format!(
        "rule {GONE} has no file and is not retired from sentinel_one tenant \"lab\": {said}"
    );
    assert_eq!(warnings, [expected]);
}

/// The rule is deleted and forgotten.
fn assert_pruned(ws: &Path) {
    let (deleted, warnings) = pruned_all(ws);
    assert_eq!(deleted, ["42"], "{warnings:?}");
}

const A: &str = "the workspace a/ of the repository";

fn same_backend() -> String {
    format!(
        "{A} holds the rule and deploys to the same backend (its tenant \"lab\"). Once it has \
         deployed the rule there, remove the \"lab\" entry of sentinel_one from \
         .opentide/states/deployment/{GONE}.json of this workspace to end this warning"
    )
}

#[test]
fn a_rule_moved_in_an_earlier_commit_is_not_pruned_where_the_other_workspace_holds_it() {
    let top = a_and_b(S1_SETUP, |_| {});
    assert_kept(&top.path().join("b"), &same_backend());
}

#[test]
fn every_layout_of_two_workspaces_keeps_the_moved_rule() {
    for (a, b, name) in [
        ("", "nested", "the workspace at the top of the repository"),
        ("nested", "", "the workspace nested/ of the repository"),
    ] {
        let top = moved((a, S1_SETUP), (b, S1_SETUP), |_| {});
        let said = same_backend().replace(A, name);
        assert_kept(&top.path().join(b), &said);
    }
}

/// A setup that proves another backend is a copy kept for another tenant.
#[test]
fn a_rule_the_other_workspace_deploys_to_another_backend_is_pruned() {
    for (from, to) in [("s1.invalid", "other.invalid"), ("1001", "1002")] {
        let apart = S1_SETUP.replace(from, to);
        assert_ne!(apart, S1_SETUP);
        let top = a_and_b(&apart, |_| {});
        assert_pruned(&top.path().join("b"));
    }
}

#[test]
fn a_backend_an_unset_variable_leaves_open_keeps_the_rule() {
    let setup = S1_SETUP.replace("\"https://s1.invalid\"", "\"$OTHER_S1_URL\"");
    let top = a_and_b(&setup, |_| {});
    assert_kept(
        &top.path().join("b"),
        &format!(
            "{A} holds the rule and may deploy to the same backend (its tenant \"lab\"): this \
             run cannot tell the two backends apart by their setup (not set in this run: \
             $OTHER_S1_URL)"
        ),
    );
}

/// The other workspace's file says which of its tenants its copy reaches.
#[test]
fn only_a_tenant_the_other_workspaces_rule_selects_counts() {
    let apart = S1_SETUP.replace("1001", "1002");
    for (listed, kept) in [("other", false), ("lab", true)] {
        let top = a_and_b(S1_SETUP, |a| {
            other_tenant(a, "sentinel_one", &apart, "");
            let text = moved_rule().replace(
                "status: DESIGN\n",
                &format!("status: DESIGN\n    tenants: [{listed}]\n"),
            );
            std::fs::write(a.join("objects/rules/moved.yaml"), text).unwrap();
        });
        let (deleted, _) = pruned_all(&top.path().join("b"));
        assert_eq!(deleted.is_empty(), kept, "{listed}");
    }
    // A manual tenant takes only a rule that names it.
    let top = a_and_b(S1_SETUP, |a| {
        let config = a.join(".opentide/configurations/platforms/sentinel_one.toml");
        let text = std::fs::read_to_string(&config).unwrap();
        let manual = text.replace("name = \"lab\"\n", "name = \"lab\"\nmanual = true\n");
        assert_ne!(manual, text);
        std::fs::write(&config, manual).unwrap();
    });
    assert_pruned(&top.path().join("b"));
    // A rule with no block of the platform reaches no tenant of it.
    let top = a_and_b(S1_SETUP, |a| {
        let text = rule("Moved rule", GONE, &sentinel_block("PRODUCTION"));
        std::fs::write(a.join("objects/rules/moved.yaml"), text).unwrap();
    });
    assert_pruned(&top.path().join("b"));
}

/// A file that does not load may hold the rule: kept where a tenant of that
/// workspace may reach the backend, whatever the rule's tenants.
#[test]
fn a_broken_file_of_the_other_workspace_may_hold_the_rule() {
    let broken = |a: &Path| {
        std::fs::write(a.join("objects/rules/moved.yaml"), "configurations: [\n").unwrap();
    };
    let top = a_and_b(S1_SETUP, broken);
    assert_kept(
        &top.path().join("b"),
        &format!(
            "{A} has a file that could not be read, so may hold the rule, and deploys to the \
             same backend (its tenant \"lab\"). Fix the file (opentide validate there shows \
             where)"
        ),
    );
    let top = a_and_b(&S1_SETUP.replace("1001", "1002"), broken);
    assert_pruned(&top.path().join("b"));
}

#[test]
fn a_file_the_other_workspaces_deploy_does_not_read_still_holds_the_rule() {
    let top = a_and_b(S1_SETUP, |a| {
        let rules = a.join("objects/rules");
        std::fs::create_dir(rules.join("later")).unwrap();
        std::fs::rename(rules.join("moved.yaml"), rules.join("later/moved.yaml")).unwrap();
    });
    assert_kept(&top.path().join("b"), &same_backend());
}

#[test]
fn the_other_workspaces_own_rules_folder_is_read() {
    let top = a_and_b(S1_SETUP, |a| {
        std::fs::create_dir(a.join("detections")).unwrap();
        std::fs::write(
            a.join(".opentide/configurations/paths.toml"),
            "[paths.objects]\nrule = \"detections/\"\n",
        )
        .unwrap();
        std::fs::rename(
            a.join("objects/rules/moved.yaml"),
            a.join("detections/moved.yaml"),
        )
        .unwrap();
    });
    assert_kept(&top.path().join("b"), &same_backend());
}

#[test]
fn another_workspace_whose_configuration_does_not_load_keeps_the_rule() {
    let top = a_and_b(S1_SETUP, |a| {
        std::fs::write(
            a.join(".opentide/configurations/platforms/sentinel_one.toml"),
            "[platform\n",
        )
        .unwrap();
        std::fs::remove_file(a.join("objects/rules/moved.yaml")).unwrap();
    });
    assert_kept(
        &top.path().join("b"),
        &format!(
            "{A} has a configuration that does not load, so whether it deploys the rule to the \
             same backend is not known: fix it (opentide validate there shows where)"
        ),
    );
}

/// A sparse checkout of one workspace cannot tell what the other deploys.
#[test]
fn a_configuration_left_out_of_the_work_tree_keeps_the_rule() {
    let said = format!(
        "{A} has configuration files in the checked-out commit that are not in the work tree, so \
         whether it deploys the rule to the same backend is not known: check them out"
    );
    for gone in [
        "a",
        "a/.opentide/configurations/platforms/sentinel_one.toml",
    ] {
        // Whatever the configuration left out says.
        let top = a_and_b(&S1_SETUP.replace("1001", "1002"), |_| {});
        let path = top.path().join(gone);
        if path.is_dir() {
            std::fs::remove_dir_all(path).unwrap();
        } else {
            std::fs::remove_file(path).unwrap();
        }
        assert_kept(&top.path().join("b"), &said);
    }
}

/// Workspaces that share the configuration of the folder they are in, which a
/// sparse checkout may leave out.
#[test]
fn workspaces_that_read_their_parents_configuration_are_compared() {
    let not_checked_out = "has configuration files in the checked-out commit that are not in the \
         work tree, so whether it deploys the rule to the same backend is not known: check them out";
    for sparse in [false, true] {
        let top = tempfile::tempdir().unwrap();
        let one = workspace("sentinel_one", S1_SETUP, &[]);
        copy(&one.path().join(".opentide"), &top.path().join(".opentide"));
        for (at, uuid) in [("a", KEPT), ("b", OTHER), ("a", GONE)] {
            let rules = top.path().join(at).join("objects/rules");
            std::fs::create_dir_all(&rules).unwrap();
            let text = rule("A rule", uuid, block());
            std::fs::write(rules.join(format!("{uuid}.yaml")), text).unwrap();
        }
        // `b` has a configuration of its own too, so it is checked out.
        copy(
            &one.path().join(".opentide"),
            &top.path().join("b/.opentide"),
        );
        record(&top.path().join("b"), "sentinel_one", GONE, "42");
        committed(top.path());
        if sparse {
            std::fs::remove_dir_all(top.path().join(".opentide")).unwrap();
            let (deleted, warnings) = pruned_all(&top.path().join("b"));
            assert_eq!(deleted, Vec::<String>::new());
            // The parent, and `a`, which reads it.
            let first = format!(
                "rule {GONE} has no file and is not retired from sentinel_one tenant \"lab\": the \
                 workspace at the top of the repository {not_checked_out}"
            );
            assert_eq!(warnings, [first]);
        } else {
            assert_kept(&top.path().join("b"), &same_backend());
        }
    }
}

/// A configuration folder may be a link to one that several workspaces use.
#[test]
fn a_linked_configuration_folder_is_a_workspaces() {
    let top = a_and_b(S1_SETUP, |a| {
        let shared = a.parent().unwrap().join("shared");
        std::fs::rename(a.join(".opentide/configurations"), &shared).unwrap();
        std::os::unix::fs::symlink("../../shared", a.join(".opentide/configurations")).unwrap();
    });
    assert_kept(&top.path().join("b"), &same_backend());
}

/// A workspace that certainly keeps the rule back is the one the warning
/// names, whichever comes first.
#[test]
fn the_workspace_that_certainly_holds_the_rule_is_named() {
    let unset = S1_SETUP.replace("\"https://s1.invalid\"", "\"$OTHER_S1_URL\"");
    let top = a_and_b(&unset, |a| {
        let c = a.parent().unwrap().join("c");
        add(a.parent().unwrap(), "c", S1_SETUP, KEPT);
        std::fs::write(c.join("objects/rules/moved.yaml"), moved_rule()).unwrap();
    });
    let said = same_backend().replace(A, "the workspace c/ of the repository");
    assert_kept(&top.path().join("b"), &said);
}

/// A HarfangLab Sigma rule's address is its UUID in every workspace, so a
/// record binding of it is not this change's alone.
#[test]
fn a_harfanglab_sigma_address_another_workspace_holds_is_kept() {
    let setup = "url = \"https://hl.invalid\"\napi_token = \"$HARFANGLAB_API_TOKEN\"\n";
    for (apart, kept) in [(false, true), (true, false)] {
        let top = tempfile::tempdir().unwrap();
        let other = setup.replace(
            "hl.invalid",
            if apart { "other.invalid" } else { "hl.invalid" },
        );
        for (at, setup, uuid) in [("a", other.as_str(), GONE), ("b", setup, KEPT)] {
            let block = "  harfanglab:\n    status: DESIGN\n";
            let one = workspace(
                "harfanglab",
                setup,
                &[("one.yaml", rule("One rule", uuid, block))],
            );
            copy(one.path(), &top.path().join(at));
        }
        let b = top.path().join("b");
        preview_only(&b, "harfanglab");
        let folder = b.join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(
            folder.join(format!("{GONE}.json")),
            format!(
                "{{\"changes\": {{\"harfanglab\": {{\"lab\": [{{\"number\": 41, \"platform\": \
                 \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
                 \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
                 \"{GONE}\", \"platforms\": {{\"harfanglab\": {{\"lab\": \"{GONE}\"}}}}, \"schema\": \
                 \"inflight.deployment::1.0\"}}\n"
            ),
        )
        .unwrap();
        committed(top.path());
        let pull_request = Env::from_pairs([
            ("HARFANGLAB_API_TOKEN", "secret"),
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
            (
                "INFLIGHT_CHANGE_JSON",
                r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#,
            ),
        ]
        .map(|(name, value)| (name.to_owned(), value.to_owned())));
        let (registry, recorder) = recorder("harfanglab", Vec::new());
        let mut args = release("harfanglab", true);
        args.all = true;
        let (sent, stderr) = deploy_in(&b, &args, &registry, &pull_request);
        let deletes = (recorder.seen.lock().unwrap().iter())
            .filter(|seen| seen.operation == Operation::Delete)
            .count();
        assert_eq!(
            deletes,
            usize::from(!kept),
            "{apart}: {stderr} {:?}",
            warnings(&sent)
        );
    }
}

/// Without `--prune` a rule another workspace holds is not one `--prune`
/// would retire, and the run says why.
#[test]
fn a_held_rule_is_not_listed_as_retirable() {
    let top = a_and_b(S1_SETUP, |_| {});
    let (registry, _) = recorder("sentinel_one", Vec::new());
    let mut args = release("sentinel_one", false);
    args.all = true;
    let (sent, stderr) = deploy(&top.path().join("b"), &args, &registry);
    assert_eq!(get(&sent, "retirable"), None, "{stderr}");
    let said = format!("{A} holds the rule");
    assert!(
        warnings(&sent).iter().any(|it| it.contains(&said)),
        "{:?}",
        warnings(&sent)
    );
}

/// A dry run plans what the run would send: no retirement of a held rule.
#[test]
fn a_dry_run_plans_no_retirement_of_a_held_rule() {
    for (setup, retired) in [
        (S1_SETUP.to_owned(), false),
        (S1_SETUP.replace("1001", "1002"), true),
    ] {
        let top = a_and_b(&setup, |_| {});
        for prune in [&["--prune"][..], &[]] {
            let output = isolate::command(&mut std::process::Command::new(env!(
                "CARGO_BIN_EXE_opentide-cli"
            )))
            .args([
                "deploy",
                "--strategy",
                "RELEASE",
                "--all",
                "--dry-run",
                "--platform",
                "sentinel_one",
                "--json",
            ])
            .args(prune)
            .current_dir(top.path().join("b"))
            .env("S1_API_TOKEN", "secret")
            .output()
            .unwrap();
            let stdout = String::from_utf8(output.stdout).unwrap();
            assert!(output.status.success(), "{stdout}");
            assert_eq!(
                stdout.contains(GONE) && stdout.contains("\"delete\""),
                retired,
                "{stdout}"
            );
            assert_eq!(stdout.contains("holds the rule"), !retired, "{stdout}");
        }
    }
}

/// Outside git there is no repository whose workspaces to read.
#[test]
fn folders_side_by_side_outside_git_are_pruned_as_before() {
    let top = tempfile::tempdir().unwrap();
    add(top.path(), "a", S1_SETUP, KEPT);
    add(top.path(), "b", S1_SETUP, OTHER);
    std::fs::write(top.path().join("a/objects/rules/moved.yaml"), moved_rule()).unwrap();
    record(&top.path().join("b"), "sentinel_one", GONE, "42");
    assert_pruned(&top.path().join("b"));
}

/// A rule that one workspace deselects stays where another deploys it to
/// that tenant's backend.
#[test]
fn a_dropped_tenant_another_workspace_deploys_to_is_not_retired() {
    let apart = S1_SETUP.replace("1001", "1002");
    let top = a_and_b(S1_SETUP, |a| {
        let b = a.parent().unwrap().join("b");
        other_tenant(&b, "sentinel_one", &apart, "");
        let text =
            moved_rule().replace("status: DESIGN\n", "status: DESIGN\n    tenants: [other]\n");
        std::fs::write(b.join("objects/rules/moved.yaml"), text).unwrap();
    });
    let (deleted, warnings) = pruned_all(&top.path().join("b"));
    assert_eq!(deleted, Vec::<String>::new());
    let said = format!(
        "rule Moved rule ({GONE}) no longer selects the tenant and is not retired from \
         sentinel_one tenant \"lab\": {A} holds the rule"
    );
    assert!(
        warnings.iter().any(|it| it.starts_with(&said)),
        "{warnings:?}"
    );
}

/// A pull request run's `--prune` of a rule only its record binds: the id is
/// this change's own copy's, unless the other workspace binds it too.
#[test]
fn a_record_binding_is_kept_only_when_the_other_workspace_binds_its_id() {
    // A state file that does not read may bind it.
    for (bound, kept) in [
        (None, false),
        (Some("60"), false),
        (Some("52"), true),
        (Some("\""), true),
    ] {
        let top = tempfile::tempdir().unwrap();
        add(top.path(), "a", S1_SETUP, KEPT);
        add(top.path(), "b", S1_SETUP, OTHER);
        std::fs::write(top.path().join("a/objects/rules/moved.yaml"), moved_rule()).unwrap();
        if let Some(id) = bound {
            record(&top.path().join("a"), "sentinel_one", GONE, id);
        }
        let b = top.path().join("b");
        preview_only(&b, "sentinel_one");
        let folder = b.join(".opentide/inflight/deployment");
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(
            folder.join(format!("{GONE}.json")),
            format!(
                "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \
                 \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
                 \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \
                 \"{GONE}\", \"platforms\": {{\"sentinel_one\": {{\"lab\": \"52\"}}}}, \"schema\": \
                 \"inflight.deployment::1.0\"}}\n"
            ),
        )
        .unwrap();
        committed(top.path());
        let pull_request = Env::from_pairs([
            ("S1_API_TOKEN", "secret"),
            ("GITHUB_ACTIONS", "true"),
            ("GITHUB_EVENT_NAME", "pull_request"),
            (
                "INFLIGHT_CHANGE_JSON",
                r#"{"platform": "github", "number": 41, "url": "https://github.com/o/r/pull/41"}"#,
            ),
        ]
        .map(|(name, value)| (name.to_owned(), value.to_owned())));
        let (registry, recorder) = recorder("sentinel_one", Vec::new());
        let mut args = release("sentinel_one", true);
        args.all = true;
        let (sent, stderr) = deploy_in(&b, &args, &registry, &pull_request);
        let deletes = (recorder.seen.lock().unwrap().iter())
            .filter(|seen| seen.operation == Operation::Delete)
            .count();
        assert_eq!(
            deletes,
            usize::from(!kept),
            "{bound:?}: {stderr} {:?}",
            warnings(&sent)
        );
    }
}
