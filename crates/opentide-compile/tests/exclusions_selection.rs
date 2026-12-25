//! Change selection for `exclusions.toml` (exclusions 1.0, "Applying at
//! deploy"), over a git checkout: a run that deploys what its change touched
//! also takes each rule whose applicable entries of the file differ, on the
//! tenants where they differ.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: a repository every step of which succeeds"
)]

use std::path::{Path, PathBuf};
use std::process::Command;

use opentide_compile::dry_run::{self, Outcome, Request};
use opentide_compile::exclusions::select;
use opentide_compile::plan::Scope;
use opentide_compile::{Json, Owned};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{Options, RootOptions, Workspace};

const RULE_A: &str = "00000000-0000-4000-8000-00000000000a";
const RULE_B: &str = "00000000-0000-4000-8000-00000000000b";
const FILE: &str = ".opentide/configurations/exclusions.toml";

fn git(dir: &Path, args: &[&str]) {
    let done = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args([
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.com",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(done.status.success(), "{args:?}: {done:?}");
}

fn write(root: &Path, path: &str, text: &str) {
    let path = root.join(path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, text).unwrap();
}

fn commit(root: &Path) {
    git(root, &["add", "-A"]);
    git(root, &["commit", "-qm", "change"]);
}

fn entry(tenant: &str, value: &str, reason: &str) -> String {
    format!(
        "[[exclusions]]\nname = \"scanner\"\nreason = \"{reason}\"\nowner = \"soc\"\n\
         expires = 2999-01-01\n[exclusions.conditions]\nrules = [\"{RULE_A}\"]\n\
         tenants = [\"{tenant}\"]\n[[exclusions.match.microsoft_defender]]\n\
         field = \"DeviceName\"\nis = \"{value}\"\n"
    )
}

/// Two Defender rules and two tenants, committed.
fn repository() -> tempfile::TempDir {
    let folder = tempfile::tempdir().unwrap();
    let root = folder.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(
        root,
        ".opentide/configurations/platforms/microsoft_defender.toml",
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\ndescription = \"d\"\n\
         deployment = \"STAGING\"\nstrategies = [\"RELEASE\"]\n\n[[tenants]]\nname = \"prod\"\n\
         description = \"d\"\ndeployment = \"PRODUCTION\"\nstrategies = [\"RELEASE\"]\n",
    );
    for uuid in [RULE_A, RULE_B] {
        write(
            root,
            &format!("objects/rules/{uuid}.yaml"),
            &format!(
                "name: Rule {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n\
                 description: d\nconfigurations:\n  microsoft_defender:\n    status: PRODUCTION\n    \
                 query: DeviceProcessEvents\n"
            ),
        );
    }
    commit(root);
    folder
}

fn open(root: &Path) -> (Workspace, Owned) {
    let workspace = Workspace::open(
        std::sync::Arc::new(opentide_workspace::OsFs),
        Options {
            roots: RootOptions {
                repo: Some(root.to_path_buf()),
                cwd: root.to_path_buf(),
                ..RootOptions::default()
            },
        },
    )
    .unwrap();
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    (workspace, owned)
}

/// The dry run of what the last commit changed.
fn plan(root: &Path) -> Outcome {
    let (workspace, owned) = open(root);
    let env = |_: &str| None;
    let changed =
        |rules: &Path, folder: &str| -> Result<(Scope, Option<String>), dry_run::ScopeError> {
            dry_run::git_scope(root, root, &env, rules, folder)
        };
    let reselect =
        || select::reselected(&workspace, &owned, root, &env).map_err(dry_run::ScopeError::from);
    let request = Request {
        strategies: vec!["release".to_owned()],
        cwd: PathBuf::from(root),
        ..Request::default()
    };
    dry_run::run_cached(
        &workspace,
        &owned,
        &request,
        (&changed, &reselect),
        &|_| true,
        &opentide_compile::plan::ReadCache::default(),
    )
}

/// The (uuid, tenant) of each planned change.
fn planned(root: &Path) -> Vec<(String, String)> {
    let outcome = plan(root);
    let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).unwrap().to_owned();
    let rows = match outcome.payload.get("changes") {
        Some(Json::Array(rows)) => rows.as_slice(),
        _ => &[],
    };
    let mut planned: Vec<(String, String)> = rows
        .iter()
        .map(|row| (text(row, "uuid"), text(row, "tenant")))
        .collect();
    planned.sort();
    planned
}

fn on(uuid: &str, tenants: &[&str]) -> Vec<(String, String)> {
    tenants
        .iter()
        .map(|tenant| (uuid.to_owned(), (*tenant).to_owned()))
        .collect()
}

#[test]
fn the_files_change_selects_the_rules_it_reaches_on_their_tenants() {
    let folder = repository();
    let root = folder.path();

    // Added: the rule it targets, on the tenant it names.
    write(root, FILE, &entry("prod", "scanner.lab", "why"));
    commit(root);
    assert_eq!(planned(root), on(RULE_A, &["prod"]));

    // A new reason changes nothing that is compiled.
    write(root, FILE, &entry("prod", "scanner.lab", "why, again"));
    commit(root);
    assert_eq!(planned(root), []);

    // Moved to the other tenant: one loses it, one gains it.
    write(root, FILE, &entry("lab", "scanner.lab", "why"));
    commit(root);
    assert_eq!(planned(root), on(RULE_A, &["lab", "prod"]));

    // Deleted with the file: lifted where it was.
    std::fs::remove_file(root.join(FILE)).unwrap();
    commit(root);
    assert_eq!(planned(root), on(RULE_A, &["lab"]));
}

/// #5070: a sync that gives a tuned rule another source changes what its
/// entries compile to, so it selects the tuning, on that tenant alone.
#[test]
fn a_snapshots_change_of_source_selects_the_tunings_with_entries() {
    let folder = tempfile::tempdir().unwrap();
    let root = folder.path();
    git(root, &["init", "-q", "-b", "main"]);
    write(
        root,
        ".opentide/configurations/platforms/sysdig.toml",
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\nstrategies = [\"RELEASE\"]\n\n\
         [[tenants]]\nname = \"prod\"\nstrategies = [\"RELEASE\"]\n",
    );
    let entry = "    exclusions:\n    - name: a\n      reason: r\n      owner: o\n      \
                 match: [{field: proc.name, contains: nc}]\n";
    for (uuid, exclusions) in [(RULE_A, entry), (RULE_B, "")] {
        write(
            root,
            &format!("objects/rules/{uuid}.yaml"),
            &format!(
                "name: Rule {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n\
                 description: d\nconfigurations:\n  sysdig:\n    status: PRODUCTION\n    \
                 append_to_rule: Mine\n    condition: and proc.name = x\n{exclusions}"
            ),
        );
    }
    commit(root);
    let sync = |tenant: &str, id: i64, source: &str| {
        let folder = format!(".opentide/catalogs/sysdig/{tenant}");
        write(root, &format!("{folder}/meta.json"), "{}");
        write(
            root,
            &format!("{folder}/rules.json"),
            &format!(r#"[{{"ids": [{id}], "name": "Mine", "source": "{source}", "tunings": []}}]"#),
        );
        commit(root);
    };
    // The first sync: the source was not known.
    sync("prod", 1, "windows");
    assert_eq!(planned(root), on(RULE_A, &["prod"]));
    sync("prod", 1, "syscall");
    assert_eq!(planned(root), on(RULE_A, &["prod"]));
    // Another id changes nothing that is compiled.
    sync("prod", 2, "syscall");
    assert_eq!(planned(root), []);
    // The snapshot goes, and the source with it.
    std::fs::remove_dir_all(root.join(".opentide/catalogs")).unwrap();
    commit(root);
    assert_eq!(planned(root), on(RULE_A, &["prod"]));
}

#[test]
fn a_rule_whose_own_file_changed_goes_to_every_tenant() {
    let folder = repository();
    let root = folder.path();
    write(root, FILE, &entry("prod", "scanner.lab", "why"));
    let rule = root.join(format!("objects/rules/{RULE_A}.yaml"));
    let text = std::fs::read_to_string(&rule).unwrap();
    std::fs::write(rule, text.replace("description: d", "description: e")).unwrap();
    commit(root);
    assert_eq!(planned(root), on(RULE_A, &["lab", "prod"]));
}

/// A rule that takes none, a YARA rule of HarfangLab, fails when an entry
/// applies to it, as its deploy does; a rule to delete is not sent, so nothing holds it back.
#[test]
fn an_entry_on_a_rule_that_takes_none_fails_all_but_a_deletion() {
    let folder = repository();
    let root = folder.path();
    write(
        root,
        ".opentide/configurations/platforms/harfanglab.toml",
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\ndescription = \"d\"\n\
         strategies = [\"RELEASE\"]\n[tenants.setup]\nyara_source_id = \"s\"\n",
    );
    write(
        root,
        FILE,
        &format!(
            "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"soc\"\n\
             expires = 2999-01-01\n[exclusions.conditions]\nrules = [\"{RULE_A}\"]\n\
             [[exclusions.match.harfanglab]]\nfield = \"Image\"\nis = \"a\"\n"
        ),
    );
    let diagnostics = |status: &str| {
        write(
            root,
            &format!("objects/rules/{RULE_A}.yaml"),
            &format!(
                "name: R\nmetadata:\n  uuid: {RULE_A}\n  schema: rule::1.0\ndescription: d\n\
                 configurations:\n  harfanglab:\n    status: {status}\n    \
                 yara:\n      signature: 'rule r {{ condition: true }}'\n"
            ),
        );
        commit(root);
        format!("{:?}", plan(root).payload.get("diagnostics"))
    };
    let found = diagnostics("PRODUCTION");
    assert!(found.contains("exclusion_unsupported"), "{found}");
    assert!(!diagnostics("REMOVED").contains("exclusion_unsupported"));
    // The rule is planned all the same.
    assert_eq!(planned(root), on(RULE_A, &["lab"]));
}
