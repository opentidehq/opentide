//! The macro plan of a run (splunk-macros-1.0, "Lifecycle", "Ordering"):
//! which macros a run writes or leaves retirable on which tenant, in what
//! order, what a saved search that calls a failed macro is held back by, and
//! the offline checks (`splunk_macro_name_taken`, callers).

use std::path::PathBuf;

use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions};

use super::*;

const SPLUNK: &str = "/ws/.opentide/configurations/platforms/splunk.toml";

/// `splunk.toml` with tenants `prod` (app `search`) and `es` (app
/// `$SPLUNK_APP`), and `macros` after them.
fn splunk_toml(macros: &str) -> String {
    format!(
        "[platform]\nenabled = true\nname = \"Splunk\"\n\n\
         [[tenants]]\nname = \"prod\"\n[tenants.setup]\nurl = \"https://prod.example\"\napp = \"search\"\n\n\
         [[tenants]]\nname = \"es\"\n[tenants.setup]\nurl = \"https://es.example\"\napp = \"$SPLUNK_APP\"\n\n\
         {macros}"
    )
}

fn open(fs: Arc<MemoryFs>) -> (Workspace, Owned) {
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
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

fn fs_with(macros: &str) -> Arc<MemoryFs> {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.write(SPLUNK, splunk_toml(macros));
    fs
}

fn env() -> Env {
    Env::from_pairs([(
        "SPLUNK_APP".to_owned(),
        "SplunkEnterpriseSecuritySuite".to_owned(),
    )])
}

/// The plan of a run of *runs*, narrowed when *selecting*, with *keys*.
fn plan_of(
    workspace: &Workspace,
    owned: &Owned,
    runs: &[StatusStrategy],
    selecting: bool,
    keys: &[(String, Identity)],
    retire: bool,
) -> Run {
    let env = env();
    let rules = IndexMap::new();
    plan(&Search {
        workspace,
        owned,
        runs,
        platform: None,
        retire,
        selecting,
        keys,
        rules: &rules,
        env: &env,
        ownership: crate::commands::deploy_send::Ownership::StateFile,
    })
}

fn ids(run: &Run) -> Vec<(String, String)> {
    run.items
        .iter()
        .map(|item| (item.tenant.clone(), item.id()))
        .collect()
}

const CHAIN: &str = "[[macros]]\nname = \"outer\"\nargs = [\"u\"]\ndefinition = '`inner` user=$u$'\ntenants = [\"prod\", \"es\"]\n\n\
     [[macros]]\nname = \"inner\"\ndefinition = 'index=main'\nsharing = \"global\"\ntenants = [\"prod\", \"es\"]\n\n\
     [[macros]]\nname = \"alone\"\ndefinition = 'index=other'\ntenants = [\"prod\"]\n";

#[test]
fn a_full_run_writes_each_tenants_macros_callees_first_in_its_app() {
    let (workspace, owned) = open(fs_with(CHAIN));
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    assert!(run.issues.is_empty(), "{:?}", run.issues);
    assert_eq!(
        ids(&run),
        [
            ("prod".into(), "splunk_macro/search/alone".into()),
            ("prod".into(), "splunk_macro/search/inner".into()),
            ("prod".into(), "splunk_macro/search/outer(1)".into()),
            (
                "es".into(),
                "splunk_macro/SplunkEnterpriseSecuritySuite/inner".into()
            ),
            (
                "es".into(),
                "splunk_macro/SplunkEnterpriseSecuritySuite/outer(1)".into()
            ),
        ]
    );
    assert_eq!(run.tenants(), ["prod", "es"]);
    let outer = &run.items[2];
    let want = outer.want.as_ref().unwrap();
    assert_eq!(want.args, ["u"]);
    assert_eq!(want.sharing, wire::Sharing::App);
    assert_eq!(
        run.items[1].want.as_ref().unwrap().sharing,
        wire::Sharing::Global
    );
    assert_eq!(outer.action(false), Some("create"));
    let row = outer.row("create", &[]);
    assert_eq!(
        row.to_compact(),
        r#"{"platform":"splunk","tenant":"prod","id":"splunk_macro/search/outer(1)","name":"outer","action":"create","kind":"splunk_macro","app":"search","arity":1}"#
    );
}

#[test]
fn a_run_that_does_not_carry_release_or_is_narrowed_writes_no_macro_unless_named() {
    let (workspace, owned) = open(fs_with(CHAIN));
    assert!(
        plan_of(
            &workspace,
            &owned,
            &[StatusStrategy::Preview],
            false,
            &[],
            false
        )
        .is_empty()
    );
    assert!(
        plan_of(
            &workspace,
            &owned,
            &[StatusStrategy::Release],
            true,
            &[],
            false
        )
        .is_empty()
    );
    // A key opens its tenant and writes its macro alone.
    let keys = [("prod".to_owned(), Identity::new("search", "inner", 0))];
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Preview],
        true,
        &keys,
        false,
    );
    assert_eq!(
        ids(&run),
        [("prod".into(), "splunk_macro/search/inner".into())]
    );
}

#[test]
fn a_recorded_macro_the_file_dropped_is_retirable_after_the_writes_and_only_on_a_full_run() {
    let fs = fs_with(CHAIN);
    fs.write(
        "/ws/.opentide/states/splunk-macros/prod.json",
        "{\n  \"entries\": [\n    {\"app\": \"search\", \"arity\": 0, \"name\": \"gone\", \"owner\": \"nobody\", \"sharing\": \"app\"},\n    {\"app\": \"search\", \"arity\": 0, \"name\": \"inner\", \"owner\": \"nobody\", \"sharing\": \"global\", \"updated\": \"t1\"}\n  ],\n  \"schema\": \"splunk.macros.state::1.0\",\n  \"tenant\": \"prod\"\n}\n",
    );
    let (workspace, owned) = open(fs);
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    let prod: Vec<(String, Option<&str>)> = run
        .of("prod")
        .map(|item| (item.id(), item.action(false)))
        .collect();
    assert_eq!(
        prod,
        [
            ("splunk_macro/search/alone".into(), Some("create")),
            ("splunk_macro/search/inner".into(), Some("update")),
            ("splunk_macro/search/outer(1)".into(), Some("create")),
            ("splunk_macro/search/gone".into(), Some("retirable")),
        ]
    );
    let gone = run.of("prod").last().unwrap();
    assert_eq!(gone.action(true), Some("retire"));
    assert_eq!(gone.change(false), None);
    assert_eq!(
        gone.change(true).map(|change| change.action),
        Some("delete")
    );
    // Updates are left out of the bulk count; creates and deletes are not.
    let bulk: Vec<&str> = run.bulk_changes().iter().map(|c| c.action).collect();
    assert_eq!(bulk, ["create", "create", "create", "create"]);
    assert_eq!(run.changes().len(), 5);
    // A narrowed run never retires.
    let keys = [("prod".to_owned(), Identity::new("search", "alone", 0))];
    let narrowed = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        true,
        &keys,
        true,
    );
    assert!(narrowed.items.iter().all(Item::writes));
    // Callers of a dropped macro: none in the workspace.
    let row = gone.row("retirable", &callers(gone, &run, &workspace));
    assert_eq!(row.get("callers").unwrap().to_compact(), "[]");
}

#[test]
fn a_file_that_breaks_a_constraint_or_a_definition_that_does_not_parse_plans_nothing() {
    let (workspace, owned) = open(fs_with(
        "[[macros]]\nname = \"m(1)\"\ndefinition = 'x'\ntenants = [\"prod\"]\n",
    ));
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    assert!(run.is_empty());
    assert_eq!(run.issues[0].code, "splunk_macro_name");
    let (workspace, owned) = open(fs_with(
        "[[macros]]\nname = \"m\"\ndefinition = 'index=x | where ('\ntenants = [\"prod\"]\n",
    ));
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    assert!(run.is_empty());
    assert_eq!(run.issues[0].code, "splunk_macro_definition");
}

#[test]
fn a_state_file_out_of_shape_is_refused() {
    let fs = fs_with(CHAIN);
    fs.write("/ws/.opentide/states/splunk-macros/prod.json", "{}");
    let (workspace, owned) = open(fs);
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    assert_eq!(run.issues.len(), 1, "{:?}", run.issues);
    assert!(run.of("prod").next().is_none());
}

#[test]
fn a_search_that_calls_a_failed_macro_through_another_is_held_back() {
    let (workspace, owned) = open(fs_with(CHAIN));
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    let query = "`outer(alice)` | stats count";
    assert_eq!(
        uses(&run.resolver, "prod", query),
        BTreeSet::from([
            Identity::new("search", "inner", 0),
            Identity::new("search", "outer", 1)
        ])
    );
    assert_eq!(run.holding("prod", query), None);
    run.hold("prod", &Identity::new("search", "inner", 0));
    assert_eq!(
        run.holding("prod", query),
        Some(Identity::new("search", "inner", 0))
    );
    assert_eq!(run.holding("es", query), None);
    assert_eq!(run.holding("prod", "index=x `alone`"), None);
    assert!(uses(&run.resolver, "nowhere", query).is_empty());
}

#[test]
fn a_placeholder_app_is_read_from_the_environment() {
    let env = env();
    assert_eq!(
        resolve_app("$SPLUNK_APP", &env),
        "SplunkEnterpriseSecuritySuite"
    );
    assert_eq!(resolve_app("$UNSET_APP", &env), "$UNSET_APP");
    assert_eq!(resolve_app(" search ", &env), "search");
    assert_eq!(resolve_app("", &env), "search");
    assert_eq!(resolve_app("$", &env), "$");
}

#[test]
fn a_create_the_snapshot_shows_taken_is_name_taken_and_a_recorded_one_reads_unchanged() {
    let fs = fs_with(CHAIN);
    let dir = "/ws/.opentide/catalogs/splunk/prod";
    fs.write(
        format!("{dir}/meta.json"),
        "{\n  \"taken\": \"2026-12-17T09:00:00Z\",\n  \"tenant\": \"prod\",\n  \"url\": \"https://prod.example:8089\"\n}\n",
    );
    let stanza = |name: &str, definition: &str, sharing: &str| {
        format!(
            "{{\"app\": \"search\", \"args\": [], \"definition\": \"{definition}\", \"description\": \"\", \"disabled\": false, \"errormsg\": \"\", \"iseval\": false, \"name\": \"{name}\", \"owner\": \"nobody\", \"removable\": true, \"sharing\": \"{sharing}\", \"stanza\": \"{name}\", \"validation\": \"\"}}"
        )
    };
    fs.write(
        format!("{dir}/macros.json"),
        format!(
            "{{\"macros\": [{}, {}, {}]}}",
            stanza("alone", "index=taken", "app"),
            stanza("inner", "index=main", "global"),
            stanza("caller", "`inner` x", "app"),
        ),
    );
    fs.write(
        "/ws/.opentide/states/splunk-macros/prod.json",
        "{\n  \"entries\": [\n    {\"app\": \"search\", \"arity\": 0, \"name\": \"inner\", \"owner\": \"nobody\", \"sharing\": \"global\"}\n  ],\n  \"schema\": \"splunk.macros.state::1.0\",\n  \"tenant\": \"prod\"\n}\n",
    );
    let (workspace, owned) = open(fs);
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    let taken = names_taken(&run, &workspace);
    assert_eq!(taken.len(), 1, "{taken:?}");
    assert_eq!(taken[0].code, "splunk_macro_name_taken");
    assert!(
        taken[0].message.contains("'alone' in app search"),
        "{}",
        taken[0].message
    );
    let rows = rows(&run, &workspace);
    let actions: Vec<(&str, &str)> = rows
        .iter()
        .filter(|row| row.get("tenant").and_then(Json::as_str) == Some("prod"))
        .map(|row| {
            (
                row.get("name").and_then(Json::as_str).unwrap(),
                row.get("action").and_then(Json::as_str).unwrap(),
            )
        })
        .collect();
    assert_eq!(
        actions,
        [
            ("alone", "create"),
            ("inner", "unchanged"),
            ("outer", "create")
        ]
    );
    assert!(has_snapshot(&workspace, "prod"));
    assert!(!has_snapshot(&workspace, "es"));
    // The snapshot's `caller` and the file's `outer` call `inner`: the
    // file's first, then the snapshot's.
    let inner = run.of("prod").nth(1).unwrap().clone();
    let found = callers(&inner, &run, &workspace);
    assert_eq!(
        found,
        [
            "macro 'outer(1)' (app search) of .opentide/configurations/platforms/splunk.toml",
            "macro 'caller' (app search, snapshot)",
        ]
    );
    run.retired("prod", &Identity::new("search", "caller", 0));
    assert_eq!(callers(&inner, &run, &workspace).len(), 1);
}

#[test]
fn removals_go_before_the_removed_macros_they_call() {
    let item = |name: &str| Item {
        tenant: "prod".into(),
        identity: Identity::new("search", name, 0),
        want: None,
        recorded: Some(StateEntry::new(
            &Identity::new("search", name, 0),
            wire::Sharing::App,
            None,
        )),
        from_record: false,
        elsewhere: false,
        holder: None,
        kept: None,
    };
    let mut snapshots = BTreeMap::new();
    snapshots.insert(
        ("prod".to_owned(), Identity::new("search", "b_caller", 0)),
        vec![("a_callee".to_owned(), 0)],
    );
    let ordered = order(
        vec![item("a_callee"), item("b_caller"), item("c")],
        &MacroWorkspace::default(),
        &snapshots,
    );
    let names: Vec<&str> = ordered.iter().map(|i| i.identity.name.as_str()).collect();
    assert_eq!(names, ["b_caller", "a_callee", "c"]);
}

#[test]
fn a_rule_narrowed_deploy_sends_nothing_for_an_unknown_rule_and_none_for_a_broken_file() {
    let (workspace, owned) = open(fs_with(CHAIN));
    let sent = macros_sent_with_rule(&workspace, &owned, &env(), "prod", "nope").unwrap();
    assert!(sent.is_empty());
    let (workspace, owned) = open(fs_with("[[macros]]\nname = 1\n"));
    assert_eq!(
        macros_sent_with_rule(&workspace, &owned, &env(), "prod", "nope"),
        None
    );
}

/// A Splunk rule deploying to every tenant, with *query*.
fn splunk_rule(query: &str) -> String {
    splunk_rule_on(query, "")
}

/// A Splunk rule with *query*, whose block also holds *tenants* (a
/// `    tenants: [..]\n` line, or nothing).
fn splunk_rule_on(query: &str, tenants: &str) -> String {
    format!(
        "name: Caller\n\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000099\n  schema: rule::1.0\n  version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\n\
         description: |\n  Calls a macro.\nstatus: STAGING\nseverity: High\n\n\
         configurations:\n  splunk:\n    enabled: true\n    name: Caller\n    status: STAGING\n{tenants}    query: '{query}'\n    scheduling:\n      schedule:\n        cron: \"0 * * * *\"\n"
    )
}

#[test]
fn a_caller_of_a_macro_that_left_the_file_is_found_through_the_recorded_identity() {
    let state = |sharing: &str, app: &str| {
        format!(
            "{{\n  \"entries\": [\n    {{\"app\": \"{app}\", \"arity\": 0, \"name\": \"gone\", \"owner\": \"nobody\", \"sharing\": \"{sharing}\"}}\n  ],\n  \"schema\": \"splunk.macros.state::1.0\",\n  \"tenant\": \"prod\"\n}}\n"
        )
    };
    let callers_of = |sharing: &str, app: &str, query: &str, macros: &str| {
        let fs = fs_with(macros);
        fs.create_dir("/ws/objects/rules");
        fs.write("/ws/objects/rules/caller.yaml", splunk_rule(query));
        fs.write(
            "/ws/.opentide/states/splunk-macros/prod.json",
            state(sharing, app),
        );
        let (workspace, owned) = open(fs);
        assert_eq!(workspace.index().rules().count(), 1);
        let run = plan_of(
            &workspace,
            &owned,
            &[StatusStrategy::Release],
            false,
            &[],
            true,
        );
        let gone = run
            .of("prod")
            .find(|item| item.identity.name == "gone")
            .unwrap()
            .clone();
        callers(&gone, &run, &workspace)
    };
    let rule = "rule 00000000-0000-4000-8003-000000000099 (Caller)";
    // A rule calling it directly, and through a macro of the file that calls it.
    let via = "[[macros]]\nname = \"via\"\ndefinition = '`gone` x'\ntenants = [\"prod\"]\n";
    assert_eq!(
        callers_of("app", "search", "`gone` | head 1", ""),
        [rule.to_owned()]
    );
    assert_eq!(
        callers_of("app", "search", "`via` | head 1", via),
        [
            "macro 'via' (app search) of .opentide/configurations/platforms/splunk.toml".to_owned(),
            rule.to_owned(),
        ]
    );
    // Shared in another app only, it is not what the rule's call reaches;
    // shared globally, it is.
    assert!(callers_of("app", "other", "`gone` | head 1", "").is_empty());
    assert_eq!(
        callers_of("global", "other", "`gone` | head 1", ""),
        [rule.to_owned()]
    );
    // Another arity is another macro.
    assert!(callers_of("app", "search", "`gone(1)` | head 1", "").is_empty());
}

/// The state of `search/gone` on `prod`, a macro the file never held.
const GONE_STATE: &str = "{\n  \"entries\": [\n    {\"app\": \"search\", \"arity\": 0, \"name\": \"gone\", \"owner\": \"nobody\", \"sharing\": \"app\"}\n  ],\n  \"schema\": \"splunk.macros.state::1.0\",\n  \"tenant\": \"prod\"\n}\n";

#[test]
fn a_rule_that_names_other_tenants_is_not_a_caller_on_this_one() {
    let callers_on_prod = |tenants: &str| {
        let fs = fs_with("");
        fs.create_dir("/ws/objects/rules");
        fs.write(
            "/ws/objects/rules/caller.yaml",
            splunk_rule_on("`gone` | head 1", tenants),
        );
        fs.write("/ws/.opentide/states/splunk-macros/prod.json", GONE_STATE);
        let (workspace, owned) = open(fs);
        assert_eq!(workspace.index().rules().count(), 1);
        let run = plan_of(
            &workspace,
            &owned,
            &[StatusStrategy::Release],
            false,
            &[],
            true,
        );
        let gone = run.of("prod").next().unwrap().clone();
        callers(&gone, &run, &workspace)
    };
    let rule = "rule 00000000-0000-4000-8003-000000000099 (Caller)";
    assert_eq!(callers_on_prod("    tenants: [prod, es]\n"), [rule]);
    assert_eq!(callers_on_prod("    tenants: []\n"), [rule]);
    assert!(callers_on_prod("    tenants: [es]\n").is_empty());
}

#[test]
fn a_narrowed_deploy_of_a_rule_sends_the_macros_its_query_calls() {
    let fs = fs_with(CHAIN);
    fs.create_dir("/ws/objects/rules");
    fs.write(
        "/ws/objects/rules/caller.yaml",
        splunk_rule("`outer(1)` | head 1"),
    );
    let (workspace, owned) = open(fs);
    assert_eq!(workspace.index().rules().count(), 1);
    let sent = macros_sent_with_rule(
        &workspace,
        &owned,
        &env(),
        "prod",
        "00000000-0000-4000-8003-000000000099",
    )
    .unwrap();
    assert_eq!(
        sent.into_iter().collect::<Vec<_>>(),
        [
            Identity::new("search", "inner", 0),
            Identity::new("search", "outer", 1),
        ]
    );
}

#[test]
fn macros_that_left_the_file_go_before_the_macros_their_snapshot_stanza_calls() {
    let fs = fs_with("");
    let dir = "/ws/.opentide/catalogs/splunk/prod";
    fs.write(
        format!("{dir}/meta.json"),
        "{\n  \"taken\": \"2026-12-17T09:00:00Z\",\n  \"tenant\": \"prod\",\n  \"url\": \"https://prod.example:8089\"\n}\n",
    );
    let stanza = |app: &str, name: &str, definition: &str| {
        format!(
            "{{\"app\": \"{app}\", \"args\": [], \"definition\": \"{definition}\", \"description\": \"\", \"disabled\": false, \"errormsg\": \"\", \"iseval\": false, \"name\": \"{name}\", \"owner\": \"nobody\", \"removable\": true, \"sharing\": \"app\", \"stanza\": \"{name}\", \"validation\": \"\"}}"
        )
    };
    fs.write(
        format!("{dir}/macros.json"),
        format!(
            "{{\"macros\": [{}, {}, {}]}}",
            stanza("search", "a_callee", "index=main"),
            stanza("search", "b_caller", "`a_callee` x"),
            // The same name in another app: not the recorded macro.
            stanza("other", "a_callee", "`b_caller` x"),
        ),
    );
    let entry = |name: &str| {
        format!(
            "{{\"app\": \"search\", \"arity\": 0, \"name\": \"{name}\", \"owner\": \"nobody\", \"sharing\": \"app\"}}"
        )
    };
    fs.write(
        "/ws/.opentide/states/splunk-macros/prod.json",
        format!(
            "{{\n  \"entries\": [{}, {}],\n  \"schema\": \"splunk.macros.state::1.0\",\n  \"tenant\": \"prod\"\n}}\n",
            entry("a_callee"),
            entry("b_caller"),
        ),
    );
    let (workspace, owned) = open(fs);
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        true,
    );
    // `b_caller` calls `a_callee`: it goes first, though its name sorts after.
    assert_eq!(
        ids(&run),
        [
            ("prod".to_owned(), "splunk_macro/search/b_caller".to_owned()),
            ("prod".to_owned(), "splunk_macro/search/a_callee".to_owned()),
        ]
    );
}

#[test]
fn the_rows_of_the_plan_are_replaced_by_the_macros_own_and_only_for_its_ids() {
    let (workspace, owned) = open(fs_with(CHAIN));
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    let plan_row = |platform: &str, uuid: &str| {
        Json::parse(&format!(r#"{{"platform":"{platform}","uuid":"{uuid}"}}"#)).unwrap()
    };
    let mut shown = vec![
        plan_row("splunk", "splunk_macro/search/inner"),
        plan_row("elastic", "splunk_macro/search/inner"),
        plan_row("splunk", "00000000-0000-4000-8003-000000000099"),
    ];
    replace_rows(&mut shown, &run, &workspace);
    let kept: Vec<String> = shown.iter().map(Json::to_compact).collect();
    let own: Vec<String> = rows(&run, &workspace)
        .iter()
        .map(Json::to_compact)
        .collect();
    assert_eq!(own.len(), 5);
    let mut want = vec![
        plan_row("elastic", "splunk_macro/search/inner").to_compact(),
        plan_row("splunk", "00000000-0000-4000-8003-000000000099").to_compact(),
    ];
    want.extend(own);
    assert_eq!(kept, want);
    // A run with no macro leaves the rows as they are.
    let mut untouched = vec![plan_row("splunk", "splunk_macro/search/inner")];
    replace_rows(&mut untouched, &Run::default(), &workspace);
    assert_eq!(untouched.len(), 1);
}

#[test]
fn a_run_for_another_platform_writes_no_macro() {
    let (workspace, owned) = open(fs_with(CHAIN));
    let env = env();
    let rules = IndexMap::new();
    let search = |platform: Option<&'static str>| {
        plan(&Search {
            workspace: &workspace,
            owned: &owned,
            runs: &[StatusStrategy::Release],
            platform,
            retire: false,
            selecting: false,
            keys: &[],
            rules: &rules,
            env: &env,
            ownership: crate::commands::deploy_send::Ownership::StateFile,
        })
    };
    assert!(search(Some("sentinel")).is_empty());
    assert_eq!(search(Some("splunk")).items.len(), 5);
}

/// A macro of the snapshot calls the one that left the file when it sees it:
/// a macro shared in its app only is seen from that app alone.
#[test]
fn a_snapshot_macro_of_another_app_does_not_call_an_app_shared_one() {
    let callers_of = |sharing: &str| {
        let fs = fs_with("");
        let dir = "/ws/.opentide/catalogs/splunk/prod";
        fs.write(
            format!("{dir}/meta.json"),
            "{\n  \"taken\": \"2026-12-17T09:00:00Z\",\n  \"tenant\": \"prod\",\n  \"url\": \"https://prod.example:8089\"\n}\n",
        );
        let stanza = |name: &str, app: &str| {
            format!(
                "{{\"app\": \"{app}\", \"args\": [], \"definition\": \"`gone` x\", \"description\": \"\", \"disabled\": false, \"errormsg\": \"\", \"iseval\": false, \"name\": \"{name}\", \"owner\": \"nobody\", \"removable\": true, \"sharing\": \"app\", \"stanza\": \"{name}\", \"validation\": \"\"}}"
            )
        };
        fs.write(
            format!("{dir}/macros.json"),
            format!(
                "{{\"macros\": [{}, {}]}}",
                stanza("near", "search"),
                stanza("far", "other")
            ),
        );
        fs.write(
            "/ws/.opentide/states/splunk-macros/prod.json",
            GONE_STATE.replace(
                "\"sharing\": \"app\"",
                &format!("\"sharing\": \"{sharing}\""),
            ),
        );
        let (workspace, owned) = open(fs);
        let run = plan_of(
            &workspace,
            &owned,
            &[StatusStrategy::Release],
            false,
            &[],
            true,
        );
        let gone = run
            .of("prod")
            .find(|item| item.identity.name == "gone")
            .unwrap()
            .clone();
        callers(&gone, &run, &workspace)
    };
    assert_eq!(callers_of("app"), ["macro 'near' (app search, snapshot)"]);
    assert_eq!(
        callers_of("global"),
        [
            "macro 'far' (app other, snapshot)",
            "macro 'near' (app search, snapshot)",
        ]
    );
}

/// A snapshot macro calls the one that left the file by its name and its
/// argument count: `gone(1)` is another macro, and so is `other`.
#[test]
fn a_snapshot_macro_calls_a_macro_by_its_name_and_argument_count() {
    let fs = fs_with("");
    let dir = "/ws/.opentide/catalogs/splunk/prod";
    fs.write(
        format!("{dir}/meta.json"),
        "{\n  \"taken\": \"2026-12-17T09:00:00Z\",\n  \"tenant\": \"prod\",\n  \"url\": \"https://prod.example:8089\"\n}\n",
    );
    let stanza = |name: &str, definition: &str| {
        format!(
            "{{\"app\": \"search\", \"args\": [], \"definition\": \"{definition}\", \"description\": \"\", \"disabled\": false, \"errormsg\": \"\", \"iseval\": false, \"name\": \"{name}\", \"owner\": \"nobody\", \"removable\": true, \"sharing\": \"app\", \"stanza\": \"{name}\", \"validation\": \"\"}}"
        )
    };
    fs.write(
        format!("{dir}/macros.json"),
        format!(
            "{{\"macros\": [{}, {}, {}]}}",
            stanza("same", "`gone` x"),
            stanza("one_argument", "`gone(1)` x"),
            stanza("other_name", "`other` x"),
        ),
    );
    fs.write("/ws/.opentide/states/splunk-macros/prod.json", GONE_STATE);
    let (workspace, owned) = open(fs);
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        true,
    );
    let gone = run
        .of("prod")
        .find(|item| item.identity.name == "gone")
        .unwrap();
    assert_eq!(
        callers(gone, &run, &workspace),
        ["macro 'same' (app search, snapshot)"]
    );
}

/// A macro that does not parse, `enabled` or not, under *name*.
fn broken(name: &str, enabled: bool) -> String {
    format!(
        "[[macros]]\nname = \"{name}\"\ndefinition = 'index=x | where ('\nenabled = {enabled}\ntenants = [\"prod\"]\n\n"
    )
}

/// Only an enabled entry's definition is checked.
#[test]
fn a_switched_off_macro_that_does_not_parse_stops_nothing() {
    let (workspace, owned) = open(fs_with(&format!("{}{CHAIN}", broken("off", false))));
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    assert!(run.issues.is_empty(), "{}", run.issues[0].message);
    assert_eq!(run.items.len(), 5);
}

/// What the tip defines cannot be told from a file with an issue: every
/// issue is named, and no identity is returned.
#[test]
fn a_broken_macros_file_gives_no_identities_and_says_why() {
    let (workspace, owned) = open(fs_with(&format!(
        "{}{}",
        broken("one", true),
        broken("two", true)
    )));
    let why = tip_identities(&workspace, &owned, &env()).unwrap_err();
    let named: Vec<&str> = why.split("; splunk_macro_definition: ").collect();
    assert_eq!(named.len(), 2, "{why}");
    assert!(named[0].starts_with("splunk_macro_definition: "), "{why}");
}

/// Text between backticks that is no call, and a backtick never closed,
/// call no macro.
#[test]
fn a_malformed_call_names_no_macro() {
    let (workspace, owned) = open(fs_with(CHAIN));
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        false,
    );
    assert_eq!(
        uses(&run.resolver, "prod", "`alone` | search `never closed"),
        BTreeSet::from([Identity::new("search", "alone", 0)])
    );
    let gone = Item {
        tenant: "prod".into(),
        identity: Identity::new("search", "gone", 0),
        want: None,
        recorded: None,
        from_record: false,
        elsewhere: false,
        holder: None,
        kept: None,
    };
    let on = run.resolver.tenant("prod").unwrap();
    let retired = |text: &str| calls_retired(&run.resolver, on, "search", text, &gone);
    assert!(retired("`gone`"));
    assert!(!retired("`gone"));
}

/// A rule reaches a macro that left the file through the validation of a
/// macro it calls; a rule whose Splunk block has no query calls nothing, and
/// the rules after it are still read.
#[test]
fn a_caller_through_a_validation_is_found_past_a_rule_with_no_query() {
    let fs = fs_with(
        "[[macros]]\nname = \"via\"\nargs = [\"u\"]\ndefinition = 'user=$u$'\nvalidation = '`gone` > 0'\nerrormsg = \"no\"\ntenants = [\"prod\"]\n",
    );
    fs.create_dir("/ws/objects/rules");
    let silent = splunk_rule("x")
        .replace("    query: 'x'\n", "")
        .replace("000000000099", "000000000001");
    assert!(!silent.contains("query:"));
    fs.write("/ws/objects/rules/a.yaml", silent);
    fs.write("/ws/objects/rules/b.yaml", splunk_rule("`via(alice)`"));
    fs.write("/ws/.opentide/states/splunk-macros/prod.json", GONE_STATE);
    let (workspace, owned) = open(fs);
    assert_eq!(workspace.index().rules().count(), 2);
    let run = plan_of(
        &workspace,
        &owned,
        &[StatusStrategy::Release],
        false,
        &[],
        true,
    );
    assert!(run.issues.is_empty(), "{}", run.issues[0].message);
    let gone = run
        .of("prod")
        .find(|item| item.identity.name == "gone")
        .unwrap()
        .clone();
    assert_eq!(
        callers(&gone, &run, &workspace),
        [
            "macro 'via(1)' (app search) of .opentide/configurations/platforms/splunk.toml",
            "rule 00000000-0000-4000-8003-000000000099 (Caller)",
        ]
    );
}

/// A state file that cannot be written says which macro to record by hand.
/// A link to a folder that does not exist reads as no state, and takes no
/// write, for root too.
#[cfg(unix)]
#[test]
fn a_state_that_cannot_be_written_says_to_record_it_by_hand() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let platforms = root.join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(platforms.join("splunk.toml"), splunk_toml("")).unwrap();
    let workspace = Workspace::open_os(Some(root.to_path_buf())).unwrap();
    let identity = Identity::new("search", "m", 0);
    let path = wire::state_path(workspace.root(), "prod");
    let folder = path.parent().unwrap();
    std::fs::create_dir_all(folder.parent().unwrap()).unwrap();
    std::os::unix::fs::symlink(root.join("nowhere"), folder).unwrap();
    let change = wire::StateChange::Record(StateEntry::new(&identity, wire::Sharing::App, None));
    let why = record(&workspace, "prod", &identity, &change).unwrap_err();
    assert!(
        why.starts_with(
            "deployment_state_write_failed: the Splunk macro state of tenant prod could not be \
             written ("
        ),
        "{why}"
    );
    assert!(
        why.ends_with(&format!(
            "); record the macro in {} by hand before the next deploy",
            path.display()
        )),
        "{why}"
    );
}
