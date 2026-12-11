//! Sysdig's macros and lists, deployed as workspace `falco::1.0` definitions
//! (falco-1.0, "Deploy to Sysdig", RFC 0029, #3457), against a stand-in
//! tenant that does what the live one was seen to do on 11 December 2026
//! (F10 to F16): an append needs a base, a second base is refused, a `PUT`
//! never checks `version` (and a name cannot change), a macro a rule names
//! cannot be deleted, `groups?name=` lists the base first. Each rule of the
//! spec is shown by the requests it sends and what it records.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use opentide_connectors::connector::TenantContext;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{
    self, BindingChange, Client, Content, DefinitionAction, DefinitionDeploy, DefinitionFinish,
    DefinitionOutcome, PolicyIndex, Retire,
};
use opentide_workspace::state::sysdig_definition::{DefinitionBinding, EntryKind, ReplacedEntry};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

const TOKEN: (&str, &str) = ("SYSDIG_SECURE_API_TOKEN", "sysdig-test-token-only");

/// A failure armed on the stand-in: method, path and query as sent, status
/// and body, and how many times.
struct Fault {
    method: &'static str,
    path: String,
    status: u16,
    body: &'static str,
    left: u32,
}

#[derive(Default)]
struct Held {
    /// Entries by (kind, id), as `GET` answers them.
    entries: BTreeMap<(String, i64), Value>,
    next_id: i64,
    faults: Vec<Fault>,
    /// Macros a rule names: a delete is refused.
    named_by_rule: Vec<String>,
    /// A console write that lands right after the next `PUT` of this id.
    race_after_put: Option<i64>,
}

/// The stand-in tenant.
#[derive(Clone, Default)]
struct Stand(Arc<Mutex<Held>>);

fn kind_of(path: &str) -> Option<&'static str> {
    if path.starts_with("/api/secure/falco/macros") {
        Some("macro")
    } else if path.starts_with("/api/secure/falco/lists") {
        Some("list")
    } else {
        None
    }
}

impl Stand {
    fn new() -> Self {
        let stand = Self::default();
        stand.0.lock().unwrap().next_id = 7000;
        stand
    }

    /// Holds an entry as the console made it (or Sysdig, for `origin`).
    #[expect(
        clippy::too_many_arguments,
        reason = "an entry's fields, each one a test sets"
    )]
    fn hold(
        &self,
        kind: &str,
        id: i64,
        name: &str,
        append: bool,
        content: Value,
        origin: &str,
        version: i64,
    ) -> &Self {
        let mut entry = json!({
            "id": id, "name": name, "append": append, "origin": origin,
            "version": version, "versionId": "", "filename": "falco_rules_local.yaml",
        });
        let key = if kind == "macro" {
            "condition"
        } else {
            "items"
        };
        entry[key] = content;
        self.0
            .lock()
            .unwrap()
            .entries
            .insert((kind.to_owned(), id), entry);
        self
    }

    fn fail(&self, method: &'static str, path: &str, status: u16, body: &'static str, left: u32) {
        self.0.lock().unwrap().faults.push(Fault {
            method,
            path: path.to_owned(),
            status,
            body,
            left,
        });
    }

    fn name_a_macro_in_a_rule(&self, name: &str) {
        self.0.lock().unwrap().named_by_rule.push(name.to_owned());
    }

    fn race_after_put(&self, id: i64) {
        self.0.lock().unwrap().race_after_put = Some(id);
    }

    /// The ids held of *kind*, ascending.
    fn ids(&self, kind: &str) -> Vec<i64> {
        self.0
            .lock()
            .unwrap()
            .entries
            .keys()
            .filter(|(held, _)| held == kind)
            .map(|(_, id)| *id)
            .collect()
    }

    fn entry(&self, kind: &str, id: i64) -> Option<Value> {
        self.0
            .lock()
            .unwrap()
            .entries
            .get(&(kind.to_owned(), id))
            .cloned()
    }
}

fn answer(status: u16, body: &Value) -> wiremock::ResponseTemplate {
    wiremock::ResponseTemplate::new(status).set_body_json(body)
}

fn refused(message: &str) -> wiremock::ResponseTemplate {
    answer(400, &json!({ "message": message }))
}

impl wiremock::Respond for Stand {
    #[expect(
        clippy::too_many_lines,
        reason = "the stand-in tenant's routes, one match"
    )]
    fn respond(&self, request: &wiremock::Request) -> wiremock::ResponseTemplate {
        let mut held = self.0.lock().unwrap();
        let verb = request.method.as_str();
        let path = request.url.path().to_owned();
        let full = match request.url.query() {
            Some(query) => format!("{path}?{query}"),
            None => path.clone(),
        };
        if let Some(fault) = held
            .faults
            .iter_mut()
            .find(|fault| fault.method == verb && fault.path == full && fault.left > 0)
        {
            fault.left -= 1;
            return wiremock::ResponseTemplate::new(fault.status).set_body_string(fault.body);
        }
        let Some(kind) = kind_of(&path) else {
            return answer(404, &json!({"message": "no route"}));
        };
        let body_key = if kind == "macro" {
            "condition"
        } else {
            "items"
        };
        let rest = path
            .trim_start_matches("/api/secure/falco/macros")
            .trim_start_matches("/api/secure/falco/lists")
            .trim_start_matches('/')
            .to_owned();
        if verb == "GET" && rest == "groups" {
            let name = request
                .url
                .query_pairs()
                .find(|(key, _)| key == "name")
                .map(|(_, value)| value.into_owned())
                .unwrap_or_default();
            let mut named: Vec<Value> = held
                .entries
                .iter()
                .filter(|((held, _), entry)| held == kind && entry["name"] == name.as_str())
                .map(|(_, entry)| entry.clone())
                .collect();
            // The base first, then the appends in id order.
            named.sort_by_key(|entry| entry["append"] == true);
            return answer(200, &Value::Array(named));
        }
        if verb == "POST" && rest.is_empty() {
            let sent: Value = request.body_json().unwrap();
            let name = sent["name"].as_str().unwrap().to_owned();
            let append = sent["append"] == true;
            let same_name = held
                .entries
                .iter()
                .filter(|((held, _), entry)| held == kind && entry["name"] == name.as_str());
            let (has_base, bases): (bool, usize) = same_name.fold((false, 0), |(_, n), (_, e)| {
                (true, n + usize::from(e["append"] == false))
            });
            let _ = has_base;
            if append && bases == 0 {
                return refused(&format!(
                    "could not find the parent {kind} for appended {kind}"
                ));
            }
            if !append && bases > 0 {
                return refused(&format!(
                    "{name} is already used in custom {kind}s without append flag"
                ));
            }
            let id = held.next_id;
            held.next_id += 1;
            let mut entry = sent;
            entry["id"] = id.into();
            entry["version"] = 1.into();
            entry["origin"] = "Secure UI".into();
            entry["versionId"] = "".into();
            entry["filename"] = "falco_rules_local.yaml".into();
            held.entries.insert((kind.to_owned(), id), entry.clone());
            return answer(200, &entry);
        }
        let Ok(id) = rest.parse::<i64>() else {
            return answer(404, &json!({"message": "no route"}));
        };
        let key = (kind.to_owned(), id);
        let Some(entry) = held.entries.get(&key).cloned() else {
            return answer(404, &json!({"message": "not found"}));
        };
        match verb {
            "GET" => answer(200, &entry),
            "PUT" => {
                let sent: Value = request.body_json().unwrap();
                // A name cannot change (F15); the version is never checked
                // (F13), and rises with each write.
                if sent["name"] != entry["name"] {
                    return refused("could not find the parent macro for appended macro");
                }
                let mut taken = sent;
                taken["version"] = (entry["version"].as_i64().unwrap() + 1).into();
                taken["origin"] = entry["origin"].clone();
                held.entries.insert(key.clone(), taken.clone());
                if held.race_after_put == Some(id) {
                    held.race_after_put = None;
                    let mut console = taken.clone();
                    console["version"] = (taken["version"].as_i64().unwrap() + 1).into();
                    console[body_key] = if kind == "macro" {
                        json!({"condition": "proc.name = console"})
                    } else {
                        json!({"items": ["console"]})
                    };
                    held.entries.insert(key, console);
                }
                answer(200, &taken)
            }
            "DELETE" => {
                let name = entry["name"].as_str().unwrap().to_owned();
                if kind == "macro" && held.named_by_rule.contains(&name) {
                    return refused(&format!("Undefined macro '{name}' used in filter"));
                }
                // Deleting a list base deletes its appends (F16).
                held.entries.remove(&key);
                if kind == "list" && entry["append"] == false {
                    held.entries.retain(|(held, _), other| {
                        !(held == "list" && other["name"] == name.as_str())
                    });
                }
                wiremock::ResponseTemplate::new(204)
            }
            _ => answer(405, &json!({"message": "method"})),
        }
    }
}

/// *run* against *stand*, served, and the requests sent as `METHOD path?query`.
fn with_tenant<T>(stand: &Stand, run: impl FnOnce(&Client<'_>) -> T) -> (T, Vec<String>) {
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    rt.block_on(
        wiremock::Mock::given(wiremock::matchers::any())
            .respond_with(stand.clone())
            .mount(&server),
    );
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n",
        server.uri()
    ))
    .unwrap();
    let tenant = opentide_connectors::Tenant::from_setup(
        "sysdig",
        "staging",
        &setup,
        &env,
        opentide_connectors::credentials::Mode::Required,
        &sysdig::http_defaults(),
    )
    .unwrap();
    let http =
        opentide_connectors::HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let policies = PolicyIndex::default();
    let client = Client::new(cx, &policies);
    let result = run(&client);
    let requests = rt
        .block_on(server.received_requests())
        .unwrap()
        .iter()
        .map(|request| match request.url.query() {
            Some(query) => format!("{} {}?{query}", request.method, request.url.path()),
            None => format!("{} {}", request.method, request.url.path()),
        })
        .collect();
    (result, requests)
}

fn apply(stand: &Stand, def: &DefinitionDeploy) -> (DefinitionOutcome, Vec<String>) {
    with_tenant(stand, |client| {
        block_on(async { client.apply_definition(def).await })
            .unwrap()
            .unwrap()
    })
}

fn finish(stand: &Stand, finish: &DefinitionFinish) -> (DefinitionOutcome, Vec<String>) {
    with_tenant(stand, |client| {
        block_on(async { client.finish_definition(finish).await })
            .unwrap()
            .unwrap()
    })
}

fn list(name: &str, items: &[&str]) -> DefinitionDeploy {
    DefinitionDeploy::new(
        name,
        false,
        Content::Items(items.iter().map(|item| (*item).to_owned()).collect()),
    )
}

fn macro_of(name: &str, append: bool, condition: &str) -> DefinitionDeploy {
    DefinitionDeploy::new(name, append, Content::Condition(condition.to_owned()))
}

fn bound_list(id: &str, name: &str, version: Option<u64>) -> DefinitionBinding {
    DefinitionBinding::new(id, name, EntryKind::List, false).with_version(version)
}

fn failure_code(outcome: &DefinitionOutcome) -> &'static str {
    outcome
        .failure
        .as_ref()
        .map(|failure| failure.code)
        .unwrap()
}

fn warning_events(outcome: &DefinitionOutcome) -> Vec<&'static str> {
    outcome
        .warnings
        .iter()
        .map(|warning| warning.event)
        .collect()
}

const GROUPS_RUNNERS: &str = "GET /api/secure/falco/lists/groups?name=ci_runners";

#[test]
fn a_base_is_created_after_a_name_check_and_its_id_and_version_are_recorded() {
    let stand = Stand::new();
    let (outcome, sent) = apply(
        &stand,
        &list("ci_runners", &["gitlab-runner", "buildkite-agent"]),
    );
    assert_eq!(sent, [GROUPS_RUNNERS, "POST /api/secure/falco/lists"]);
    assert_eq!(outcome.action, Some(DefinitionAction::Create));
    assert_eq!(
        outcome.state,
        BindingChange::Record(bound_list("7000", "ci_runners", Some(1)))
    );
    assert_eq!(outcome.failure, None);
    // The create body is the spec's (falco-list-1.0.create.api.json).
    assert_eq!(
        stand.entry("list", 7000).unwrap()["items"],
        json!({"items": ["gitlab-runner", "buildkite-agent"]})
    );
}

#[test]
fn a_second_base_of_a_name_is_refused_before_any_write_even_sysdigs() {
    for origin in ["Secure UI", "Sysdig"] {
        let stand = Stand::new();
        stand.hold(
            "list",
            11,
            "ci_runners",
            false,
            json!({"items": ["x"]}),
            origin,
            1,
        );
        let (outcome, sent) = apply(&stand, &list("ci_runners", &["a"]));
        assert_eq!(sent, [GROUPS_RUNNERS], "{origin}");
        assert_eq!(failure_code(&outcome), sysdig::FALCO_NAME_TAKEN);
        assert_eq!(outcome.state, BindingChange::Keep);
        assert_eq!(stand.ids("list"), [11]);
    }
}

#[test]
fn an_append_needs_a_base_on_the_tenant_or_earlier_in_the_run() {
    let stand = Stand::new();
    let hook = macro_of("user_hook", true, "or proc.name = ci");
    let (outcome, sent) = apply(&stand, &hook);
    assert_eq!(sent, ["GET /api/secure/falco/macros/groups?name=user_hook"]);
    assert_eq!(failure_code(&outcome), sysdig::FALCO_BASE_MISSING);
    // A base the run creates first counts, and the tenant's own refusal
    // (`could not find the parent`) maps to the same code.
    let (outcome, sent) = apply(&stand, &hook.clone().with_base_in_run(true));
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/macros/groups?name=user_hook",
            "POST /api/secure/falco/macros"
        ]
    );
    assert_eq!(failure_code(&outcome), sysdig::FALCO_BASE_MISSING);
    assert_eq!(stand.ids("macro"), Vec::<i64>::new());
    // With the base on the tenant, even Sysdig's, the append is created.
    stand.hold(
        "macro",
        5,
        "user_hook",
        false,
        json!({"condition": "(never_true)"}),
        "Sysdig",
        4,
    );
    let (outcome, _) = apply(&stand, &hook);
    assert_eq!(outcome.action, Some(DefinitionAction::Create));
    assert_eq!(
        outcome.state,
        BindingChange::Record(
            DefinitionBinding::new("7000", "user_hook", EntryKind::Macro, true)
                .with_version(Some(1))
        )
    );
}

#[test]
fn an_unchanged_entry_is_sent_no_write_and_its_version_is_recorded() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["a", "b"]}),
        "Secure UI",
        4,
    );
    let (outcome, sent) = apply(
        &stand,
        &list("ci_runners", &["a", "b"]).with_recorded(Some(bound_list(
            "7311",
            "ci_runners",
            None,
        ))),
    );
    assert_eq!(sent, ["GET /api/secure/falco/lists/7311"]);
    assert_eq!(outcome.action, Some(DefinitionAction::Unchanged));
    assert_eq!(
        outcome.state,
        BindingChange::Record(bound_list("7311", "ci_runners", Some(4)))
    );
    // Items are compared in order: the same items reversed are an update.
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["b", "a"]).with_recorded(Some(bound_list(
            "7311",
            "ci_runners",
            Some(4),
        ))),
    );
    assert_eq!(outcome.action, Some(DefinitionAction::Update));
}

#[test]
fn a_macros_trailing_white_space_is_not_a_change() {
    let stand = Stand::new();
    stand.hold(
        "macro",
        9,
        "m",
        false,
        json!({"condition": "proc.name = sh  \n"}),
        "Secure UI",
        2,
    );
    let bound = DefinitionBinding::new("9", "m", EntryKind::Macro, false).with_version(Some(2));
    let (outcome, sent) = apply(
        &stand,
        &macro_of("m", false, "proc.name = sh").with_recorded(Some(bound)),
    );
    assert_eq!(sent, ["GET /api/secure/falco/macros/9"]);
    assert_eq!(outcome.action, Some(DefinitionAction::Unchanged));
    assert_eq!(outcome.state, BindingChange::Keep);
}

#[test]
fn an_update_reads_the_entry_writes_it_with_the_version_read_and_reads_it_back() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["old"]}),
        "Secure UI",
        2,
    );
    let (outcome, sent) =
        apply(
            &stand,
            &list("ci_runners", &["gitlab-runner", "buildkite-agent"])
                .with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
        );
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/lists/7311",
            "PUT /api/secure/falco/lists/7311",
            "GET /api/secure/falco/lists/7311"
        ]
    );
    assert_eq!(outcome.action, Some(DefinitionAction::Update));
    assert!(outcome.warnings.is_empty());
    assert_eq!(
        outcome.state,
        BindingChange::Record(bound_list("7311", "ci_runners", Some(3)))
    );
    assert_eq!(outcome.landed, ["list 7311 updated"]);
}

#[test]
fn a_version_above_the_bindings_is_a_warning_and_the_entry_is_overwritten() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["console"]}),
        "Secure UI",
        5,
    );
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
    );
    assert_eq!(warning_events(&outcome), [sysdig::FALCO_CHANGED]);
    assert_eq!(outcome.action, Some(DefinitionAction::Update));
    assert_eq!(
        stand.entry("list", 7311).unwrap()["items"],
        json!({"items": ["a"]})
    );
    // A binding with no version (an adopted entry) gives no warning.
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["console"]}),
        "Secure UI",
        5,
    );
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", None))),
    );
    assert!(outcome.warnings.is_empty());
}

#[test]
fn a_write_right_after_the_put_is_overwritten_and_the_binding_is_left() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["old"]}),
        "Secure UI",
        2,
    );
    stand.race_after_put(7311);
    let (outcome, sent) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
    );
    assert_eq!(sent.len(), 3);
    assert_eq!(failure_code(&outcome), sysdig::FALCO_OVERWRITTEN);
    assert_eq!(outcome.state, BindingChange::Keep);
}

#[test]
fn a_lost_entry_is_created_again_with_a_warning() {
    let stand = Stand::new();
    let (outcome, sent) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
    );
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/lists/7311",
            GROUPS_RUNNERS,
            "POST /api/secure/falco/lists"
        ]
    );
    assert_eq!(warning_events(&outcome), [sysdig::FALCO_RECREATED]);
    assert_eq!(
        outcome.state,
        BindingChange::Record(bound_list("7000", "ci_runners", Some(1)))
    );
}

#[test]
fn an_entry_sysdig_manages_is_never_written() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["a"]}),
        "Sysdig",
        2,
    );
    let (outcome, sent) = apply(
        &stand,
        &list("ci_runners", &["b"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
    );
    assert_eq!(sent, ["GET /api/secure/falco/lists/7311"]);
    assert_eq!(failure_code(&outcome), sysdig::FALCO_MANAGED);
    // A managed entry is not deleted either: a hand-written binding to one
    // is refused on the next apply, and an append to it is allowed (above).
}

#[test]
fn an_adopted_entry_that_is_not_the_definitions_is_refused() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "other_name",
        false,
        json!({"items": ["a"]}),
        "Secure UI",
        2,
    );
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", None))),
    );
    assert_eq!(failure_code(&outcome), sysdig::FALCO_FAILED);
}

#[test]
fn a_create_that_got_a_server_error_is_never_sent_again() {
    let stand = Stand::new();
    stand.fail("POST", "/api/secure/falco/macros", 503, "{}", 5);
    let (outcome, sent) = apply(&stand, &macro_of("m", false, "proc.name = sh"));
    assert_eq!(failure_code(&outcome), sysdig::CREATE_UNCONFIRMED);
    assert_eq!(
        sent.iter().filter(|line| line.starts_with("POST")).count(),
        1,
        "{sent:?}"
    );
    assert_eq!(outcome.state, BindingChange::Keep);
}

#[test]
fn any_other_refusal_is_a_failed_definition_with_sysdigs_message() {
    let stand = Stand::new();
    stand.fail(
        "POST",
        "/api/secure/falco/macros",
        400,
        r#"{"message":"syntax error near 'and'"}"#,
        1,
    );
    let (outcome, _) = apply(&stand, &macro_of("m", false, "and"));
    assert_eq!(failure_code(&outcome), sysdig::FALCO_FAILED);
    assert!(
        outcome
            .failure
            .unwrap()
            .message
            .contains("syntax error near 'and'")
    );
}

#[test]
fn a_rename_creates_the_new_entry_and_records_the_old_one_as_replaced() {
    let stand = Stand::new();
    stand.hold(
        "list",
        5004,
        "ci_images",
        false,
        json!({"items": ["a"]}),
        "Secure UI",
        1,
    );
    let (outcome, sent) = apply(
        &stand,
        &list("ci_runner_images", &["a"]).with_recorded(Some(bound_list(
            "5004",
            "ci_images",
            Some(1),
        ))),
    );
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/lists/5004",
            "GET /api/secure/falco/lists/groups?name=ci_runner_images",
            "POST /api/secure/falco/lists"
        ]
    );
    assert_eq!(outcome.action, Some(DefinitionAction::Replace));
    let new = bound_list("7000", "ci_runner_images", Some(1)).replacing(Some(ReplacedEntry::new(
        "5004",
        "ci_images",
        EntryKind::List,
    )));
    assert_eq!(outcome.state, BindingChange::Record(new.clone()));
    // The old base stays until a run retires definitions.
    let (done, sent) = finish(
        &stand,
        &DefinitionFinish::new(Some(new.clone()), false).with_replaced_append(Some(false)),
    );
    assert_eq!(sent, Vec::<String>::new());
    assert_eq!(done.action, Some(DefinitionAction::Retirable));
    assert_eq!(warning_events(&done), [sysdig::FALCO_RETIRABLE]);
    assert_eq!(done.state, BindingChange::Keep);
    assert_eq!(stand.ids("list"), [5004, 7000]);
    // ...and an old append is deleted at once, the binding losing `replaces`.
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "hook",
        false,
        json!({"condition": "(never_true)"}),
        "Sysdig",
        1,
    );
    stand.hold(
        "macro",
        6,
        "hook",
        true,
        json!({"condition": "or a"}),
        "Secure UI",
        1,
    );
    let old = DefinitionBinding::new("7001", "hook", EntryKind::Macro, true)
        .with_version(Some(1))
        .replacing(Some(ReplacedEntry::new("6", "hook", EntryKind::Macro)));
    let (done, sent) = finish(
        &stand,
        &DefinitionFinish::new(Some(old.clone()), false).with_replaced_append(Some(true)),
    );
    assert_eq!(sent, ["DELETE /api/secure/falco/macros/6"]);
    assert_eq!(done.action, Some(DefinitionAction::Delete));
    assert_eq!(done.state, BindingChange::Record(old.replacing(None)));
}

#[test]
fn a_pending_replacement_reads_the_old_entry_to_know_whether_it_appends() {
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "hook",
        false,
        json!({"condition": "(never_true)"}),
        "Sysdig",
        1,
    );
    stand.hold(
        "macro",
        6,
        "hook",
        true,
        json!({"condition": "or a"}),
        "Secure UI",
        1,
    );
    let binding = DefinitionBinding::new("7001", "hook2", EntryKind::Macro, true)
        .with_version(Some(1))
        .replacing(Some(ReplacedEntry::new("6", "hook", EntryKind::Macro)));
    let (done, sent) = finish(&stand, &DefinitionFinish::new(Some(binding.clone()), false));
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/macros/6",
            "DELETE /api/secure/falco/macros/6"
        ]
    );
    assert_eq!(
        done.state,
        BindingChange::Record(binding.clone().replacing(None))
    );
    // An old entry that is already gone finishes the replacement too.
    let (done, sent) = finish(&stand, &DefinitionFinish::new(Some(binding.clone()), false));
    assert_eq!(sent, ["GET /api/secure/falco/macros/6"]);
    assert_eq!(done.state, BindingChange::Record(binding.replacing(None)));
}

#[test]
fn an_append_is_deleted_with_its_object_and_its_binding_forgotten() {
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "hook",
        false,
        json!({"condition": "(never_true)"}),
        "Sysdig",
        1,
    );
    stand.hold(
        "macro",
        6,
        "hook",
        true,
        json!({"condition": "or a"}),
        "Secure UI",
        1,
    );
    let bound = DefinitionBinding::new("6", "hook", EntryKind::Macro, true).with_version(Some(1));
    let (done, sent) = finish(&stand, &DefinitionFinish::new(Some(bound.clone()), true));
    assert_eq!(sent, ["DELETE /api/secure/falco/macros/6"]);
    assert_eq!(done.action, Some(DefinitionAction::Delete));
    assert_eq!(done.state, BindingChange::Forget);
    assert_eq!(stand.ids("macro"), [5]);
    // A delete the tenant already did is a success.
    let (done, _) = finish(&stand, &DefinitionFinish::new(Some(bound), true));
    assert_eq!(done.failure, None);
    assert_eq!(done.state, BindingChange::Forget);
}

#[test]
fn a_definition_with_no_binding_has_nothing_to_delete() {
    let stand = Stand::new();
    let (done, sent) = finish(&stand, &DefinitionFinish::new(None, true));
    assert_eq!(sent, Vec::<String>::new());
    assert_eq!(warning_events(&done), ["external_id_missing"]);
    assert_eq!(done.action, None);
}

#[test]
fn a_base_is_only_reported_retirable_unless_the_run_retires_definitions() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["a"]}),
        "Secure UI",
        1,
    );
    let bound = bound_list("7311", "ci_runners", Some(1));
    let (done, sent) = finish(&stand, &DefinitionFinish::new(Some(bound), true));
    assert_eq!(sent, Vec::<String>::new());
    assert_eq!(done.action, Some(DefinitionAction::Retirable));
    assert_eq!(warning_events(&done), [sysdig::FALCO_RETIRABLE]);
    assert_eq!(done.state, BindingChange::Keep);
    assert_eq!(stand.ids("list"), [7311]);
}

#[test]
fn a_base_is_retired_after_a_live_read_that_finds_no_foreign_append() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["a"]}),
        "Secure UI",
        1,
    );
    let bound = bound_list("7311", "ci_runners", Some(1));
    let retire =
        DefinitionFinish::new(Some(bound.clone()), true).with_retire(Some(Retire::default()));
    let (done, sent) = finish(&stand, &retire);
    assert_eq!(
        sent,
        [GROUPS_RUNNERS, "DELETE /api/secure/falco/lists/7311"]
    );
    assert_eq!(done.action, Some(DefinitionAction::Retire));
    assert_eq!(done.state, BindingChange::Forget);
    assert_eq!(stand.ids("list"), Vec::<i64>::new());
}

#[test]
fn a_base_something_names_or_someone_appended_to_is_not_retired() {
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["a"]}),
        "Secure UI",
        1,
    );
    stand.hold(
        "list",
        7312,
        "ci_runners",
        true,
        json!({"items": ["b"]}),
        "Secure UI",
        1,
    );
    let bound = bound_list("7311", "ci_runners", Some(1));
    // A foreign append, found by the live read.
    let (done, sent) = finish(
        &stand,
        &DefinitionFinish::new(Some(bound.clone()), true).with_retire(Some(Retire::default())),
    );
    assert_eq!(sent, [GROUPS_RUNNERS]);
    assert_eq!(failure_code(&done), sysdig::FALCO_IN_USE);
    assert_eq!(done.state, BindingChange::Keep);
    assert!(done.failure.unwrap().message.contains("7312"));
    // A referrer the run found: refused before any request but the read.
    let stand = Stand::new();
    stand.hold(
        "list",
        7311,
        "ci_runners",
        false,
        json!({"items": ["a"]}),
        "Secure UI",
        1,
    );
    let (done, _) = finish(
        &stand,
        &DefinitionFinish::new(Some(bound), true)
            .with_retire(Some(Retire::new(vec!["rule 'Shell'".to_owned()]))),
    );
    assert_eq!(failure_code(&done), sysdig::FALCO_IN_USE);
    assert_eq!(stand.ids("list"), [7311]);
}

#[test]
fn a_delete_a_rule_blocks_is_in_use_and_keeps_the_binding_to_be_retried() {
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "hook",
        false,
        json!({"condition": "(never_true)"}),
        "Sysdig",
        1,
    );
    stand.hold(
        "macro",
        6,
        "hook",
        true,
        json!({"condition": "or a"}),
        "Secure UI",
        1,
    );
    stand.name_a_macro_in_a_rule("hook");
    let bound = DefinitionBinding::new("6", "hook", EntryKind::Macro, true).with_version(Some(1));
    let (done, sent) = finish(&stand, &DefinitionFinish::new(Some(bound), true));
    assert_eq!(sent, ["DELETE /api/secure/falco/macros/6"]);
    assert_eq!(failure_code(&done), sysdig::FALCO_IN_USE);
    assert_eq!(done.state, BindingChange::Keep);
    assert_eq!(stand.ids("macro"), [5, 6]);
}
