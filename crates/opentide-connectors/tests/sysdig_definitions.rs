//! Sysdig's macros and lists, deployed from the `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`
//! (sysdig-falco 1.0, "Deploy to Sysdig", RFC 0029, #3457), against a stand-in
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
    DefinitionOutcome, FalcoStaging, PolicyIndex, Retire,
};
use opentide_workspace::sysdig_falco::{Key, Kind, StateEntry};
use serde_json::{Value, json};
use tokio_util::sync::CancellationToken;

/// A tenant address nothing listens on: binding port 1 takes root.
const CLOSED: &str = "http://127.0.0.1:1";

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
    /// The next `GET` of this id answers `500` (the read-back after a `PUT`).
    fail_get_of: Option<i64>,
    /// A `PUT` of this id arms [`fail_get_of`](Self::fail_get_of).
    fail_get_after_put: Option<i64>,
    /// The version a `PUT` answers (the entry itself is at the next one).
    put_answer_version: Option<i64>,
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

    fn fail_the_get_after_put(&self, id: i64) {
        self.0.lock().unwrap().fail_get_after_put = Some(id);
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
            "GET" if held.fail_get_of == Some(id) => {
                held.fail_get_of = None;
                answer(500, &json!({"message": "down"}))
            }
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
                if held.fail_get_after_put == Some(id) {
                    held.fail_get_of = Some(id);
                }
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
                let mut said = taken;
                if let Some(version) = held.put_answer_version {
                    said["version"] = version.into();
                }
                answer(200, &said)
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

fn recorded(kind: Kind, name: &str, append: bool, id: &str, version: Option<u64>) -> StateEntry {
    let key = Key {
        kind,
        name: name.to_owned(),
        append,
    };
    StateEntry::new(&key, id, version)
}

fn bound_list(id: &str, name: &str, version: Option<u64>) -> StateEntry {
    recorded(Kind::List, name, false, id, version)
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

/// Only a base takes a name: an append of the name left on the tenant (its
/// base gone) does not stop a new base, which is created.
#[test]
fn an_append_left_on_the_tenant_does_not_take_the_name_from_a_base() {
    let stand = Stand::new();
    stand.hold(
        "macro",
        12,
        "user_hook",
        true,
        json!({"condition": "or proc.name = ci"}),
        "Secure UI",
        1,
    );
    let (outcome, sent) = apply(&stand, &macro_of("user_hook", false, "(never_true)"));
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/macros/groups?name=user_hook",
            "POST /api/secure/falco/macros"
        ]
    );
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(DefinitionAction::Create));
    assert_eq!(
        outcome.state,
        BindingChange::Record(recorded(Kind::Macro, "user_hook", false, "7000", Some(1)))
    );
    assert_eq!(stand.ids("macro"), [12, 7000]);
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
        BindingChange::Record(recorded(Kind::Macro, "user_hook", true, "7000", Some(1)))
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
    let bound = recorded(Kind::Macro, "m", false, "9", Some(2));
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
    // A binding with no version (a hand-written binding) gives no warning.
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
fn a_hand_written_binding_that_is_not_the_definitions_is_refused() {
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
    let bound = recorded(Kind::Macro, "hook", true, "6", Some(1));
    let (done, sent) = finish(&stand, &DefinitionFinish::new(bound.clone()));
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/macros/6",
            "DELETE /api/secure/falco/macros/6"
        ]
    );
    assert_eq!(done.action, Some(DefinitionAction::Delete));
    assert_eq!(done.state, BindingChange::Forget);
    assert_eq!(stand.ids("macro"), [5]);
    // A delete the tenant already did is a success.
    let (done, _) = finish(&stand, &DefinitionFinish::new(bound));
    assert_eq!(done.failure, None);
    assert_eq!(done.state, BindingChange::Forget);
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
    let (done, sent) = finish(&stand, &DefinitionFinish::new(bound));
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
    let retire = DefinitionFinish::new(bound.clone()).with_retire(Some(Retire::default()));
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
        &DefinitionFinish::new(bound.clone()).with_retire(Some(Retire::default())),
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
        &DefinitionFinish::new(bound)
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
    let bound = recorded(Kind::Macro, "hook", true, "6", Some(1));
    let (done, sent) = finish(&stand, &DefinitionFinish::new(bound));
    assert_eq!(
        sent,
        [
            "GET /api/secure/falco/macros/6",
            "DELETE /api/secure/falco/macros/6"
        ]
    );
    assert_eq!(failure_code(&done), sysdig::FALCO_IN_USE);
    assert_eq!(done.state, BindingChange::Keep);
    assert_eq!(stand.ids("macro"), [5, 6]);
}

#[test]
fn the_appends_the_state_file_records_go_with_the_base_and_are_no_one_elses() {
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
    stand.hold(
        "list",
        7313,
        "ci_runners",
        true,
        json!({"items": ["c"]}),
        "Secure UI",
        1,
    );
    let base = bound_list("7311", "ci_runners", Some(1));
    // Ours: 7312 is recorded; 7313 is someone else's, so it blocks.
    let retire = Retire::default().with_own_appends(vec!["7312".to_owned()]);
    let (done, _) = finish(
        &stand,
        &DefinitionFinish::new(base.clone()).with_retire(Some(retire)),
    );
    assert_eq!(failure_code(&done), sysdig::FALCO_IN_USE);
    let message = done.failure.unwrap().message;
    assert!(
        message.contains("7313") && !message.contains("7312"),
        "{message}"
    );
    // With no one else's append, the base goes, and its appends with it (F16).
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
    let retire = Retire::default().with_own_appends(vec!["7312".to_owned()]);
    let (done, _) = finish(
        &stand,
        &DefinitionFinish::new(base).with_retire(Some(retire)),
    );
    assert_eq!(done.action, Some(DefinitionAction::Retire));
    assert!(stand.ids("list").is_empty());
}

#[test]
fn an_action_names_itself_as_its_row_does() {
    use opentide_connectors::sysdig::DefinitionAction as A;
    for (action, name) in [
        (A::Create, "create"),
        (A::Update, "update"),
        (A::Unchanged, "unchanged"),
        (A::Delete, "delete"),
        (A::Retirable, "retirable"),
        (A::Retire, "retire"),
    ] {
        assert_eq!(action.as_str(), name);
    }
}

/// Applies a new macro to a tenant that answers the name lookup, then either
/// drops the connection after reading the create (`drop_create`) or stops
/// listening, so the create never leaves.
fn apply_to_a_tenant_that_goes_away(
    drop_create: bool,
) -> (
    Result<DefinitionOutcome, opentide_connectors::ConnectorError>,
    Vec<String>,
) {
    use std::io::{BufRead, BufReader, Read, Write};
    let (listener, _held) = held_port::listener();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let served = std::thread::spawn(move || {
        let mut seen = Vec::new();
        let mut listener = Some(listener);
        while let Some(open) = listener.as_ref() {
            let Ok((mut stream, _)) = open.accept() else {
                break;
            };
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            let mut length = 0;
            loop {
                let mut header = String::new();
                reader.read_line(&mut header).unwrap();
                if header.trim().is_empty() {
                    break;
                }
                if let Some(value) = header.to_ascii_lowercase().strip_prefix("content-length:") {
                    length = value.trim().parse().unwrap();
                }
            }
            let mut body = vec![0; length];
            reader.read_exact(&mut body).unwrap();
            let request = line
                .split_whitespace()
                .take(2)
                .collect::<Vec<_>>()
                .join(" ");
            seen.push(request.clone());
            if request.starts_with("POST") {
                drop(stream);
                break;
            }
            if !drop_create {
                // The listener closes before this answer, so the create that
                // follows it is always refused. Closed any later, the
                // create's connection can land in the backlog first and be
                // reset instead, which may have carried the request.
                listener = None;
            }
            stream
                .write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 2\r\nConnection: close\r\n\r\n[]",
                )
                .unwrap();
        }
        seen
    });
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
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
    let outcome = block_on(async {
        client
            .apply_definition(&macro_of("m", false, "proc.name = sh"))
            .await
    })
    .unwrap();
    (outcome, served.join().unwrap())
}

#[test]
fn a_create_whose_connection_drops_after_sending_is_unconfirmed_and_sent_once() {
    let (outcome, seen) = apply_to_a_tenant_that_goes_away(true);
    assert_eq!(failure_code(&outcome.unwrap()), sysdig::CREATE_UNCONFIRMED);
    assert_eq!(
        seen.iter().filter(|line| line.starts_with("POST")).count(),
        1,
        "{seen:?}"
    );
}

#[test]
fn a_create_that_never_left_is_not_unconfirmed() {
    let (outcome, _) = apply_to_a_tenant_that_goes_away(false);
    assert!(
        matches!(
            outcome,
            Err(opentide_connectors::ConnectorError::Unreachable { .. })
        ),
        "{outcome:?}"
    );
}

/// A tenant that answers each request with the next of `replies`, then
/// stops listening; what it was asked.
fn apply_with_replies(
    replies: Vec<String>,
    def: &DefinitionDeploy,
) -> (
    Result<DefinitionOutcome, opentide_connectors::ConnectorError>,
    Vec<String>,
) {
    use std::io::{BufRead, BufReader, Read, Write};
    let (listener, _held) = held_port::listener();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let served = std::thread::spawn(move || {
        let mut seen = Vec::new();
        for reply in replies {
            let (mut stream, _) = listener.accept().unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut line = String::new();
            reader.read_line(&mut line).unwrap();
            let mut length = 0;
            loop {
                let mut header = String::new();
                reader.read_line(&mut header).unwrap();
                if header.trim().is_empty() {
                    break;
                }
                if let Some(value) = header.to_ascii_lowercase().strip_prefix("content-length:") {
                    length = value.trim().parse().unwrap();
                }
            }
            let mut body = vec![0; length];
            reader.read_exact(&mut body).unwrap();
            seen.push(
                line.split_whitespace()
                    .take(2)
                    .collect::<Vec<_>>()
                    .join(" "),
            );
            let answer = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{reply}",
                reply.len()
            );
            stream.write_all(answer.as_bytes()).unwrap();
        }
        seen
    });
    let result = apply_at(&url, def);
    (result, served.join().unwrap())
}

/// Applies `def` to the tenant at `url`.
fn apply_at(
    url: &str,
    def: &DefinitionDeploy,
) -> Result<DefinitionOutcome, opentide_connectors::ConnectorError> {
    let env = opentide_connectors::Environment::from_pairs([(TOKEN.0, TOKEN.1)]);
    let setup: opentide_core::json::Object = toml::from_str(&format!(
        "url = \"{url}\"\napi_token = \"$SYSDIG_SECURE_API_TOKEN\"\n"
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
    block_on(async { client.apply_definition(def).await }).unwrap()
}

#[test]
fn a_tenant_that_goes_away_after_a_write_landed_is_the_definitions_failure() {
    let entry = |version: u64| {
        json!({"id": 7, "name": "m", "append": false, "version": version,
               "origin": "Secure UI", "condition": {"condition": "proc.name = sh"}})
        .to_string()
    };
    let def = macro_of("m", false, "proc.name = bash").with_recorded(Some(recorded(
        Kind::Macro,
        "m",
        false,
        "7",
        Some(3),
    )));
    // The read and the write are answered; the read-back finds nobody.
    let (result, seen) = apply_with_replies(vec![entry(3), entry(4)], &def);
    let outcome = result.expect("a landed write keeps the failure with the definition");
    assert!(outcome.failure.is_some(), "{seen:?}");
    assert_eq!(outcome.landed.len(), 1, "{seen:?}");
}

#[test]
fn a_tenant_that_is_gone_before_any_write_is_the_tenants_failure() {
    let def = macro_of("m", false, "proc.name = bash").with_recorded(Some(recorded(
        Kind::Macro,
        "m",
        false,
        "7",
        Some(3),
    )));
    // Nothing listens on port 1 (binding it takes root), so the connection
    // is always refused. A stand-in that drops its listener at once would
    // free a port another test running alongside can bind and answer on.
    let result = apply_at(CLOSED, &def);
    assert!(
        matches!(
            result,
            Err(opentide_connectors::ConnectorError::Unreachable { .. })
        ),
        "{result:?}"
    );
}

#[test]
fn a_create_answered_without_a_usable_id_is_unconfirmed_and_never_recorded() {
    for body in [
        r#"{"name":"ci_runners","version":1}"#,
        r#"{"id":null,"name":"ci_runners","version":1}"#,
        r#"{"id":"007","name":"ci_runners","version":1}"#,
        r#"{"id":7000.0,"name":"ci_runners","version":1}"#,
        r#"{"id":7000,"name":"ci_runners","version":0}"#,
    ] {
        let stand = Stand::new();
        stand.fail("POST", "/api/secure/falco/lists", 200, body, 1);
        let (outcome, _) = apply(&stand, &list("ci_runners", &["a"]));
        assert_eq!(failure_code(&outcome), sysdig::CREATE_UNCONFIRMED, "{body}");
        assert_eq!(outcome.state, BindingChange::Keep, "{body}");
        assert_eq!(outcome.landed.len(), 1, "{body}");
    }
}

#[test]
fn a_null_field_in_an_answer_does_not_make_it_unreadable() {
    let stand = Stand::new();
    stand.fail(
        "GET",
        "/api/secure/falco/lists/groups?name=ci_runners",
        200,
        r#"[{"id":1,"name":null,"append":null,"origin":null,"version":null,"items":null}]"#,
        1,
    );
    let (outcome, _) = apply(&stand, &list("ci_runners", &["a"]));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(DefinitionAction::Create));
}

#[test]
fn a_put_that_landed_records_its_version_even_when_the_read_back_fails() {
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
    stand.fail_the_get_after_put(7311);
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
    );
    assert!(outcome.failure.is_some());
    assert_eq!(
        outcome.state,
        BindingChange::Record(bound_list("7311", "ci_runners", Some(3)))
    );
}

#[test]
fn a_version_at_the_top_of_its_range_does_not_overflow() {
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
    stand
        .0
        .lock()
        .unwrap()
        .entries
        .get_mut(&("list".to_owned(), 7311))
        .unwrap()["version"] = json!(u64::MAX);
    stand.fail(
        "PUT",
        "/api/secure/falco/lists/7311",
        200,
        r#"{"id":7311,"name":"ci_runners"}"#,
        1,
    );
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
    );
    assert_eq!(failure_code(&outcome), sysdig::FALCO_OVERWRITTEN);
}

#[test]
fn a_binding_that_points_at_a_sysdig_managed_entry_is_never_deleted() {
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "hook",
        false,
        json!({"condition": "x"}),
        "Sysdig",
        1,
    );
    stand.hold(
        "macro",
        6,
        "hook",
        true,
        json!({"condition": "or a"}),
        "Sysdig",
        1,
    );
    // A retire of the base, and the delete of an append, each by its id.
    let base = recorded(Kind::Macro, "hook", false, "5", Some(1));
    let (done, sent) = finish(
        &stand,
        &DefinitionFinish::new(base).with_retire(Some(Retire::new(Vec::new()))),
    );
    assert_eq!(failure_code(&done), sysdig::FALCO_MANAGED);
    assert!(
        !sent.iter().any(|line| line.starts_with("DELETE")),
        "{sent:?}"
    );
    let append = recorded(Kind::Macro, "hook", true, "6", Some(1));
    let (done, sent) = finish(&stand, &DefinitionFinish::new(append));
    assert_eq!(failure_code(&done), sysdig::FALCO_MANAGED);
    assert!(
        !sent.iter().any(|line| line.starts_with("DELETE")),
        "{sent:?}"
    );
    assert_eq!(stand.ids("macro"), [5, 6]);
}

#[test]
fn a_read_back_below_the_puts_answer_is_no_overwrite_and_a_lower_tenant_version_no_warning() {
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
    stand.0.lock().unwrap().put_answer_version = Some(9);
    // The tenant is at 2, below the 5 the state records: no `changed`
    // warning; the read-back (3) is below the PUT's answer (9): no overwrite.
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(5)))),
    );
    assert_eq!(outcome.failure, None);
    assert!(
        outcome.warnings.is_empty(),
        "{:?}",
        warning_events(&outcome)
    );
    assert_eq!(outcome.action, Some(DefinitionAction::Update));
}

#[test]
fn a_put_the_tenant_refuses_is_a_failed_definition_and_records_nothing() {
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
    stand.fail(
        "PUT",
        "/api/secure/falco/lists/7311",
        400,
        r#"{"message":"boom"}"#,
        1,
    );
    let (outcome, _) = apply(
        &stand,
        &list("ci_runners", &["a"]).with_recorded(Some(bound_list("7311", "ci_runners", Some(2)))),
    );
    assert_eq!(failure_code(&outcome), sysdig::FALCO_FAILED);
    assert_eq!(outcome.state, BindingChange::Keep);
    assert_eq!(outcome.action, None);
}

#[test]
fn only_the_recorded_id_decides_whether_a_retire_meets_a_sysdig_managed_base() {
    // The managed base is the recorded one: refused, nothing deleted.
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "hook",
        false,
        json!({"condition": "x"}),
        "Sysdig",
        1,
    );
    let base = recorded(Kind::Macro, "hook", false, "5", Some(1));
    let (done, sent) = finish(
        &stand,
        &DefinitionFinish::new(base).with_retire(Some(Retire::new(Vec::new()))),
    );
    assert_eq!(failure_code(&done), sysdig::FALCO_MANAGED);
    assert!(
        !sent.iter().any(|line| line.starts_with("DELETE")),
        "{sent:?}"
    );
    // A managed entry of the name with another id than the recorded one is
    // not the recorded base: the retire goes on and deletes the recorded one.
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "hook",
        false,
        json!({"condition": "x"}),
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
    let own = recorded(Kind::Macro, "hook", false, "6", Some(1));
    let (done, sent) = finish(
        &stand,
        &DefinitionFinish::new(own).with_retire(Some(Retire::new(Vec::new()))),
    );
    assert_ne!(
        failure_code_or_none(&done),
        Some(sysdig::FALCO_MANAGED),
        "{sent:?}"
    );
}

fn failure_code_or_none(outcome: &DefinitionOutcome) -> Option<&'static str> {
    outcome.failure.as_ref().map(|failure| failure.code)
}

mod held_port;

/// The held port the "goes away" stand-ins rely on: once the listener
/// closes, a connection is refused and no other socket can take the port.
#[cfg(target_os = "linux")]
#[test]
fn a_held_port_refuses_once_its_listener_closes_and_no_one_else_binds_it() {
    let (listener, held) = held_port::listener();
    let address = listener.local_addr().unwrap();
    assert!(std::net::TcpStream::connect(address).is_ok());
    drop(listener);
    let refused = std::net::TcpStream::connect(address).unwrap_err();
    assert_eq!(refused.kind(), std::io::ErrorKind::ConnectionRefused);
    assert!(std::net::TcpListener::bind(address).is_err());
    let tokio_style = block_on(async { tokio::net::TcpListener::bind(address).await }).unwrap();
    assert!(tokio_style.is_err());
    drop(held);
    assert!(std::net::TcpListener::bind(address).is_ok());
}

/// A pull-request run's deploy of *def*, with *recorded_ids* bound by the
/// state file or the inflight record.
fn staged(def: DefinitionDeploy, recorded_ids: &[&str]) -> DefinitionDeploy {
    def.with_staging(Some(FalcoStaging::new(
        recorded_ids.iter().map(|id| (*id).to_owned()).collect(),
    )))
}

const GROUPS_HOOK: &str = "GET /api/secure/falco/macros/groups?name=user_hook";

fn failure_message(outcome: &DefinitionOutcome) -> String {
    outcome.failure.as_ref().unwrap().message.clone()
}

/// sysdig-falco 1.3, "Outcomes": two bases of a name are more than a staging
/// run can tell apart; every id is named and nothing is written. Any other
/// run keeps `sysdig_falco_name_taken`.
#[test]
fn a_staging_create_over_two_bases_of_its_name_is_duplicated_and_writes_nothing() {
    let stand = Stand::new();
    for id in [11, 12] {
        stand.hold(
            "list",
            id,
            "ci_runners",
            false,
            json!({"items": ["x"]}),
            "Secure UI",
            1,
        );
    }
    let (outcome, sent) = apply(&stand, &staged(list("ci_runners", &["a"]), &[]));
    assert_eq!(sent, [GROUPS_RUNNERS]);
    assert_eq!(failure_code(&outcome), sysdig::FALCO_ENTRY_DUPLICATED);
    let message = failure_message(&outcome);
    assert!(message.contains("ids 11, 12"), "{message}");
    assert!(message.contains("tenant 'staging'"), "{message}");
    assert_eq!(outcome.state, BindingChange::Keep);
    let (outcome, _) = apply(&stand, &list("ci_runners", &["a"]));
    assert_eq!(failure_code(&outcome), sysdig::FALCO_NAME_TAKEN);
    assert_eq!(stand.ids("list"), [11, 12]);
}

/// One unrecorded base of the name is still `sysdig_falco_name_taken`; in a
/// staging run the message names the key and the tenant and says what to do
/// (sysdig-falco 1.3, "A fork, or a run that cannot publish the record").
#[test]
fn a_staging_create_over_an_unrecorded_base_is_name_taken_with_what_to_do() {
    let stand = Stand::new();
    stand.hold(
        "list",
        11,
        "ci_runners",
        false,
        json!({"items": ["x"]}),
        "Secure UI",
        1,
    );
    let (outcome, sent) = apply(&stand, &staged(list("ci_runners", &["a"]), &[]));
    assert_eq!(sent, [GROUPS_RUNNERS]);
    assert_eq!(failure_code(&outcome), sysdig::FALCO_NAME_TAKEN);
    let message = failure_message(&outcome);
    for words in [
        "list 'ci_runners'",
        "tenant 'staging'",
        "id 11",
        "earlier run of this change",
        "Rerun from a branch of the repository",
        "delete the list 'ci_runners' in Sysdig on the staging tenant",
    ] {
        assert!(message.contains(words), "{words:?} not in {message}");
    }
    let (outcome, _) = apply(&stand, &list("ci_runners", &["a"]));
    assert!(!failure_message(&outcome).contains("Rerun"));
}

/// An unrecorded append of the name with the entry's text is the copy a lost
/// record left: a staging run refuses to add a second. One that a file binds,
/// or one of other text (another team's), does not stop the create; nor does
/// any of them outside a staging run.
#[test]
fn a_staging_append_over_an_unrecorded_one_of_the_same_text_is_duplicated() {
    let stand = Stand::new();
    stand.hold(
        "macro",
        5,
        "user_hook",
        false,
        json!({"condition": "(never_true)"}),
        "Secure UI",
        1,
    );
    stand.hold(
        "macro",
        6,
        "user_hook",
        true,
        json!({"condition": "or proc.name = ci"}),
        "Secure UI",
        1,
    );
    let hook = macro_of("user_hook", true, "or proc.name = ci");
    let (outcome, sent) = apply(&stand, &staged(hook.clone(), &["5"]));
    assert_eq!(sent, [GROUPS_HOOK]);
    assert_eq!(failure_code(&outcome), sysdig::FALCO_ENTRY_DUPLICATED);
    assert!(failure_message(&outcome).contains("ids 6"));
    assert_eq!(stand.ids("macro"), [5, 6]);
    // The same append, bound by a file: recorded, so not a duplicate.
    let (outcome, _) = apply(&stand, &staged(hook.clone(), &["6"]));
    assert_eq!(outcome.failure, None);
    assert_eq!(outcome.action, Some(DefinitionAction::Create));
    // Another team's append (other text) does not stop it.
    let other = macro_of("user_hook", true, "or proc.name = other");
    let (outcome, _) = apply(&stand, &staged(other, &[]));
    assert_eq!(outcome.failure, None);
    // Outside a staging run, nothing is looked for.
    let (outcome, _) = apply(&stand, &hook);
    assert_eq!(outcome.failure, None);
}

/// A staging lookup that fails writes nothing and is
/// `sysdig_falco_entry_lookup_failed`, never a create; outside a staging run
/// the failure keeps its own code.
#[test]
fn a_staging_lookup_that_fails_is_lookup_failed_and_never_a_create() {
    for (body, staging) in [
        (r#"{"message":"bad"}"#, true),
        (r#"{"message":"bad"}"#, false),
    ] {
        let stand = Stand::new();
        stand.fail(
            "GET",
            "/api/secure/falco/lists/groups?name=ci_runners",
            400,
            body,
            1,
        );
        let def = list("ci_runners", &["a"]);
        let def = if staging { staged(def, &[]) } else { def };
        let (outcome, sent) = apply(&stand, &def);
        assert_eq!(sent, [GROUPS_RUNNERS], "{staging}");
        assert_eq!(
            failure_code(&outcome) == sysdig::FALCO_ENTRY_LOOKUP_FAILED,
            staging
        );
        assert_eq!(outcome.state, BindingChange::Keep);
        assert_eq!(stand.ids("list"), Vec::<i64>::new());
    }
    // An answer that is not a list of entries fails it too.
    let stand = Stand::new();
    stand.fail(
        "GET",
        "/api/secure/falco/lists/groups?name=ci_runners",
        200,
        r#"{"not":"a list"}"#,
        1,
    );
    let (outcome, _) = apply(&stand, &staged(list("ci_runners", &["a"]), &[]));
    assert_eq!(failure_code(&outcome), sysdig::FALCO_ENTRY_LOOKUP_FAILED);
    assert_eq!(stand.ids("list"), Vec::<i64>::new());
}
