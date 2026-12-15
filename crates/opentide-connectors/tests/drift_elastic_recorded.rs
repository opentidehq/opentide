//! The Elastic deploy and drift against answers recorded from a real Kibana
//! 9.3.0 (`fixtures/drift/elastic/README.md`): what a deploy sent, and what
//! Kibana held right after, with the members it writes itself.
//!
//! `drift_parity.rs` runs the same fixtures through the read-back. This file
//! holds the lifecycle: the deploy's own check calls a rule it just wrote
//! unchanged (so a redeploy writes nothing), and a replace converges.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};

use opentide_compile::Json;
use opentide_connectors::elastic;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/drift/elastic")
}

fn read(path: &Path) -> Json {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// A recorded rule: the body a deploy sent, and what Kibana held after it.
fn recorded(name: &str) -> (Json, Json) {
    (
        read(&root().join(format!("compiled/recorded-{name}.json"))),
        read(&root().join(format!("held/recorded_{name}.json"))),
    )
}

/// The first action of a rule body.
fn first_action(rule: &mut Json) -> &mut opentide_compile::json::Object {
    let Some(Json::Array(actions)) = rule.get_mut("actions") else {
        panic!("no actions")
    };
    match actions.first_mut() {
        Some(Json::Object(action)) => action,
        _ => panic!("no first action"),
    }
}

/// Whether the deploy's own check finds the held rule already as sent.
fn unchanged(sent: &Json, held: &Json) -> bool {
    let (payload, block) = elastic::parts(sent);
    elastic::unchanged(held, payload, false, block)
}

/// Kibana's write of a replace: the body, then the members Kibana adds to
/// each action (a new `uuid`, the default `frequency` when none was sent).
fn as_kibana_stores(body: &Json) -> Json {
    let mut stored = body.clone();
    if let Some(Json::Array(actions)) = stored.get_mut("actions") {
        for action in actions {
            if let Json::Object(members) = action {
                members.insert("uuid".into(), Json::Str("a-new-uuid-per-write".into()));
                if members.get("frequency").is_none() {
                    members.insert(
                        "frequency".into(),
                        serde_json::from_str(
                            r#"{"summary": true, "notifyWhen": "onActiveAlert", "throttle": null}"#,
                        )
                        .unwrap(),
                    );
                }
            }
        }
    }
    stored
}

#[test]
fn a_rule_with_a_notify_action_is_unchanged_right_after_its_deploy() {
    // Kibana gave the action a `uuid` the deploy never sent.
    let (sent, held) = recorded("full_with_notify_action");
    let mut held = held;
    assert!(first_action(&mut held).get("uuid").is_some());
    assert!(unchanged(&sent, &held));
}

#[test]
fn an_action_sent_without_a_frequency_is_unchanged_with_kibanas_default() {
    let (sent, held) = recorded("extras_action_without_frequency");
    let (mut payload, mut held) = (elastic::parts(&sent).0.clone(), held);
    assert!(first_action(&mut payload).get("frequency").is_none());
    assert!(first_action(&mut held).get("frequency").is_some());
    assert!(unchanged(&sent, &held));
}

#[test]
fn a_sent_action_whose_params_differ_is_still_changed() {
    let (sent, mut held) = recorded("full_with_notify_action");
    let Some(Json::Object(params)) = first_action(&mut held).get_mut("params") else {
        panic!("no params")
    };
    params.insert("message".into(), Json::Str("changed by hand".into()));
    assert!(!unchanged(&sent, &held));
}

#[test]
fn a_frequency_set_by_hand_on_an_action_sent_without_one_is_changed() {
    let (sent, mut held) = recorded("extras_action_without_frequency");
    let Some(Json::Object(frequency)) = first_action(&mut held).get_mut("frequency") else {
        panic!("no frequency")
    };
    frequency.insert("summary".into(), Json::Bool(false));
    assert!(!unchanged(&sent, &held));
}

#[test]
fn a_replace_converges_whatever_kibana_adds_to_the_actions() {
    for name in ["full_with_notify_action", "extras_action_without_frequency"] {
        let (sent, held) = recorded(name);
        let (payload, block) = elastic::parts(&sent);
        // What `drift fix --to tenant` or a deploy PUTs over the held rule,
        // and what Kibana then holds: a second run must write nothing.
        let body = elastic::update_body(&held, &elastic::replaced(payload, false), block);
        let stored = as_kibana_stores(&body);
        assert!(elastic::unchanged(&stored, payload, false, block), "{name}");
        let again = elastic::update_body(&stored, &elastic::replaced(payload, false), block);
        assert!(
            elastic::unchanged(&as_kibana_stores(&again), payload, false, block),
            "{name}"
        );
    }
}

#[test]
fn an_action_copied_back_from_the_tenant_keeps_its_uuid_and_is_unchanged() {
    // A block with no `actions` table leaves the tenant's actions alone: they
    // are copied into the body with Kibana's own members.
    let (sent, held) = recorded("full_with_notify_action");
    let (payload, _) = elastic::parts(&sent);
    let block = serde_json::from_str::<Json>("{}").unwrap();
    let mut payload = payload.clone();
    payload.as_object_mut().unwrap().shift_remove("actions");
    assert!(elastic::unchanged(&held, &payload, false, &block));
}

#[test]
fn a_frequency_the_block_sends_is_changed_when_the_tenant_holds_kibanas_default() {
    // The block sends `summary: false`; the tenant holds the default Kibana
    // gives an action sent without one. The default is excused only for an
    // action that sends none.
    let (sent, mut held) = recorded("full_with_notify_action");
    let Some(Json::Object(frequency)) = first_action(&mut held).get_mut("frequency") else {
        panic!("no frequency")
    };
    frequency.insert("summary".into(), Json::Bool(true));
    assert!(!unchanged(&sent, &held));
}
