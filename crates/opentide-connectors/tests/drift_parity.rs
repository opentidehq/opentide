//! The parity of `opentide drift` with each deploy (RFC 0024 sections 4.1 and 4.3).
//!
//! `tests/fixtures/drift/<platform>/` holds, for each platform with a read-back:
//!
//! - `compiled.json`: the body a deploy sends; `compiled/<name>.json`, another
//!   body a case can name;
//! - `held/<case>.json`: what the tenant holds;
//! - `expected/<case>.json`: `{"state": "...", "differences": [{path, kind,
//!   expected, observed}]}`, the state being `in_sync`, `drifted`, `missing`,
//!   `lingering`, ...: the differences are non-empty exactly when the state is
//!   `drifted`. The specifications' form; no file carries an `in_sync` flag;
//! - `cases.json`: per case, optionally `"compiled": "<name>"` and
//!   `"disabled": true`, and for Google SecOps `"scope"` (the tenant's data
//!   access scope, which no body carries). A held `null` is a rule the
//!   tenant does not hold (Defender's DISABLEMENT, which creates nothing).
//!
//! On every case the verdict is the deploy's own unchanged check, and the
//! differences are non-empty exactly when that check says the deploy would
//! write. The fixtures are the specifications' `fixtures/drift/`: that copy is
//! canonical, and this directory is a copy of it (`docs/internal/drift.md`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::{Path, PathBuf};

use opentide_compile::Json;
use opentide_connectors::connector::{Audit, AuditRequest, AuditState, Expect};
use opentide_connectors::drift::resolve_placeholders;
use opentide_connectors::google_secops::audit as google_secops;
use opentide_connectors::google_secops::deploy::holds as google_secops_holds;
use opentide_connectors::splunk::{self, SavedSearch};
use opentide_connectors::{
    bitdefender, carbon_black, crowdstrike, datadog, elastic, exabeam, graylog, harfanglab,
    microsoft_defender, sentinel, sentinel_one, sysdig,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/drift")
}

fn read(path: &Path) -> Json {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

/// One fixture case: its name, request, held body and expectation.
struct Case {
    name: String,
    request: AuditRequest,
    /// The tenant's data access scope (`cases.json`'s `scope`).
    scope: Option<String>,
    held: Json,
    state: String,
    differences: Vec<Json>,
}

fn cases(platform: &str) -> Vec<Case> {
    let dir = root().join(platform);
    let compiled = read(&dir.join("compiled.json"));
    let meta = read(&dir.join("cases.json"));
    let mut names: Vec<String> = std::fs::read_dir(dir.join("held"))
        .unwrap()
        .map(|entry| {
            let name = entry.unwrap().file_name().into_string().unwrap();
            name.strip_suffix(".json").unwrap().to_owned()
        })
        .collect();
    names.sort();
    names
        .into_iter()
        .map(|name| {
            let options = meta.get(&name);
            let body = match options.and_then(|options| options.get("compiled")) {
                Some(Json::Str(variant)) => read(&dir.join(format!("compiled/{variant}.json"))),
                _ => compiled.clone(),
            };
            let disabled =
                options.and_then(|options| options.get("disabled")) == Some(&Json::Bool(true));
            let expected = read(&dir.join(format!("expected/{name}.json")));
            Case {
                request: AuditRequest {
                    uuid: None,
                    rule_id: "id".into(),
                    expect: Expect::Present,
                    disabled,
                    compiled: Some(body.clone()),
                    body,
                },
                scope: options
                    .and_then(|options| options.get("scope"))
                    .and_then(Json::as_str)
                    .map(str::to_owned),
                held: read(&dir.join(format!("held/{name}.json"))),
                state: expected
                    .get("state")
                    .and_then(Json::as_str)
                    .unwrap_or_else(|| panic!("{platform}/{name}: no `state`"))
                    .to_owned(),
                differences: expected
                    .get("differences")
                    .and_then(Json::as_array)
                    .unwrap()
                    .clone(),
                name,
            }
        })
        .collect()
}

/// A difference as the fixtures hold it.
fn four(difference: &opentide_connectors::drift::Difference) -> Json {
    let json = difference.to_json();
    let member = |key: &str| json.get(key).cloned().unwrap();
    let mut object = opentide_compile::json::Object::new();
    for key in ["path", "kind", "expected", "observed"] {
        object.insert(key.into(), member(key));
    }
    Json::Object(object)
}

/// Runs one platform's cases: `audit` is the read-back's comparison and
/// `would_write` the deploy's own unchanged check, called directly.
fn check(
    platform: &str,
    audit: fn(&AuditRequest, &Json) -> Audit,
    would_write: fn(&AuditRequest, &Json) -> bool,
) {
    let all = cases(platform);
    assert!(all.len() >= 10, "{platform} has {} cases", all.len());
    for case in all {
        let audited = audit(&case.request, &case.held);
        let deploy_writes = would_write(&case.request, &case.held);
        assert_case(platform, &case, &audited, deploy_writes);
    }
}

/// One case: the verdict is the deploy's check, and the fixture's.
fn assert_case(platform: &str, case: &Case, audited: &Audit, deploy_writes: bool) {
    let name = format!("{platform}/{}", case.name);
    // The verdict is the deploy's check.
    assert_eq!(
        audited.state == AuditState::InSync,
        !deploy_writes,
        "{name}: the verdict is not the deploy's"
    );
    // The fixture holds the same verdict, and is itself well formed:
    // differences are listed exactly when its state is `drifted`.
    assert_eq!(audited.state.name(), case.state, "{name}");
    assert_eq!(
        case.state == "drifted",
        !case.differences.is_empty(),
        "{name}: the fixture's state and differences disagree"
    );
    // Drifted exactly when a difference is listed: never a verdict without
    // its explanation, never an explanation of a rule in sync.
    assert_eq!(
        audited.state == AuditState::Drifted,
        !audited.differences.is_empty(),
        "{name}: {:?}",
        audited.state
    );
    let found: Vec<Json> = audited.differences.iter().map(four).collect();
    assert_eq!(found, case.differences, "{name}");
    if !matches!(audited.state, AuditState::InSync | AuditState::Drifted) {
        // A rule missing, or one that lingers, is neither: the deploy's
        // check has no verdict of that kind to compare.
        return;
    }
    // The explanation is non-empty exactly when the deploy would write.
    assert_eq!(
        !audited.differences.is_empty(),
        deploy_writes,
        "{name}: differences {:?}",
        audited.differences
    );
    // A rule the deploy skips reports no difference; one it writes is drifted.
    assert_eq!(
        audited.state,
        if deploy_writes {
            AuditState::Drifted
        } else {
            AuditState::InSync
        },
        "{name}"
    );
}

/// Every expected file is in the specifications' form: `state` names the
/// verdict, and no object carries the older `in_sync` flag.
#[test]
fn no_expected_file_carries_an_in_sync_flag() {
    fn walk(name: &str, json: &Json) {
        match json {
            Json::Object(object) => {
                assert!(object.get("in_sync").is_none(), "{name}: an `in_sync` flag");
                if object.get("differences").is_some() {
                    let state = object.get("state").and_then(Json::as_str);
                    assert!(state.is_some(), "{name}: no `state`");
                }
            }
            Json::Array(items) => items.iter().for_each(|item| walk(name, item)),
            _ => {}
        }
    }
    let mut seen = 0;
    for platform in std::fs::read_dir(root()).unwrap() {
        let expected = platform.unwrap().path().join("expected");
        if !expected.is_dir() {
            continue;
        }
        for file in std::fs::read_dir(expected).unwrap() {
            let path = file.unwrap().path();
            walk(&path.display().to_string(), &read(&path));
            seen += 1;
        }
    }
    assert!(seen >= 100, "only {seen} expected files");
}

#[test]
fn sentinel_drift_is_the_deploys_check_and_explains_it() {
    check(
        "sentinel",
        |request, held| sentinel::audit_held(request, Some(held)),
        |request, held| !sentinel::holds(held, &resolve_placeholders(&request.body, held)),
    );
}

#[test]
fn elastic_drift_is_the_deploys_check_and_explains_it() {
    check(
        "elastic",
        |request, held| elastic::audit_held(request, Some(held)),
        |request, held| {
            let body = elastic::with_held_placeholders(&request.body, held);
            let (payload, block) = elastic::parts(&body);
            !elastic::unchanged(held, payload, request.disabled, block)
        },
    );
}

#[test]
fn datadog_drift_is_the_deploys_check_and_explains_it() {
    check(
        "datadog",
        |request, held| datadog::audit_held(request, Some(held)),
        |request, held| {
            !datadog::unchanged_check(
                &resolve_placeholders(&request.body, held),
                request.disabled,
                held.as_object().unwrap(),
            )
            .is_empty()
        },
    );
}

#[test]
fn bitdefender_drift_is_the_deploys_check_and_explains_it() {
    check(
        "bitdefender",
        |request, held| bitdefender::audit_held(request, Some(held)),
        |request, held| {
            let sent = bitdefender::sent_by_update(request, held).unwrap();
            !bitdefender::unchanged(held, &sent)
        },
    );
}

#[test]
fn harfanglab_drift_is_the_deploys_check_and_explains_it() {
    check(
        "harfanglab",
        |request, held| harfanglab::audit_held(request, Some(held)),
        |request, held| {
            let (kind, rule) = harfanglab::expectation(&request.body).unwrap();
            !harfanglab::unchanged(kind, held, &resolve_placeholders(&rule, held))
        },
    );
}

#[test]
fn exabeam_drift_is_the_deploys_check_and_explains_it() {
    check(
        "exabeam",
        |request, held| exabeam::audit_held(request, Some(held)),
        |request, held| !exabeam::unchanged(held, &resolve_placeholders(&request.body, held)),
    );
}

#[test]
fn crowdstrike_drift_is_the_deploys_check_and_explains_it() {
    check(
        "crowdstrike",
        |request, held| crowdstrike::audit_held(request, Some(held)),
        |request, held| {
            let sent = crowdstrike::sent_by_update(request, held).unwrap();
            !crowdstrike::unchanged(held, &sent)
        },
    );
}

#[test]
fn sentinel_one_drift_is_the_deploys_check_and_explains_it() {
    check(
        "sentinel_one",
        |request, held| sentinel_one::audit_held(request, Some(held)),
        |request, held| {
            let sent = sentinel_one::sent_by_update(request).unwrap();
            !sentinel_one::unchanged(held, sent)
        },
    );
}

#[test]
fn splunk_drift_is_the_deploys_check_and_explains_it() {
    check(
        "splunk",
        |request, held| splunk::audit_held(request, Some(held)),
        |request, held| {
            let (_, settings) = splunk::expected_settings(&request.body).unwrap();
            let Json::Object(resolved) = resolve_placeholders(&Json::Object(settings), held) else {
                unreachable!("an object resolves to an object")
            };
            !SavedSearch::from_json(held).unwrap().unchanged(&resolved)
        },
    );
}

/// `body` as `opentide deploy --dry-run` shows the request of a deployer
/// platform: the list of its writes, here the one write that sends `body`.
fn dry_run_shape(method: &str, url: &str, body: &Json) -> Json {
    let mut write = opentide_compile::json::Object::new();
    write.insert("method".into(), Json::str(method));
    write.insert("url".into(), Json::str(url));
    write.insert("body".into(), body.clone());
    Json::Array(vec![Json::Object(write)])
}

/// Every case of `platform` audited with its body in the dry run's shape
/// (`wrapped`) gives the audit of the body alone: the verdict and each
/// difference. `audit` is the platform's read-back comparison, and `method`
/// the method of the write that sends a body. The seam `drift_parity`'s other
/// tests leave open: drift hands an auditor the dry run's body, which these
/// platforms' fixtures (the specifications') hold unwrapped.
fn check_dry_run_shape(
    platform: &str,
    url: &str,
    method: fn(&Json) -> &'static str,
    audit: fn(&AuditRequest, &Json) -> Audit,
) {
    let all = cases(platform);
    assert!(all.len() >= 10, "{platform} has {} cases", all.len());
    let mut in_sync = 0;
    for case in all {
        let name = format!("{platform}/{}", case.name);
        let bare = audit(&case.request, &case.held);
        let request = AuditRequest {
            body: dry_run_shape(method(&case.request.body), url, &case.request.body),
            ..case.request.clone()
        };
        let wrapped = audit(&request, &case.held);
        assert_eq!(wrapped.state, bare.state, "{name}");
        assert_eq!(
            wrapped.differences.iter().map(four).collect::<Vec<_>>(),
            bare.differences.iter().map(four).collect::<Vec<_>>(),
            "{name}"
        );
        // And is the verdict the fixture holds.
        assert_eq!(wrapped.state.name(), case.state, "{name}");
        in_sync += usize::from(wrapped.state == AuditState::InSync);
    }
    assert!(in_sync > 0, "{platform}: no case is in sync");
}

#[test]
fn crowdstrike_drift_reads_the_body_of_the_dry_runs_write() {
    check_dry_run_shape(
        "crowdstrike",
        "https://api.eu-1.crowdstrike.com/correlation-rules/entities/rules/v1",
        // An update's body is the one-rule list; a create's, the rule.
        |body| {
            if body.as_array().is_some() {
                "PATCH"
            } else {
                "POST"
            }
        },
        |request, held| crowdstrike::audit_held(request, Some(held)),
    );
}

#[test]
fn sentinel_one_drift_reads_the_body_of_the_dry_runs_write() {
    check_dry_run_shape(
        "sentinel_one",
        "https://s1.invalid/web/api/v2.1/cloud-detection/rules/1900000000000000001",
        |_| "PUT",
        |request, held| sentinel_one::audit_held(request, Some(held)),
    );
}

#[test]
fn defender_drift_reads_the_body_of_the_dry_runs_write() {
    check_dry_run_shape(
        "microsoft_defender",
        "https://graph.microsoft.com/beta/security/rules/detectionRules/opentide-id",
        |_| "PATCH",
        |request, held| microsoft_defender::audit_held(request, (!held.is_null()).then_some(held)),
    );
}

/// One Sysdig case: the rule the tenant answers (`None`: it answers `404`
/// naming the rule), the policies it lists and the ones deployment state
/// records for the rule. `held/<case>.json` is
/// `{"rule", "policies", "recorded"}`; `expected/<case>.json` also names the
/// `state`, since a rule can be missing or lingering as well as drifted.
#[test]
fn sysdig_drift_is_the_deploys_check_and_explains_it() {
    let dir = root().join("sysdig");
    let compiled = read(&dir.join("compiled.json"));
    let meta = read(&dir.join("cases.json"));
    let mut names: Vec<String> = std::fs::read_dir(dir.join("held"))
        .unwrap()
        .map(|entry| {
            let name = entry.unwrap().file_name().into_string().unwrap();
            name.strip_suffix(".json").unwrap().to_owned()
        })
        .collect();
    names.sort();
    assert!(names.len() >= 10, "sysdig has {} cases", names.len());
    for name in names {
        let options = meta.get(&name);
        let option = |key: &str| options.and_then(|options| options.get(key));
        let body = match option("compiled") {
            Some(Json::Str(variant)) => read(&dir.join(format!("compiled/{variant}.json"))),
            _ => compiled.clone(),
        };
        let disabled = option("disabled") == Some(&Json::Bool(true));
        let absent = option("expect") == Some(&Json::Str("absent".into()));
        let request = AuditRequest {
            uuid: None,
            rule_id: "4242".into(),
            expect: if absent {
                Expect::Absent
            } else {
                Expect::Present
            },
            disabled,
            body: body.clone(),
            compiled: None,
        };
        let held = read(&dir.join(format!("held/{name}.json")));
        let expected = read(&dir.join(format!("expected/{name}.json")));
        let rule = held.get("rule").filter(|rule| !rule.is_null());
        let listed: Vec<opentide_compile::json::Object> = held
            .get("policies")
            .and_then(Json::as_array)
            .unwrap()
            .iter()
            .map(|policy| policy.as_object().unwrap().clone())
            .collect();
        let recorded: Vec<i64> = held
            .get("recorded")
            .and_then(Json::as_array)
            .unwrap()
            .iter()
            .map(|id| id.as_i64().unwrap())
            .collect();
        let holding = rule
            .and_then(|rule| rule.get("name"))
            .and_then(Json::as_str)
            .map_or_else(Vec::new, |rule_name| {
                sysdig::held_by_recorded(&listed, &recorded, rule_name).unwrap()
            });
        let audited = sysdig::audit_held(&request, rule, &holding);
        let name = format!("sysdig/{name}");
        let shown = |audit: &Audit| format!("{:?} {:?}", audit.state, audit.differences);
        // The agreement: drifted exactly when differences are listed.
        assert_eq!(
            audited.state == AuditState::Drifted,
            !audited.differences.is_empty(),
            "{name}: {}",
            shown(&audited)
        );
        // The verdict, worked out from the deploy's own check beside it.
        let tuning = body
            .get("details")
            .and_then(|details| details.get("append"))
            == Some(&Json::Bool(true));
        let state = match (rule, absent || (disabled && tuning)) {
            (None, true) => AuditState::InSync,
            (Some(_), true) => AuditState::Lingering,
            (None, false) if disabled => AuditState::InSync,
            (None, false) => AuditState::Missing,
            (Some(rule), false) => {
                let leaves = disabled && !holding.is_empty();
                if sysdig::unchanged(&resolve_placeholders(&body, rule), rule) && !leaves {
                    AuditState::InSync
                } else {
                    AuditState::Drifted
                }
            }
        };
        assert_eq!(audited.state, state, "{name}: {}", shown(&audited));
        // The fixture holds the same verdict and the same differences.
        let word = expected.get("state").and_then(Json::as_str).unwrap();
        assert_eq!(audited.state.name(), word, "{name}");
        let found: Vec<Json> = audited.differences.iter().map(four).collect();
        assert_eq!(
            Json::Array(found),
            expected.get("differences").cloned().unwrap(),
            "{name}"
        );
    }
}

/// What the tenant holds: a case's `null` is a tenant with no such report.
fn held_report(held: &Json) -> Option<&Json> {
    (!held.is_null()).then_some(held)
}

#[test]
fn carbon_black_cloud_drift_is_the_deploys_decision_and_explains_it() {
    check(
        "carbon_black_cloud",
        |request, held| carbon_black::audit_held(request, held_report(held)).unwrap(),
        |request, held| carbon_black::deploy_writes(request, held_report(held)).unwrap(),
    );
}

#[test]
fn defender_drift_is_the_deploys_check_and_explains_it() {
    check(
        "microsoft_defender",
        |request, held| microsoft_defender::audit_held(request, (!held.is_null()).then_some(held)),
        |request, held| {
            if held.is_null() {
                // A DISABLEMENT finds no rule and creates nothing; anything
                // else would create one.
                return !request.disabled;
            }
            !microsoft_defender::changes(held, &resolve_placeholders(&request.body, held))
                .is_empty()
        },
    );
}

#[test]
fn graylog_drift_is_the_deploys_check_and_explains_it() {
    check(
        "graylog",
        |request, held| graylog::audit_held(request, Some(held)),
        |request, held| {
            let expected = graylog::expected_definition(&request.body).unwrap();
            !graylog::unchanged(
                held,
                &resolve_placeholders(&expected, held),
                !request.disabled,
            )
        },
    );
}

#[test]
fn google_secops_drift_is_the_deploys_check_and_explains_it() {
    let all = cases("google_secops");
    assert!(all.len() >= 20, "google_secops has {} cases", all.len());
    for case in all {
        let scope = case.scope.as_deref();
        let audited = google_secops::audit_held(&case.request, scope, true, Some(&case.held))
            .unwrap_or_else(|error| panic!("{}: {error:?}", case.name));
        // The deploy's check, called directly on the same two bodies.
        let expected =
            google_secops::expected_of(&case.request.body, scope, case.request.disabled).unwrap();
        let deploy_writes = !google_secops_holds(&case.held, &expected, case.request.disabled);
        assert_case("google_secops", &case, &audited, deploy_writes);
    }
}

/// One case of a Sysdig kind other than `rule`: the request's input (the
/// kind's `compiled.json`, or the variant the case names, with the case's
/// `input` members laid over it), what the tenant holds and what is expected.
struct KindCase {
    name: String,
    input: Json,
    held: Json,
    expected: Json,
}

fn kind_cases(kind: &str) -> Vec<KindCase> {
    let dir = root().join(kind);
    let compiled = read(&dir.join("compiled.json"));
    let meta = read(&dir.join("cases.json"));
    let mut names: Vec<String> = std::fs::read_dir(dir.join("held"))
        .unwrap()
        .map(|entry| {
            let name = entry.unwrap().file_name().into_string().unwrap();
            name.strip_suffix(".json").unwrap().to_owned()
        })
        .collect();
    names.sort();
    names
        .into_iter()
        .map(|name| {
            let options = meta.get(&name);
            let mut input = match options.and_then(|options| options.get("compiled")) {
                Some(Json::Str(variant)) => read(&dir.join(format!("compiled/{variant}.json"))),
                _ => compiled.clone(),
            };
            if let (Json::Object(input), Some(Json::Object(over))) =
                (&mut input, options.and_then(|options| options.get("input")))
            {
                for (key, value) in over {
                    input.insert(key.clone(), value.clone());
                }
            }
            KindCase {
                held: read(&dir.join(format!("held/{name}.json"))),
                expected: read(&dir.join(format!("expected/{name}.json"))),
                input,
                name: format!("{kind}/{name}"),
            }
        })
        .collect()
}

/// One finding as the fixtures hold it: its state, differences and notes.
fn kind_finding(finding: &opentide_connectors::connector::KindFinding) -> Json {
    let mut object = opentide_compile::json::Object::new();
    object.insert("key".into(), finding.key.clone());
    object.insert("state".into(), Json::Str(finding.audit.state.name().into()));
    object.insert(
        "differences".into(),
        Json::Array(finding.audit.differences.iter().map(four).collect()),
    );
    object.insert(
        "notes".into(),
        Json::Array(
            finding
                .notes
                .iter()
                .map(|note| Json::Str((*note).into()))
                .collect(),
        ),
    );
    Json::Object(object)
}

/// The case's expectation is *actual*.
fn expect(case: &KindCase, actual: Json) {
    assert_eq!(actual, case.expected, "{}", case.name);
}

/// The agreement of every kind: drifted exactly when differences are listed.
fn agree(name: &str, finding: &opentide_connectors::connector::KindFinding) {
    assert_eq!(
        finding.audit.state == AuditState::Drifted,
        !finding.audit.differences.is_empty(),
        "{name}: {finding:?}"
    );
}

#[test]
fn sysdig_falco_definition_drift_is_the_deploys_check_and_explains_it() {
    let all = kind_cases("sysdig_falco_definition");
    assert!(all.len() >= 10, "{} cases", all.len());
    for case in all {
        let request = sysdig::kinds::falco_request(
            opentide_workspace::sysdig_falco::Kind::parse(
                case.input.get("kind").and_then(Json::as_str).unwrap(),
            )
            .unwrap(),
            case.input.get("name").and_then(Json::as_str).unwrap(),
            case.input.get("append") == Some(&Json::Bool(true)),
            Some("7302".into()),
            falco_wanted(&case.input).as_ref(),
        );
        let wanted = falco_wanted(&request.input);
        let held = (!case.held.is_null()).then_some(&case.held);
        let audit = sysdig::kinds::falco_audit_held(wanted.as_ref(), held);
        // The answer of every case reads as an entry, except the one that says so.
        let audit = audit.unwrap_or_else(|| panic!("{}: unreadable", case.name));
        let finding = opentide_connectors::connector::KindFinding {
            key: Json::Null,
            remote_id: None,
            audit,
            notes: Vec::new(),
        };
        agree(&case.name, &finding);
        // The deploy's own check, called directly beside it.
        if let (Some(wanted), Some(held)) = (&wanted, held) {
            let writes = !sysdig::falco_unchanged(wanted, held).unwrap();
            assert_eq!(
                finding.audit.state == AuditState::Drifted,
                writes,
                "{}",
                case.name
            );
        }
        let mut found = opentide_compile::json::Object::new();
        found.insert("state".into(), Json::Str(finding.audit.state.name().into()));
        found.insert(
            "differences".into(),
            Json::Array(finding.audit.differences.iter().map(four).collect()),
        );
        expect(&case, Json::Object(found));
    }
}

/// What a falco request's input expects: `None` for an entry expected absent.
fn falco_wanted(input: &Json) -> Option<opentide_connectors::sysdig::Content> {
    use opentide_connectors::sysdig::Content;
    if let Some(Json::Str(condition)) = input.get("condition") {
        return Some(Content::Condition(condition.clone()));
    }
    let items = input.get("items")?.as_array()?;
    Some(Content::Items(
        items
            .iter()
            .map(|item| item.as_str().unwrap().to_owned())
            .collect(),
    ))
}

#[test]
fn sysdig_policy_membership_drift_is_what_reconcile_would_change() {
    use opentide_connectors::sysdig::kinds::{Membership, membership_findings};
    let all = kind_cases("sysdig_policy_membership");
    assert!(all.len() >= 10, "{} cases", all.len());
    for case in all {
        let ids = |key: &str| -> Vec<i64> {
            case.input
                .get(key)
                .and_then(Json::as_array)
                .unwrap()
                .iter()
                .map(|id| id.as_i64().unwrap())
                .collect()
        };
        let (desired, recorded) = (ids("desired"), ids("recorded"));
        let listing: Vec<opentide_compile::json::Object> = case
            .held
            .get("policies")
            .and_then(Json::as_array)
            .unwrap()
            .iter()
            .map(|policy| policy.as_object().unwrap().clone())
            .collect();
        // A policy of the listing answers its own read; any other answers `404`.
        let read = desired
            .iter()
            .chain(&recorded)
            .map(|id| {
                let policy = listing
                    .iter()
                    .find(|policy| policy.get("id").and_then(Json::as_i64) == Some(*id));
                (*id, policy.cloned())
            })
            .collect();
        let facts = Membership {
            uuid: case.input.get("uuid").and_then(Json::as_str).unwrap(),
            rule: case.input.get("rule").and_then(Json::as_str).unwrap(),
            desired: &desired,
            recorded: &recorded,
            disabled: case.input.get("disabled") == Some(&Json::Bool(true)),
        };
        let found = membership_findings(&facts, &read, &listing).unwrap();
        for finding in &found {
            agree(&case.name, finding);
        }
        let found: Vec<Json> = found.iter().map(kind_finding).collect();
        expect(&case, Json::Array(found));
    }
}

#[test]
fn sysdig_policy_name_drift_is_the_deploys_renamed_check() {
    use opentide_connectors::sysdig::kinds::policy_name_audit;
    let all = kind_cases("sysdig_policy_name");
    assert!(all.len() >= 8, "{} cases", all.len());
    for case in all {
        let label = case.input.get("label").and_then(Json::as_str).unwrap();
        let held = case.held.as_object();
        let audited = policy_name_audit(label, held);
        let mut found = opentide_compile::json::Object::new();
        match audited {
            None => {
                found.insert("state".into(), Json::Str("unreadable".into()));
                found.insert("differences".into(), Json::Array(Vec::new()));
            }
            Some(audit) => {
                // The deploy's check, called directly beside it.
                if let Some(held) = held {
                    let renamed = opentide_connectors::sysdig::policy_renamed(
                        held.get("name").and_then(Json::as_str).unwrap(),
                        label,
                    );
                    assert_eq!(audit.state == AuditState::Drifted, renamed, "{}", case.name);
                }
                assert_eq!(
                    audit.state == AuditState::Drifted,
                    !audit.differences.is_empty(),
                    "{}",
                    case.name
                );
                found.insert("state".into(), Json::Str(audit.state.name().into()));
                found.insert(
                    "differences".into(),
                    Json::Array(audit.differences.iter().map(four).collect()),
                );
            }
        }
        expect(&case, Json::Object(found));
    }
}
