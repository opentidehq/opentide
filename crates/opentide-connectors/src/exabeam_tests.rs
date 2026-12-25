//! The Exabeam client's pure parts: the pacer on a paused clock, `Retry-After`,
//! Exabeam's error bodies, the name check, the created id and the `SELECT`
//! columns.

use super::*;
use tokio::time::Instant;

/// Waits for the pacer's next call.
async fn wait(pacer: &Pacer) {
    assert!(
        pacer
            .wait(PACE_KEY, &tokio_util::sync::CancellationToken::new())
            .await
            .is_ok()
    );
}

fn object(value: serde_json::Value) -> Object {
    match serde_json::from_value::<Json>(value) {
        Ok(Json::Object(object)) => object,
        _ => Object::new(),
    }
}

fn reply(status: u16, body: &str) -> Reply {
    Reply {
        answer: Answer {
            earlier_copy_may_have_run: false,
            status,
            content_type: Some("application/json".to_owned()),
            body: body.as_bytes().to_vec(),
            elapsed: Duration::from_millis(5),
            credentials: crate::answer::Credentials::default(),
        },
        retry_after: None,
        challenge: None,
    }
}

#[tokio::test(start_paused = true)]
async fn the_pacer_lets_a_hundred_through_a_minute() {
    let pacer = Pacer::new(PACED_CALLS, PACE_WINDOW);
    let started = Instant::now();
    for _ in 0..PACED_CALLS {
        wait(&pacer).await;
    }
    assert_eq!(Instant::now(), started, "the first hundred do not wait");
    wait(&pacer).await;
    assert_eq!(
        Instant::now().duration_since(started),
        PACE_WINDOW,
        "the 101st waits for the first to leave the window"
    );
    // The window rolls: the next one waits only until the second call leaves it.
    wait(&pacer).await;
    assert_eq!(Instant::now().duration_since(started), PACE_WINDOW);
}

#[tokio::test(start_paused = true)]
async fn the_pacer_rolls_with_time_and_resets() {
    let pacer = Pacer::new(2, Duration::from_secs(10));
    let started = Instant::now();
    wait(&pacer).await;
    tokio::time::advance(Duration::from_secs(4)).await;
    wait(&pacer).await;
    wait(&pacer).await;
    assert_eq!(
        Instant::now().duration_since(started),
        Duration::from_secs(10)
    );
    wait(&pacer).await;
    assert_eq!(
        Instant::now().duration_since(started),
        Duration::from_secs(14)
    );
    pacer.reset();
    let now = Instant::now();
    wait(&pacer).await;
    wait(&pacer).await;
    assert_eq!(Instant::now(), now);
}

#[tokio::test(start_paused = true)]
async fn the_pacer_is_shared_by_every_session_of_the_process() {
    let pacer = shared_pacer();
    assert!(Arc::ptr_eq(&pacer, &shared_pacer()));
    assert_eq!(pacer.limit(), PACED_CALLS);
    assert_eq!(pacer.window(), PACE_WINDOW);
    assert!(Arc::ptr_eq(&Exabeam::new().pacer, &shared_pacer()));
}

#[tokio::test(start_paused = true)]
async fn concurrent_sessions_queue_on_one_pacer() {
    let pacer = Arc::new(Pacer::new(3, Duration::from_secs(60)));
    let started = Instant::now();
    let mut tasks = Vec::new();
    for _ in 0..7 {
        let pacer = Arc::clone(&pacer);
        tasks.push(tokio::spawn(async move {
            wait(&pacer).await;
            Instant::now().duration_since(started)
        }));
    }
    let mut waited = Vec::new();
    for task in tasks {
        waited.push(task.await.unwrap_or_default());
    }
    waited.sort();
    let seconds: Vec<u64> = waited.iter().map(Duration::as_secs).collect();
    assert_eq!(seconds, [0, 0, 0, 60, 60, 60, 120]);
}

#[test]
fn a_429_waits_as_retry_after_asks_else_a_minute() {
    let now: jiff::Timestamp = "2026-11-11T12:00:00Z".parse().unwrap_or_default();
    let wait = |value: Option<&str>| RATE_LIMIT.rate_limit_wait(value, 0, now);
    let minute = Some(DEFAULT_RETRY_AFTER);
    assert_eq!(wait(None), minute);
    for value in ["  ", " 1.5 ", "-3", "inf", "NaN", "soon"] {
        assert_eq!(wait(Some(value)), minute, "{value:?}");
    }
    assert_eq!(wait(Some("7")), Some(Duration::from_secs(7)));
    assert_eq!(wait(Some("301")), Some(crate::retry::MAX_BACKOFF));
    assert_eq!(
        wait(Some("Wed, 11 Nov 2026 12:00:30 GMT")),
        Some(Duration::from_secs(30))
    );
    assert_eq!(
        wait(Some("Wed, 11 Nov 2026 11:00:00 GMT")),
        Some(Duration::ZERO)
    );
    assert_eq!(
        RATE_LIMIT.rate_limit_wait(Some("7"), MAX_RATE_LIMITED, now),
        None
    );
}

#[test]
fn api_errors_do_not_quote_the_bearer() {
    use crate::answer::{TEST_BEARER, answer_to_bearer};
    let answer = answer_to_bearer(&format!(
        r#"{{"errors": [{{"code": "DENIED", "message": "for {TEST_BEARER}"}}]}}"#
    ));
    let reply = Reply {
        answer,
        retry_after: None,
        challenge: None,
    };
    let error = api_error("POST /x", &reply);
    assert!(error.to_string().contains("DENIED: for ***"), "{error}");
    assert!(!error.to_string().contains(TEST_BEARER), "{error}");
    assert!(!format!("{:?}", error.errors).contains(TEST_BEARER));
}

#[test]
fn api_errors_carry_exabeams_details() {
    let error = api_error(
        "POST /x",
        &reply(
            400,
            r#"{"errors": [{"code": "INVALID", "message": " bad query ", "fields": ["query", "name"]},
                {"code": "TOO_LONG"}, {"message": "only words", "fields": "name"}, 3],
               "traceId": "abc"}"#,
        ),
    );
    assert_eq!(error.status, 400);
    assert_eq!(error.errors.len(), 3);
    assert_eq!(error.trace_id.as_deref(), Some("abc"));
    assert_eq!(
        error.detail,
        "INVALID: bad query (fields: query, name); TOO_LONG; only words (fields: name) \
         (traceId abc)"
    );
    assert_eq!(
        error.to_string(),
        format!("POST /x: HTTP 400: {}", error.detail)
    );
    assert_eq!(
        api_error("a", &reply(500, r#"{"message": "boom"}"#)).detail,
        "boom"
    );
    assert_eq!(
        api_error("a", &reply(500, r#"{"error": "bad"}"#)).detail,
        "bad"
    );
    assert_eq!(
        api_error("a", &reply(500, r#"{"traceId": "t"}"#)).detail,
        r#"{"traceId": "t"} (traceId t)"#
    );
    let mut empty = reply(503, "");
    empty.answer.content_type = None;
    let detail = api_error("a", &empty).detail;
    assert!(!detail.is_empty(), "{detail}");
    let html = Reply {
        answer: Answer {
            content_type: Some("text/html".to_owned()),
            ..reply(502, "<html><title>Bad gateway</title></html>").answer
        },
        ..reply(502, "")
    };
    assert!(api_error("a", &html).detail.contains("Bad gateway"));
    assert!(ApiError::new("a", 404, "").not_found());
    assert!(!ApiError::new("a", 400, "").not_found());
}

#[test]
fn an_expired_token_is_read_from_the_body_or_the_challenge() {
    assert!(reply(401, r#"{"message": "Jwt is expired"}"#).token_expired());
    let mut challenge = reply(401, "");
    challenge.challenge =
        Some("Bearer error=\"invalid_token\", error_description=\"EXPIRED\"".into());
    assert!(challenge.token_expired());
    assert!(!reply(401, r#"{"message": "bad key"}"#).token_expired());
}

#[test]
fn a_body_that_is_not_json_is_an_api_error() {
    assert_eq!(reply(200, "").json("a").ok(), Some(None));
    let mut text = reply(200, "<html>no</html>");
    text.answer.content_type = Some("text/html".to_owned());
    assert!(text.json("a").is_err());
    assert!(reply(200, "[1]").json("a").is_ok());
}

#[test]
fn the_name_check_is_exact_and_case_insensitive() {
    let rules = vec![
        object(serde_json::json!({"id": "1", "name": "Failed Logins"})),
        object(serde_json::json!({"id": "2", "name": "Failed logins from outside"})),
        object(serde_json::json!({"id": "3"})),
        object(serde_json::json!({"id": "4", "name": "STRASSE"})),
    ];
    let ids = |name: &str| -> Vec<String> {
        name_matches(&rules, name)
            .iter()
            .map(|rule| rule.get("id").map(Json::to_text).unwrap_or_default())
            .collect()
    };
    assert_eq!(ids("failed logins"), ["1"]);
    assert_eq!(ids("Failed"), Vec::<String>::new());
    assert_eq!(ids("straße"), ["4"]);
}

/// Names compare under full case folding, as `str.casefold()` does, not
/// lowercase plus `ß` (#1930): `ﬁ` folds to `fi` and a final `ς` to `σ`.
#[test]
fn the_name_check_folds_case_fully() {
    let rules = vec![
        object(serde_json::json!({"id": "1", "name": "ﬁle Access 😀"})),
        object(serde_json::json!({"id": "2", "name": "Final ς"})),
        object(serde_json::json!({"id": "3", "name": "Straße é"})),
    ];
    let ids = |name: &str| -> Vec<String> {
        name_matches(&rules, name)
            .iter()
            .map(|rule| rule.get("id").map(Json::to_text).unwrap_or_default())
            .collect()
    };
    assert_eq!(ids("FILE ACCESS 😀"), ["1"]);
    assert_eq!(ids("final σ"), ["2"]);
    assert_eq!(ids("FINAL Σ"), ["2"]);
    assert_eq!(ids("STRASSE É"), ["3"]);
    assert_eq!(ids("Strasse e"), Vec::<String>::new());
}

#[test]
fn the_created_id_is_a_canonical_uuid() {
    let id = |value: serde_json::Value| returned_rule_id(&object(serde_json::json!({"id": value})));
    assert_eq!(
        id(serde_json::json!(" 016DBC1D-A727-43DF-A143-9546DCC81A5A ")),
        Some("016dbc1d-a727-43df-a143-9546dcc81a5a".to_owned())
    );
    assert_eq!(
        id(serde_json::json!("016dbc1da72743dfa1439546dcc81a5a")),
        None
    );
    assert_eq!(
        id(serde_json::json!("{016dbc1d-a727-43df-a143-9546dcc81a5a}")),
        None
    );
    assert_eq!(id(serde_json::json!(42)), None);
    assert_eq!(returned_rule_id(&Object::new()), None);
}

#[test]
fn a_retained_schedule_is_one_the_body_no_longer_sets() {
    let stored = object(serde_json::json!({"scheduleConfig": {"recurrences": [{"x": 1}]}}));
    assert!(schedule_retained(&stored, false));
    assert!(!schedule_retained(&stored, true));
    assert!(!schedule_retained(
        &object(serde_json::json!({"scheduleConfig": {"recurrences": []}})),
        false
    ));
    assert!(schedule_retained(
        &object(serde_json::json!({"scheduleConfig": "on"})),
        false
    ));
    assert!(!schedule_retained(
        &object(serde_json::json!({"scheduleConfig": null})),
        false
    ));
    assert!(!schedule_retained(&Object::new(), false));
}

#[test]
fn selected_columns_are_the_select_list() {
    for (query, columns) in [
        (
            "SELECT user, COUNT(*) AS logins WHERE x GROUP-BY user",
            vec!["user", "logins"],
        ),
        (
            "select distinct host, src_ip | where x",
            vec!["host", "src_ip"],
        ),
        ("SELECT * WHERE x", vec![]),
        ("activity_type:\"app-login\"", vec![]),
        (
            "SELECT CONCAT(a, \"x, y\") AS joined, b FROM t",
            vec!["joined", "b"],
        ),
        ("SELECT a,, b", vec!["a", "b"]),
        ("SELECT 'it\\'s', c", vec!["'it\\'s'", "c"]),
        ("SELECT", vec![]),
        (
            "SELECT é😀, COUNT(😀) AS n WHERE é😀 GROUP-BY é",
            vec!["é😀", "n"],
        ),
        ("é😀 SELECT 😀 | where é", vec![]),
        ("SELECT 😀 | where é", vec!["😀"]),
    ] {
        assert_eq!(selected_columns(query), columns, "{query}");
    }
}

#[test]
fn rows_are_flattened_with_their_total() {
    let read = |body: &str| rows(&crate::reply::read::<Search>(body.as_bytes()).unwrap());
    let (found, total) = read(r#"{"rows": [{"a": {"b": 1}}, 3, {"c": 2}], "totalRows": 10}"#);
    assert_eq!(found.len(), 2);
    assert!(found[0].contains_key("a.b"));
    assert_eq!(total, Some(10));
    let (found, total) = read("[]");
    assert!(found.is_empty());
    assert_eq!(total, None);
    assert_eq!(read(r#"{"totalRows": true}"#).1, None);
}

#[test]
fn errors_display_with_their_code_first() {
    let tenant = TenantError {
        code: UNAUTHORIZED,
        message: "tenant t refused the API key: HTTP 401".to_owned(),
        status: Some(401),
    };
    assert_eq!(
        tenant.to_string(),
        "exabeam_tenant_unauthorized: tenant t refused the API key: HTTP 401"
    );
    let failure = TenantFailure::of(Failure::Tenant(tenant));
    assert_eq!(failure.code, UNAUTHORIZED);
    assert!(matches!(
        failure.into_error("t"),
        ConnectorError::Refused { .. }
    ));
    let failure = TenantFailure::of(Failure::Api(ApiError::new("a", 429, "slow")));
    assert_eq!(failure.code, UNREACHABLE);
    let failure = TenantFailure::of(Failure::NoAnswer(ConnectorError::Cancelled));
    assert!(matches!(failure.into_error("t"), ConnectorError::Cancelled));
    let rejected = failed(&ApiError {
        errors: vec![
            serde_json::from_value(serde_json::json!({"code": "C", "message": "m", "x": 1}))
                .unwrap_or(Json::Null),
        ],
        trace_id: Some("t".to_owned()),
        ..ApiError::new("a", 400, "C: m")
    });
    assert_eq!(rejected.code, "exabeam_request_rejected");
    assert_eq!(
        rejected.fields,
        [
            ("errors", r#"[{"code":"C","message":"m"}]"#.to_owned()),
            ("trace_id", "t".to_owned())
        ]
    );
    assert_eq!(
        failed(&ApiError::new("a", 500, "x")).code,
        "exabeam_request_failed"
    );
    let window = rule_check_window("2026-11-11T12:00:00Z".parse().unwrap_or_default());
    assert_eq!(window.start.to_string(), "2026-11-11T11:45:00Z");
    assert_eq!(http_defaults().timeout, Duration::from_secs(30));
}

/// What `api_error` makes of a body: its detail, how many `errors` it kept and its
/// trace id.
fn refusal(body: &str) -> (String, usize, Option<String>) {
    let error = api_error("a", &reply(400, body));
    (error.detail, error.errors.len(), error.trace_id)
}

#[test]
fn an_errors_member_that_is_no_list_holds_no_error() {
    for errors in ["{}", r#"{"code":"X"}"#, r#""x""#, "null", "7", "true"] {
        let body = format!(r#"{{"errors":{errors},"message":"m"}}"#);
        assert_eq!(refusal(&body), ("m".to_owned(), 0, None), "{body}");
    }
    let (detail, kept, _) = refusal(r#"{"errors":[3,"x",null,[1],{"code":"A"},{}],"message":"m"}"#);
    assert_eq!((detail.as_str(), kept), ("A; ", 2));
}

#[test]
fn an_entry_reads_its_code_message_and_fields_as_each_type_it_may_be() {
    for (entry, expected) in [
        (r#"{"code":"A","message":"m"}"#, "A: m"),
        (r#"{"code":"A"}"#, "A"),
        (r#"{"code":"","message":"m"}"#, "m"),
        (r#"{"code":null,"message":"m"}"#, "m"),
        (r#"{"code":0,"message":"m"}"#, "0: m"),
        (r#"{"code":7}"#, "7"),
        (r#"{"code":["a"],"message":" m "}"#, r#"["a"]: m"#),
        (r#"{"message":7}"#, "7"),
        (r#"{"message":["a",1]}"#, r#"["a",1]"#),
        (r#"{"message":null,"code":"A"}"#, "A"),
        (r#"{"message":"m","fields":[]}"#, "m"),
        (
            r#"{"message":"m","fields":["a",1,null]}"#,
            "m (fields: a, 1, null)",
        ),
        (r#"{"message":"m","fields":"f"}"#, "m (fields: f)"),
        (r#"{"message":"m","fields":""}"#, "m"),
        (r#"{"message":"m","fields":{}}"#, "m"),
        (
            r#"{"message":"m","fields":{"a":1}}"#,
            r#"m (fields: {"a":1})"#,
        ),
        (r#"{"message":"m","fields":7}"#, "m"),
        (r#"{"message":"m","fields":null}"#, "m"),
    ] {
        let body = format!(r#"{{"errors":[{entry}]}}"#);
        let (detail, kept, _) = refusal(&body);
        assert_eq!((detail.as_str(), kept), (expected, 1), "{entry}");
    }
}

#[test]
fn a_refusal_without_errors_says_its_message_then_its_error() {
    for (body, expected) in [
        (r#"{"message":"m","error":"e"}"#, "m"),
        (r#"{"message":"","error":"e"}"#, "e"),
        (r#"{"message":null,"error":"e"}"#, "e"),
        (r#"{"message":[],"error":"e"}"#, "e"),
        (r#"{"message":{},"error":"e"}"#, "e"),
        (r#"{"message":7}"#, "7"),
        (r#"{"message":["a"]}"#, r#"["a"]"#),
        (r#"{"error":{"a":1}}"#, r#"{"a":1}"#),
        (r#"{"error":false}"#, "false"),
        (r#"{"errors":[],"error":"e"}"#, "e"),
        (r#"{"errors":[3],"message":"m"}"#, "m"),
    ] {
        assert_eq!(refusal(body).0, expected, "{body}");
    }
    // Nothing to say: the body is.
    for body in [
        r#"{"message":""}"#,
        r#"{"errors":"x"}"#,
        "{}",
        "[1]",
        "null",
        "7",
        r#""x""#,
    ] {
        assert_eq!(refusal(body).0, body, "{body}");
    }
}

#[test]
fn the_trace_id_is_whatever_is_filled() {
    for (trace, expected) in [
        (r#""abc""#, Some("abc")),
        ("7", Some("7")),
        (r#"["a",1]"#, Some(r#"["a",1]"#)),
        (r#"{"a":1}"#, Some(r#"{"a":1}"#)),
        ("true", Some("true")),
        (r#""""#, None),
        ("null", None),
        ("[]", None),
        ("{}", None),
    ] {
        let (detail, _, found) = refusal(&format!(r#"{{"message":"m","traceId":{trace}}}"#));
        assert_eq!(found.as_deref(), expected, "{trace}");
        let expected_detail =
            expected.map_or_else(|| "m".to_owned(), |id| format!("m (traceId {id})"));
        assert_eq!(detail, expected_detail, "{trace}");
    }
}

#[test]
fn the_bearer_is_masked_in_every_part_an_error_copies() {
    use crate::answer::{TEST_BEARER, answer_to_bearer};
    for body in [
        format!(r#"{{"message":"for {TEST_BEARER}","traceId":"{TEST_BEARER}"}}"#),
        format!(r#"{{"error":"for {TEST_BEARER}","traceId":"{TEST_BEARER}"}}"#),
        format!(
            r#"{{"errors":[{{"code":"{TEST_BEARER}","message":"{TEST_BEARER}","fields":["{TEST_BEARER}"]}}],"traceId":"{TEST_BEARER}"}}"#
        ),
    ] {
        let reply = Reply {
            answer: answer_to_bearer(&body),
            retry_after: None,
            challenge: None,
        };
        let error = api_error("a", &reply);
        let shown = format!("{error} {:?} {:?}", error.errors, error.trace_id);
        assert!(!shown.contains(TEST_BEARER), "{body}: {shown}");
        assert!(shown.contains("***"), "{body}: {shown}");
    }
}

#[test]
fn a_token_is_the_access_token_when_it_is_text() {
    let token =
        |body: &str| token_in(&reply(200, body).answer).map(|token| token.expose().to_owned());
    assert_eq!(
        token(r#"{"access_token":"abc","expires_in":3600}"#),
        Ok("abc".to_owned())
    );
    for body in [
        "{}",
        "[]",
        "null",
        "7",
        r#""abc""#,
        r#"{"access_token":""}"#,
        r#"{"access_token":null}"#,
        r#"{"access_token":7}"#,
        r#"{"access_token":["abc"]}"#,
        r#"{"access_token":{"a":"b"}}"#,
        r#"{"token":"abc"}"#,
    ] {
        assert_eq!(token(body), Err("the answer has no access_token"), "{body}");
    }
    for body in ["", "<html>", r#"{"access_token":"abc"} x"#] {
        assert_eq!(token(body), Err("the answer is not JSON"), "{body}");
    }
}

/// `rows` over a body, as the client reads a search's answer.
fn rows_in(body: &str) -> (Vec<String>, Option<i64>) {
    let (rows, total) = rows(&crate::reply::read::<Search>(body.as_bytes()).unwrap());
    (
        rows.iter()
            .map(|row| Json::Object(row.clone()).to_compact())
            .collect(),
        total,
    )
}

#[test]
fn rows_are_the_objects_of_a_list_and_a_total_is_an_integer() {
    assert_eq!(
        rows_in(r#"{"rows":[{"a":{"b":1,"c":[2]}},3,null,[1],"x",{}],"totalRows":10}"#),
        (
            vec![r#"{"a.b":1,"a.c":[2]}"#.to_owned(), "{}".to_owned()],
            Some(10)
        )
    );
    for rows in ["{}", r#"{"a":1}"#, r#""x""#, "null", "7", "true"] {
        assert_eq!(
            rows_in(&format!(r#"{{"rows":{rows}}}"#)),
            (Vec::new(), None),
            "{rows}"
        );
    }
    for (total, expected) in [
        ("0", Some(0)),
        ("-1", Some(-1)),
        ("9223372036854775807", Some(i64::MAX)),
        ("18446744073709551615", None),
        ("1.0", None),
        (r#""10""#, None),
        ("null", None),
        ("true", None),
        ("[10]", None),
    ] {
        assert_eq!(
            rows_in(&format!(r#"{{"totalRows":{total}}}"#)).1,
            expected,
            "{total}"
        );
    }
    for body in ["[]", "null", "7", r#""x""#, r#"[{"rows":[{"a":1}]}]"#] {
        assert_eq!(rows_in(body), (Vec::new(), None), "{body}");
    }
}

// ---------------------------------------------------------------------------
// `unchanged`: whether a PUT would change nothing.
// ---------------------------------------------------------------------------

fn sent_rule() -> Json {
    serde_json::from_value(serde_json::json!({
        "name": "Spray",
        "description": "d",
        "severity": "high",
        "enabled": true,
        "testMode": false,
        "sequencesConfig": {
            "sequences": [{
                "name": "Failed logins",
                "query": "outcome:\"fail\"",
                "condition": {
                    "triggerOnAnyMatch": false,
                    "groupByOption": true,
                    "groupBy": ["src_ip"],
                    "functionType": "unique_count",
                    "subject": "field",
                    "field": "user",
                    "operator": "more_than",
                    "value": "3",
                    "time": 30,
                    "unit": "minutes"
                }
            }],
            "outcomes": {
                "sendAlertTriage": false,
                "createCase": true,
                "sendEmail": false,
                "case": {"description": "Spray"}
            }
        },
        "suppressConfig": {"suppressOption": false},
        "delayConfig": {"delay": false}
    }))
    .unwrap()
}

/// The rule as the tenant answers it: the body and the members Exabeam
/// writes itself.
fn held_rule() -> Json {
    let mut held = sent_rule();
    let Some(members) = held.as_object_mut() else {
        return held;
    };
    members.insert(
        "id".into(),
        Json::str("016dbc1d-a727-43df-a143-9546dcc81a5a"),
    );
    members.insert("autoDisabled".into(), Json::Bool(false));
    held
}

/// `rule` with the member at `path` (object keys and array indexes) set to
/// `value`, or removed when `value` is `None`.
fn edited(rule: &Json, path: &[&str], value: Option<serde_json::Value>) -> Json {
    let mut raw = serde_json::to_value(rule).unwrap();
    let mut at = &mut raw;
    let (last, parents) = path.split_last().unwrap();
    for step in parents {
        at = match step.parse::<usize>() {
            Ok(index) => &mut at[index],
            Err(_) => &mut at[*step],
        };
    }
    match value {
        Some(value) => at[*last] = value,
        None => {
            at.as_object_mut().unwrap().remove(*last);
        }
    }
    serde_json::from_value(raw).unwrap()
}

#[test]
fn a_rule_held_as_sent_is_unchanged_with_the_members_exabeam_writes() {
    assert!(unchanged(&sent_rule(), &sent_rule()));
    assert!(unchanged(&held_rule(), &sent_rule()));
}

#[test]
fn a_member_that_is_not_a_rule_is_never_unchanged() {
    assert!(!unchanged(&Json::Null, &sent_rule()));
    assert!(!unchanged(&Json::Array(vec![held_rule()]), &sent_rule()));
    assert!(!unchanged(&held_rule(), &Json::Null));
    assert!(!unchanged(&held_rule(), &Json::Object(Object::new())));
    assert!(!unchanged(&Json::Object(Object::new()), &sent_rule()));
}

#[test]
fn each_member_the_body_sends_is_compared() {
    let changed = [
        (vec!["name"], serde_json::json!("Other")),
        (vec!["description"], serde_json::json!("e")),
        (vec!["severity"], serde_json::json!("low")),
        (vec!["enabled"], serde_json::json!(false)),
        (vec!["testMode"], serde_json::json!(true)),
        (
            vec!["sequencesConfig", "sequences", "0", "query"],
            serde_json::json!("outcome:\"success\""),
        ),
        (
            vec!["sequencesConfig", "sequences", "0", "name"],
            serde_json::json!("Other"),
        ),
        (
            vec!["sequencesConfig", "sequences", "0", "condition", "value"],
            serde_json::json!("4"),
        ),
        (
            vec!["sequencesConfig", "sequences", "0", "condition", "time"],
            serde_json::json!(31),
        ),
        (
            vec!["sequencesConfig", "sequences", "0", "condition", "groupBy"],
            serde_json::json!(["src_ip", "user"]),
        ),
        (
            vec!["sequencesConfig", "outcomes", "createCase"],
            serde_json::json!(false),
        ),
        (
            vec!["sequencesConfig", "outcomes", "case", "description"],
            serde_json::json!("Other"),
        ),
        (
            vec!["suppressConfig", "suppressOption"],
            serde_json::json!(true),
        ),
        (vec!["delayConfig", "delay"], serde_json::json!(true)),
    ];
    for (path, value) in changed {
        let held = edited(&held_rule(), &path, Some(value.clone()));
        assert!(!unchanged(&held, &sent_rule()), "{path:?} = {value}");
        // The same edit on the body side is as much a difference.
        let sent = edited(&sent_rule(), &path, Some(value));
        assert!(!unchanged(&held_rule(), &sent), "{path:?}");
    }
}

#[test]
fn a_member_the_body_sends_and_the_tenant_lacks_is_a_difference() {
    for path in [
        vec!["name"],
        vec!["enabled"],
        vec!["testMode"],
        vec!["delayConfig"],
        vec!["sequencesConfig", "sequences", "0", "query"],
        vec!["sequencesConfig", "sequences", "0", "condition", "time"],
        vec!["sequencesConfig", "outcomes", "createCase"],
        vec!["sequencesConfig", "outcomes", "case"],
    ] {
        let held = edited(&held_rule(), &path, None);
        assert!(!unchanged(&held, &sent_rule()), "{path:?}");
    }
}

#[test]
fn a_body_value_that_says_nothing_matches_a_member_the_tenant_lacks() {
    let mut sent = sent_rule();
    let Some(members) = sent.as_object_mut() else {
        return;
    };
    members.insert("scheduleConfig".into(), Json::Null);
    assert!(unchanged(&held_rule(), &sent));
    for silent in [
        Json::Str(String::new()),
        Json::Array(vec![]),
        Json::object([("recurrences", Json::Array(vec![]))]),
    ] {
        let sent = edited(
            &sent,
            &["scheduleConfig"],
            Some(serde_json::to_value(&silent).unwrap()),
        );
        assert!(unchanged(&held_rule(), &sent), "{silent:?}");
    }
    // A flag or a number sent is something, even `false` or `0`.
    for something in [serde_json::json!(false), serde_json::json!(0)] {
        let sent = edited(&sent, &["scheduleConfig"], Some(something.clone()));
        assert!(!unchanged(&held_rule(), &sent), "{something}");
    }
}

#[test]
fn numbers_compare_by_value() {
    let path = ["sequencesConfig", "sequences", "0", "condition", "time"];
    for (held, same) in [
        (serde_json::json!(30.0), true),
        (serde_json::json!(30), true),
        (serde_json::json!(30.5), false),
        (serde_json::json!(3), false),
        // A string is not a number: `"30"` is not `30`.
        (serde_json::json!("30"), false),
    ] {
        let stored = edited(&held_rule(), &path, Some(held.clone()));
        assert_eq!(unchanged(&stored, &sent_rule()), same, "{held}");
        let body = edited(&sent_rule(), &path, Some(held.clone()));
        assert_eq!(unchanged(&held_rule(), &body), same, "sent {held}");
    }
}

#[test]
fn the_values_of_a_condition_are_strings_and_compare_as_text() {
    let path = ["sequencesConfig", "sequences", "0", "condition", "value"];
    let held = edited(&held_rule(), &path, Some(serde_json::json!(3)));
    assert!(!unchanged(&held, &sent_rule()));
    let held = edited(&held_rule(), &path, Some(serde_json::json!("3.0")));
    assert!(!unchanged(&held, &sent_rule()));
}

#[test]
fn lists_compare_item_by_item_in_order() {
    let path = ["sequencesConfig", "sequences", "0", "condition", "groupBy"];
    let sent = edited(
        &sent_rule(),
        &path,
        Some(serde_json::json!(["src_ip", "user"])),
    );
    let same = edited(
        &held_rule(),
        &path,
        Some(serde_json::json!(["src_ip", "user"])),
    );
    assert!(unchanged(&same, &sent));
    let swapped = edited(
        &held_rule(),
        &path,
        Some(serde_json::json!(["user", "src_ip"])),
    );
    assert!(!unchanged(&swapped, &sent));
    let shorter = edited(&held_rule(), &path, Some(serde_json::json!(["src_ip"])));
    assert!(!unchanged(&shorter, &sent));
    let longer = edited(
        &held_rule(),
        &path,
        Some(serde_json::json!(["src_ip", "user", "host"])),
    );
    assert!(!unchanged(&longer, &sent));
}

#[test]
fn a_second_sequence_the_body_lacks_is_a_difference() {
    let path = ["sequencesConfig", "sequences"];
    let mut two = serde_json::to_value(sent_rule()).unwrap()["sequencesConfig"]["sequences"]
        .as_array()
        .unwrap()
        .clone();
    two.push(two[0].clone());
    let held = edited(&held_rule(), &path, Some(serde_json::Value::Array(two)));
    assert!(!unchanged(&held, &sent_rule()));
}

#[test]
fn a_held_member_the_body_omits_follows_the_replace() {
    // A schedule the block dropped is kept until it is cleared: a difference.
    let schedule = serde_json::json!({"recurrences": [{"recurrenceType": "DAILY"}]});
    let mut held = held_rule();
    held.as_object_mut().unwrap().insert(
        "scheduleConfig".into(),
        serde_json::from_value(schedule).unwrap(),
    );
    assert!(!unchanged(&held, &sent_rule()));
    // An empty schedule is nothing.
    for empty in [
        serde_json::json!(null),
        serde_json::json!({"recurrences": []}),
        serde_json::json!({}),
    ] {
        let held = edited(&held_rule(), &["scheduleConfig"], Some(empty.clone()));
        assert!(unchanged(&held, &sent_rule()), "{empty}");
    }
    // An outcome a person added in the console and the body leaves out.
    let held = edited(
        &held_rule(),
        &["sequencesConfig", "outcomes", "alertTriage"],
        Some(serde_json::json!({"name": "A"})),
    );
    assert!(!unchanged(&held, &sent_rule()));
    let held = edited(
        &held_rule(),
        &["sequencesConfig", "outcomes", "alertTriage"],
        Some(serde_json::json!(null)),
    );
    assert!(unchanged(&held, &sent_rule()));
    // A suppression left over while the body turns it off.
    let held = edited(
        &held_rule(),
        &["suppressConfig", "suppressTime"],
        Some(serde_json::json!(1)),
    );
    assert!(!unchanged(&held, &sent_rule()));
    // A flag the body leaves out, held at its default `false`.
    let held = edited(
        &held_rule(),
        &["suppressConfig", "granularSuppressOption"],
        Some(serde_json::json!(false)),
    );
    assert!(unchanged(&held, &sent_rule()));
    let held = edited(
        &held_rule(),
        &["suppressConfig", "granularSuppressOption"],
        Some(serde_json::json!(true)),
    );
    assert!(!unchanged(&held, &sent_rule()));
}

#[test]
fn only_the_members_the_tenant_is_known_to_write_are_ignored() {
    let held = edited(&held_rule(), &["id"], Some(serde_json::json!("another")));
    assert!(unchanged(&held, &sent_rule()));
    // So are the other members of the documented `RuleDetail` no request sets.
    for (key, value) in [
        ("type", serde_json::json!("custom")),
        ("author", serde_json::json!("someone")),
        ("lastModifier", serde_json::json!("someone")),
        ("createdAt", serde_json::json!("2026-11-02T08:15:00Z")),
        ("updatedAt", serde_json::json!("2026-11-03T08:15:00Z")),
        ("lastTriggeredAt", serde_json::json!("2026-11-04T08:15:00Z")),
        ("timesTriggered", serde_json::json!(12)),
        ("timesSuppressed", serde_json::json!(3)),
    ] {
        let held = edited(&sent_rule(), &[key], Some(value));
        assert!(unchanged(&held, &sent_rule()), "{key}");
    }
    // Any other member the body omits is compared: its read form is unknown.
    for (key, value) in [
        ("createdBy", serde_json::json!("someone")),
        ("modifiedAt", serde_json::json!(1)),
        ("version", serde_json::json!(7)),
    ] {
        let held = edited(&sent_rule(), &[key], Some(value));
        assert!(!unchanged(&held, &sent_rule()), "{key}");
    }
    // Unless it is empty.
    let held = edited(&sent_rule(), &["version"], Some(serde_json::json!(null)));
    assert!(unchanged(&held, &sent_rule()));
}

#[test]
fn a_rule_exabeam_stopped_is_a_difference_unless_the_body_keeps_it_disabled() {
    let stopped = edited(
        &held_rule(),
        &["autoDisabled"],
        Some(serde_json::json!(true)),
    );
    assert!(!unchanged(&stopped, &sent_rule()));
    // Disabling a stopped rule changes nothing more than it is.
    let disabled = edited(&sent_rule(), &["enabled"], Some(serde_json::json!(false)));
    let held = edited(&stopped, &["enabled"], Some(serde_json::json!(false)));
    assert!(unchanged(&held, &disabled));
    // A body that says nothing of `enabled` is not a disable.
    let silent = edited(&sent_rule(), &["enabled"], None);
    assert!(!unchanged(&stopped, &silent));
}

// ---------------------------------------------------------------------------
// Drift's verdict.
// ---------------------------------------------------------------------------

fn request(expect: crate::connector::Expect, disabled: bool) -> crate::connector::AuditRequest {
    crate::connector::AuditRequest {
        uuid: None,
        rule_id: "id".into(),
        expect,
        disabled,
        body: if disabled {
            edited(&sent_rule(), &["enabled"], Some(serde_json::json!(false)))
        } else {
            sent_rule()
        },
        compiled: None,
    }
}

#[test]
fn an_absent_rule_is_missing_unless_it_is_expected_disabled_or_gone() {
    use crate::connector::{AuditState, Expect};
    let state = |expect, disabled| audit_held(&request(expect, disabled), None).state;
    assert_eq!(state(Expect::Present, false), AuditState::Missing);
    assert_eq!(state(Expect::Present, true), AuditState::InSync);
    assert_eq!(state(Expect::Absent, false), AuditState::InSync);
    // A present rule is judged by `unchanged`, disabled or not.
    let held = held_rule();
    let audit = audit_held(&request(Expect::Present, true), Some(&held));
    assert_eq!(audit.state, AuditState::Drifted);
    let audit = audit_held(&request(Expect::Absent, false), Some(&held));
    assert_eq!(audit.state, AuditState::Lingering);
}

#[test]
fn a_stopped_rule_is_drifted_at_its_own_member_unless_expected_disabled() {
    use crate::connector::{AuditState, Expect};
    let stopped = edited(
        &held_rule(),
        &["autoDisabled"],
        Some(serde_json::json!(true)),
    );
    let audit = audit_held(&request(Expect::Present, false), Some(&stopped));
    assert_eq!(audit.state, AuditState::Drifted);
    assert!(
        audit
            .differences
            .iter()
            .any(|difference| difference.path == "autoDisabled")
    );
    let held = edited(&stopped, &["enabled"], Some(serde_json::json!(false)));
    let audit = audit_held(&request(Expect::Present, true), Some(&held));
    assert_eq!(audit.state, AuditState::InSync);
    assert!(audit.differences.is_empty());
}

#[test]
fn only_an_error_body_that_names_the_rule_is_exabeams_not_found() {
    let id = "016dbc1d-a727-43df-a143-9546dcc81a5a";
    let named =
        format!(r#"{{"errors":[{{"code":"c","message":"Rule {id} not found"}}],"traceId":"t"}}"#);
    assert!(is_rule_not_found(&reply(404, &named), id));
    // The id's case does not matter.
    assert!(is_rule_not_found(
        &reply(404, &named.replace(id, &id.to_uppercase())),
        id
    ));
    // Another rule's, an error naming nothing, or no error at all is the route's.
    let other = named.replace("016dbc1d", "ffffffff");
    for body in [
        other.as_str(),
        r#"{"errors":[{"code":"c","message":"not found"}]}"#,
        "",
        "not json",
        "{}",
        r#"{"errors":[]}"#,
        r#"{"errors":7}"#,
        "[]",
    ] {
        assert!(!is_rule_not_found(&reply(404, body), id), "{body}");
    }
    assert!(!is_rule_not_found(&reply(404, &named), ""));
}

/// The explanation lists what `unchanged` rejects: removing any flag the
/// body sends from the held rule is drift with that member named.
#[test]
fn a_sent_flag_the_tenant_lacks_is_listed_wherever_it_is() {
    use crate::connector::{AuditState, Expect};
    fn flags(value: &Json, at: &mut Vec<String>, found: &mut Vec<Vec<String>>) {
        match value {
            Json::Object(members) => {
                for (key, member) in members {
                    at.push(key.clone());
                    if matches!(member, Json::Bool(_)) {
                        found.push(at.clone());
                    }
                    flags(member, at, found);
                    at.pop();
                }
            }
            Json::Array(items) => {
                for (index, item) in items.iter().enumerate() {
                    at.push(format!("[{index}]"));
                    flags(item, at, found);
                    at.pop();
                }
            }
            _ => {}
        }
    }
    for fixture in [
        "../../tests/fixtures/exabeam/rule-exabeam-threshold-1.0.create.api.json",
        "../../tests/fixtures/exabeam/rule-exabeam-sequence-1.0.create.api.json",
    ] {
        let text =
            std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture))
                .unwrap();
        let sent: Json = serde_json::from_str(&text).unwrap();
        let sent = sent.get("body").cloned().unwrap();
        let mut paths = Vec::new();
        flags(&sent, &mut Vec::new(), &mut paths);
        assert!(!paths.is_empty());
        for path in paths {
            let mut held = serde_json::to_value(&sent).unwrap();
            let mut cursor = &mut held;
            for (index, step) in path.iter().enumerate() {
                if index + 1 == path.len() {
                    cursor.as_object_mut().unwrap().remove(step);
                } else if let Some(number) = step.strip_prefix('[') {
                    let number: usize = number.trim_end_matches(']').parse().unwrap();
                    cursor = &mut cursor[number];
                } else {
                    cursor = &mut cursor[step.as_str()];
                }
            }
            let held: Json = serde_json::from_value(held).unwrap();
            let request = crate::connector::AuditRequest {
                uuid: None,
                rule_id: "id".into(),
                expect: Expect::Present,
                disabled: false,
                body: sent.clone(),
                compiled: None,
            };
            let audit = audit_held(&request, Some(&held));
            let rejected = !unchanged(&held, &sent);
            // `true` flags and `false` flags alike: the verdict and the
            // explanation agree.
            assert_eq!(audit.state == AuditState::Drifted, rejected, "{path:?}");
            assert_eq!(!audit.differences.is_empty(), rejected, "{path:?}");
        }
    }
}

/// `false_is_empty` is `true`: `unchanged` accepts a held `false` the body
/// omits (the default of an omitted flag), so the explanation must not list
/// it, while a sent `false` the tenant lacks is listed (`required`).
#[test]
fn a_held_false_the_body_omits_is_no_difference_and_a_sent_false_the_tenant_lacks_is() {
    use crate::connector::{AuditState, Expect};
    let held = edited(&held_rule(), &["handled"], Some(serde_json::json!(false)));
    assert!(unchanged(&held, &sent_rule()));
    let audit = audit_held(&request(Expect::Present, false), Some(&held));
    assert_eq!(audit.state, AuditState::InSync);
    assert!(audit.differences.is_empty());
    let held = edited(&held_rule(), &["testMode"], None);
    assert!(!unchanged(&held, &sent_rule()));
    let audit = audit_held(&request(Expect::Present, false), Some(&held));
    assert_eq!(audit.state, AuditState::Drifted);
    assert_eq!(audit.differences.len(), 1);
}

const MARK_UUID: &str = "0e0b1c1e-5f4b-4c3a-9a56-1d2f3a4b5c6d";

#[test]
fn marked_ids_are_the_matching_rules_ids_in_order() {
    let mark = format!("opentide: {MARK_UUID}");
    let rules = vec![
        object(serde_json::json!({"id": "a", "description": "plain"})),
        object(serde_json::json!({"id": " b ", "description": format!("x\n{mark}")})),
        object(serde_json::json!({"id": "c", "description": format!("{mark}-extra")})),
        object(serde_json::json!({"id": "d", "description": mark})),
    ];
    assert_eq!(marked_ids(&rules, MARK_UUID), ["b", "d"]);
    assert_eq!(marked_ids(&rules[..2], MARK_UUID), ["b"]);
    assert_eq!(marked_ids(&rules[..1], MARK_UUID), Vec::<String>::new());
    assert_eq!(marked_ids(&[], MARK_UUID), Vec::<String>::new());
}

#[test]
fn marked_ids_read_the_last_non_empty_line_in_exact_case() {
    let mark = format!("opentide: {MARK_UUID}");
    let rules = vec![
        object(serde_json::json!({"id": "last", "description": format!("t\n{mark}\n\n")})),
        object(serde_json::json!({"id": "middle", "description": format!("{mark}\nmore")})),
        object(serde_json::json!({
            "id": "upper",
            "description": format!("opentide: {}", MARK_UUID.to_uppercase())
        })),
        object(serde_json::json!({"id": "longer", "description": format!("{mark}0")})),
        object(serde_json::json!({"id": "mention", "description": format!("see {mark}")})),
    ];
    assert_eq!(marked_ids(&rules, MARK_UUID), ["last"]);
}

#[test]
fn marked_ids_skip_a_rule_without_a_text_description_or_an_id() {
    let mark = format!("opentide: {MARK_UUID}");
    let rules = vec![
        object(serde_json::json!({"id": "a"})),
        object(serde_json::json!({"id": "b", "description": null})),
        object(serde_json::json!({"id": "c", "description": 7})),
        object(serde_json::json!({"description": mark})),
        object(serde_json::json!({"id": "  ", "description": mark})),
        object(serde_json::json!({"id": "ok", "description": mark})),
    ];
    assert_eq!(marked_ids(&rules, MARK_UUID), ["ok"]);
}

#[test]
fn a_marked_id_is_the_canonical_lower_case_uuid() {
    let mark = format!("opentide: {MARK_UUID}");
    let rules = vec![
        object(serde_json::json!({
            "id": " 016DBC1D-A727-43DF-A143-9546DCC81A5A ",
            "description": mark
        })),
        object(serde_json::json!({"id": "not-a-uuid", "description": mark})),
    ];
    assert_eq!(
        marked_ids(&rules, MARK_UUID),
        ["016dbc1d-a727-43df-a143-9546dcc81a5a", "not-a-uuid"]
    );
}

#[test]
fn a_bare_list_wrapper_with_no_extra_member_is_whole() {
    assert_eq!(
        incomplete(&object(serde_json::json!({"rules": []})), 0),
        None
    );
    assert_eq!(
        incomplete(&object(serde_json::json!({"items": [1, 2], "total": 2})), 2),
        None
    );
}

#[test]
fn a_paging_member_holding_something_makes_the_list_incomplete() {
    for wrapper in [
        serde_json::json!({"next": "https://x/rules?page=2"}),
        serde_json::json!({"nextPageToken": "abc"}),
        serde_json::json!({"next_page": "abc"}),
        serde_json::json!({"cursor": 3}),
        serde_json::json!({"hasMore": true}),
        serde_json::json!({"links": {"next": "x"}}),
        serde_json::json!({"Paging": {"page": 1}}),
        serde_json::json!({"continuation-token": "t"}),
    ] {
        let found = incomplete(&object(wrapper.clone()), 1);
        assert!(found.is_some(), "{wrapper}");
    }
    let found = incomplete(&object(serde_json::json!({"nextPageToken": "abc"})), 1).unwrap();
    assert!(found.contains("nextPageToken"), "{found}");
}

#[test]
fn a_paging_member_saying_there_is_no_next_page_is_no_paging() {
    for wrapper in [
        serde_json::json!({"next": null}),
        serde_json::json!({"nextPageToken": ""}),
        serde_json::json!({"hasMore": false}),
        serde_json::json!({"links": []}),
        serde_json::json!({"paging": {}}),
    ] {
        assert_eq!(incomplete(&object(wrapper.clone()), 1), None, "{wrapper}");
    }
}

#[test]
fn a_count_that_is_not_the_number_of_items_makes_the_list_incomplete() {
    for count in [
        serde_json::json!({"total": 3}),
        serde_json::json!({"count": 1}),
        serde_json::json!({"totalCount": "5"}),
        serde_json::json!({"total_items": 0}),
        serde_json::json!({"total": null}),
        serde_json::json!({"total": -2}),
        serde_json::json!({"total": 2.5}),
        serde_json::json!({"numFound": 18_446_744_073_709_551_615_u64}),
    ] {
        let found = incomplete(&object(count.clone()), 2);
        assert!(found.is_some(), "{count}");
    }
    let found = incomplete(&object(serde_json::json!({"total": 3})), 2).unwrap();
    assert_eq!(found, "the answer's total (3) is not the 2 rules it lists");
    for count in [
        serde_json::json!({"total": 2}),
        serde_json::json!({"count": "2"}),
        serde_json::json!({"totalCount": " 2 "}),
        serde_json::json!({"totalElements": 2}),
    ] {
        assert_eq!(incomplete(&object(count.clone()), 2), None, "{count}");
    }
}

/// A failure that is the request's recreate refusal, its code and its
/// message both, is the refusal as it was given (its status and fields);
/// one that shares only the code or only the message is its own.
#[test]
fn only_the_refusal_itself_is_reported_as_the_refusal() {
    let refusal = DeployFailure::new("deployment_state_unpersisted", "state is read-only")
        .with_status(409)
        .with_field("shard", "r.json");
    let failed = |code, message: &str| {
        let mut outcome = RuleOutcome::new();
        outcome.failure = Some(Event::new(code, message).with("detail", "d"));
        reported(
            outcome,
            "r1",
            Operation::Update,
            Some(&refusal),
            &|failure: DeployFailure| {
                failure
                    .with_field("platform", PLATFORM)
                    .with_field("tenant", "lab")
            },
        )
        .unwrap_err()
        .failure
    };
    let located = |failure: DeployFailure| {
        failure
            .with_field("platform", PLATFORM)
            .with_field("tenant", "lab")
            .with_field("detail", "d")
    };
    assert_eq!(
        failed("deployment_state_unpersisted", "state is read-only"),
        located(refusal.clone())
    );
    for (code, message) in [
        ("deployment_state_unpersisted", "another reason"),
        ("exabeam_name_conflict", "state is read-only"),
        ("exabeam_name_conflict", "another reason"),
    ] {
        assert_eq!(
            failed(code, message),
            located(DeployFailure::new(code, message)),
            "{code}: {message}"
        );
    }
}
