//! The warnings of V9 and V10 on the spec's cases and their near misses, which cross-check
//! the contracts themselves.

#![expect(clippy::unwrap_used, reason = "a test fails by panicking")]

use opentide_wiz::{Json, check_filters};

fn found(text: &str) -> Vec<(&'static str, String)> {
    let filters: Json = serde_json::from_str(text).unwrap();
    check_filters(&filters)
        .into_iter()
        .map(|p| (p.code.as_str(), p.path))
        .collect()
}

fn paths(code: &str, text: &str) -> Vec<String> {
    found(text)
        .into_iter()
        .filter(|(c, _)| *c == code)
        .map(|(_, path)| path)
        .collect()
}

fn never(text: &str) -> Vec<String> {
    paths("wiz_filter_never_matches", text)
}

fn name(leaf: &str) -> String {
    format!(r#"{{"actor": {{"name": {leaf}}}}}"#)
}

#[test]
fn an_int_is_a_whole_number() {
    let key = "IPMetaAutonomousSystemNumber";
    let filter = |value: &str| format!(r#"{{"actor": {{"{key}": {{"greaterThan": {value}}}}}}}"#);
    for good in ["1", "-9223372036854775808", "9223372036854775807"] {
        assert_eq!(found(&filter(good)), [], "{good}");
    }
    for bad in ["1.5", "1.0", "9223372036854775808", "1e30", "\"1\""] {
        assert_eq!(
            found(&filter(bad)),
            [("wiz_filter_value", format!(".actor.{key}.greaterThan"))],
            "{bad}"
        );
    }
    // A float stays a number.
    assert_eq!(
        found(r#"{"networkConnectionBytesTransferred": {"greaterThan": 1.5}}"#),
        []
    );
}

#[test]
fn one_leaf_never_matches() {
    for leaf in [
        r#"{"isSet": false, "equals": ["a"]}"#,
        r#"{"isSet": false, "startsWith": ["a"]}"#,
        r#"{"isSet": false, "endsWith": ["a"]}"#,
        r#"{"isSet": false, "contains": ["a"]}"#,
        r#"{"isSet": false, "containsAll": ["a"]}"#,
        r#"{"equals": ["a"], "notEquals": ["a", "b"]}"#,
        r#"{"equals": ["ab"], "doesNotStartWith": ["a"]}"#,
        r#"{"equals": ["ab"], "doesNotEndWith": ["b"]}"#,
        r#"{"equals": ["ab", "cb"], "doesNotContain": ["b"]}"#,
        r#"{"equals": ["ab"], "startsWith": ["b"]}"#,
        r#"{"equals": ["ab"], "endsWith": ["a"]}"#,
        r#"{"equals": ["ab"], "contains": ["x"]}"#,
        r#"{"equals": ["ab"], "containsAll": ["a", "x"]}"#,
        r#"{"startsWith": ["ab", "ac"], "doesNotStartWith": ["a"]}"#,
        r#"{"endsWith": ["ab"], "doesNotEndWith": ["b"]}"#,
        r#"{"contains": ["abc"], "doesNotContain": ["b"]}"#,
    ] {
        assert_eq!(never(&name(leaf)), [".actor.name"], "{leaf}");
    }
}

#[test]
fn a_near_miss_does_not_warn() {
    for leaf in [
        r#"{"isSet": false, "notEquals": ["a"]}"#,
        r#"{"isSet": false, "doesNotContain": ["a"]}"#,
        r#"{"isSet": true, "equals": ["a"]}"#,
        r#"{"isSet": false, "equals": [""]}"#,
        r#"{"isSet": false, "equals": ["a", ""]}"#,
        r#"{"isSet": false, "matchesRegex": ["a"]}"#,
        r#"{"equals": ["Admin"], "notEquals": ["admin"]}"#,
        r#"{"equals": ["a", "b"], "notEquals": ["a"]}"#,
        r#"{"equals": ["Ab"], "doesNotStartWith": ["a"]}"#,
        r#"{"equals": ["AB"], "startsWith": ["a"]}"#,
        r#"{"equals": ["é"], "startsWith": ["É"]}"#,
        r#"{"equals": ["a"], "contains": ["é"]}"#,
        r#"{"equals": ["é"], "contains": ["a"]}"#,
        r#"{"equals": ["ab"], "containsAll": ["b", "a"]}"#,
        r#"{"startsWith": ["ab", "c"], "doesNotStartWith": ["a"]}"#,
        r#"{"startsWith": ["Ab"], "doesNotStartWith": ["a"]}"#,
        r#"{"startsWith": ["a"], "doesNotStartWith": ["ab"]}"#,
        r#"{"startsWith": ["a"], "endsWith": ["b"]}"#,
    ] {
        assert_eq!(never(&name(leaf)), Vec::<String>::new(), "{leaf}");
    }
}

#[test]
fn numbers_and_times() {
    let number = ".actor.IPMetaAutonomousSystemNumber";
    let float = ".networkConnectionBytesTransferred";
    for (key, ops, warns) in [
        (number, r#"{"greaterThan": 6, "lessThan": 5}"#, true),
        (number, r#"{"greaterThan": -5, "lessThan": -6}"#, true),
        (number, r#"{"greaterThan": 5, "lessThan": 5}"#, false),
        (number, r#"{"greaterThan": 4, "lessThan": 5}"#, false),
        (number, r#"{"equals": [1], "notEquals": [1]}"#, true),
        (number, r#"{"isSet": false, "greaterThan": 1}"#, false),
        (number, r#"{"isSet": false, "lessThan": 1}"#, false),
        (float, r#"{"greaterThan": 1.5, "lessThan": 1}"#, true),
        (float, r#"{"greaterThan": 1, "lessThan": 1.5}"#, false),
        (float, r#"{"greaterThan": -1.5, "lessThan": -2}"#, true),
        (float, r#"{"greaterThan": 0.0, "lessThan": -0.0}"#, false),
        (float, r#"{"greaterThan": 3, "lessThan": 2.5}"#, true),
        (
            float,
            r#"{"greaterThan": 9007199254740992, "lessThan": 9007199254740991}"#,
            true,
        ),
        (float, r#"{"equals": [1], "notEquals": [1.0]}"#, true),
    ] {
        let text = key
            .trim_start_matches('.')
            .rsplit('.')
            .fold(ops.to_owned(), |inner, part| {
                format!("{{{part:?}: {inner}}}")
            });
        let want = if warns { vec![key.to_owned()] } else { vec![] };
        assert_eq!(never(&text), want, "{text}");
    }
    for (after, before, warns) in [
        ("2026-01-02T00:00:00Z", "2026-01-01T00:00:00Z", true),
        ("2026-01-01T00:00:00.5Z", "2026-01-01T00:00:00Z", true),
        ("2026-03-01T00:00:00Z", "2026-02-28T23:59:59Z", true),
        ("2026-01-01T00:00:00Z", "2026-01-01T00:00:00Z", false),
        ("2026-01-01T01:00:00+01:00", "2026-01-01T00:00:00Z", false),
        ("2026-01-01T00:00:00-01:00", "2026-01-01T00:30:00Z", true),
        ("2026-01-01T00:00:00Z", "2026-01-02T00:00:00Z", false),
    ] {
        let text = format!(r#"{{"timestamp": {{"after": "{after}", "before": "{before}"}}}}"#);
        assert_eq!(!never(&text).is_empty(), warns, "{text}");
    }
}

#[test]
fn ranges() {
    for (inside, outside, warns) in [
        (
            r#"["10.1.0.0/16", "10.2.3.4/32"]"#,
            r#"["10.0.0.0/8"]"#,
            true,
        ),
        (r#"["2001:db8:1::/48"]"#, r#"["2001:db8::/32"]"#, true),
        (
            r#"["2001:db8::1"]"#,
            r#"["2001:0DB8:0:0:0:0:0:1/128"]"#,
            true,
        ),
        (r#"["10.0.0.0/8"]"#, r#"["10.1.0.0/16"]"#, false),
        (
            r#"["10.0.0.0/8"]"#,
            r#"["10.0.0.0/9", "10.128.0.0/9"]"#,
            false,
        ),
        (
            r#"["10.1.0.0/16", "192.0.2.0/24"]"#,
            r#"["10.0.0.0/8"]"#,
            false,
        ),
        (r#"["office"]"#, r#"["0.0.0.0/0"]"#, false),
        (r#"["::/0"]"#, r#"["0.0.0.0/0"]"#, false),
    ] {
        let text = format!(
            r#"{{"actor": {{"IPCIDR": {{"isInRange": {inside}, "isNotInRange": {outside}}}}}}}"#
        );
        assert_eq!(!never(&text).is_empty(), warns, "{text}");
    }
    let two = |a: &str, b: &str| {
        let leaf = |net: &str| format!(r#"{{"actor": {{"IPCIDR": {{"isInRange": [{net}]}}}}}}"#);
        never(&format!(r#"{{"and": [{}, {}]}}"#, leaf(a), leaf(b)))
    };
    assert_eq!(two(r#""10.0.0.0/8""#, r#""192.0.2.0/24""#), [""]);
    assert_eq!(two(r#""2001:db8::/32""#, r#""10.0.0.0/8""#), [""]);
    assert_eq!(
        two(r#""10.0.0.0/8", "192.0.2.0/24""#, r#""192.0.2.1/32""#),
        Vec::<String>::new()
    );
    // An IPv4-mapped range may be read as its IPv4 addresses.
    assert_eq!(
        two(r#""::ffff:0:0/96""#, r#""10.0.0.0/8""#),
        Vec::<String>::new()
    );
}

#[test]
fn a_field_with_several_values_is_not_checked() {
    for text in [
        r#"{"imageName": {"isSet": false, "equals": ["a"]}}"#,
        r#"{"imageName": {"equals": ["a"], "notEquals": ["a"]}}"#,
        // A CloudEventStringArrayFilter with two equals.
        r#"{"and": [{"imageName": {"equals": ["a"]}}, {"imageName": {"equals": ["b"]}}]}"#,
        r#"{"and": [{"resource": {"applicationService": {"equals": ["a"]}}},
                    {"resource": {"applicationService": {"equals": ["b"]}}}]}"#,
    ] {
        assert_eq!(never(text), Vec::<String>::new(), "{text}");
    }
}

#[test]
fn a_kind_of_kinds_is_read_field_by_field() {
    let text = r#"{"statusDetails": {"providerErrorCode": {"equals": ["a"], "notEquals": ["a"]}}}"#;
    assert_eq!(never(text), [".statusDetails.providerErrorCode"]);
}

#[test]
fn two_leaves_of_a_key_are_one() {
    let leaf = |ops: &str| name(ops);
    let both = |a: &str, b: &str| never(&format!(r#"{{"and": [{}, {}]}}"#, leaf(a), leaf(b)));
    assert_eq!(both(r#"{"equals": ["a"]}"#, r#"{"equals": ["b"]}"#), [""]);
    assert_eq!(both(r#"{"isSet": false}"#, r#"{"equals": ["a"]}"#), [""]);
    for (a, b) in [
        ("Admin", "admin"),
        // Non-ASCII strings are not folded.
        ("é", "É"),
    ] {
        let ops = |v: &str| format!(r#"{{"equals": ["{v}"]}}"#);
        assert_eq!(both(&ops(a), &ops(b)), Vec::<String>::new(), "{a} {b}");
    }
    let a = r#"{"equals": ["a"]}"#;
    let b = r#"{"equals": ["b"]}"#;
    let text = format!(r#"{{"actor": {{"name": {a}}}, "or": [{}]}}"#, leaf(b));
    assert_eq!(never(&text), [".or", ".or.0"]);
    let text = format!(
        r#"{{"actor": {{"name": {a}}}, "or": [{}, {}]}}"#,
        leaf(b),
        leaf(a)
    );
    assert_eq!(never(&text), [".or.0"]);
    // Siblings of an `or` do not hold together.
    let text = format!(r#"{{"or": [{}, {}]}}"#, leaf(a), leaf(b));
    assert_eq!(never(&text), Vec::<String>::new());
}

#[test]
fn every_group_of_an_or() {
    let dead = name(r#"{"isSet": false, "equals": ["a"]}"#);
    let live = r#"{"actor": {"MFA": {"equals": false}}}"#;
    assert_eq!(
        never(&format!(r#"{{"or": [{dead}, {dead}]}}"#)),
        [".or", ".or.0.actor.name", ".or.1.actor.name"]
    );
    assert_eq!(
        never(&format!(r#"{{"or": [{dead}, {live}]}}"#)),
        [".or.0.actor.name"]
    );
}

fn raw(path: &str, ops: &str) -> String {
    let path = serde_json::to_string(path).unwrap();
    format!(r#"{{"rawAuditLogRecordPath": {{"path": {path}, {ops}}}}}"#)
}

#[test]
fn a_raw_record_path_is_checked_for_is_set_alone() {
    let aws = r#""origin": {"equals": ["AWS_CLOUDTRAIL"]}, "rawAuditLogRecordPath""#;
    for (path, ops, warns) in [
        ("$.a", r#""isSet": false, "equals": ["x"]"#, true),
        ("$['a'][0]", r#""isSet": false, "equals": ["x"]"#, true),
        ("$.a", r#""isSet": false, "equals": [""]"#, false),
        ("$.a", r#""equals": ["x"], "notEquals": ["x"]"#, false),
        ("$.a", r#""greaterThan": 6, "lessThan": 5"#, false),
        ("$.a[*]", r#""isSet": false, "equals": ["x"]"#, false),
    ] {
        let text = raw(path, ops).replace(r#""rawAuditLogRecordPath""#, aws);
        let text = format!("{{{}", text.strip_prefix('{').unwrap());
        assert_eq!(!never(&text).is_empty(), warns, "{text}");
    }
    let both = |a: &str, b: &str| never(&format!(r#"{{"and": [{a}, {b}]}}"#));
    let unset = raw("$.a", r#""isSet": false"#);
    let y = r#""equals": ["y"]"#;
    assert_eq!(both(&unset, &raw("$.a", y)), [""]);
    assert_eq!(both(&unset, &raw("$.b", y)), Vec::<String>::new());
}

fn origin(filters: &str) -> Vec<String> {
    paths("wiz_filter_path_origin", filters)
}

#[test]
fn the_source_of_a_path() {
    let leaf = |path: &str| raw(path, r#""isSet": true"#);
    let with = |origin: &str, rest: &str| {
        format!(
            r#"{{"origin": {origin}, {}"#,
            rest.strip_prefix('{').unwrap()
        )
    };
    let aws = r#"{"equals": ["AWS_CLOUDTRAIL"]}"#;
    let gcp = r#"{"equals": ["GCP_AUDIT_LOGS"]}"#;
    let either = r#"{"equals": ["AWS_CLOUDTRAIL", "GCP_AUDIT_LOGS"]}"#;
    let azure = r#"{"equals": ["AZURE_ACTIVITY_LOGS"]}"#;
    let one_unpublished = r#"{"equals": ["AZURE_ACTIVITY_LOGS", "GCP_AUDIT_LOGS"]}"#;
    let here = leaf("$.userIdentity.type");
    let other = leaf("$.protoPayload");
    let none = Vec::<String>::new();
    let at = vec![".rawAuditLogRecordPath.path".to_owned()];
    assert_eq!(origin(&with(aws, &here)), none);
    assert_eq!(origin(&with(aws, &leaf("$['eventName']"))), none);
    assert_eq!(origin(&here), at);
    assert_eq!(
        origin(&with(r#"{"notEquals": ["AWS_CLOUDTRAIL"]}"#, &here)),
        at
    );
    assert_eq!(origin(&with(aws, &other)), at);
    assert_eq!(origin(&with(either, &other)), none);
    assert_eq!(origin(&with(either, &leaf("$.nope"))), at);
    assert_eq!(origin(&with(azure, &leaf("$.nope"))), none);
    assert_eq!(origin(&with(one_unpublished, &leaf("$.nope"))), none);
    assert_eq!(origin(&with(aws, &leaf("$..x"))), none);
    // An origin not in the table has no record to check against.
    assert_eq!(
        origin(&with(
            r#"{"equals": ["GITHUB_AUDIT_LOGS"]}"#,
            &leaf("$.nope")
        )),
        none
    );
    let both = with(
        either,
        &format!(
            r#"{{"and": [{{"origin": {gcp}}}], {}"#,
            here.strip_prefix('{').unwrap()
        ),
    );
    assert_eq!(origin(&both), at);
    // Above and in an `and` list it is context; a sibling of an `or` is not.
    assert_eq!(
        origin(&format!(r#"{{"and": [{{"origin": {aws}}}, {here}]}}"#)),
        none
    );
    assert_eq!(
        origin(&format!(r#"{{"origin": {aws}, "or": [{here}]}}"#)),
        none
    );
    assert_eq!(
        origin(&format!(r#"{{"or": [{{"origin": {aws}}}, {here}]}}"#)),
        [".or.1.rawAuditLogRecordPath.path"]
    );
}

#[test]
fn a_filter_with_an_error_gets_no_warning() {
    let text = r#"{"actor": {"name": {"isSet": false, "equals": ["a"]}}, "nope": 1}"#;
    assert_eq!(found(text), [("wiz_filter_key", ".nope".to_owned())]);
}

#[test]
fn only_a_single_valued_key_is_checked() {
    let both = r#"{"equals": ["a"], "notEquals": ["a"]}"#;
    let ranges = r#"{"isInRange": ["10.0.0.0/8"], "isNotInRange": ["10.0.0.0/8"]}"#;
    for (key, ops) in [
        ("everyIp", both),
        ("everyIPMetaCountryCode", both),
        ("everyIpCIDR", ranges),
        ("networkConnectionSourceResource.ip.address", ranges),
        ("networkConnectionSourceResource.cloudAccount.id", both),
        ("resource.type", both),
    ] {
        let text = key.rsplit('.').fold(ops.to_owned(), |inner, part| {
            format!("{{{part:?}: {inner}}}")
        });
        assert_eq!(found(&text), [], "{text}");
    }
    for (text, at) in [
        (
            r#"{"executionScopeType": {"equals": ["CONTAINER"], "notEquals": ["CONTAINER"]}}"#,
            ".executionScopeType",
        ),
        (
            r#"{"cicdScan": {"state": {"equals": ["PENDING"], "notEquals": ["PENDING"]}}}"#,
            ".cicdScan.state",
        ),
    ] {
        assert_eq!(never(text), [at], "{text}");
    }
}

#[test]
fn is_unset_needs_non_empty_strings() {
    for text in [
        r#"{"actor": {"MFA": {"isSet": false, "equals": false}}}"#,
        r#"{"rawAuditLogRecordPath": {"path": "$.a", "isSet": false, "equals": [0]}}"#,
        r#"{"rawAuditLogRecordPath": {"path": "$.a", "isSet": false, "equals": ["a", false]}}"#,
        r#"{"rawAuditLogRecordPath": {"path": "$.a", "isSet": false, "equals": [""]}}"#,
        r#"{"rawAuditLogRecordPath": {"path": "$.a", "isSet": false, "greaterThan": 1, "lessThan": 2}}"#,
        r#"{"actor": {"name": {"isSet": false, "matchesRegex": ["a"]}}}"#,
    ] {
        assert_eq!(never(text), Vec::<String>::new(), "{text}");
    }
}

#[test]
fn origins_that_allow_none_are_not_a_path_origin() {
    let text = r#"{"origin": {"equals": ["AWS_CLOUDTRAIL"]},
        "and": [{"origin": {"equals": ["GCP_AUDIT_LOGS"]}}],
        "rawAuditLogRecordPath": {"path": "$.nope", "isSet": true}}"#;
    assert_eq!(origin(text), Vec::<String>::new());
    assert_eq!(never(text), [""]);
}
