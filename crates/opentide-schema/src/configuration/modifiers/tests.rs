//! The spec of `[[modifiers]]`: one test per fault the engine it replaced
//! had (`docs/internal/modifiers.md`, D1 to D16), and the edit's laws.

use super::*;

fn json(text: &str) -> Json {
    Json::parse(text).unwrap()
}

fn scope(platform: PlatformId) -> Scope<'static> {
    Scope {
        platform: Some(platform),
        statuses: None,
        tenants: None,
    }
}

/// The modifiers of `text` (a JSON array) for `platform`, or the findings'
/// codes and messages.
fn read_one(text: &str, platform: PlatformId) -> Result<Vec<Modifier>, Vec<(String, String)>> {
    let (modifiers, findings) = read(&json(text), scope(platform));
    if findings.is_empty() {
        Ok(modifiers)
    } else {
        Err(findings
            .into_iter()
            .map(|finding| (finding.code, finding.message))
            .collect())
    }
}

fn applied(block: &str, edits: &[Edit]) -> String {
    let Json::Object(mut block) = json(block) else {
        unreachable!()
    };
    assert!(apply(&mut block, edits).is_empty());
    Json::Object(block).to_compact()
}

fn edits(text: &str, platform: PlatformId) -> Vec<Edit> {
    let modifiers = read_one(text, platform).unwrap();
    modifiers.into_iter().flat_map(|m| m.edits).collect()
}

fn messages(text: &str, platform: PlatformId) -> Vec<String> {
    read_one(text, platform)
        .unwrap_err()
        .into_iter()
        .map(|(_, message)| message)
        .collect()
}

#[test]
fn a_string_is_written_as_it_is_whatever_it_holds() {
    // D1, D2, D3, D4: `::` and NONE are text.
    let edits = edits(
        r#"[{"conditions": {"default": true},
             "set": {"query": "FROM logs | EVAL y = x::long"},
             "suffix": {"name": " | z::double::x"},
             "prefix": {"alert": {"title": "replace::x"}}}]"#,
        PlatformId::Sentinel,
    );
    assert_eq!(
        applied(r#"{"status": "S", "name": "n"}"#, &edits),
        r#"{"status":"S","name":"n | z::double::x","query":"FROM logs | EVAL y = x::long","alert":{"title":"replace::x"}}"#
    );
    let edits = super::tests::edits(
        r#"[{"conditions": {"default": true}, "set": {"query": "NONE"}}]"#,
        PlatformId::Sentinel,
    );
    assert_eq!(applied(r#"{"query": "q"}"#, &edits), r#"{"query":"NONE"}"#);
}

#[test]
fn the_old_modifications_table_is_refused_with_its_rewrite() {
    let found = read_one(
        r#"[{"conditions": {"default": true}, "modifications": {"query": "prefix::x"}}]"#,
        PlatformId::Sentinel,
    )
    .unwrap_err();
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].0, codes::MODIFIER_LEGACY_SYNTAX);
    assert!(found[0].1.contains("[modifiers.prefix]"), "{}", found[0].1);
    assert!(found[0].1.contains("[modifiers.unset]"), "{}", found[0].1);
}

/// #3619: a Carbon Black Cloud modifier that writes the block's removed
/// `report`, in any operation, is `carbon_black_report_removed` at the key,
/// with the step that removes it; nested, or on another platform, it is the
/// key it is there.
#[test]
fn a_carbon_black_modifier_that_writes_report_is_the_removed_key() {
    for operation in OPERATIONS {
        let value = if operation == "unset" {
            "true"
        } else {
            r#""x""#
        };
        let (_, findings) = read(
            &json(&format!(
                r#"[{{"conditions": {{"default": true}}, "{operation}": {{"report": {value}}}}}]"#
            )),
            scope(PlatformId::CarbonBlackCloud),
        );
        assert_eq!(findings.len(), 1, "{operation}: {findings:?}");
        assert_eq!(
            findings[0].code,
            crate::objects::platform::carbon_black::REPORT_REMOVED,
            "{operation}"
        );
        assert_eq!(findings[0].severity, Severity::Error);
        assert_eq!(
            findings[0].field_path.last().map(String::as_str),
            Some("report")
        );
        assert_eq!(
            findings[0].field_path[findings[0].field_path.len() - 2],
            operation
        );
        assert_eq!(
            findings[0].message,
            "report was removed from the Carbon Black Cloud block: each rule deploys as its own \
             report, titled with its name, and holds its IOC alone; a modifier cannot set it. Run \
             'opentide migrate carbon-black-report --apply', or delete the key"
        );
    }
    // Another platform's `report` is that platform's field, or none.
    let found = read_one(
        r#"[{"conditions": {"default": true}, "set": {"report": "x"}}]"#,
        PlatformId::Sentinel,
    )
    .unwrap_err();
    assert_eq!(found[0].0, codes::MODIFIER_INVALID);
    // The block's other fields still take a modifier.
    assert!(
        read_one(
            r#"[{"conditions": {"default": true}, "set": {"watchlist": "w"}}]"#,
            PlatformId::CarbonBlackCloud,
        )
        .is_ok()
    );
}

#[test]
fn an_unknown_field_is_an_error_naming_the_fields() {
    // D5, D16: the shipped CrowdStrike example's `alert.title`.
    let found = messages(
        r#"[{"conditions": {"default": true}, "prefix": {"alert": {"title": "Staging "}}}]"#,
        PlatformId::Crowdstrike,
    );
    assert_eq!(found.len(), 1);
    assert!(
        found[0].starts_with("`alert` is not a field of the"),
        "{}",
        found[0]
    );
    assert!(found[0].contains("`details`"), "{}", found[0]);
    let found = messages(
        r#"[{"conditions": {"default": true}, "set": {"scheduling": {"frequncy": "1h"}}}]"#,
        PlatformId::Sentinel,
    );
    assert!(
        found[0].starts_with("`scheduling.frequncy` is not a field"),
        "{}",
        found[0]
    );
}

#[test]
fn a_path_is_the_toml_nesting_repeated_keys_included() {
    // D6: a repeated key is a key, never a quirk of where it repeats.
    let edits = edits(
        r#"[{"conditions": {"default": true}, "set": {"advanced": {"advanced": "1"}}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(edits[0].path, ["advanced", "advanced"]);
    // A map's key holds dots of its own: Splunk's savedsearches.conf keys.
    let edits = super::tests::edits(
        r#"[{"conditions": {"default": true}, "set": {"advanced": {"dispatch.latest_time": "now"}}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(edits[0].path, ["advanced", "dispatch.latest_time"]);
    assert_eq!(
        applied(r#"{"query": "q"}"#, &edits),
        r#"{"query":"q","advanced":{"dispatch.latest_time":"now"}}"#
    );
}

#[test]
fn a_value_must_have_the_fields_type() {
    // D7, D8, D14: types are checked when the file is read.
    let found = messages(
        r#"[{"conditions": {"default": true}, "prefix": {"scheduling": "x"}}]"#,
        PlatformId::Sentinel,
    );
    assert!(found[0].contains("not a free-text field"), "{}", found[0]);
    let found = messages(
        r#"[{"conditions": {"default": true}, "set": {"scheduling": "x"}}]"#,
        PlatformId::Sentinel,
    );
    assert_eq!(found, ["`scheduling` is a table, not a string."]);
    let found = messages(
        r#"[{"conditions": {"default": true}, "set": {"correlation_search": "yes"}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(
        found,
        ["`correlation_search` takes a boolean, not a string."]
    );
    let found = messages(
        r#"[{"conditions": {"default": true}, "set": {"query": 1}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(found, ["`query` takes a string, not an integer."]);
}

#[test]
fn an_empty_table_is_an_error_not_a_silent_nothing() {
    // D9.
    let found = messages(
        r#"[{"conditions": {"default": true}, "set": {"scheduling": {}}}]"#,
        PlatformId::Sentinel,
    );
    assert!(
        found[0].starts_with("An empty table under `set`"),
        "{}",
        found[0]
    );
}

#[test]
fn two_edits_of_one_field_are_an_error() {
    // D10.
    let found = messages(
        r#"[{"conditions": {"default": true},
             "set": {"query": "a"}, "prefix": {"query": "b"}}]"#,
        PlatformId::Sentinel,
    );
    assert_eq!(
        found,
        ["Two edits of this modifier reach `query`: one edit per field."]
    );
    let found = messages(
        r#"[{"conditions": {"default": true},
             "set": {"scheduling": {"frequency": "1h"}}, "unset": {"scheduling": true}}]"#,
        PlatformId::Sentinel,
    );
    assert_eq!(found.len(), 1);
}

#[test]
fn conditions_are_checked() {
    // D11, D12.
    let conditions = |conditions: &str| {
        let (_, findings) = read(
            &json(&format!(
                r#"[{{"conditions": {conditions}, "set": {{"query": "q"}}}}]"#
            )),
            Scope {
                platform: Some(PlatformId::Sentinel),
                statuses: Some(&["STAGING".to_owned(), "PRODUCTION".to_owned()]),
                tenants: Some(&["lab".to_owned()]),
            },
        );
        findings
            .into_iter()
            .map(|finding| finding.message)
            .collect::<Vec<_>>()
    };
    assert!(conditions(r#"{"default": true}"#).is_empty());
    assert!(conditions(r#"{"status": ["STAGING"], "tenants": ["lab"]}"#).is_empty());
    assert!(
        conditions(r#"{"default": true, "tenants": ["lab"]}"#)[0].contains("cannot stand beside")
    );
    assert!(conditions("{}")[0].starts_with("The modifier applies to no rule"));
    assert!(conditions(r#"{"default": false}"#)[0].contains("not a condition"));
    assert!(conditions(r#"{"status": []}"#)[0].starts_with("An empty `status` list"));
    assert!(conditions(r#"{"status": "STAGING"}"#)[0].contains("list of strings"));
    assert!(conditions(r#"{"tenant": ["lab"]}"#)[0].contains("has no `tenant`"));
    let typo = conditions(r#"{"status": ["STAGNG"], "tenants": ["lba"]}"#);
    assert_eq!(typo.len(), 2);
    assert!(
        typo[0].starts_with(
            "No status is named `STAGNG`, so this condition never holds: the statuses are `"
        ),
        "{}",
        typo[0]
    );
    assert!(
        typo[1].starts_with(
            "No tenant is named `lba`, so this condition never holds: the tenants are `lab`"
        ),
        "{}",
        typo[1]
    );
    let (_, missing) = read(
        &json(r#"[{"set": {"query": "q"}}]"#),
        scope(PlatformId::Sentinel),
    );
    assert!(
        missing[0]
            .message
            .starts_with("A modifier needs `conditions`")
    );
}

#[test]
fn the_fields_that_route_a_rule_are_not_editable() {
    // D13.
    for field in PROTECTED_FIELDS {
        let found = messages(
            &format!(r#"[{{"conditions": {{"default": true}}, "set": {{"{field}": "x"}}}}]"#),
            PlatformId::Sentinel,
        );
        assert!(found[0].starts_with(&format!("A modifier cannot change `{field}`")));
    }
}

#[test]
fn a_required_field_cannot_be_unset() {
    let found = messages(
        r#"[{"conditions": {"default": true}, "unset": {"query": true}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(found.len(), 1);
    assert!(found[0].contains("is required"), "{}", found[0]);
    let edits = edits(
        r#"[{"conditions": {"default": true}, "unset": {"scheduling": true}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(
        applied(r#"{"query": "q", "scheduling": {}}"#, &edits),
        r#"{"query":"q"}"#
    );
}

#[test]
fn the_guard_holds_when_every_condition_holds() {
    let guard = Guard::When {
        status: Some(vec!["STAGING".into()]),
        tenants: Some(vec!["core".into()]),
        flags: Some(vec!["noisy".into()]),
    };
    let noisy = ["noisy".to_owned()];
    assert!(guard.holds("STAGING", "core", &noisy));
    assert!(!guard.holds("PRODUCTION", "core", &noisy));
    assert!(!guard.holds("STAGING", "es", &noisy));
    assert!(!guard.holds("STAGING", "core", &[]));
    assert!(Guard::Always.holds("ANY", "any", &[]));
    assert!(guard.admits_tenant("core"));
    assert!(!guard.admits_tenant("es"));
}

#[test]
fn fill_writes_only_an_unset_field_and_prefix_reads_unset_as_empty() {
    let edits = edits(
        r#"[{"conditions": {"default": true},
             "fill": {"alert": {"severity": "Low"}, "trigger": {"operator": "GreaterThan"}},
             "prefix": {"alert": {"title": "[LAB] "}}}]"#,
        PlatformId::Sentinel,
    );
    assert_eq!(
        applied(
            r#"{"alert": {"severity": "High"}, "trigger": {"operator": null}}"#,
            &edits
        ),
        r#"{"alert":{"severity":"High","title":"[LAB] "},"trigger":{"operator":"GreaterThan"}}"#
    );
}

#[test]
fn a_prefix_on_a_value_that_is_not_text_is_refused_not_stringified() {
    let edits = [Edit {
        path: vec!["n".into()],
        op: Op::Prefix("P".into()),
    }];
    let Json::Object(mut block) = json(r#"{"n": 5}"#) else {
        unreachable!()
    };
    assert_eq!(apply(&mut block, &edits), [vec!["n".to_owned()]]);
    assert_eq!(Json::Object(block).to_compact(), r#"{"n":5}"#);
}

#[test]
fn a_modifier_with_one_bad_edit_is_left_out_whole() {
    let (modifiers, findings) = read(
        &json(
            r#"[{"conditions": {"default": true},
                 "set": {"query": "x"}, "prefix": {"scheduling": "x"}}]"#,
        ),
        scope(PlatformId::Sentinel),
    );
    assert!(!findings.is_empty());
    assert!(modifiers.is_empty(), "{modifiers:?}");
}

#[test]
fn a_path_is_shown_as_toml_keys() {
    let path =
        |keys: &[&str]| display_path(&keys.iter().map(|k| (*k).to_owned()).collect::<Vec<_>>());
    assert_eq!(path(&["alert", "title"]), "alert.title");
    assert_eq!(path(&["a_b", "c-d", "E9"]), "a_b.c-d.E9");
    assert_eq!(
        path(&["advanced", "dispatch.latest_time"]),
        "advanced.\"dispatch.latest_time\""
    );
    assert_eq!(path(&["a b"]), "\"a b\"");
    assert_eq!(path(&[""]), "\"\"");
    assert_eq!(path(&["a.b"]), "\"a.b\"");
}

#[test]
fn an_edit_over_an_earlier_one_is_an_error() {
    // The longer path comes first (`set` is listed before `unset`).
    let longer_first = messages(
        r#"[{"conditions": {"default": true},
             "set": {"actions": {"allowed": []}}, "unset": {"actions": true}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(
        longer_first,
        ["Two edits of this modifier reach `actions`: one edit per field."]
    );
}

#[test]
fn only_free_text_takes_a_prefix() {
    let leaf = |schema: &Value| {
        let shape = Shape::of(PlatformId::Splunk);
        Kind::Leaf { schema }.is_text(shape)
    };
    assert!(leaf(&serde_json::json!({"type": "string"})));
    assert!(!leaf(&serde_json::json!({"type": "integer"})));
    assert!(!leaf(&serde_json::json!({"type": "null"})));
    assert!(!leaf(&serde_json::json!({})));
    assert!(!leaf(
        &serde_json::json!({"type": "string", "enum": ["a", "b"]})
    ));
    assert!(!leaf(&serde_json::json!({"type": "string", "const": "a"})));
    assert!(!leaf(
        &serde_json::json!({"anyOf": [{"type": "string"}, {"type": "object"}]})
    ));
    let found = messages(
        r#"[{"conditions": {"default": true}, "prefix": {"severity": "x"}}]"#,
        PlatformId::Elastic,
    );
    assert!(found[0].contains("not a free-text field"), "{}", found[0]);
}

#[test]
fn a_value_is_checked_against_the_fields_type_and_closed_values() {
    let shape = Shape::of(PlatformId::Splunk);
    let admits = |schema: &Value, value: &str| Kind::Leaf { schema }.admits(&json(value), shape);
    let number = serde_json::json!({"type": "number"});
    assert!(admits(&number, "1").is_ok());
    assert!(admits(&number, "1.5").is_ok());
    assert!(admits(&number, "\"x\"").is_err());
    let integer = serde_json::json!({"type": "integer"});
    assert!(admits(&integer, "1").is_ok());
    assert!(admits(&integer, "1.5").is_err());
    let closed = serde_json::json!({"enum": ["a", 2, true]});
    assert!(admits(&closed, "\"a\"").is_ok());
    assert!(admits(&closed, "2").is_ok());
    assert!(admits(&closed, "true").is_ok());
    assert_eq!(
        admits(&closed, "\"b\"").unwrap_err(),
        "takes one of its values, not a string"
    );
    assert!(admits(&closed, "3").is_err());
    assert!(admits(&closed, "false").is_err());
    let one = serde_json::json!({"const": "a"});
    assert!(admits(&one, "\"a\"").is_ok());
    assert_eq!(
        admits(&one, "\"b\"").unwrap_err(),
        "takes its one value, not a string"
    );
}

#[test]
fn a_type_is_named_in_a_message() {
    for (kind, text) in [
        ("boolean", "a boolean"),
        ("integer", "an integer"),
        ("number", "a number"),
        ("string", "a string"),
        ("array", "a list"),
        ("object", "a table"),
        ("null", "nothing"),
        ("one of its values", "one of its values"),
        ("its one value", "its one value"),
        ("whatever", "another value"),
    ] {
        assert_eq!(article(kind), text);
    }
}

#[test]
fn a_plugins_block_takes_any_path_and_keeps_the_other_checks() {
    let (modifiers, findings) = read(
        &json(
            r#"[{"conditions": {"default": true},
                 "set": {"anything": {"deep": 1}}, "prefix": {"title": "x"}}]"#,
        ),
        Scope::default(),
    );
    assert!(findings.is_empty(), "{findings:?}");
    assert_eq!(modifiers[0].edits[0].path, ["anything", "deep"]);
    let (_, findings) = read(
        &json(r#"[{"conditions": {"default": true}, "set": {"status": "x"}}]"#),
        Scope::default(),
    );
    assert_eq!(findings.len(), 1);
}

#[test]
fn splunk_actions_are_narrowed_through_the_model() {
    let edits = edits(
        r#"[{"conditions": {"flags": ["noisy"]}, "set": {"actions": {"allowed": []}}}]"#,
        PlatformId::Splunk,
    );
    assert_eq!(
        applied(r#"{"query": "q"}"#, &edits),
        r#"{"query":"q","actions":{"allowed":[]}}"#
    );
}

#[test]
fn every_platforms_block_has_a_shape() {
    for platform in PlatformId::ALL {
        assert!(
            matches!(Shape::of(platform).root(), Kind::Struct { .. }),
            "{}",
            platform.as_str()
        );
    }
}

/// The commented `[[modifiers]]` examples of a bundled template, uncommented:
/// each line from a `#[[modifiers]]` to the next other table header or the
/// next line that is not a comment.
fn modifier_examples(text: &str) -> String {
    let mut examples = String::new();
    let mut inside = false;
    for line in text.lines() {
        let Some(comment) = line.strip_prefix('#') else {
            inside = false;
            continue;
        };
        let content = comment.strip_prefix(' ').unwrap_or(comment);
        if content.starts_with("[[") {
            inside = content.starts_with("[[modifiers]]");
        }
        if inside {
            examples.push_str(content);
            examples.push('\n');
        }
    }
    examples
}

#[test]
fn every_bundled_templates_modifier_example_is_valid() {
    // D5, D16: the templates showed fields their blocks do not have.
    let statuses = crate::configuration::checks::bundled_status_names();
    let mut seen = 0;
    for (path, text) in crate::configuration::bundled::FILES {
        let Some(id) = path
            .strip_prefix("platforms/")
            .and_then(|file| file.strip_suffix(".toml"))
        else {
            continue;
        };
        let examples = modifier_examples(text());
        assert!(
            !examples.is_empty(),
            "{path} shows no [[modifiers]] example"
        );
        let document = crate::configuration::toml::parse(&examples)
            .unwrap_or_else(|error| panic!("{path}: {error:?}\n{examples}"));
        let findings =
            crate::configuration::checks::modifier_issues(id, document.node(), &statuses);
        assert!(
            findings.is_empty(),
            "{path}: {:?}\n{examples}",
            findings
                .iter()
                .map(|finding| &finding.message)
                .collect::<Vec<_>>()
        );
        seen += 1;
    }
    assert_eq!(seen, PlatformId::ALL.len());
}

mod laws {
    //! The edit's laws over any block and any path: an edit changes its
    //! path and nothing else, keeps every other key where it was, and a
    //! string is written as it is.

    use proptest::prelude::*;

    use super::super::{Edit, Op, apply};
    use opentide_core::json::{Json, Object};

    fn key() -> impl Strategy<Value = String> {
        prop::sample::select(vec!["a", "b", "c", "scheduling", "x::y", "NONE"])
            .prop_map(str::to_owned)
    }

    fn scalar() -> impl Strategy<Value = Json> {
        prop_oneof![
            any::<String>().prop_map(Json::Str),
            any::<i32>().prop_map(|n| Json::Int(n.into())),
            Just(Json::Null),
        ]
    }

    /// A block two levels deep.
    fn block() -> impl Strategy<Value = Object> {
        let inner = prop::collection::vec((key(), scalar()), 0..4).prop_map(|entries| {
            let mut object = Object::new();
            for (key, value) in entries {
                object.insert(key, value);
            }
            Json::Object(object)
        });
        prop::collection::vec((key(), prop_oneof![scalar(), inner]), 0..5).prop_map(|entries| {
            let mut object = Object::new();
            for (key, value) in entries {
                object.insert(key, value);
            }
            object
        })
    }

    fn path() -> impl Strategy<Value = Vec<String>> {
        prop::collection::vec(key(), 1..3)
    }

    fn get<'j>(block: &'j Object, path: &[String]) -> Option<&'j Json> {
        let (first, rest) = path.split_first()?;
        let mut value = block.get(first)?;
        for key in rest {
            let Json::Object(object) = value else {
                return None;
            };
            value = object.get(key)?;
        }
        Some(value)
    }

    /// Every top-level key of `before` but `except`, with its value, in
    /// order.
    fn others(block: &Object, except: &str) -> Vec<(String, Json)> {
        block
            .iter()
            .filter(|(key, _)| key.as_str() != except)
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect()
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(512))]

        #[test]
        fn set_writes_its_value_and_touches_nothing_else(
            mut block in block(), path in path(), value in scalar(),
        ) {
            let before = block.clone();
            let edit = Edit { path: path.clone(), op: Op::Set(value.clone()) };
            let refused = apply(&mut block, &[edit]);
            prop_assert!(refused.is_empty());
            prop_assert_eq!(get(&block, &path), Some(&value));
            prop_assert_eq!(others(&block, &path[0]), others(&before, &path[0]));
            // A key the block held stays where it was.
            let kept: Vec<&String> = block.keys().filter(|key| before.get(key.as_str()).is_some()).collect();
            let order: Vec<&String> = before.keys().collect();
            prop_assert_eq!(kept, order);
        }

        #[test]
        fn prefix_and_suffix_add_the_text_as_it_is(
            text in any::<String>(), operand in any::<String>(), absent in any::<bool>(),
        ) {
            let field = vec!["f".to_owned()];
            let mut block = Object::new();
            if !absent {
                block.insert("f".to_owned(), Json::Str(text.clone()));
            }
            let start = if absent { String::new() } else { text };
            let mut prefixed = block.clone();
            let refused = apply(&mut prefixed, &[Edit { path: field.clone(), op: Op::Prefix(operand.clone()) }]);
            prop_assert!(refused.is_empty());
            prop_assert_eq!(get(&prefixed, &field), Some(&Json::Str(format!("{operand}{start}"))));
            let mut suffixed = block;
            let refused = apply(&mut suffixed, &[Edit { path: field.clone(), op: Op::Suffix(operand.clone()) }]);
            prop_assert!(refused.is_empty());
            prop_assert_eq!(get(&suffixed, &field), Some(&Json::Str(format!("{start}{operand}"))));
        }

        #[test]
        fn fill_writes_only_where_the_field_is_absent_or_null(
            mut block in block(), path in path(), value in scalar(),
        ) {
            let before = block.clone();
            let held = get(&before, &path).filter(|held| !matches!(held, Json::Null)).cloned();
            apply(&mut block, &[Edit { path: path.clone(), op: Op::Fill(value.clone()) }]);
            match held {
                Some(held) => prop_assert_eq!(&block, &before, "{:?} was {:?}", path, held),
                None => prop_assert_eq!(get(&block, &path), Some(&value)),
            }
        }

        #[test]
        fn unset_removes_the_field_and_touches_nothing_else(mut block in block(), path in path()) {
            let before = block.clone();
            apply(&mut block, &[Edit { path: path.clone(), op: Op::Unset }]);
            prop_assert_eq!(get(&block, &path), None);
            prop_assert_eq!(others(&block, &path[0]), others(&before, &path[0]));
        }
    }
}
