//! Rule extraction (#2780): what `opentide generate extract` turns a tenant's
//! listing into. The listing is the tenant's word, so the conversions read
//! JSON that has any shape; what they write is a file in a folder.
//!
//! Oracles: every file stem is one safe path component and no two plans'
//! files share a name (compared in lower case); every file's YAML loads back
//! as a mapping; a document written as YAML reads back as the same document.

use arbitrary::Unstructured;
use opentide_connectors::extract::plan::{self, Item, Names, Plan};
use opentide_connectors::extract::{
    STEM_LIMIT, defender, elastic, rule_yaml, sanitize_filename, sentinel,
};
use opentide_core::json::{Json, Object};

use super::values::{list, object, string};
use crate::{Target, oracles};

/// The `extract` target.
pub const TARGET: Target = Target {
    name: "extract",
    format: 1,
    run: extract,
};

/// The keys of a Sentinel, Defender and Elastic listing, and of the
/// documents they become.
const KEYS: &[&str] = &[
    // Sentinel (ARM nests a rule under `properties`)
    "id",
    "name",
    "kind",
    "etag",
    "properties",
    "displayName",
    "enabled",
    "query",
    "queryFrequency",
    "queryPeriod",
    "severity",
    "triggerOperator",
    "triggerThreshold",
    "suppressionDuration",
    "suppressionEnabled",
    "tactics",
    "techniques",
    "subTechniques",
    "alertRuleTemplateName",
    "templateVersion",
    "eventGroupingSettings",
    "aggregationKind",
    "incidentConfiguration",
    "createIncident",
    "groupingConfiguration",
    "reopenClosedIncident",
    "entityMappings",
    "customDetails",
    "alertDetailsOverride",
    "description",
    // Defender
    "title",
    "schedule",
    "frequency",
    "lookback",
    "status",
    "createdBy",
    "createdDateTime",
    "lastModifiedBy",
    "queryCondition",
    "queryText",
    "detectionAction",
    "alertTemplate",
    "category",
    "recommendedActions",
    "mitreTechniques",
    "organizationalScope",
    "responseActions",
    "automatedActions",
    "deviceGroups",
    "isExcludedFromIncidentCorrelation",
    "eventGroupingKind",
    // Elastic
    "rule_id",
    "type",
    "language",
    "interval",
    "from",
    "to",
    "risk_score",
    "author",
    "threat",
    "tactic",
    "technique",
    "subtechnique",
    "reference",
    "filters",
    "index",
    "data_view_id",
    "threshold",
    "field",
    "value",
    "cardinality",
    "suppression",
    "duration",
    "machine_learning_job_id",
    "anomaly_threshold",
    "threat_query",
    "threat_mapping",
    "threat_indicator_path",
    "new_terms_fields",
    "history_window_start",
    "timeline_title",
    "building_block_type",
    "investigation_fields",
    "meta",
    "immutable",
    "rule_source",
    "created_at",
    "updated_at",
    "exceptions_list",
    "namespace_type",
    "list_id",
    "entries",
    "negate",
    "action_type_id",
    "params",
    "config",
    "command",
    "setup",
    "note",
    "max_signals",
    "tags",
    "false_positives",
    "version",
];

fn extract(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match u.int_in_range(0..=6)? {
        0 => sentinel_plan(u),
        1 => defender_plan(u),
        2 => elastic_plan(u),
        3 => sentinel_render(u),
        4 => defender_render(u),
        5 => elastic_document(u),
        _ => files_and_yaml(u),
    }
}

/// A rule that is an object with the fields a conversion needs most of the
/// time, so a run gets past its first `need_text`.
fn seeded_rule(u: &mut Unstructured<'_>) -> arbitrary::Result<Json> {
    let mut members = object(u, 3, KEYS)?;
    for key in ["id", "name", "displayName", "kind", "query"] {
        if !members.contains_key(key) && u.ratio(3, 4)? {
            members.insert(key.to_owned(), Json::Str(string(u)?));
        }
    }
    Ok(Json::Object(members))
}

fn sentinel_plan(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let listed = list(u, 4, seeded_rule)?;
    let tenant = string(u)?;
    let key = Json::Array(listed.clone()).to_compact();
    let build = |names: &mut Names| plan::sentinel(&listed, &tenant, names);
    let mut names = Names::new();
    let first = build(&mut names);
    let mut taken = Vec::new();
    check_plan("sentinel", &first, &mut taken);
    // A second import into the same names: no file takes a name the first did.
    let second = build(&mut names);
    check_plan("sentinel (second run)", &second, &mut taken);
    oracles::deterministic(key.as_bytes(), || build(&mut Names::new()));
    Ok(())
}

fn defender_plan(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    // The listing as the command builds it: each tenant's rules grouped under
    // their id (`defender_group`), so every group holds a copy.
    let tenants = list(u, 3, |u| Ok((string(u)?, list(u, 3, seeded_rule)?)))?;
    let mut listed = Vec::new();
    for (tenant, rules) in tenants {
        let _ = plan::defender_group(&tenant, rules, &mut listed);
    }
    let first = plan::defender(&listed);
    check_plan("defender", &first, &mut Vec::new());
    let key = format!("{listed:?}");
    oracles::deterministic(key.as_bytes(), || plan::defender(&listed));
    Ok(())
}

fn elastic_plan(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let rules = list(u, 4, seeded_rule)?;
    let include_prebuilt = u.arbitrary()?;
    let mut names = Names::new();
    let mut taken = Vec::new();
    let first = plan::elastic_page(&rules, include_prebuilt, &mut names);
    check_plan("elastic", &first, &mut taken);
    let second = plan::elastic_page(&rules, include_prebuilt, &mut names);
    check_plan("elastic (second page)", &second, &mut taken);
    let key = Json::Array(rules.clone()).to_compact();
    oracles::deterministic(key.as_bytes(), || {
        plan::elastic_page(&rules, include_prebuilt, &mut Names::new())
    });
    Ok(())
}

fn sentinel_render(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let rule = seeded_rule(u)?;
    let tenant = string(u)?;
    let flat = sentinel::flat_rule(&rule);
    // Not an idempotence check: `properties` is merged up once, and a rule
    // that nests `properties.properties` is flattened again by a second pass,
    // which nothing promises against.
    assert!(
        matches!(flat, Json::Object(_)),
        "flat_rule: anything in, an object out, not {flat:?}"
    );
    properties_survive(&rule, &flat);
    if let Json::Object(flat) = &flat
        && let Ok(Some((name, text))) = sentinel::render(flat, &tenant)
    {
        let _ = name;
        reads_back("sentinel::render", &text);
    }
    let _ = sentinel::file_stem(&string(u)?, &tenant, &string(u)?);
    Ok(())
}

/// Every property survives, merged up: a key that snake-casing leaves as it is
/// (lower case letters and digits) is there under its own name.
fn properties_survive(rule: &Json, flat: &Json) {
    if let Some(Json::Object(properties)) = rule.get("properties") {
        for key in properties.keys().filter(|key| {
            !key.is_empty()
                && key
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        }) {
            assert!(
                flat.get(key).is_some(),
                "flat_rule: the property {key:?} is gone from {flat:?}"
            );
        }
    }
}

fn defender_render(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let rule = seeded_rule(u)?;
    let uuid = string(u)?;
    let tenants = list(u, 3, string)?;
    let (resolved, _) = defender::rule_uuid(&uuid);
    let _ = resolved;
    if let Ok((stem, text)) = defender::render(&rule, &uuid, &tenants) {
        reads_back("defender::render", &text);
        stem_is_safe("defender::render", &stem);
        // Rendered only when `displayName` is a string: the stem is made of it.
        let shown = rule
            .get("displayName")
            .and_then(Json::as_str)
            .unwrap_or_default();
        assert!(
            is_model_stem(shown, &stem),
            "defender::render: the stem {stem:?} is not the file name of {shown:?}"
        );
    }
    let _ = defender::content(&rule);
    Ok(())
}

fn elastic_document(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let rule = seeded_rule(u)?;
    let make_custom = u.arbitrary()?;
    let document = elastic::document(&rule, make_custom);
    document_round_trips("elastic::document", &document);
    // The document is named as the rule is (a string name), plus ` (Custom)`
    // for a prebuilt rule made custom.
    if let Some(name) = rule.get("name").and_then(Json::as_str) {
        let suffix = if make_custom && elastic::is_prebuilt(&rule) {
            " (Custom)"
        } else {
            ""
        };
        assert_eq!(
            document.get("name").and_then(Json::as_str),
            Some(format!("{name}{suffix}").as_str()),
            "elastic::document: the rule's name is not the document's"
        );
    }
    let name = string(u)?;
    let file = elastic::filename(&name);
    stem_is_safe("elastic::filename", &file);
    // The Elastic file name is the stem with its whitespace runs collapsed.
    let collapsed = model_stem(&name)
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    assert!(
        file == collapsed || file.strip_prefix('_') == Some(collapsed.as_str()),
        "elastic::filename: {file:?} is not {collapsed:?}"
    );
    let _ = elastic::is_prebuilt(&rule);
    Ok(())
}

/// `sanitize_filename`, `rule_yaml` and the YAML round trip on documents the
/// bytes spell.
fn files_and_yaml(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let name = string(u)?;
    let stem = sanitize_filename(&name);
    stem_is_safe("sanitize_filename", &stem);
    assert!(
        is_model_stem(&name, &stem),
        "sanitize_filename({name:?}) is {stem:?}, not the file name the rule gives"
    );
    let document = object(u, 4, KEYS)?;
    document_round_trips("rule_yaml", &document);
    Ok(())
}

/// The file name an importer makes of `name`, written again from the rule
/// the docs state, independently of `sanitize_filename`: each character
/// Windows refuses in a file name and each control character is a space, and
/// the stem is cut to [`STEM_LIMIT`] bytes at a character boundary. A reserved
/// device name gets a `_` before it, which the model leaves to the caller.
fn model_stem(name: &str) -> String {
    let mut stem = String::new();
    for c in name.chars() {
        let c = if matches!(c, '<' | '>' | ':' | '"' | '/' | '\\' | '|' | '?' | '*')
            || c.is_control()
        {
            ' '
        } else {
            c
        };
        if stem.len() + c.len_utf8() > STEM_LIMIT {
            break;
        }
        stem.push(c);
    }
    stem
}

/// `got` is the model's stem for `name`, or that with the `_` of a device name.
fn is_model_stem(name: &str, got: &str) -> bool {
    let model = model_stem(name);
    got == model || got.strip_prefix('_') == Some(model.as_str())
}

/// A file named `stem` + `.yaml` is one file in the folder it is written to,
/// on every system: no separator, no character Windows refuses, no control
/// character, and a length the file systems accept.
fn stem_is_safe(what: &str, stem: &str) {
    assert!(
        stem.len() <= STEM_LIMIT + 1,
        "{what}: the stem is {} bytes, past {STEM_LIMIT}: {stem:?}",
        stem.len()
    );
    stem_is_a_file_name(what, stem);
}

/// The longest file name the file systems the importer writes to accept, in bytes.
const FILE_NAME_MAX: usize = 255;

/// [`stem_is_safe`] for the stem of a plan's file, which a run that already holds the
/// name makes unique: `sanitize_filename`'s stem (at most [`STEM_LIMIT`] bytes, a `_`
/// before a device name) and a space with the first eight characters of the rule's id
/// or with a counter. That is longer than [`STEM_LIMIT`] by design ("callers add a
/// de-duplicating suffix and `.yaml`", `STEM_LIMIT`'s docs; #2999): what holds is that
/// the file name is one the file systems accept.
fn planned_stem_is_safe(what: &str, stem: &str) {
    let file = format!("{stem}.yaml");
    assert!(
        file.len() <= FILE_NAME_MAX,
        "{what}: the file name is {} bytes, past {FILE_NAME_MAX}: {file:?}",
        file.len()
    );
    stem_is_a_file_name(what, stem);
}

fn stem_is_a_file_name(what: &str, stem: &str) {
    assert!(
        !stem
            .chars()
            .any(|c| "<>:\"/\\|?*".contains(c) || c.is_control()),
        "{what}: the stem holds a character no file name may: {stem:?}"
    );
    let file = format!("{stem}.yaml");
    let mut parts = std::path::Path::new(&file).components();
    assert!(
        matches!(
            (parts.next(), parts.next()),
            (Some(std::path::Component::Normal(_)), None)
        ),
        "{what}: `{file}` is not one file inside its folder"
    );
}

/// Every file of a plan is safe and loads as a mapping, and no file shares a
/// name (case folded) with another of the plans that fed `taken`.
fn check_plan(what: &str, plan: &Plan, taken: &mut Vec<String>) {
    for item in &plan.items {
        if let Item::File { stem, text } = item {
            planned_stem_is_safe(what, stem);
            reads_back(what, text);
            let lower = stem.to_lowercase();
            assert!(
                !taken.contains(&lower),
                "{what}: two files are named {lower:?}"
            );
            taken.push(lower);
        }
    }
}

/// `text` is YAML whose root is a mapping.
fn reads_back(what: &str, text: &str) {
    let loaded = opentide_schema::node::load(text)
        .unwrap_or_else(|error| panic!("{what}: the YAML written does not load: {error:?}"));
    assert!(
        matches!(
            loaded.root_node().map(Json::from_node),
            Some(Json::Object(_))
        ),
        "{what}: the YAML written is not a mapping:\n{text}"
    );
}

/// The document as YAML reads back as the same document.
fn document_round_trips(what: &str, document: &Object) {
    let Ok(text) = rule_yaml(document) else {
        return;
    };
    let loaded = opentide_schema::node::load(&text)
        .unwrap_or_else(|error| panic!("{what}: the YAML written does not load: {error:?}"));
    let back = loaded.root_node().map(Json::from_node);
    assert!(
        back.as_ref() == Some(&Json::Object(document.clone())),
        "{what}: the document did not come back as it was:\n   was: {document:?}\n  back: {back:?}\n  yaml: {text:?}"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A Kibana rule named `name` under the rule id `id`.
    fn kibana(id: &str, name: &str) -> Json {
        serde_json::from_str(&format!(
            r#"{{"rule_id": "{id}", "name": "{name}", "description": "d", "severity": "low",
                "type": "query", "language": "kuery", "query": "x", "risk_score": 21}}"#
        ))
        .unwrap()
    }

    /// #2999: two rules whose names are the same and longer than the stem limit get
    /// `sanitize_filename`'s stem and, for the second, the first characters of its id:
    /// 209 bytes, which is a file name (`.yaml` makes it 214), not a fault.
    #[test]
    fn a_de_duplicated_stem_is_longer_than_the_limit_and_still_a_file_name() {
        let name = "n".repeat(STEM_LIMIT + 60);
        let mut names = Names::new();
        let rules = [
            kibana("aaaaaaaa-0000-4000-8000-000000000001", &name),
            kibana("123e4567-0000-4000-8000-000000000002", &name),
        ];
        let plan = plan::elastic_page(&rules, false, &mut names);
        let stems: Vec<usize> = plan
            .items
            .iter()
            .filter_map(|item| match item {
                Item::File { stem, .. } => Some(stem.len()),
                _ => None,
            })
            .collect();
        assert_eq!(stems, [STEM_LIMIT, STEM_LIMIT + 1 + 8], "{plan:?}");
        check_plan("elastic", &plan, &mut Vec::new());
    }

    /// The bound is the file system's, not a longer one: a stem that makes the file
    /// name longer than 255 bytes is refused.
    #[test]
    #[should_panic(expected = "the file name is")]
    fn a_stem_that_makes_a_file_name_past_the_file_systems_limit_is_refused() {
        planned_stem_is_safe("test", &"s".repeat(FILE_NAME_MAX));
    }

    use super::super::values::seeded_inputs;

    type Arm = fn(&mut Unstructured<'_>) -> arbitrary::Result<()>;

    /// The arms of `extract`, in the order of its draw.
    const ARMS: [Arm; 7] = [
        sentinel_plan,
        defender_plan,
        elastic_plan,
        sentinel_render,
        defender_render,
        elastic_document,
        files_and_yaml,
    ];

    #[test]
    fn extract_runs_the_arm_its_first_draw_names() {
        for bytes in seeded_inputs().take(1500) {
            let arm = Unstructured::new(&bytes)
                .int_in_range(0..=6)
                .expect("bytes");
            let mut whole = Unstructured::new(&bytes);
            let mut by_hand = Unstructured::new(&bytes);
            by_hand.int_in_range(0..=6).expect("bytes");
            let ran = extract(&mut whole);
            let expected = ARMS[arm](&mut by_hand);
            assert_eq!(ran, expected, "arm {arm}");
            assert_eq!(whole.len(), by_hand.len(), "arm {arm} read other bytes");
        }
    }

    #[test]
    fn each_arm_of_extract_draws_from_its_input_and_ends_well() {
        for (arm, run) in ARMS.iter().enumerate() {
            let mut most = 0;
            for bytes in seeded_inputs().take(300) {
                let mut u = Unstructured::new(&bytes);
                run(&mut u).expect("512 bytes are enough");
                most = most.max(bytes.len() - u.len());
            }
            assert!(most > 20, "arm {arm} read at most {most} bytes");
        }
    }

    #[test]
    fn a_seeded_rule_is_an_object_that_mostly_names_itself() {
        let (mut rules, mut named, mut unnamed, mut odd_name) = (0, 0, 0, 0);
        for bytes in seeded_inputs().take(1500) {
            let rule = seeded_rule(&mut Unstructured::new(&bytes)).expect("bytes");
            let Json::Object(members) = rule else {
                panic!("a seeded rule is an object, not {rule:?}")
            };
            rules += 1;
            match members.get("name") {
                Some(Json::Str(_)) => named += 1,
                Some(_) => odd_name += 1,
                None => unnamed += 1,
            }
        }
        // Three in four get the five fields they lack.
        assert!(named * 10 > rules * 6, "{named} of {rules} are named");
        assert!(unnamed > 0, "a rule is sometimes left without a name");
        assert!(odd_name > 0, "a name the listing made is kept as it was");
    }

    #[test]
    fn a_property_that_snake_casing_leaves_alone_survives_in_the_flat_rule() {
        // The check every run of `sentinel_render` makes, on rules it shapes.
        let rule: Json =
            serde_json::from_str(r#"{"properties": {"displayName": 1, "a": 2, "": 3, "q9": 4}}"#)
                .unwrap();
        let flat: Json =
            serde_json::from_str(r#"{"display_name": 1, "a": 2, "q9": 4, "x": 5}"#).unwrap();
        properties_survive(&rule, &flat);
    }

    #[test]
    #[should_panic(expected = "the property \"q9\" is gone")]
    fn a_plain_property_missing_from_the_flat_rule_is_refused() {
        let rule: Json = serde_json::from_str(r#"{"properties": {"q9": 4}}"#).unwrap();
        let flat: Json = serde_json::from_str(r#"{"a": 2}"#).unwrap();
        properties_survive(&rule, &flat);
    }

    #[test]
    fn sentinel_render_holds_on_every_input() {
        for bytes in seeded_inputs().take(4000) {
            sentinel_render(&mut Unstructured::new(&bytes)).expect("bytes");
        }
    }

    #[test]
    fn the_model_stem_is_cut_at_the_limit_in_bytes_on_a_character_boundary() {
        let exact = "a".repeat(STEM_LIMIT);
        assert_eq!(model_stem(&exact), exact);
        assert_eq!(model_stem(&format!("{exact}a")), exact);
        assert_eq!(model_stem(&"a".repeat(STEM_LIMIT + 50)), exact);
        // Two-byte characters: the last one that fits, no half of one.
        let wide = model_stem(&"é".repeat(STEM_LIMIT));
        assert_eq!(wide.len(), STEM_LIMIT - STEM_LIMIT % 2);
        assert!(wide.chars().all(|c| c == 'é'));
        // A wide character that does not fit stops the stem, a narrow one after it too.
        let near = format!("{}éa", "a".repeat(STEM_LIMIT - 1));
        assert_eq!(model_stem(&near), "a".repeat(STEM_LIMIT - 1));
        assert_eq!(model_stem("a<b>c\n"), "a b c ");
    }

    #[test]
    fn a_stem_is_the_model_with_or_without_the_underscore_of_a_device_name() {
        assert!(is_model_stem("a/b", "a b"));
        assert!(is_model_stem("con", "_con"));
        assert!(!is_model_stem("a/b", "a_b"));
        assert!(!is_model_stem("a", "b"));
        assert!(!is_model_stem("a", "__a"));
    }

    #[test]
    #[should_panic(expected = "the stem is")]
    fn a_stem_past_the_limit_is_refused() {
        stem_is_safe("test", &"s".repeat(STEM_LIMIT + 2));
    }

    #[test]
    fn a_stem_of_the_limit_and_a_device_underscore_is_accepted() {
        stem_is_safe("test", &"s".repeat(STEM_LIMIT + 1));
    }

    #[test]
    #[should_panic(expected = "a character no file name may")]
    fn a_stem_with_a_separator_is_refused() {
        stem_is_safe("test", "a/b");
    }

    fn file(stem: &str, text: &str) -> Plan {
        let mut plan = Plan::default();
        plan.items.push(Item::File {
            stem: stem.to_owned(),
            text: text.to_owned(),
        });
        plan
    }

    #[test]
    #[should_panic(expected = "two files are named")]
    fn two_files_of_one_name_in_different_case_are_refused() {
        let mut taken = Vec::new();
        check_plan("test", &file("Rule", "a: 1\n"), &mut taken);
        check_plan("test", &file("rULE", "a: 1\n"), &mut taken);
    }

    #[test]
    fn a_plan_of_distinct_safe_mappings_is_taken_in_lower_case() {
        let mut taken = Vec::new();
        check_plan("test", &file("Rule", "a: 1\n"), &mut taken);
        check_plan("test", &file("Other", "b: 2\n"), &mut taken);
        assert_eq!(taken, ["rule", "other"]);
    }

    #[test]
    #[should_panic(expected = "the file name is")]
    fn a_plan_with_a_file_name_past_the_limit_is_refused() {
        check_plan("test", &file(&"s".repeat(300), "a: 1\n"), &mut Vec::new());
    }

    #[test]
    #[should_panic(expected = "is not a mapping")]
    fn yaml_that_is_no_mapping_does_not_read_back() {
        reads_back("test", "- a\n- b\n");
    }

    #[test]
    #[should_panic(expected = "does not load")]
    fn yaml_that_does_not_load_does_not_read_back() {
        reads_back("test", "a: [\n");
    }

    #[test]
    fn yaml_that_is_a_mapping_reads_back() {
        reads_back("test", "a: 1\n");
    }

    #[test]
    fn a_document_comes_back_as_it_was() {
        let document =
            object(&mut Unstructured::new(&[0xFF; 300]), 2, &["name", "query"]).expect("bytes");
        document_round_trips("test", &document);
    }
}
