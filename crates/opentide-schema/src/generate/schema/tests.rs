use super::*;

use crate::configuration::toml::parse;
use crate::vocab::offer::{HINT_ABBREVIATIONS, dropdown, search_hint, search_text, summary_in};
use crate::vocab::{Entry, Vocabulary};
use opentide_core::json::{Json, Object};

fn sources(config: &str, objects: &[Vocabulary]) -> Sources {
    let mut vocabularies = Vocabularies::bundled();
    for vocabulary in objects {
        vocabularies.insert(vocabulary.clone());
    }
    Sources {
        config: parse(config).unwrap(),
        vocabularies: Arc::new(vocabularies),
    }
}

fn objectives(entries: &[(&str, &str)]) -> Vocabulary {
    let keys: Vec<Json> = entries
        .iter()
        .map(|(id, name)| {
            Json::object([
                ("id", Json::from(*id)),
                ("name", Json::from(*name)),
                ("description", Json::from("Finds it. Then more.")),
            ])
        })
        .collect();
    let table = Object::from([
        ("name".to_owned(), Json::from("Detection Objectives")),
        ("field".to_owned(), Json::from("objective")),
        ("key".to_owned(), Json::from("id")),
        ("keys".to_owned(), Json::Array(keys)),
    ]);
    Vocabulary::from_object(table, "objective").unwrap()
}

const CONFIG: &str = r#"
[[deployment.statuses]]
name = "DEVELOPMENT"
description = "Being written."
strategy = "INERT"

[[deployment.statuses]]
name = "PRODUCTION"
description = "Live."
strategy = "RELEASE"

[[deployment.responders]]
name = "SOC"
description = "Tier 1."

[platforms.sentinel.platform]
enabled = true
name = "Microsoft Sentinel"
description = "The SIEM."

[[platforms.sentinel.tenants]]
name = "prod"
description = "Production."

[platforms.splunk.platform]
enabled = false

[[visibility.assets]]
name = "dc"
description = "Domain controllers"
criticality = "High"

[[visibility.logsources]]
name = "SecurityEvent"
description = "Windows events"
system = "sentinel"
tenants = ["prod"]
assets = ["dc", "missing"]

[[visibility.logsources]]
name = "SecurityEvent"
description = "The same table"
system = "microsoft_defender"
"#;

fn rule(identifier: &str, sources: &Sources) -> Value {
    revision_schema(identifier, sources).unwrap().to_value()
}

fn strings(value: &Value) -> Vec<&str> {
    value
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item.as_str().unwrap_or("<null>"))
        .collect()
}

#[test]
fn every_registered_revision_has_a_schema_and_no_other() {
    let sources = sources("", &[]);
    for identifier in ["rule::1.0", "rule::1.1", "threat::1.0", "objective::1.0"] {
        let schema = rule(identifier, &sources);
        assert_eq!(schema["additionalProperties"], false, "{identifier}");
        assert!(
            !serde_json::to_string(&schema).unwrap().contains("\"tide."),
            "{identifier} keeps a framework keyword"
        );
    }
    assert!(revision_schema("rule::9.9", &sources).is_none());
}

#[test]
fn the_family_requires_its_keys_first_and_keeps_the_models() {
    let schema = rule("threat::1.0", &sources("", &[]));
    let required = strings(&schema["required"]);
    assert_eq!(
        &required[..4],
        ["name", "criticality", "metadata", "threat"]
    );
    assert_eq!(schema["title"], "Threat Vector Schema");
    let schema = rule("rule::1.1", &sources("", &[]));
    let required = strings(&schema["required"]);
    assert_eq!(
        &required[..5],
        [
            "name",
            "metadata",
            "response",
            "description",
            "configurations"
        ]
    );
    assert_eq!(
        required.iter().filter(|key| **key == "name").count(),
        1,
        "{required:?}"
    );
}

#[test]
fn metadata_schema_is_the_revisions_identifier() {
    let schema = rule("rule::1.1", &sources("", &[]));
    let metadata = deref_pointer(&schema, "/properties/metadata");
    let pinned = schema
        .pointer(&format!("{metadata}/properties/schema"))
        .unwrap();
    assert_eq!(pinned["const"], "rule::1.1");
    assert_eq!(pinned["type"], "string");
}

#[test]
fn a_pinned_vocabulary_becomes_an_enum_with_its_texts() {
    let schema = rule("rule::1.1", &sources("", &[]));
    let metadata = deref_pointer(&schema, "/properties/metadata");
    let tlp = schema
        .pointer(&format!("{metadata}/properties/tlp"))
        .unwrap();
    assert_eq!(
        strings(&tlp["enum"]),
        ["clear", "green", "amber", "amber+strict", "red"]
    );
    assert_eq!(tlp["markdownEnumDescriptions"].as_array().unwrap().len(), 5);
    assert_eq!(tlp["enumDescriptions"].as_array().unwrap().len(), 5);
    let markdown = tlp["markdownEnumDescriptions"][0].as_str().unwrap();
    assert!(
        markdown.starts_with("### Clear\n\n**Identifier**: `TLP:CLEAR`"),
        "{markdown}"
    );
    assert!(markdown.contains("_Vocabulary_ : `"), "{markdown}");
}

#[test]
fn a_nullable_field_keeps_null_beside_its_enum() {
    let schema = rule("rule::1.1", &sources("", &[]));
    let severity = &schema["properties"]["severity"];
    let values = strings(&severity["enum"]);
    assert_eq!(values.last(), Some(&"<null>"), "{values:?}");
    assert!(values.contains(&"High"), "{values:?}");
}

#[test]
fn model_vocabularies_offer_search_hints_after_their_values() {
    let objectives = objectives(&[
        ("00000000-0000-4000-8000-000000000001", "Credential access"),
        ("00000000-0000-4000-8000-000000000002", "Lateral movement"),
    ]);
    let schema = rule("rule::1.1", &sources("", &[objectives]));
    let values = strings(&schema["properties"]["detection_model"]["enum"]);
    assert_eq!(
        values,
        [
            "00000000-0000-4000-8000-000000000001",
            "00000000-0000-4000-8000-000000000002",
            "00000000-0000-4000-8000-000000000001 #Credential access",
            "00000000-0000-4000-8000-000000000002 #Lateral movement",
            "<null>",
        ]
    );
    let plain = strings(&schema["properties"]["detection_model"]["enumDescriptions"]);
    assert_eq!(plain[0], "Credential access: Finds it.");
}

#[test]
fn an_empty_vocabulary_offers_the_empty_string() {
    let schema = rule("rule::1.1", &sources("", &[objectives(&[])]));
    assert_eq!(
        strings(&schema["properties"]["detection_model"]["enum"]),
        ["", "<null>"]
    );
}

#[test]
fn long_hints_are_abbreviated_unless_the_field_says_not_to() {
    let mut entry = Entry {
        key: "T1".to_owned(),
        name: "Use of a tool and an agent with credentials to escalate privileges".to_owned(),
        version: "1.0".parse().unwrap(),
        removed: None,
        description: crate::vocab::Description::default(),
        icon: String::new(),
        link: String::new(),
        stages: Vec::new(),
        extra: Object::new(),
    };
    // Whole words only, and none dropped: `Use` and `to` stay.
    assert_eq!(
        search_hint("T1", &entry, false),
        "T1 #Use of a tool & an agent w/ credentials to escalate privileges"
    );
    entry.name = "User Activity Based Checks used with Andromeda and Usenet sandboxes".to_owned();
    assert_eq!(
        search_hint("T1", &entry, false),
        "T1 #User Activity Based Checks used w/ Andromeda & Usenet sandboxes"
    );
    entry.name = "Use of a tool and an agent with credentials to escalate privileges".to_owned();
    assert_eq!(
        search_hint("T1", &entry, true),
        "T1 #Use of a tool and an agent with credentials to escalate privileges"
    );
    entry.name = "Short".to_owned();
    entry
        .extra
        .insert("alias".to_owned(), Json::Array(vec!["S".into()]));
    assert_eq!(search_hint("T1", &entry, false), "T1 #Short, S");
}

/// Every search hint of the bundled ATT&CK and actor vocabularies says each
/// word of the entry's name and aliases, whole or as one of
/// [`HINT_ABBREVIATIONS`]: none loses letters (`Bypass User Account Control`
/// once read `Bypass  r Account Control`) and none is dropped.
#[test]
fn no_search_hint_of_the_bundled_vocabularies_loses_letters_from_a_word() {
    let mut checked = 0;
    let mut abbreviated = 0;
    for field in ["att&ck", "actors"] {
        let vocabulary = crate::vocab::bundled::get(field).unwrap();
        for entry in vocabulary.entries.values() {
            let hint = search_hint(&entry.key, entry, false);
            let (value, shown) = hint.split_once(" #").unwrap();
            assert_eq!(value, entry.key, "{hint}");
            let tips = search_text(entry);
            let words: Vec<&str> = tips.split(' ').collect();
            let shown: Vec<&str> = shown.split(' ').collect();
            assert_eq!(
                words.len(),
                shown.len(),
                "a word was dropped: {hint} ({tips})"
            );
            for (word, said) in words.iter().zip(&shown) {
                assert!(
                    word == said || HINT_ABBREVIATIONS.contains(&(*word, *said)),
                    "`{word}` is shown as `{said}`: {hint}"
                );
            }
            checked += 1;
            abbreviated += usize::from(shown != words);
        }
    }
    assert!(checked > 2000, "{checked} entries");
    assert!(abbreviated > 0, "no hint was long enough to abbreviate");
    let attack = crate::vocab::bundled::get("att&ck").unwrap();
    let uac = &attack.entries["T1548.002"];
    assert_eq!(
        search_hint("T1548.002", uac, false),
        "T1548.002 #Abuse Elevation Control Mechanism: Bypass User Account Control"
    );
}

#[test]
fn configurations_offer_each_enabled_platform_with_its_statuses_and_tenants() {
    let schema = rule("rule::1.1", &sources(CONFIG, &[]));
    let configurations = &schema["properties"]["configurations"];
    let platforms: Vec<&String> = configurations["properties"]
        .as_object()
        .unwrap()
        .keys()
        .collect();
    assert_eq!(platforms, ["sentinel"]);
    let sentinel = &configurations["properties"]["sentinel"];
    assert_eq!(sentinel["title"], "Microsoft Sentinel");
    assert_eq!(sentinel["description"], "The SIEM.");
    assert_eq!(sentinel["type"], "object");
    assert_eq!(sentinel["additionalProperties"], false);
    assert_eq!(
        &strings(&sentinel["required"])[..4],
        ["status", "query", "scheduling", "alert"]
    );
    assert_eq!(
        strings(&sentinel["properties"]["status"]["enum"]),
        ["DEVELOPMENT", "PRODUCTION"]
    );
    let status_docs = strings(&sentinel["properties"]["status"]["markdownEnumDescriptions"]);
    assert_eq!(
        status_docs[1],
        "**Strategy**: `RELEASE` - _Deployment from the default branch (also called trunk, or \
         main branch)_\n\nLive."
    );
    let tenants = &sentinel["properties"]["tenants"];
    assert_eq!(strings(&tenants["items"]["enum"]), ["prod"]);
    assert_eq!(tenants["uniqueItems"], true);
    assert_eq!(
        strings(&sentinel["properties"]["schema"]["enum"]),
        ["platform::sentinel::1.0", "<null>"]
    );
    // The definition itself is not narrowed: only the recomposed copy is.
    assert!(
        schema["$defs"]["SentinelConfig"]["properties"]["status"]
            .get("enum")
            .is_none()
    );
}

#[test]
fn no_enabled_platform_recomposes_nothing() {
    let schema = rule("rule::1.1", &sources("", &[]));
    assert_eq!(
        schema["properties"]["configurations"]["properties"],
        json!({})
    );
    assert_eq!(
        schema["properties"]["configurations"]["recomposition"],
        "systems"
    );
}

#[test]
fn responders_constrain_the_field_only_when_configured() {
    let configured = rule("rule::1.1", &sources(CONFIG, &[]));
    let response = deref_pointer(&configured, "/properties/response/anyOf/0");
    let responders = configured
        .pointer(&format!("{response}/properties/responders"))
        .unwrap();
    assert_eq!(strings(&responders["enum"]), ["SOC", "<null>"]);
    let bare = rule("rule::1.1", &sources("", &[]));
    let response = deref_pointer(&bare, "/properties/response/anyOf/0");
    let responders = bare
        .pointer(&format!("{response}/properties/responders"))
        .unwrap();
    assert!(responders.get("enum").is_none(), "{responders}");
}

#[test]
fn signals_name_the_configured_log_sources_bare_and_qualified() {
    let schema = rule("objective::1.0", &sources(CONFIG, &[]));
    let text = serde_json::to_string(&schema).unwrap();
    let start = text.find("\"SecurityEvent\"").unwrap();
    assert!(start > 0);
    let offer = logsources(parse(CONFIG).unwrap().node()).unwrap();
    assert_eq!(
        offer.values,
        [
            json!("SecurityEvent"),
            json!("sentinel::SecurityEvent"),
            json!("sentinel::prod::SecurityEvent"),
            json!("microsoft_defender::SecurityEvent"),
        ]
    );
    assert!(offer.markdown[0].contains("---\n\n### SecurityEvent"));
    assert!(offer.markdown[0].contains("_Warning_: Asset not found"));
    assert!(offer.markdown[0].contains("_Criticality_: High"));
}

#[test]
fn the_enum_lands_on_the_string_or_array_branch() {
    let keywords: Map<String, Value> = serde_json::from_value(json!({"enum": ["a"]})).unwrap();
    let mut union: Map<String, Value> = serde_json::from_value(json!({
        "anyOf": [{"type": "string"}, {"type": "array", "items": {"type": "string"}},
                  {"type": "array", "items": {"type": "object"}}, {"type": "null"}]
    }))
    .unwrap();
    apply_enum(&mut union, &keywords);
    assert_eq!(
        Value::Object(union),
        json!({"anyOf": [
            {"type": "string", "enum": ["a"]},
            {"type": "array", "items": {"enum": ["a"]}, "uniqueItems": true},
            {"type": "array", "items": {"type": "object"}},
            {"type": "null"},
        ]})
    );
    let mut list: Map<String, Value> =
        serde_json::from_value(json!({"type": ["array", "null"], "items": {"type": "string"}}))
            .unwrap();
    apply_enum(&mut list, &keywords);
    assert_eq!(list["items"], json!({"enum": ["a"]}));
    let mut integer: Map<String, Value> =
        serde_json::from_value(json!({"type": ["integer", "null"]})).unwrap();
    apply_enum(&mut integer, &keywords);
    assert!(integer.get("enum").is_none());
}

#[test]
fn a_vocabulary_union_defined_apart_is_written_in_place() {
    let mut schema = json!({
        "properties": {
            "killchain": {"anyOf": [{"$ref": "#/$defs/Killchain"}, {"type": "null"}], "tide.vocab": true},
            "other": {"anyOf": [{"$ref": "#/$defs/Killchain"}, {"type": "null"}]},
            "body": {"anyOf": [{"$ref": "#/$defs/Body"}, {"type": "null"}], "tide.vocab": true},
        },
        "$defs": {
            "Killchain": {"anyOf": [{"type": "string"}, {"type": "array", "items": {"type": "string"}}]},
            "Body": {"type": "object", "properties": {"a": {"type": "string"}}},
        },
    });
    let defs = schema["$defs"].clone();
    inline_vocabulary_unions(&mut schema);
    assert_eq!(
        schema["properties"]["killchain"]["anyOf"],
        json!([{"type": "string"}, {"type": "array", "items": {"type": "string"}}, {"type": "null"}])
    );
    // A field without a vocabulary, a model, and the definitions are kept.
    assert_eq!(
        schema["properties"]["other"]["anyOf"][0],
        json!({"$ref": "#/$defs/Killchain"})
    );
    assert_eq!(
        schema["properties"]["body"]["anyOf"][0],
        json!({"$ref": "#/$defs/Body"})
    );
    assert_eq!(schema["$defs"], defs);
}

#[test]
fn objects_are_closed_unless_they_say_otherwise() {
    let mut schema = Schema::try_from(json!({
        "properties": {
            "open": {"type": "object"},
            "map": {"type": "object", "additionalProperties": {"type": "string"}},
            "any": {"type": "object", "additionalProperties": true},
        }
    }))
    .unwrap();
    CloseObjects.transform(&mut schema);
    let value = schema.to_value();
    assert_eq!(value["properties"]["open"]["additionalProperties"], false);
    assert_eq!(
        value["properties"]["map"]["additionalProperties"],
        json!({"type": "string"})
    );
    assert_eq!(value["properties"]["any"]["additionalProperties"], true);
}

#[test]
fn the_visibility_schema_is_the_configuration_models() {
    let schema = visibility_schema().to_value();
    assert_eq!(schema["title"], "visibility.toml");
    assert_eq!(schema["additionalProperties"], false);
    assert_eq!(strings(&schema["required"]), ["logsources"]);
    assert_eq!(
        schema["$defs"]["VisibilityLogSource"]["properties"]["columns"]["type"],
        json!(["object", "null"])
    );
}

#[test]
fn the_editor_text_is_annotated() {
    let schema = revision_schema("threat::1.0", &sources("", &[])).unwrap();
    let text = editor_text(&schema);
    assert!(text.ends_with("}\n"));
    assert!(
        text.contains("\"$comment\": \"Generated by opentide"),
        "{}",
        text.chars().take(400).collect::<String>()
    );
    // UTF-8 as it is: no `\uXXXX` escape stands for a character past ASCII.
    assert!(!text.contains("\\u00"));
}

#[test]
fn an_all_lower_case_name_is_title_cased_by_english_rules() {
    let vocabulary = objectives(&[
        ("o1", "command and control over it's own channel"),
        ("o2", "already Cased name"),
        ("o3", "o3"),
    ]);
    let heading = |key: &str| -> String {
        let entry = &vocabulary.entries[key];
        dropdown(&vocabulary, entry, &[])
            .lines()
            .next()
            .unwrap()
            .to_owned()
    };
    // Small words stay lower case and an apostrophe starts no word.
    assert_eq!(
        heading("o1"),
        "### Command and Control Over It's Own Channel"
    );
    // A name that has a capital is written as it is.
    assert_eq!(heading("o2"), "### already Cased name");
    assert_eq!(heading("o3"), "### O3");
}

/// The `tide.*` keywords [`ResolveValues`] does not resolve: no object model
/// may carry one, or its schema would silently leave out what the keyword
/// asks for (a model that needs one adds its branch, with a test).
#[test]
fn no_model_carries_a_keyword_the_generator_does_not_resolve() {
    let unresolved = [
        keys::META_DEPRECATION,
        keys::CONFIG_VISIBILITY_DETECTORS,
        keys::CONFIG_PARAMETER_LIST,
        keys::CONFIG_SYSTEMS_ENABLED,
        keys::VOCAB_STAGES,
    ];
    let texts: Vec<(String, String)> = ["rule::1.0", "rule::1.1", "threat::1.0", "objective::1.0"]
        .into_iter()
        .map(|identifier| {
            (
                identifier.to_owned(),
                serde_json::to_string(&revision_model_schema(identifier).unwrap()).unwrap(),
            )
        })
        .collect();
    for (name, text) in &texts {
        // The derived schemas do carry the keywords that are resolved.
        assert!(text.contains("\"tide."), "{name}: no tide keyword at all");
        for keyword in unresolved {
            assert!(
                !text.contains(&format!("\"{keyword}\"")),
                "{name} carries {keyword}, which the generator does not resolve"
            );
        }
    }
}

/// The description summary is worked out once per distinct text: a hit
/// answers what the Markdown clean-up answers, an edited description is
/// worked out afresh, and the cache starts over at its bound.
#[test]
fn a_description_summary_is_kept_by_its_text_and_bounded() {
    use std::collections::HashMap;
    use std::sync::Mutex;

    let cache = Mutex::new(HashMap::new());
    let text = "Runs **commands** through [a shell](https://example.org). And more.";
    let expected =
        super::super::annotate::first_sentence(&super::super::annotate::plain_text(text, true));
    assert_eq!(expected, "Runs commands through a shell.");
    assert_eq!(summary_in(&cache, 2, text), expected);
    assert_eq!(cache.lock().unwrap().get(text), Some(&expected));
    // A hit is the cached answer, not a fresh one.
    cache
        .lock()
        .unwrap()
        .insert(text.to_owned(), "cached".to_owned());
    assert_eq!(summary_in(&cache, 2, text), "cached");
    // Another text is its own entry; the third starts the cache over.
    assert_eq!(summary_in(&cache, 2, "Second. Third."), "Second.");
    assert_eq!(cache.lock().unwrap().len(), 2);
    assert_eq!(summary_in(&cache, 2, "Fourth `x`."), "Fourth x.");
    let kept = cache.lock().unwrap();
    assert_eq!(kept.len(), 1);
    assert!(kept.contains_key("Fourth `x`."));
}

/// The offers `build.rs` makes (`OFFERED` there) are the bundled offers the
/// schemas and the field catalog ask for, no fewer and no more.
#[test]
fn the_build_makes_the_offers_the_catalog_asks_for() {
    use crate::configuration::resolve::{Instance, resolve};
    use crate::vocab::bundled_offers;

    ASKED.with(|asked| asked.borrow_mut().clear());
    let resolved = resolve(&Instance {
        skip_parent: true,
        ..Instance::default()
    })
    .unwrap();
    let sources = Sources {
        config: resolved.tree,
        vocabularies: Arc::new(Vocabularies::bundled()),
    };
    // Both phases that resolve vocabularies: the language server's field catalog
    // and `generate schemas` (each registered revision's editor schema).
    let _ = crate::generate::catalog::fields_catalog("test", &sources);
    let schemas = crate::generate::workspace::schema_artifacts(&sources);
    assert!(!schemas.is_empty());
    let mut asked: Vec<(String, bool)> = ASKED.with(|asked| asked.borrow().clone());
    asked.sort();
    asked.dedup();
    let mut made: Vec<(String, bool)> = bundled_offers::offered()
        .map(|(field, scoped)| (field.to_owned(), scoped))
        .collect();
    made.sort();
    assert_eq!(
        asked, made,
        "an offer the build does not make, or makes for nothing"
    );
}

/// The offer read from what the build made is the offer worked out at run
/// time from the bundled document, for every reference the build makes one of
/// (the bytes of the field catalog, in `tests/catalog.rs`, hold the rest).
#[test]
fn what_the_build_made_is_what_is_worked_out_at_run_time() {
    use crate::vocab::{VocabRef, bundled, bundled_offers};

    let vocabularies = Vocabularies::bundled();
    let mut checked = 0;
    for (reference, scoped) in bundled_offers::offered() {
        let options = VocabOptions {
            scoped,
            no_wrap: false,
        };
        let vocab: VocabRef = reference.parse().unwrap();
        let worked_out = offer_of(&bundled::get(&vocab.field).unwrap(), &vocab, options);
        assert!(!worked_out.values.is_empty(), "{reference}");
        assert_eq!(
            bundled_offer(reference, scoped),
            Some(&worked_out),
            "{reference} (scoped: {scoped})"
        );
        // And through the lookup the schemas use, against the same lookup for a
        // vocabulary the workspace brings (a copy of the bundled document), which
        // is worked out and never read from what the build made.
        let mut brought = Vocabularies::bundled();
        brought.insert((*bundled::get(&vocab.field).unwrap()).clone());
        assert!(!brought.uses_bundled(&vocab.field));
        assert!(vocabularies.uses_bundled(&vocab.field));
        assert_eq!(
            vocabulary_offer(&vocabularies, reference, options),
            vocabulary_offer(&brought, reference, options),
            "{reference} (scoped: {scoped})"
        );
        checked += 1;
    }
    assert_eq!(checked, 16);
}

/// A vocabulary the workspace brings, a data root's vocabularies, a field that
/// asks for unwrapped hints and a reference the build made nothing of are
/// worked out from the vocabularies the workspace has.
#[test]
fn a_vocabulary_of_the_workspace_is_worked_out_not_read() {
    use crate::vocab::bundled_offers;

    let replaced = Object::from([
        ("name".to_owned(), Json::from("Traffic Light Protocol")),
        ("field".to_owned(), Json::from("tlp")),
        ("key".to_owned(), Json::from("name")),
        (
            "keys".to_owned(),
            Json::Array(vec![Json::object([("name", Json::from("mine"))])]),
        ),
    ]);
    let own = Vocabulary::from_object(replaced, "tlp").unwrap();
    let options = VocabOptions {
        scoped: false,
        no_wrap: false,
    };
    assert!(bundled_offers::offered().any(|offered| offered == ("tlp::1.0", false)));
    let bundled_only = vocabulary_offer(&Vocabularies::bundled(), "tlp::1.0", options);
    assert_eq!(
        bundled_only.values,
        ["clear", "green", "amber", "amber+strict", "red"]
    );
    // A document of the workspace replaces the bundled one.
    let mut vocabularies = Vocabularies::bundled();
    vocabularies.insert(own);
    assert_eq!(
        vocabulary_offer(&vocabularies, "tlp::1.0", options).values,
        ["mine"]
    );
    // A data root's vocabularies are not the bundled ones.
    let (rooted, _) = Vocabularies::from_files([]);
    assert_eq!(vocabulary_offer(&rooted, "tlp::1.0", options).values, [""]);
    // A reference the build made nothing of, and unwrapped hints, are worked out.
    let pin = vocabulary_offer(&Vocabularies::bundled(), "tlp::0.1", options);
    assert_eq!(pin.values, [""]);
    let unwrapped = vocabulary_offer(
        &Vocabularies::bundled(),
        "att&ck::1.2",
        VocabOptions {
            scoped: false,
            no_wrap: true,
        },
    );
    assert_ne!(
        unwrapped,
        vocabulary_offer(&Vocabularies::bundled(), "att&ck::1.2", options)
    );
}

#[test]
fn closing_objects_leaves_the_data_keywords_alone() {
    // #1614: an object inside `enum`, `const`, `default` or `examples` is a
    // value, not a schema.
    let data = json!({"type": "object"});
    let mut node = json!({
        "type": "object",
        "properties": {"inner": {"type": "object"}},
        "enum": [data],
        "const": data,
        "default": data,
        "examples": [data],
    });
    close(&mut node);
    assert_eq!(node["additionalProperties"], false);
    assert_eq!(node["properties"]["inner"]["additionalProperties"], false);
    assert_eq!(node["enum"], json!([data]));
    assert_eq!(node["const"], data);
    assert_eq!(node["default"], data);
    assert_eq!(node["examples"], json!([data]));
}

#[test]
fn framework_keywords_are_stripped_inside_lists() {
    // #1614: a union's branches lose theirs too.
    let mut node = json!({
        "tide.vocab": true,
        "anyOf": [{"type": "string", "tide.vocab": "tlp"}, {"type": "null"}],
    });
    strip(&mut node);
    assert_eq!(
        node,
        json!({"anyOf": [{"type": "string"}, {"type": "null"}]})
    );
}

#[test]
fn the_objective_family_requires_its_keys_first() {
    // #1614: the objective's own title and required keys.
    let schema = rule("objective::1.0", &sources("", &[]));
    assert_eq!(schema["title"], "Detection Objective Schema");
    assert_eq!(
        &strings(&schema["required"])[..3],
        ["name", "metadata", "objective"]
    );
}

#[test]
fn a_platform_block_requires_the_models_keys_once_each() {
    // #1614: the block's required keys are the extras', then each of the
    // model's not already listed.
    let schema = rule("rule::1.1", &sources(CONFIG, &[]));
    let required =
        strings(&schema["properties"]["configurations"]["properties"]["sentinel"]["required"]);
    let model = strings(&schema["$defs"]["SentinelConfig"]["required"]);
    assert!(!model.is_empty());
    for key in &model {
        assert_eq!(
            required.iter().filter(|listed| *listed == key).count(),
            1,
            "{key}: {required:?}"
        );
    }
    let mut unique = required.clone();
    unique.sort_unstable();
    unique.dedup();
    assert_eq!(unique.len(), required.len(), "{required:?}");
}

#[test]
fn only_a_bare_reference_to_a_union_is_written_in_place() {
    // #1614: a branch with keywords beside its `$ref` stays as it is, a
    // vocabulary field inside a list is reached, and the data keywords are
    // not walked.
    let defs = json!({
        "Union": {"anyOf": [{"type": "string"}, {"type": "array"}]},
    });
    let defs = defs.as_object().unwrap();
    let field = json!({
        "tide.vocab": true,
        "anyOf": [{"$ref": "#/$defs/Union"}, {"type": "null"}],
    });
    let inlined = json!({
        "tide.vocab": true,
        "anyOf": [{"type": "string"}, {"type": "array"}, {"type": "null"}],
    });
    let mut node = json!({
        "allOf": [field],
        "enum": [field],
        "const": field,
        "default": field,
    });
    inline_unions_in(&mut node, defs);
    assert_eq!(
        node,
        json!({"allOf": [inlined], "enum": [field], "const": field, "default": field})
    );
    let described = json!({
        "tide.vocab": true,
        "anyOf": [{"$ref": "#/$defs/Union", "description": "Its own."}],
    });
    let mut node = described.clone();
    inline_unions_in(&mut node, defs);
    assert_eq!(node, described);
}

#[test]
fn vocabulary_fields_are_resolved_in_lists_and_property_maps_only() {
    // #1614: a field named by its property (`tide.vocab: true`), by a list of
    // references, or inside a union's branches takes the enum; the data
    // keywords are not walked.
    let sources = sources("", &[]);
    let tlp = ["clear", "green", "amber", "amber+strict", "red"];
    let field = json!({"type": "string", "tide.vocab": "tlp::1.0"});
    let mut node = json!({
        "anyOf": [field],
        "properties": {
            "tlp": {"type": "string", "tide.vocab": true},
            "listed": {"type": "string", "tide.vocab": ["tlp::1.0"]},
        },
        "enum": [field],
        "const": field,
        "default": field,
    });
    resolve_node(&mut node, None, &sources);
    assert_eq!(strings(&node["anyOf"][0]["enum"]), tlp);
    assert_eq!(strings(&node["properties"]["tlp"]["enum"]), tlp);
    assert_eq!(strings(&node["properties"]["listed"]["enum"]), tlp);
    for data in [&node["enum"][0], &node["const"], &node["default"]] {
        assert_eq!(*data, field);
    }
}

#[test]
fn plain_descriptions_are_written_when_asked_for_and_one_per_value() {
    // #1614: `enumDescriptions` only with `plain`, and only when they pair.
    let offer = Offer {
        values: vec!["a".to_owned()],
        markdown: vec!["**A**".to_owned()],
        plain: vec!["A".to_owned()],
        ..Offer::default()
    };
    assert_eq!(
        Value::Object(offer.keywords(true)),
        json!({"enum": ["a"], "markdownEnumDescriptions": ["**A**"], "enumDescriptions": ["A"]})
    );
    assert_eq!(
        Value::Object(offer.keywords(false)),
        json!({"enum": ["a"], "markdownEnumDescriptions": ["**A**"]})
    );
    let unpaired = Offer {
        plain: Vec::new(),
        ..offer
    };
    assert!(!unpaired.keywords(true).contains_key("enumDescriptions"));
}

#[test]
fn an_enum_lands_on_strings_and_lists_of_them_only() {
    // #1614: items are objects by type, properties or reference; another
    // scalar type takes no enum.
    for (items, objects) in [
        (json!({"type": "object"}), true),
        (json!({"properties": {}}), true),
        (json!({"$ref": "#/$defs/A"}), true),
        (json!({"type": "string"}), false),
        (json!({}), false),
    ] {
        let array = json!({"type": "array", "items": items});
        assert_eq!(
            items_are_objects(array.as_object().unwrap()),
            objects,
            "{items}"
        );
    }
    assert!(!items_are_objects(
        json!({"type": "array"}).as_object().unwrap()
    ));
    let keywords = json!({"enum": ["a"]});
    let keywords = keywords.as_object().unwrap();
    for kind in ["integer", "boolean", "object"] {
        let mut field = json!({"type": kind}).as_object().cloned().unwrap();
        apply_enum(&mut field, keywords);
        assert_eq!(Value::Object(field), json!({"type": kind}));
    }
    let mut field = json!({"type": "array", "items": {"type": "object"}})
        .as_object()
        .cloned()
        .unwrap();
    apply_enum(&mut field, keywords);
    assert_eq!(
        Value::Object(field),
        json!({"type": "array", "items": {"type": "object"}})
    );
}

#[test]
fn a_log_source_describes_its_own_assets_tenants_and_qualified_names() {
    // #1614: each asset is found by its name, with its custom details; a
    // source without tenants or assets says nothing of them.
    let config = r#"
[[visibility.assets]]
name = "web"
description = "Web servers"
criticality = "Low"

[[visibility.assets]]
name = "dc"
description = "Domain controllers"
criticality = "High"
custom_details = { owner = "it" }

[[visibility.logsources]]
name = "Syslog"
description = "Unix logs"
system = "splunk"

[[visibility.logsources]]
name = "SecurityEvent"
description = "Windows events"
system = "sentinel"
tenants = ["prod"]
assets = ["dc"]
"#;
    let offer = logsources(parse(config).unwrap().node()).unwrap();
    assert_eq!(
        offer.values,
        [
            "Syslog",
            "SecurityEvent",
            "splunk::Syslog",
            "sentinel::SecurityEvent",
            "sentinel::prod::SecurityEvent",
        ]
    );
    // A source without tenants or assets: its name, system and description.
    assert_eq!(
        offer.markdown[0],
        "### Syslog\n**System**: splunk\n**Description**: Unix logs\n\n"
    );
    // Its tenants, and the asset it names (not the other) with its details.
    let parts: Vec<&str> = offer.markdown[1].split("\n\n").collect();
    assert_eq!(
        parts[..3],
        [
            "### SecurityEvent\n**System**: sentinel\n**Description**: Windows events",
            "**Tenants**: prod",
            "### Associated Assets:",
        ]
    );
    assert_eq!(
        parts[3],
        "- **dc**\n  - _Criticality_: High\n  - _Description_: Domain controllers\n  \
         - _Custom Details_:\n    - owner: it\n"
    );
    // Each qualified name is described as its bare one.
    assert_eq!(offer.markdown[3], offer.markdown[1]);
    assert_eq!(offer.markdown[4], offer.markdown[1]);
    assert!(logsources(parse("").unwrap().node()).is_none());
}

#[test]
fn a_model_vocabulary_with_hints_turned_off_offers_its_values_only() {
    // #1614: `vocab.search_hints = false` drops the hints, and only them.
    let keys = vec![Json::object([
        ("id", Json::from("00000000-0000-4000-8000-000000000001")),
        ("name", Json::from("Credential access")),
    ])];
    let table = Object::from([
        ("name".to_owned(), Json::from("Detection Objectives")),
        ("field".to_owned(), Json::from("objective")),
        ("key".to_owned(), Json::from("id")),
        ("vocab.search_hints".to_owned(), Json::Bool(false)),
        ("keys".to_owned(), Json::Array(keys)),
    ]);
    let vocabulary = Vocabulary::from_object(table, "objective").unwrap();
    assert!(!vocabulary.search_hints());
    let schema = rule("rule::1.1", &sources("", &[vocabulary]));
    assert_eq!(
        strings(&schema["properties"]["detection_model"]["enum"]),
        ["00000000-0000-4000-8000-000000000001", "<null>"]
    );
}

/// An object vocabulary with two stages whose descriptions sit either side
/// of the 300-character cut, and one entry `W` named `W`.
fn staged() -> Vocabulary {
    let text = format!(
        "name = \"Objectives\"\nfield = \"objective\"\nkey = \"id\"\n\
         [[stages]]\nid = \"S1\"\nname = \"Stage One\"\ndescription = \"{}\"\n\
         [[stages]]\nid = \"S2\"\nname = \"Stage Two\"\ndescription = \"{}\"\n\
         [[keys]]\nid = \"W\"\nname = \"W\"\ndescription = \"Wins. Then more.\"\n\
         criticality = \"\"\npriority = \"P1\"\nlink = \"https://example.com/w\"\n",
        "a".repeat(300),
        "b".repeat(301),
    );
    Vocabulary::from_file("objective.vocab.toml", &text).unwrap()
}

#[test]
fn a_dropdown_shows_each_part_it_has_and_its_stages_by_name() {
    // #1614: an empty level is passed over for the next, each stage is the
    // one its id names, a description past 300 characters is cut, and an
    // unknown stage is written as it is.
    let vocabulary = staged();
    let entry = &vocabulary.entries["W"];
    let stages = ["S1".to_owned(), "S2".to_owned()];
    let text = dropdown(&vocabulary, entry, &stages);
    let stage_one = format!("**Stage One**: _{}_", "a".repeat(300));
    let stage_two = format!("**Stage Two**: _{}..._", "b".repeat(300));
    let parts: Vec<&str> = text.trim_end().split("\n\n").collect();
    assert_eq!(
        parts,
        [
            "### W",
            "**Identifier**: `W`",
            "_Vocabulary_ : `Objectives`",
            "**Priority**: P1",
            &stage_one,
            &stage_two,
            "https://example.com/w",
            "---",
            "Wins. Then more.",
        ]
    );
    let unknown = dropdown(&vocabulary, entry, &["S9".to_owned()]);
    assert!(
        unknown.contains("**Priority**: P1\n\n`S9`\n\nhttps://"),
        "{unknown}"
    );
}

#[test]
fn a_dropdown_leaves_out_the_parts_an_entry_lacks() {
    // #1614: no level, no stage, no link and no description write nothing.
    let vocabulary = Vocabulary::from_file(
        "t.vocab.toml",
        "name = \"T\"\nfield = \"t\"\n[[keys]]\nname = \"a\"\n",
    )
    .unwrap();
    assert_eq!(
        dropdown(&vocabulary, &vocabulary.entries["a"], &[]),
        "### A\n\n**Identifier**: `a`\n\n_Vocabulary_ : `T`\n\n---\n"
    );
}

#[test]
fn a_plain_description_leaves_out_a_name_the_value_ends_with() {
    // #1614: `W` offered as `W` is described by its first sentence alone.
    let vocabulary = staged();
    let offer = offer_of(
        &vocabulary,
        &"objective".parse().unwrap(),
        VocabOptions {
            scoped: false,
            no_wrap: false,
        },
    );
    assert_eq!(offer.values[0], "W");
    assert_eq!(offer.plain[0], "Wins.");
}
