//! The canonical form: the proof says that the text is that of the formal
//! definition; these hold the definition itself to the spec's own words.

#![expect(
    clippy::unwrap_used,
    reason = "a module that does not read fails the test"
)]

use std::fs;
use std::path::Path;

use opentide_mir::read;
use serde_json::{Value, json};

fn canonical(module: &Value) -> String {
    read(&module.to_string())
        .unwrap_or_else(|all| panic!("{all:?}"))
        .canonical_text()
}

/// A module whose plan `main` is this.
fn module(main: &Value) -> Value {
    json!({"mir": "1.0", "language": "none", "profile": "test", "plans": {"main": main}, "alert": null})
}

#[test]
fn the_names_are_sorted_by_their_utf_16_code_units() {
    let events = json!({"node": "source", "name": "events"});
    let mut it = module(&events);
    for name in ["\u{fb33}", "\u{1f600}", "\r", "b", "ab", "a"] {
        it["plans"][name] = events.clone();
    }
    let text = canonical(&it);
    let places: Vec<usize> = [
        "\"\\r\"",
        "\"a\"",
        "\"ab\"",
        "\"b\"",
        "\"main\"",
        "\"\u{1f600}\"",
        "\"\u{fb33}\"",
    ]
    .iter()
    .map(|name| text.find(&format!("{name}:")).unwrap())
    .collect();
    assert!(places.is_sorted(), "{text}");
}

#[test]
fn defaults_and_what_has_no_meaning_are_left_out() {
    let bare = module(&json!({"node": "source", "name": "events"}));
    let full = module(
        &json!({"node": "source", "name": "events", "clock": "time", "window": "run", "at": [0, 6], "written": "x", "via": []}),
    );
    assert_eq!(canonical(&full), canonical(&bare));
    let other = module(&json!({"node": "source", "name": "events", "window": "all"}));
    assert_ne!(canonical(&other), canonical(&bare));
}

#[test]
fn what_a_name_or_a_constant_says_is_kept() {
    let mut it = module(
        &json!({"node": "filter", "input": {"node": "ref", "plan": "at"}, "where":
        {"test": {"field": "a"}, "op": "eq", "values": [{"const": {"reason": 1, "at": 2, "clock": "time"}}], "missing": false}}),
    );
    it["plans"]["at"] = json!({"node": "source", "name": "events"});
    let text = canonical(&it);
    assert!(
        text.contains(r#""at":{"name":"events","node":"source"}"#),
        "{text}"
    );
    assert!(
        text.contains(r#"{"const":{"at":2,"clock":"time","reason":1}}"#),
        "{text}"
    );
}

#[test]
fn an_open_value_loses_its_reason_and_is_refused_without_one() {
    let open = |reason: Option<&str>| {
        let mut it = json!({"open": [1, 2], "id": "x"});
        if let Some(reason) = reason {
            it["reason"] = json!(reason);
        }
        module(
            &json!({"node": "keep", "input": {"node": "source", "name": "events"}, "n": it, "order": []}),
        )
    };
    let text = canonical(&open(Some("the page does not say")));
    assert_eq!(text, canonical(&open(Some("nor does the source"))));
    assert_eq!(
        read(&text).err().unwrap()[0].name.as_deref(),
        Some("reason")
    );
    assert!(read(&open(Some("")).to_string()).is_err());
}

#[test]
fn a_bound_is_refused_without_a_reason() {
    let mut it = module(&json!({"node": "source", "name": "events"}));
    it["bounds"] = json!([{"name": "memory", "max": 5, "reason": "the engine stops"}]);
    assert!(read(&it.to_string()).is_ok());
    it["bounds"][0].as_object_mut().unwrap().remove("reason");
    let problems = read(&it.to_string()).err().unwrap();
    assert_eq!(problems[0].name.as_deref(), Some("reason"));
}

#[test]
fn the_canonical_form_of_every_fixture_is_its_own() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-mir/valid");
    let mut read_back = 0;
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let fixture: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        let text = canonical(&fixture["module"]);
        if let Ok(dir) = std::env::var("MIR_CANONICAL_OUT") {
            fs::write(Path::new(&dir).join(path.file_name().unwrap()), &text).unwrap();
        }
        if !text.contains("\"open\":") {
            let again = read(&text).unwrap_or_else(|all| panic!("{}: {all:?}", path.display()));
            assert_eq!(again.canonical_text(), text, "{}", path.display());
            assert_eq!(again.write(), text, "{}", path.display());
            read_back += 1;
        }
    }
    assert!(read_back > 100, "{read_back}");
}
