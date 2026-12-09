//! The Tide grammar's scopes are generated from the semantic-token mapping
//! (#1809): each construct's TextMate scope is under the scopes its token
//! type maps to in the `opentide-yaml` language contribution (copied to
//! `highlights/test/fixtures/semantic-token-scopes.json`), so a theme
//! colours it as it colours the server's token for the same text. The
//! innermost scope of a key, a value and an enumeration member is the first
//! scope the contribution lists for their types: the scopes of a YAML file.

#![expect(
    clippy::expect_used,
    reason = "helpers of a test file: a panic is how a test fails"
)]

use opentide_core::LanguageId;
use opentide_highlight::{
    BLOCK_TEXT_SCOPE, ENUM_MEMBER_SCOPE, ENUM_VALUE_SCOPE, HighlightSpec, KEY_SCOPE,
    KEY_VALUE_SCOPE, LIST_DASH_SCOPE, LSP_TOKEN_TYPES, LSP_TYPE_SCOPES, VALUE_SCOPE,
    block_text_scope, capture_base_scope, construct_captures, construct_scope,
    generate_tm_language, lsp_capture_has_semantic_token, lsp_token_type_index, plain_value_scope,
    quoted_value_scope,
};
use serde_json::Value;
use std::collections::BTreeMap;

/// The extension's table: LSP token type → the scopes it maps to, in order.
fn type_scopes() -> BTreeMap<String, Vec<String>> {
    let text = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../highlights/test/fixtures/semantic-token-scopes.json"
    ))
    .expect("the fixture");
    let json: Value = serde_json::from_str(&text).expect("json");
    json["scopes"]
        .as_object()
        .expect("scopes")
        .iter()
        .map(|(ty, list)| {
            let scopes = list
                .as_array()
                .expect("list")
                .iter()
                .map(|s| s.as_str().expect("scope").to_string())
                .collect();
            (ty.clone(), scopes)
        })
        .collect()
}

/// A theme resolves `scope` like one of `mapped`: its innermost scope (the
/// last of a name of several) is one of them or under one.
fn under(scope: &str, mapped: &[String]) -> bool {
    let innermost = scope.rsplit(' ').next().unwrap_or(scope);
    mapped
        .iter()
        .any(|m| innermost == m || innermost.starts_with(&format!("{m}.")))
}

fn lsp_type(capture: &str) -> &'static str {
    LSP_TOKEN_TYPES[lsp_token_type_index(capture) as usize]
}

#[test]
fn every_lsp_type_has_a_base_scope_the_table_maps_it_to() {
    let table = type_scopes();
    for ty in LSP_TOKEN_TYPES {
        let (_, base) = LSP_TYPE_SCOPES
            .iter()
            .find(|(name, _)| name == ty)
            .unwrap_or_else(|| panic!("no base scope for {ty}"));
        let mapped = table
            .get(*ty)
            .unwrap_or_else(|| panic!("no table row for {ty}"));
        assert!(under(base, mapped), "{ty}: {base} is not under {mapped:?}");
    }
}

#[test]
fn a_construct_scope_is_under_the_scopes_of_its_semantic_token_type() {
    let table = type_scopes();
    for capture in construct_captures() {
        let scope = construct_scope(capture).expect("a scope");
        let ty = lsp_type(capture);
        assert!(
            under(&scope, &table[ty]),
            "{capture} ({ty}): {scope} is not under {:?}",
            table[ty]
        );
    }
    for (scope, ty) in [
        (plain_value_scope(), "string"),
        (block_text_scope(), "string"),
    ] {
        assert!(under(&scope, &table[ty]), "{scope}");
    }
}

/// The extension lists the YAML scope of a key, a value and an enumeration
/// member first for their token types; the grammar's innermost scope is it,
/// not a scope under the default scope of the type (`variable.other.property`
/// is plain in GitHub, Dracula, Monokai and Catppuccin).
#[test]
fn a_key_a_value_and_an_enumeration_member_have_the_scopes_of_a_yaml_file() {
    let table = type_scopes();
    assert_eq!(table["property"][0], KEY_SCOPE);
    assert_eq!(table["string"][0], VALUE_SCOPE);
    assert_eq!(table["enumMember"][0], ENUM_VALUE_SCOPE);
    assert_eq!(KEY_SCOPE, "entity.name.tag.yaml.tide");
    assert_eq!(VALUE_SCOPE, "string.unquoted.plain.out.yaml.tide");
    assert_eq!(BLOCK_TEXT_SCOPE, "string.unquoted.block.yaml.tide");
    assert_eq!(ENUM_VALUE_SCOPE, "support.constant.enum.tide");
    assert_eq!(construct_scope("tide.property").as_deref(), Some(KEY_SCOPE));
    assert_eq!(plain_value_scope(), VALUE_SCOPE);
    assert_eq!(block_text_scope(), BLOCK_TEXT_SCOPE);
    // An enumeration member keeps the enummember scope and adds the enum one innermost.
    assert_eq!(
        ENUM_MEMBER_SCOPE,
        "variable.other.enummember.tide support.constant.enum.tide"
    );
    for capture in ["boolean", "constant"] {
        assert_eq!(construct_scope(capture).as_deref(), Some(ENUM_MEMBER_SCOPE));
    }
    // A quoted value keeps its quote scope and adds the value scope innermost.
    assert_eq!(
        quoted_value_scope("string.quoted.opentide"),
        "string.quoted.opentide string.unquoted.plain.out.yaml.tide"
    );
}

/// The grammar has no scope of its first version left (the key under
/// `variable.other.property`, the value under `string.unquoted.plain.tide`)
/// and gives each rule the scope of the construct: a key, a plain value, a
/// quoted value, block text and an enumeration member.
#[test]
fn the_generated_grammar_uses_the_scopes_of_a_yaml_file() {
    let spec = HighlightSpec::load().expect("spec");
    let grammar = generate_tm_language(LanguageId::TideYaml, &spec);
    let mut scopes = Vec::new();
    collect(&grammar["patterns"], &mut scopes);
    for old in [
        "variable.other.property.tide",
        "string.unquoted.plain.tide",
        "string.unquoted.block.tide",
    ] {
        assert!(
            !scopes.iter().any(|s| s.split(' ').any(|p| p == old)),
            "{old}"
        );
    }
    for scope in [
        KEY_SCOPE,
        VALUE_SCOPE,
        BLOCK_TEXT_SCOPE,
        ENUM_MEMBER_SCOPE,
        "string.quoted.opentide string.unquoted.plain.out.yaml.tide",
    ] {
        assert!(scopes.iter().any(|s| s == scope), "no rule with {scope}");
    }
}

/// An Elastic block's `type` and `language` values are enumeration members to
/// the server (`type: esql` is a `constant` token); `language: <other>` is a
/// plain string there, and in the grammar.
#[test]
fn an_elastic_selector_value_is_an_enumeration_member_as_the_server_has_it() {
    let spec = HighlightSpec::load().expect("spec");
    let grammar = generate_tm_language(LanguageId::TideYaml, &spec);
    let mut regions = Vec::new();
    find_regions(&grammar["patterns"], &mut regions);
    assert!(regions.len() >= 8, "{}", regions.len());
    for (comment, scope) in regions {
        let other = comment.starts_with("configurations.elastic.language: (?!");
        let want = if other {
            VALUE_SCOPE
        } else {
            ENUM_MEMBER_SCOPE
        };
        assert_eq!(scope, want, "{comment}");
    }
}

/// The value scope (capture 7) of every Elastic selector region.
fn find_regions(rule: &Value, out: &mut Vec<(String, String)>) {
    match rule {
        Value::Array(rules) => rules.iter().for_each(|r| find_regions(r, out)),
        Value::Object(map) => {
            if let Some(comment) = map.get("comment").and_then(Value::as_str)
                && (comment.starts_with("configurations.elastic.type:")
                    || comment.starts_with("configurations.elastic.language:"))
            {
                let scope = map["beginCaptures"]["7"]["name"].as_str().expect("scope");
                out.push((comment.to_string(), scope.to_string()));
            }
            if let Some(patterns) = map.get("patterns") {
                find_regions(patterns, out);
            }
        }
        _ => {}
    }
}

#[test]
fn the_specs_tide_and_markdown_scopes_are_the_constructs() {
    let spec = HighlightSpec::load().expect("spec");
    for capture in
        construct_captures().filter(|c| c.starts_with("tide.") || c.starts_with("markdown."))
    {
        assert_eq!(
            spec.captures[capture].tm,
            construct_scope(capture).expect("a scope"),
            "highlights/spec.toml [captures.\"{capture}\"].tm"
        );
    }
}

#[test]
fn a_key_colon_and_a_list_dash_have_no_token_and_a_punctuation_scope() {
    for capture in ["punctuation", "punctuation.delimiter", "markdown.list"] {
        assert!(!lsp_capture_has_semantic_token(capture), "{capture}");
        assert_eq!(capture_base_scope(capture), None);
    }
    assert!(KEY_VALUE_SCOPE.starts_with("punctuation.separator.key-value"));
    assert!(LIST_DASH_SCOPE.starts_with("punctuation.definition.list.begin"));
}

/// Every scope the grammar gives a Tide construct is under the scopes of some
/// token type, or is punctuation, an embedded region or a YAML quote.
#[test]
fn every_scope_of_the_generated_grammar_is_a_construct_or_punctuation() {
    let table = type_scopes();
    let spec = HighlightSpec::load().expect("spec");
    let grammar = generate_tm_language(LanguageId::TideYaml, &spec);
    let mut scopes = Vec::new();
    collect(&grammar["patterns"], &mut scopes);
    assert!(scopes.len() > 40, "{}", scopes.len());
    for scope in scopes {
        let free = scope.split(' ').any(|s| {
            s.starts_with("punctuation.")
                || s.starts_with("meta.embedded.")
                || s.starts_with("string.quoted.yaml")
        });
        let known = table.values().any(|mapped| under(&scope, mapped));
        assert!(free || known, "{scope}");
    }
}

fn collect(rule: &Value, out: &mut Vec<String>) {
    match rule {
        Value::Array(rules) => rules.iter().for_each(|r| collect(r, out)),
        Value::Object(map) => {
            for key in ["name", "contentName"] {
                if let Some(scope) = map.get(key).and_then(Value::as_str) {
                    out.push(scope.to_string());
                }
            }
            for key in ["captures", "beginCaptures", "endCaptures"] {
                if let Some(captures) = map.get(key).and_then(Value::as_object) {
                    captures.values().for_each(|c| collect(c, out));
                }
            }
            if let Some(patterns) = map.get("patterns") {
                collect(patterns, out);
            }
        }
        _ => {}
    }
}

/// Google SecOps' `setup` (YARA-L) is read by its embedded region; the same
/// name under Elastic's `guide` is plain text the server colours as a string,
/// so it is neither a query block nor Markdown outside the region.
#[test]
fn setup_is_a_query_only_inside_the_google_secops_region() {
    let spec = HighlightSpec::load().expect("spec");
    let grammar = generate_tm_language(LanguageId::TideYaml, &spec);
    let begin = |comment: &str| -> String {
        grammar["patterns"]
            .as_array()
            .expect("patterns")
            .iter()
            .find(|p| p["comment"] == comment)
            .and_then(|p| p["begin"].as_str())
            .unwrap_or_else(|| panic!("no rule {comment}"))
            .to_string()
    };
    let markdown = begin("tide:block-scalar:markdown");
    assert!(
        markdown.contains("description") && markdown.contains("analysis"),
        "{markdown}"
    );
    assert!(!markdown.contains("setup"), "{markdown}");
    let query = begin("tide:block-scalar:query");
    assert!(
        query.contains("query") && !query.contains("setup"),
        "{query}"
    );
}
