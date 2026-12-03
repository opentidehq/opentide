//! A platform's `[[modifiers]]` applied to a rule for one tenant: each
//! modifier whose conditions hold rewrites keys of the rule's platform block
//! before the rule is sent there. `validate query --live` checks the queries
//! a deploy sends, so it reads the block as modified.

use opentide_schema::from_node::Model;
use opentide_schema::node::Mark;
use opentide_schema::objects::platform::{
    BitdefenderConfig, CarbonBlackConfig, CrowdstrikeConfig, DatadogConfig, ElasticConfig,
    ExabeamConfig, GoogleSecopsConfig, GraylogConfig, HarfangLabConfig, MicrosoftDefenderConfig,
    SentinelConfig, SentinelOneConfig, SplunkConfig, SysdigConfig,
};
use opentide_schema::platforms::{PlatformId, PlatformKey};
use opentide_schema::tree::{Builder, Entries, Node, NodeRef, Scalar};

use crate::deploy;
use crate::json::{Json, Object};
use crate::typed;

/// The top-level keys of `platform`'s block model, attribute and serialised
/// names. A plugin's platform has no model
/// here: [`apply`] then skips no root.
pub fn typed_roots(platform: PlatformId) -> Vec<&'static str> {
    let fields: &[(&str, &str)] = match platform {
        PlatformId::Sentinel => SentinelConfig::FIELDS,
        PlatformId::MicrosoftDefender => MicrosoftDefenderConfig::FIELDS,
        PlatformId::Splunk => SplunkConfig::FIELDS,
        PlatformId::SentinelOne => SentinelOneConfig::FIELDS,
        PlatformId::Crowdstrike => CrowdstrikeConfig::FIELDS,
        PlatformId::Harfanglab => HarfangLabConfig::FIELDS,
        PlatformId::CarbonBlackCloud => CarbonBlackConfig::FIELDS,
        PlatformId::Elastic => ElasticConfig::FIELDS,
        PlatformId::Sysdig => SysdigConfig::FIELDS,
        PlatformId::Bitdefender => BitdefenderConfig::FIELDS,
        PlatformId::Exabeam => ExabeamConfig::FIELDS,
        PlatformId::GoogleSecops => GoogleSecopsConfig::FIELDS,
        PlatformId::Graylog => GraylogConfig::FIELDS,
        PlatformId::Datadog => DatadogConfig::FIELDS,
    };
    let mut roots = Vec::with_capacity(fields.len() * 2);
    for (attribute, serialised) in fields {
        roots.push(*attribute);
        roots.push(*serialised);
    }
    roots
}

/// Whether a modifier with `conditions` applies to a rule of `status` and
/// `flags` deployed to `tenant`: every condition it
/// sets holds; one that sets none applies only with `default = true`.
pub fn applies(conditions: Option<&Json>, status: &str, tenant: &str, flags: &[String]) -> bool {
    let statuses = deploy::strings(conditions.and_then(|c| c.get("status")));
    let tenants = deploy::strings(conditions.and_then(|c| c.get("tenants")));
    let wanted = deploy::strings(conditions.and_then(|c| c.get("flags")));
    let mut checks = Vec::new();
    if !statuses.is_empty() {
        checks.push(statuses.iter().any(|item| item == status));
    }
    if !tenants.is_empty() {
        checks.push(tenants.iter().any(|item| item == tenant));
    }
    if !wanted.is_empty() {
        checks.push(flags.iter().any(|flag| wanted.contains(flag)));
    }
    if checks.is_empty() {
        return matches!(
            conditions.and_then(|c| c.get("default")),
            Some(Json::Bool(true))
        );
    }
    checks.into_iter().all(|check| check)
}

/// *data* with each nested mapping spread into dotted keys
/// (`flatten_mapping`): the top-level values that are not mappings first,
/// then the nested values in order. An empty mapping adds no key.
pub fn flatten_mapping(data: &Object) -> Vec<(String, Json)> {
    fn spread(value: &Json, path: &str, flat: &mut Vec<(String, Json)>) {
        match value {
            Json::Object(children) => {
                for (key, child) in children {
                    let next = if path.is_empty() {
                        key.clone()
                    } else {
                        format!("{path}.{key}")
                    };
                    spread(child, &next, flat);
                }
            }
            other => set(flat, path, other.clone()),
        }
    }
    fn set(flat: &mut Vec<(String, Json)>, key: &str, value: Json) {
        match flat.iter_mut().find(|(name, _)| name == key) {
            Some(entry) => entry.1 = value,
            None => flat.push((key.to_owned(), value)),
        }
    }
    let mut flat: Vec<(String, Json)> = data
        .iter()
        .filter(|(_, value)| !matches!(value, Json::Object(_)))
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect();
    for (key, value) in data {
        if matches!(value, Json::Object(_)) {
            spread(value, key, &mut flat);
        }
    }
    flat
}

/// `{"a.b": value}` as `{"a": {"b": value}}`, with its
/// quirk kept: a segment equal to the last one holds the value itself.
fn unroll(key: &str, value: Json) -> Object {
    let mut parts: Vec<&str> = key.split('.').collect();
    parts.reverse();
    let mut unrolled = Object::new();
    for part in &parts {
        let first = parts.iter().position(|seen| seen == part).unwrap_or(0);
        if first == 0 {
            unrolled.insert((*part).to_owned(), value.clone());
        } else {
            let inner = std::mem::take(&mut unrolled);
            unrolled.insert((*part).to_owned(), Json::Object(inner));
        }
    }
    unrolled
}

/// *base* updated from *update*, mappings merged rather than replaced.
fn deep_update(base: &mut Object, update: &Object) {
    for (key, value) in update {
        if let Json::Object(inner) = value {
            let mut merged = match base.get(key) {
                Some(Json::Object(existing)) => existing.clone(),
                _ => Object::new(),
            };
            deep_update(&mut merged, inner);
            base.insert(key.clone(), Json::Object(merged));
        } else {
            base.insert(key.clone(), value.clone());
        }
    }
}

/// The value of the dotted *key* in *block*, as [`flatten_mapping`] spreads it.
fn flattened<'b>(block: &'b Object, key: &str) -> Option<&'b Json> {
    let mut current: &'b Object = block;
    let parts: Vec<&str> = key.split('.').collect();
    for (at, part) in parts.iter().enumerate() {
        let value = current.get(*part)?;
        if at + 1 == parts.len() {
            return (!matches!(value, Json::Object(_))).then_some(value);
        }
        current = value.as_object()?;
    }
    None
}

/// The platform block *block* of a rule with the modifiers of `modifiers`
/// (the platform's `[[modifiers]]`) applied for `tenant`.
pub fn apply(modifiers: &[Json], platform: &PlatformKey, block: &Json, tenant: &str) -> Json {
    let Json::Object(original) = block else {
        return block.clone();
    };
    let status = match original.get("status") {
        Some(Json::Str(text)) => text.clone(),
        Some(other) if !other.is_null() => other.to_compact(),
        _ => String::new(),
    };
    let flags = deploy::strings(original.get("flags"));
    // A plugin's platform (not built in): no model, so no root is skipped.
    let roots = platform.builtin().map_or_else(Vec::new, typed_roots);
    let mut raw = original.clone();
    for modifier in modifiers {
        if !applies(modifier.get("conditions"), &status, tenant, &flags) {
            continue;
        }
        let Some(Json::Object(modifications)) = modifier.get("modifications") else {
            continue;
        };
        for (key, value) in flatten_mapping(modifications) {
            let mut value = match &value {
                Json::Str(text) if text == "NONE" || text == "NULL" => Json::Null,
                _ => value,
            };
            if let Json::Str(text) = &value
                && !text.is_empty()
                && text.contains("::")
            {
                let mut parts = text.split("::");
                let operator = parts.next().unwrap_or_default().to_owned();
                let operand = parts.next().unwrap_or_default().to_owned();
                match flattened(&raw, &key) {
                    Some(current) => {
                        let current = match current {
                            Json::Null => String::new(),
                            Json::Str(text) => text.clone(),
                            other => other.to_compact(),
                        };
                        if operator == "prefix" {
                            value = Json::Str(format!("{operand}{current}"));
                        } else if operator == "suffix" {
                            value = Json::Str(format!("{current}{operand}"));
                        }
                    }
                    None => value = Json::Str(operand),
                }
            }
            let update = unroll(&key, value);
            let Some(root) = update.keys().next() else {
                continue;
            };
            if !roots.is_empty() && !roots.contains(&root.as_str()) {
                continue;
            }
            deep_update(&mut raw, &update);
        }
    }
    Json::Object(raw)
}

/// The platform's `[[modifiers]]` in the resolved configuration `config`.
pub fn of_platform<'c>(config: &'c crate::config::Config, platform: &PlatformKey) -> &'c [Json] {
    config.modifiers(platform.as_str())
}

/// `rule` as a deploy to `tenant` sends it: its `platform` block with the
/// platform's `modifiers` applied for that tenant ([`apply`]), which the
/// deploy's batches and a dry run's tenant-compiled entries both take.
pub fn rule_for_tenant(
    modifiers: &[Json],
    platform: &PlatformKey,
    rule: &crate::Rule,
    tenant: &str,
) -> crate::Rule {
    let block = rule.block(platform.as_str()).cloned().unwrap_or(Json::Null);
    let modified = apply(modifiers, platform, &block, tenant);
    let mut sent = rule.clone();
    sync_node(&mut sent.node, platform.as_str(), &block, &modified);
    if let Json::Object(document) = &mut sent.data
        && let Some(Json::Object(configurations)) = document.get_mut("configurations")
    {
        configurations.insert(platform.as_str().to_owned(), modified);
    }
    sent
}

/// Makes the rule's node (`Rule::node`) say what its JSON now says: each key
/// of the platform block that `after` changed from `before` takes the
/// modifier's value as a node.
///
/// A compiler that reads a scalar as written (Sysdig's `macros`, `lists` and
/// `exceptions`: Falco gets `1.50`, not `1.5`) reads the node, so without
/// this a modifier on such a key would change the JSON and never reach it.
/// A key no modifier changed keeps the file's own nodes, text as written; a
/// value a modifier sets comes from the configuration (TOML), which keeps no
/// scalar's text, so it is the text of the value it holds.
fn sync_node(node: &mut NodeRef, platform: &str, before: &Json, after: &Json) {
    let (Json::Object(before), Json::Object(after)) = (before, after) else {
        return;
    };
    let changed: Vec<(&String, &Json)> = after
        .iter()
        .filter(|(key, value)| before.get(key.as_str()) != Some(*value))
        .collect();
    if changed.is_empty() {
        return;
    }
    let root = node.node();
    if root
        .get("configurations")
        .and_then(|configurations| configurations.get(platform))
        .and_then(Node::entries)
        .is_none()
    {
        return;
    }
    // The tree is rebuilt along `configurations.<platform>`: every other
    // node is the file's own, shared, and the block's changed keys take the
    // modifier's values (no position, as the configuration's).
    let mut fields = |builder: &mut Builder, fields: Entries<'_>| {
        for field in fields {
            builder.graft(field.key);
            match changed
                .iter()
                .find(|(key, _)| field.key.as_str() == Some(key.as_str()))
            {
                Some((_, value)) => {
                    builder.at(Mark::default());
                    typed::write_json(builder, value);
                }
                None => {
                    builder.graft(field.value);
                }
            }
        }
        for (key, value) in &changed {
            if fields
                .iter()
                .any(|field| field.key.as_str() == Some(key.as_str()))
            {
                continue;
            }
            builder.at(Mark::default()).scalar(Scalar::Str(key));
            typed::write_json(builder, value);
        }
    };
    let mut builder = Builder::new();
    rebuild_along(
        &mut builder,
        root,
        &["configurations", platform],
        &mut fields,
    );
    // The rebuild writes keys and values in turn, so the builder makes a
    // tree; were it not to, the rule keeps the file's node.
    if let Ok(synced) = builder.finish() {
        *node = synced;
    }
}

/// Writes the mapping `node` into `builder` with its positions: past the
/// end of `path`, its entries through `fields`; before, each entry as it is
/// but the first whose key is the path's next, rebuilt the same way.
fn rebuild_along(
    builder: &mut Builder,
    node: Node<'_>,
    path: &[&str],
    fields: &mut dyn FnMut(&mut Builder, Entries<'_>),
) {
    let entries = node.entries().unwrap_or_default();
    builder.at(node.start()).map();
    match path.split_first() {
        None => fields(builder, entries),
        Some((next, rest)) => {
            let mut found = false;
            for entry in entries {
                builder.graft(entry.key);
                if !found && entry.key.as_str() == Some(*next) {
                    found = true;
                    rebuild_along(builder, entry.value, rest, fields);
                } else {
                    builder.graft(entry.value);
                }
            }
        }
    }
    builder.at(node.end()).end();
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    #[test]
    fn conditions_must_all_hold_and_none_applies_only_by_default() {
        let flags = vec!["noisy".to_owned()];
        let conditions = json(r#"{"status": ["STAGING"], "tenants": ["lab"]}"#);
        assert!(applies(Some(&conditions), "STAGING", "lab", &[]));
        assert!(!applies(Some(&conditions), "STAGING", "prod", &[]));
        let by_flag = json(r#"{"flags": ["noisy"]}"#);
        assert!(applies(Some(&by_flag), "STAGING", "lab", &flags));
        assert!(!applies(Some(&by_flag), "STAGING", "lab", &[]));
        assert!(!applies(Some(&json("{}")), "STAGING", "lab", &[]));
        assert!(applies(
            Some(&json(r#"{"default": true}"#)),
            "STAGING",
            "lab",
            &[]
        ));
    }

    #[test]
    fn modifications_set_prefix_suffix_and_skip_untyped_roots() {
        let modifiers = vec![json(
            r#"{"conditions": {"tenants": ["lab"]}, "modifications": {
                "query": "prefix::// lab\n",
                "scheduling": {"frequency": "1h"},
                "dispatch.latest_time": "now",
                "template": "NONE",
                "trigger": "suffix:: (lab)",
                "severity": "high"
            }}"#,
        )];
        let block = json(
            r#"{"status": "STAGING", "query": "T | take 1", "scheduling": {"lookback": "2h"}}"#,
        );
        let applied = apply(&modifiers, &PlatformId::Sentinel.into(), &block, "lab");
        assert_eq!(
            applied.get("query").and_then(Json::as_str),
            Some("// lab\nT | take 1")
        );
        assert_eq!(
            applied.get("scheduling").map(Json::to_compact).as_deref(),
            Some(r#"{"lookback":"2h","frequency":"1h"}"#)
        );
        assert!(applied.get("dispatch").is_none());
        assert_eq!(applied.get("template"), Some(&Json::Null));
        // A key the model does not have is left to the deployer.
        assert!(applied.get("severity").is_none());
        // A prefix or suffix on a key the block lacks sets the operand.
        assert_eq!(
            applied.get("trigger").and_then(Json::as_str),
            Some(" (lab)")
        );
        assert_eq!(
            apply(&modifiers, &PlatformId::Sentinel.into(), &block, "prod"),
            block
        );
        // A plugin's platform has no model here, so no root is skipped: the
        // key the built-in model lacks is set too.
        let plugin = apply(&modifiers, &PlatformKey::new("acme_siem"), &block, "lab");
        assert_eq!(plugin.get("severity").and_then(Json::as_str), Some("high"));
        assert!(plugin.get("dispatch").is_some());
    }

    /// The rule's node takes the modified keys of its platform block, at no
    /// position; every other node is the file's own, positions and written
    /// text included, and a key the block lacked is appended.
    #[test]
    fn the_node_takes_the_modified_keys_and_keeps_the_rest() {
        let text = "name: R\nconfigurations:\n  splunk: {query: x}\n  sysdig:\n    macros: [1.50]\n    lists: [a]\n    status: STAGING\nresponse: {}\n";
        let document = opentide_schema::node::load(text).unwrap();
        let original = document.root_ref().unwrap();
        let mut node = original.clone();
        let before = json(r#"{"macros": [1.5], "lists": ["a"], "status": "STAGING"}"#);
        let after = json(r#"{"macros": ["m"], "lists": ["a"], "status": "STAGING", "tags": [1]}"#);
        sync_node(&mut node, "sysdig", &before, &after);
        let (old, new) = (original.node(), node.node());
        assert_eq!((new.start(), new.end()), (old.start(), old.end()));
        for key in ["name", "response"] {
            assert_eq!(new.entry(key), old.entry(key), "{key}");
        }
        fn configurations(root: Node<'_>) -> Node<'_> {
            root.get("configurations").unwrap()
        }
        assert_eq!(
            configurations(new).entry("splunk"),
            configurations(old).entry("splunk")
        );
        let (old_block, block) = (
            configurations(old).get("sysdig").unwrap(),
            configurations(new).get("sysdig").unwrap(),
        );
        assert_eq!(
            (block.start(), block.end()),
            (old_block.start(), old_block.end())
        );
        let keys: Vec<&str> = block
            .entries()
            .unwrap()
            .iter()
            .filter_map(|entry| entry.key.as_str())
            .collect();
        assert_eq!(keys, ["macros", "lists", "status", "tags"]);
        for key in ["lists", "status"] {
            assert_eq!(block.entry(key), old_block.entry(key), "{key}");
        }
        assert_eq!(
            block.entry("macros").unwrap().key,
            old_block.entry("macros").unwrap().key
        );
        let macros = block.get("macros").unwrap();
        assert_eq!(macros.start(), Mark::default());
        assert_eq!(Json::from_node(macros).to_compact(), r#"["m"]"#);
        let tags = block.entry("tags").unwrap();
        assert_eq!(tags.key.start(), Mark::default());
        assert_eq!(Json::from_node(tags.value).to_compact(), "[1]");
        // Nothing changed, or no such block: the node stays as it is.
        let mut same = original.clone();
        sync_node(&mut same, "sysdig", &before, &before);
        sync_node(&mut same, "elastic", &before, &after);
        assert!(same.node().is_same(original.node()));
    }

    #[test]
    fn mappings_flatten_with_the_plain_values_first() {
        let Json::Object(data) = json(r#"{"a": {"b": 1, "c": {}}, "d": 2}"#) else {
            unreachable!()
        };
        let flat = flatten_mapping(&data);
        let keys: Vec<&str> = flat.iter().map(|(key, _)| key.as_str()).collect();
        assert_eq!(keys, ["d", "a.b"]);
        assert_eq!(
            Json::Object(unroll("a.b", Json::Int(1))).to_compact(),
            r#"{"a":{"b":1}}"#
        );
        assert_eq!(
            Json::Object(unroll("a.a", Json::Int(1))).to_compact(),
            r#"{"a":1}"#
        );
    }
}
