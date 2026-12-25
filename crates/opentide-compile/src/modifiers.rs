//! A platform's `[[modifiers]]` applied to a rule for one tenant: each
//! modifier whose guard holds edits the rule's platform block before the
//! rule is sent there. `validate query --live` checks the queries a deploy
//! sends, so it reads the block as modified.
//!
//! The modifiers are read and checked once, when the configuration loads
//! ([`opentide_schema::configuration::modifiers::read`], through
//! [`crate::config::Config`]): a deploy never meets an edit it cannot make,
//! a field the block does not have, or a value in a syntax it has to parse.
//! Here they are only chosen, by status, flags and tenant, and applied.

use std::borrow::Cow;

use opentide_schema::configuration::modifiers::{self as spec, Edit, Modifier};
use opentide_schema::node::Mark;
use opentide_schema::platforms::PlatformKey;
use opentide_schema::tree::{Builder, Entries, Node, NodeRef, Scalar};

use crate::deploy;
use crate::json::Json;
use crate::rule::{CompileCode, CompileError};
use crate::typed;

/// A platform's `[[modifiers]]`, read and checked.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Modifiers(Vec<Modifier>);

impl Modifiers {
    /// No modifier.
    pub const fn empty() -> Self {
        Self(Vec::new())
    }

    /// The modifiers, in file order.
    pub fn new(modifiers: Vec<Modifier>) -> Self {
        Self(modifiers)
    }

    /// The modifiers, in file order.
    pub fn as_slice(&self) -> &[Modifier] {
        &self.0
    }

    /// Whether the platform has none.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The edits a rule whose block has `status` and `flags` takes when it
    /// is sent to `tenant`: those of every modifier whose guard holds, in
    /// file order.
    pub fn edits_for<'m>(
        &'m self,
        status: &'m str,
        tenant: &'m str,
        flags: &'m [String],
    ) -> impl Iterator<Item = &'m Edit> + 'm {
        self.0
            .iter()
            .filter(move |modifier| modifier.guard.holds(status, tenant, flags))
            .flat_map(|modifier| modifier.edits.iter())
    }
}

/// The platform's `[[modifiers]]` in the resolved configuration `config`.
pub fn of_platform<'c>(config: &'c crate::config::Config, platform: &PlatformKey) -> &'c Modifiers {
    config.modifiers(platform.as_str())
}

/// `rule` as a deploy to `tenant` sends it: its `platform` block with the
/// edits of each modifier whose guard holds for it and `tenant`, which the
/// deploy's batches and a dry run's tenant-compiled entries both take. The
/// rule itself when no modifier applies.
///
/// # Errors
///
/// A `prefix` or `suffix` on a field the rule holds as something other than
/// text: the model refuses such a rule anyway, and the modifier is not
/// applied in part.
pub fn rule_for_tenant<'r>(
    modifiers: &Modifiers,
    platform: &PlatformKey,
    rule: &'r crate::Rule,
    tenant: &str,
) -> Result<Cow<'r, crate::Rule>, CompileError> {
    let Some(whole @ Json::Object(block)) = rule.block(platform.as_str()) else {
        return Ok(Cow::Borrowed(rule));
    };
    // The status as the routing reads it (#3149).
    let status = deploy::status(whole).unwrap_or_default();
    let flags = deploy::strings(block.get("flags"));
    let edits: Vec<Edit> = modifiers
        .edits_for(&status, tenant, &flags)
        .cloned()
        .collect();
    if edits.is_empty() {
        return Ok(Cow::Borrowed(rule));
    }
    let mut modified = block.clone();
    if let Some(path) = spec::apply(&mut modified, &edits).first() {
        let mut field = vec!["configurations".to_owned(), platform.as_str().to_owned()];
        field.extend(path.iter().cloned());
        let mut error = CompileError::new(
            CompileCode::InvalidValue,
            format!(
                "'{}' is not text, so the modifier's prefix or suffix cannot apply to it",
                spec::display_path(path)
            ),
            Some("write the field as a string in the rule"),
        );
        error.field = field;
        return Err(error);
    }
    let before = Json::Object(block.clone());
    let after = Json::Object(modified);
    let mut sent = rule.clone();
    sync_node(&mut sent.node, platform.as_str(), &before, &after);
    if let Json::Object(document) = &mut sent.data
        && let Some(Json::Object(configurations)) = document.get_mut("configurations")
    {
        configurations.insert(platform.as_str().to_owned(), after);
    }
    Ok(Cow::Owned(sent))
}

/// `rule` with its `platform` block's `status` set to `status`: the rule as a
/// run of the strategy that status maps to would compile it (`opentide
/// backtest` measures a rule as released, so a `DEVELOPMENT` rule is compiled
/// as a `PRODUCTION` one, where a platform's body follows the strategy). The
/// rule itself when it has no such block.
pub fn with_status(rule: &crate::Rule, platform: &PlatformKey, status: &str) -> crate::Rule {
    with_key(rule, platform, "status", Json::Str(status.to_owned()))
}

/// `rule` with `key` of its `platform` block set to `value`.
pub(crate) fn with_key(
    rule: &crate::Rule,
    platform: &PlatformKey,
    key: &str,
    value: Json,
) -> crate::Rule {
    let Some(whole @ Json::Object(block)) = rule.block(platform.as_str()) else {
        return rule.clone();
    };
    let mut changed = block.clone();
    changed.insert(key.to_owned(), value);
    let before = whole.clone();
    let after = Json::Object(changed);
    let mut released = rule.clone();
    sync_node(&mut released.node, platform.as_str(), &before, &after);
    if let Json::Object(document) = &mut released.data
        && let Some(Json::Object(configurations)) = document.get_mut("configurations")
    {
        configurations.insert(platform.as_str().to_owned(), after);
    }
    released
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
    use opentide_schema::configuration::modifiers::{Guard, Op, Scope, read};
    use opentide_schema::platforms::PlatformId;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    fn modifiers(text: &str, platform: PlatformId) -> Modifiers {
        let (read, findings) = read(
            &json(text),
            Scope {
                platform: Some(platform),
                ..Scope::default()
            },
        );
        assert!(findings.is_empty(), "{findings:?}");
        Modifiers::new(read)
    }

    fn rule(block: &str) -> crate::Rule {
        let text = format!("name: R\nconfigurations:\n  sentinel: {block}\n");
        let document = opentide_schema::node::load(&text).unwrap();
        crate::Rule::new(document.root_node().unwrap(), None)
    }

    /// The status is swapped in the JSON and in the node a compiler reads, the
    /// other keys and the original rule are untouched, and a rule without the
    /// block is returned as it is.
    #[test]
    fn a_rule_takes_another_status_in_its_data_and_its_node() {
        let rule = rule("{status: DEVELOPMENT, query: q, tenants: [a]}");
        let key = PlatformKey::from(PlatformId::Sentinel);
        let released = with_status(&rule, &key, "PRODUCTION");
        let block = released.block("sentinel").unwrap();
        assert_eq!(block.get("status"), Some(&Json::Str("PRODUCTION".into())));
        assert_eq!(block.get("query"), Some(&Json::Str("q".into())));
        let node = released.node.node();
        let status = node
            .get("configurations")
            .and_then(|configurations| configurations.get("sentinel"))
            .and_then(|block| block.get("status"))
            .and_then(|status| status.as_str().map(str::to_owned));
        assert_eq!(status.as_deref(), Some("PRODUCTION"));
        assert_eq!(
            rule.block("sentinel").unwrap().get("status"),
            Some(&Json::Str("DEVELOPMENT".into()))
        );
        let other = PlatformKey::from(PlatformId::Splunk);
        assert_eq!(
            with_status(&rule, &other, "PRODUCTION").data,
            rule.data,
            "a rule without the block is unchanged"
        );
    }

    #[test]
    fn a_rule_no_modifier_applies_to_is_borrowed_not_copied() {
        let modifiers = modifiers(
            r#"[{"conditions": {"tenants": ["lab"]}, "set": {"query": "x"}}]"#,
            PlatformId::Sentinel,
        );
        let rule = rule("{status: STAGING, query: q}");
        let key = PlatformKey::from(PlatformId::Sentinel);
        assert!(matches!(
            rule_for_tenant(&modifiers, &key, &rule, "prod").unwrap(),
            Cow::Borrowed(_)
        ));
        let sent = rule_for_tenant(&modifiers, &key, &rule, "lab").unwrap();
        assert!(matches!(sent, Cow::Owned(_)));
        assert_eq!(
            sent.block("sentinel")
                .and_then(|b| b.get("query"))
                .and_then(Json::as_str),
            Some("x")
        );
    }

    #[test]
    fn edits_are_those_of_every_modifier_whose_guard_holds_in_file_order() {
        let modifiers = Modifiers::new(vec![
            Modifier {
                name: None,
                guard: Guard::Always,
                edits: vec![Edit {
                    path: vec!["a".into()],
                    op: Op::Set(Json::Int(1)),
                }],
            },
            Modifier {
                name: None,
                guard: Guard::When {
                    status: Some(vec!["STAGING".into()]),
                    tenants: None,
                    flags: None,
                },
                edits: vec![Edit {
                    path: vec!["a".into()],
                    op: Op::Set(Json::Int(2)),
                }],
            },
        ]);
        let paths = |status| {
            modifiers
                .edits_for(status, "t", &[])
                .map(|edit| edit.op.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            paths("STAGING"),
            [Op::Set(Json::Int(1)), Op::Set(Json::Int(2))]
        );
        assert_eq!(paths("PRODUCTION"), [Op::Set(Json::Int(1))]);
    }

    #[test]
    fn a_platform_with_no_modifier_is_empty() {
        assert!(Modifiers::empty().is_empty());
        let one = modifiers(
            r#"[{"conditions": {"default": true}, "set": {"query": "q"}}]"#,
            PlatformId::Sentinel,
        );
        assert!(!one.is_empty());
        assert_eq!(one.as_slice().len(), 1);
    }

    #[test]
    fn a_prefix_on_a_field_that_is_not_text_fails_the_compile() {
        let modifiers = modifiers(
            r#"[{"conditions": {"default": true}, "prefix": {"alert": {"title": "[LAB] "}}}]"#,
            PlatformId::Sentinel,
        );
        let rule = rule("{status: STAGING, query: q, alert: {title: 5}}");
        let error =
            rule_for_tenant(&modifiers, &PlatformId::Sentinel.into(), &rule, "lab").unwrap_err();
        assert_eq!(
            error.field,
            ["configurations", "sentinel", "alert", "title"]
        );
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
}
