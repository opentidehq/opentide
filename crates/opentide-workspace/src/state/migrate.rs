//! Moving vendor rule ids off rules into deployment state (RFC 0010 §3): what
//! `opentide deploy migrate-state` plans (#1954).
//!
//! The ids found on a rule for a platform that keeps ids in deployment state
//! ([`migrated_platform`]: SentinelOne, CrowdStrike, Sysdig, Bitdefender,
//! Graylog, Exabeam, Google SecOps and Datadog) are bound to a shard; the
//! YAML edit deletes whole lines located from the parsed node marks: the
//! `rule_id::<tenant>` line, or the `rule_id` / `rule_id_bundle` key and every
//! line of its mapping. Nothing else is rewritten, so comments, key order and
//! whitespace survive. The edited text is parsed again and must equal the
//! original document minus those keys, or the rule is left alone. Every other
//! platform addresses its rules without a vendor id (Sentinel, Splunk, Elastic
//! and the rest), so its keys are removed and reported, not copied into a
//! shard. [`plan_file`] reads one rule file;
//! [`run`] finds the rule files, plans each, and writes what changed, the
//! shard and then the stripped rule ([`run::apply`]), and answers with what
//! it did ([`run::Migration`]); the log and the report are the command
//! line's.

use opentide_schema::platforms::PlatformId;
use std::path::Path;

use opentide_core::json::Json;
use opentide_schema::configuration::merge::to_json;
use opentide_schema::node;
use opentide_schema::tree::{Node, Value};

use super::shard::Shard;
use crate::fs::FileSystem;

pub mod run;

/// Platform-block keys that used to carry the vendor id on the rule.
const LEGACY_MAP_KEYS: [&str; 2] = ["rule_id", "rule_id_bundle"];
/// The prefix of a one-tenant id key (`rule_id::<tenant>`).
const LEGACY_TENANT_PREFIX: &str = "rule_id::";

/// `rule_id`, `rule_id_bundle` or `rule_id::<tenant>`.
fn is_legacy_key(key: &str) -> bool {
    LEGACY_MAP_KEYS.contains(&key) || key.starts_with(LEGACY_TENANT_PREFIX)
}

/// Whether `platform`'s ids move into shards: a built-in platform whose
/// deployer addresses its rules by a vendor id kept in the deployment state
/// (the registry's [`state_platforms`](crate::state::state_platforms)), the
/// ones a deploy reads the shard of. Any other platform's keys are dropped.
pub fn migrated_platform(platform: &str) -> bool {
    // HarfangLab's rules were addressed by their uuid before 1.18: a legacy
    // key never held the id of a file of theirs, so it is dropped.
    platform != PlatformId::Harfanglab.as_str()
        && opentide_schema::platforms::get(platform).is_some_and(|row| row.external_id.is_stored())
}

/// One vendor id found on a rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    /// The platform.
    pub platform: String,
    /// The tenant.
    pub tenant: String,
    /// The id as the rule stored it.
    pub stored: String,
}

impl Binding {
    /// The binding as a result lists it.
    #[must_use]
    pub fn json(&self) -> Json {
        Json::object([
            ("platform", Json::str(&self.platform)),
            ("tenant", Json::str(&self.tenant)),
            ("external_id", Json::str(&self.stored)),
        ])
    }
}

/// Everything one rule file needs moved, or why it cannot be.
#[derive(Debug, Default)]
pub struct RuleIds {
    /// The rule's `metadata.uuid`.
    pub object_uuid: Option<String>,
    /// The ids found.
    pub bindings: Vec<Binding>,
    /// Zero-based first and last line of each key to remove.
    pub spans: Vec<(usize, usize)>,
    /// The platform and key of each id removed.
    pub removed: Vec<(String, String)>,
    /// The failures: code and message.
    pub errors: Vec<(&'static str, String)>,
}

impl RuleIds {
    /// Records a failure.
    pub fn fail(&mut self, code: &'static str, message: String) {
        self.errors.push((code, message));
    }

    /// The ids that go into a shard.
    pub fn shard_bindings(&self) -> impl Iterator<Item = &Binding> {
        self.bindings
            .iter()
            .filter(|binding| migrated_platform(&binding.platform))
    }
}

/// A node as a message shows it: the JSON of the value the YAML holds
/// (`"x"`, `1.5`, `null`, `true`, `[1, "x"]` without spaces).
fn node_repr(node: Node<'_>) -> String {
    Json::from_node(node).to_compact()
}

/// The node as a vendor id: a string or an integer (`normalise_external_id`
/// refuses anything else, a boolean included).
fn external_id(node: Node<'_>) -> Option<super::shard::ExternalId> {
    match node.value() {
        Value::Int(integer) => Some(super::shard::ExternalId::Int(integer)),
        Value::Str(text) => Some(super::shard::ExternalId::Text(text.to_string())),
        _ => None,
    }
}

/// The text as characters, for the marks (offsets in code points).
struct Source {
    chars: Vec<char>,
}

impl Source {
    /// Whether the collection that starts at `node.start()` is written in flow
    /// style (`[a, b]`, `{a: 1}`), after its anchor and tag if any.
    fn is_flow(&self, node: Node<'_>) -> bool {
        let mut index = node.start().index();
        loop {
            match self.chars.get(index) {
                Some('&' | '!') => {
                    while self.chars.get(index).is_some_and(|c| !c.is_whitespace()) {
                        index += 1;
                    }
                    while self.chars.get(index).is_some_and(|c| c.is_whitespace()) {
                        index += 1;
                    }
                }
                Some('[' | '{') => return true,
                _ => return false,
            }
        }
    }

    /// The zero-based last line `node` occupies.
    fn last_line(&self, node: Node<'_>) -> usize {
        let (start, end) = (
            node.start().line().saturating_sub(1),
            node.end().line().saturating_sub(1),
        );
        match node.value() {
            Value::Seq(items) if !items.is_empty() && !self.is_flow(node) => items
                .iter()
                .map(|item| self.last_line(item))
                .max()
                .unwrap_or(end),
            Value::Map(entries) if !entries.is_empty() && !self.is_flow(node) => entries
                .iter()
                .flat_map(|entry| [self.last_line(entry.key), self.last_line(entry.value)])
                .max()
                .unwrap_or(end),
            Value::Seq(_) | Value::Map(_) => end,
            _ if end > start && self.at_line_start(node.end().index()) => end - 1,
            _ => end,
        }
    }

    /// Whether only indentation comes before `index` on its line. saphyr
    /// ends a block scalar at the next token, a parser that ends it at the
    /// start of that token's line marks one line later: either way the
    /// scalar's last line is the one before.
    fn at_line_start(&self, index: usize) -> bool {
        let mut at = index;
        while at > 0 {
            match self.chars.get(at - 1) {
                Some(' ') => at -= 1,
                Some('\n') | None => return true,
                Some(_) => return false,
            }
        }
        true
    }
}

/// Binds one tenant's id.
fn bind(
    rule: &mut RuleIds,
    platform: &str,
    tenant: Option<&str>,
    tenant_repr: &str,
    id: Node<'_>,
    seen: &mut Vec<(String, String)>,
) {
    let Some(tenant) = tenant.filter(|tenant| !tenant.trim().is_empty()) else {
        rule.fail(
            "external_id_shape",
            format!("{platform}: tenant name {tenant_repr} is empty or not a string"),
        );
        return;
    };
    let tenant = tenant.trim();
    let normalised = match external_id(id) {
        Some(value) => super::shard::normalise_external_id(platform, &value),
        None => Err(super::shard::StateError {
            code: "external_id_shape",
            message: format!(
                "{platform} external id {} is not a string or an integer",
                node_repr(id)
            ),
        }),
    };
    let stored = match normalised {
        Ok(stored) => stored,
        Err(error) => {
            rule.fail(
                error.code,
                format!("{platform} tenant {tenant:?}: {}", error.message),
            );
            return;
        }
    };
    let key = (platform.to_owned(), tenant.to_owned());
    if seen.contains(&key) {
        rule.fail(
            "external_id_conflict",
            format!("{platform} tenant {tenant:?} is mapped more than once on the rule"),
        );
        return;
    }
    seen.push(key);
    rule.bindings.push(Binding {
        platform: platform.to_owned(),
        tenant: tenant.to_owned(),
        stored,
    });
}

/// Every legacy key under `configurations`.
fn collect(rule: &mut RuleIds, source: &Source, root: Node<'_>) {
    let Some(configurations) = root.get("configurations") else {
        return;
    };
    let Value::Map(blocks) = configurations.value() else {
        return;
    };
    let mut seen = Vec::new();
    for block_entry in blocks {
        let Value::Map(keys) = block_entry.value.value() else {
            continue;
        };
        let platform = block_entry.key.to_string();
        for entry in keys {
            let Some(key) = entry.key.as_str().filter(|key| is_legacy_key(key)) else {
                continue;
            };
            rule.removed.push((platform.clone(), key.to_owned()));
            rule.spans.push((
                entry.key.start().line().saturating_sub(1),
                source.last_line(entry.value),
            ));
            if LEGACY_MAP_KEYS.contains(&key) {
                let Value::Map(tenants) = entry.value.value() else {
                    rule.fail(
                        "external_id_shape",
                        format!("configurations.{platform}.{key} is not a mapping of tenant to id"),
                    );
                    continue;
                };
                for tenant in tenants {
                    if matches!(tenant.value.value(), Value::Seq(_) | Value::Map(_)) {
                        rule.fail(
                            "external_id_shape",
                            format!("configurations.{platform}.{key}: the id is not a scalar"),
                        );
                        continue;
                    }
                    bind(
                        rule,
                        &platform,
                        tenant.key.as_str(),
                        &node_repr(tenant.key),
                        tenant.value,
                        &mut seen,
                    );
                }
            } else {
                if matches!(entry.value.value(), Value::Seq(_) | Value::Map(_)) {
                    rule.fail(
                        "external_id_shape",
                        format!("configurations.{platform}.{key}: the id is not a scalar"),
                    );
                    continue;
                }
                // `is_legacy_key` lets through the map keys, handled above,
                // and `rule_id::<tenant>`.
                debug_assert!(key.starts_with(LEGACY_TENANT_PREFIX), "{key:?}");
                let Some(tenant) = key.strip_prefix(LEGACY_TENANT_PREFIX) else {
                    rule.fail(
                        "external_id_shape",
                        format!("configurations.{platform}.{key} is not an id key"),
                    );
                    continue;
                };
                bind(
                    rule,
                    &platform,
                    Some(tenant),
                    &format!("{tenant:?}"),
                    entry.value,
                    &mut seen,
                );
            }
        }
    }
}

/// `text` without the lines of `spans`; lines split after each LF, so a
/// CRLF line keeps its CR.
fn strip_lines(text: &str, spans: &[(usize, usize)]) -> String {
    text.split_inclusive('\n')
        .enumerate()
        .filter(|(number, _)| {
            !spans
                .iter()
                .any(|(start, end)| start <= number && number <= end)
        })
        .map(|(_, line)| line)
        .collect()
}

/// The document as plain values, with every key `strip` names (by platform
/// and key) removed from the platform blocks.
fn plain(document: &node::Document, strip: &dyn Fn(&str, &str) -> bool) -> serde_json::Value {
    let Some(root) = document.root_node() else {
        return serde_json::Value::Null;
    };
    let mut value = to_json(root);
    if let Some(serde_json::Value::Object(blocks)) = value.get_mut("configurations") {
        for (platform, block) in blocks.iter_mut() {
            if let serde_json::Value::Object(keys) = block {
                keys.retain(|key, _| !strip(platform, key));
            }
        }
    }
    value
}

/// No key: what [`plain`] strips from the document an edit is read back as.
fn none(_: &str, _: &str) -> bool {
    false
}

/// `text`, a rule file, without the platform-block keys `removed` names (by
/// platform and key), as [`plan`] removes the vendor ids: the key's lines and
/// every line of its value are deleted, nothing else, so comments, key order,
/// line endings and whitespace survive; the edit is parsed again and must
/// equal the document minus those keys (`opentide migrate
/// carbon-black-report`). `Ok(None)` when the file has no such key.
///
/// # Errors
///
/// Why the file cannot be edited so: it does not parse, it uses line breaks
/// other than LF and CRLF, or a key is written in flow style (the edit would
/// change other content).
pub fn remove_block_keys(
    text: &str,
    removed: &dyn Fn(&str, &str) -> bool,
) -> Result<Option<String>, String> {
    let document =
        node::load_keeping_repeated_keys(text).map_err(|error| format!("cannot parse: {error}"))?;
    let Some(Value::Map(blocks)) = document
        .root_node()
        .and_then(|root| root.get("configurations"))
        .map(Node::value)
    else {
        return Ok(None);
    };
    let source = Source {
        chars: document.source().chars().collect(),
    };
    let mut spans = Vec::new();
    let mut keys = Vec::new();
    for block in blocks {
        let platform = block.key.to_string();
        let Value::Map(entries) = block.value.value() else {
            continue;
        };
        for entry in entries {
            if let Some(key) = entry.key.as_str().filter(|key| removed(&platform, key)) {
                keys.push(format!("configurations.{platform}.{key}"));
                spans.push((
                    entry.key.start().line().saturating_sub(1),
                    source.last_line(entry.value),
                ));
            }
        }
    }
    if spans.is_empty() {
        return Ok(None);
    }
    if unsupported_breaks(text) {
        return Err(
            "the file uses line breaks other than LF or CRLF; remove the keys by hand".to_owned(),
        );
    }
    let edited = strip_lines(text, &spans);
    let same = node::load_keeping_repeated_keys(&edited)
        .is_ok_and(|reparsed| plain(&reparsed, &none) == plain(&document, removed));
    if !same {
        return Err(format!(
            "{} cannot be removed without rewriting other content (flow-style block?); remove \
             the keys by hand",
            keys.join(", ")
        ));
    }
    Ok(Some(edited))
}

/// Line breaks the edit cannot split: a lone CR, NEL, LS and PS.
fn unsupported_breaks(text: &str) -> bool {
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\r' if chars.peek() != Some(&'\n') => return true,
            '\u{85}' | '\u{2028}' | '\u{2029}' => return true,
            _ => {}
        }
    }
    false
}

/// Finds the ids in one rule file's `text` (at `path`, which messages name) and
/// computes its edited text: `None` when there is nothing to move or the rule
/// cannot be edited (`errors` says why).
pub fn plan(path: &Path, text: &str) -> (RuleIds, Option<String>) {
    let mut rule = RuleIds::default();
    if !text.contains("rule_id") {
        return (rule, None);
    }
    let document = match node::load_keeping_repeated_keys(text) {
        Ok(document) => document,
        Err(error) => {
            rule.fail(
                "yaml_parse",
                format!("cannot parse {}: {error}", path.display()),
            );
            return (rule, None);
        }
    };
    let Some(root) = document.root_node() else {
        return (rule, None);
    };
    let source = Source {
        chars: document.source().chars().collect(),
    };
    collect(&mut rule, &source, root);
    if rule.removed.is_empty() {
        return (rule, None);
    }
    let raw_uuid = root
        .get("metadata")
        .and_then(|metadata| metadata.get("uuid"))
        .filter(|uuid| !matches!(uuid.value(), Value::Seq(_) | Value::Map(_)));
    if rule.shard_bindings().next().is_some() {
        let canonical = raw_uuid.and_then(|uuid| match uuid.value() {
            Value::Str(text) => super::shard::canonical(text),
            Value::Int(integer) => super::shard::canonical(&integer.to_string()),
            _ => None,
        });
        match canonical {
            Some(uuid) => rule.object_uuid = Some(uuid),
            None => {
                let shown = raw_uuid.map_or_else(|| "null".to_owned(), node_repr);
                rule.fail(
                    "invalid_uuid",
                    format!("metadata.uuid {shown} is not a UUID"),
                );
            }
        }
    } else if let Some(uuid) = raw_uuid.filter(|uuid| uuid.value() != Value::Null) {
        rule.object_uuid = Some(uuid.to_string());
    }
    if !rule.errors.is_empty() {
        return (rule, None);
    }
    if unsupported_breaks(text) {
        rule.fail(
            "external_id_shape",
            "the file uses line breaks other than LF or CRLF; remove the keys by hand".to_owned(),
        );
        return (rule, None);
    }
    let edited = strip_lines(text, &rule.spans);
    let same = match node::load_keeping_repeated_keys(&edited) {
        Ok(reparsed) => plain(&reparsed, &none) == plain(&document, &|_, key| is_legacy_key(key)),
        Err(_) => false,
    };
    if !same {
        let keys: Vec<String> = rule
            .removed
            .iter()
            .map(|(platform, key)| format!("configurations.{platform}.{key}"))
            .collect();
        rule.fail(
            "external_id_shape",
            format!(
                "{} cannot be removed without rewriting other content (flow-style block?); \
                 remove the keys by hand",
                keys.join(", ")
            ),
        );
        return (rule, None);
    }
    (rule, Some(edited))
}

/// The ids in the rule file `path`, read through `fs`, and its edited text
/// ([`plan`]). A file that cannot be read, or is not UTF-8, is a `yaml_parse`
/// failure of its own.
pub fn plan_file(fs: &dyn FileSystem, path: &Path) -> (RuleIds, Option<String>) {
    match read_text(fs, path) {
        Ok(text) => plan(path, &text),
        Err(failure) => (unreadable(path, &failure), None),
    }
}

/// The text of the rule file `path` read through `fs`, or why it cannot be
/// (not readable, not UTF-8).
pub(crate) fn read_text(fs: &dyn FileSystem, path: &Path) -> Result<String, String> {
    fs.read(path)
        .map_err(|error| error.to_string())
        .and_then(|bytes| String::from_utf8(bytes).map_err(|error| error.to_string()))
}

/// The failure of a rule file [`read_text`] could not read: `yaml_parse`.
pub(crate) fn unreadable(path: &Path, reason: &str) -> RuleIds {
    let mut rule = RuleIds::default();
    rule.fail(
        "yaml_parse",
        format!("cannot read {}: {reason}", path.display()),
    );
    rule
}

/// Loads the shard through `fs` and refuses ids that disagree with it.
pub fn check_shard(rule: &mut RuleIds, fs: &dyn FileSystem, workspace: &Path) -> Option<Shard> {
    let uuid = rule.object_uuid.clone()?;
    rule.shard_bindings().next()?;
    let shard = match Shard::load(fs, workspace, &uuid) {
        Ok(shard) => shard,
        Err(error) => {
            rule.fail(error.code, error.message);
            return None;
        }
    };
    let conflicts: Vec<String> = rule
        .shard_bindings()
        .filter_map(|binding| {
            let existing = shard.get(&binding.platform, &binding.tenant)?;
            (existing != binding.stored).then(|| {
                format!(
                    "{} tenant {:?} is {:?} on the rule but {existing:?} in {}",
                    binding.platform,
                    binding.tenant,
                    binding.stored,
                    shard.path.display()
                )
            })
        })
        .collect();
    for message in conflicts {
        rule.fail("external_id_conflict", message);
    }
    Some(shard)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn last_lines_follow_pyyaml_marks() {
        let text = "a:\n  b: |\n    x\n    y\n\n  c: [1,\n    2]\n  d:\n    - 1\n    - 2\n  e: !!str &x v\n";
        let document = node::load(text).unwrap();
        let source = Source {
            chars: document.source().chars().collect(),
        };
        let root = document.root_node().unwrap();
        let a = root.get("a").unwrap();
        // `b` ends before `c`'s line: the blank line goes too.
        assert_eq!(source.last_line(a.get("b").unwrap()), 4);
        assert_eq!(source.last_line(a.get("c").unwrap()), 6);
        assert_eq!(source.last_line(a.get("d").unwrap()), 9);
        assert_eq!(source.last_line(a.get("e").unwrap()), 10);
        assert!(source.is_flow(a.get("c").unwrap()));
        assert!(!source.is_flow(a.get("e").unwrap()));
    }

    #[test]
    fn values_print_as_the_json_they_hold() {
        let document = node::load("a: [1, null, 1.5, x, {k: false}]\nb: 2024-01-01\n").unwrap();
        let root = document.root_node().unwrap();
        assert_eq!(
            node_repr(root.get("a").unwrap()),
            r#"[1,null,1.5,"x",{"k":false}]"#
        );
        assert_eq!(node_repr(root.get("b").unwrap()), r#""2024-01-01""#);
    }

    #[test]
    fn line_breaks_the_edit_cannot_split_are_refused() {
        assert!(unsupported_breaks("a\u{2028}b"));
        assert!(unsupported_breaks("a\rb"));
        assert!(!unsupported_breaks("a\r\nb\n"));
    }

    /// `remove_block_keys` (`opentide migrate carbon-black-report`, #3619):
    /// the key's lines and its value's go, nothing else; a key of another
    /// block or the root stays; a file with none is `None`; an edit that would
    /// change other content, a parse failure and a lone CR are refused.
    #[test]
    fn a_block_key_is_removed_with_its_lines_and_nothing_else() {
        let report =
            |platform: &str, key: &str| platform == "carbon_black_cloud" && key == "report";
        let text = "report: root  # é\nconfigurations:\n  sentinel:\n    report: kept\n  \
                    carbon_black_cloud:\n    report:\n      - a\n      - 😀\n    query: q\n";
        assert_eq!(
            remove_block_keys(text, &report).unwrap().as_deref(),
            Some(
                "report: root  # é\nconfigurations:\n  sentinel:\n    report: kept\n  \
                 carbon_black_cloud:\n    query: q\n"
            )
        );
        assert_eq!(
            remove_block_keys(
                "configurations:\n  carbon_black_cloud:\n    query: q\n",
                &report
            ),
            Ok(None)
        );
        assert_eq!(remove_block_keys("name: x\n", &report), Ok(None));
        assert_eq!(
            remove_block_keys("configurations: [carbon_black_cloud]\n", &report),
            Ok(None)
        );
        assert_eq!(
            remove_block_keys("configurations:\n  carbon_black_cloud: [report]\n", &report),
            Ok(None)
        );
        let flow = remove_block_keys(
            "configurations:\n  carbon_black_cloud: {query: q, report: r}\n",
            &report,
        )
        .unwrap_err();
        assert_eq!(
            flow,
            "configurations.carbon_black_cloud.report cannot be removed without rewriting other \
             content (flow-style block?); remove the keys by hand"
        );
        assert!(
            remove_block_keys("configurations: [\n", &report)
                .unwrap_err()
                .starts_with("cannot parse: ")
        );
        assert_eq!(
            remove_block_keys(
                "configurations:\r  carbon_black_cloud:\r    report: r\r",
                &report
            ),
            Err("the file uses line breaks other than LF or CRLF; remove the keys by hand".into())
        );
    }

    /// A quoted id that runs over two lines goes with both of them.
    #[test]
    fn an_id_written_over_two_lines_goes_with_both() {
        let text =
            "configurations:\n  splunk:\n    rule_id::prod: \"a\n      b\"\n    enabled: true\n";
        let (rule, edited) = plan(Path::new("r.yaml"), text);
        assert!(rule.errors.is_empty(), "{rule:?}");
        assert_eq!(
            edited.as_deref(),
            Some("configurations:\n  splunk:\n    enabled: true\n")
        );
    }

    /// A file that says `rule_id` and has no id key in a platform block is
    /// left alone, with no failure, and needs no uuid.
    #[test]
    fn a_file_that_names_rule_id_outside_an_id_key_is_left_alone() {
        for text in [
            "name: the rule_id report\n",
            "name: r\nconfigurations: [rule_id]\n",
            "configurations:\n  sentinel_one:\n    query: rule_id\n",
        ] {
            let (rule, edited) = plan(Path::new("r.yaml"), text);
            assert!(rule.errors.is_empty(), "{text}: {rule:?}");
            assert!(rule.removed.is_empty(), "{text}: {rule:?}");
            assert_eq!(edited, None, "{text}");
        }
    }

    /// Ids for a platform that keeps them need a rule uuid.
    #[test]
    fn a_uuid_that_is_no_text_or_number_is_refused() {
        let text = "metadata:\n  uuid: true\nconfigurations:\n  sentinel_one:\n    \
                    rule_id::prod: 1\n";
        let (rule, edited) = plan(Path::new("r.yaml"), text);
        assert_eq!(edited, None);
        assert_eq!(
            rule.errors,
            [(
                "invalid_uuid",
                "metadata.uuid true is not a UUID".to_owned()
            )]
        );
    }

    /// The reasons an edit is refused: line breaks it cannot split, a result
    /// that does not parse, and one that would leave no document.
    #[test]
    fn an_edit_that_cannot_be_made_is_refused() {
        let refused = |text: &str| {
            let (rule, edited) = plan(Path::new("r.yaml"), text);
            assert_eq!(edited, None, "{text:?}");
            let [(code, message)] = rule.errors.as_slice() else {
                panic!("one failure: {rule:?}");
            };
            assert_eq!(*code, "external_id_shape", "{text:?}");
            message.clone()
        };
        assert_eq!(
            refused("configurations:\r  splunk:\r    rule_id::prod: a\r"),
            "the file uses line breaks other than LF or CRLF; remove the keys by hand"
        );
        // The closing brace goes with the key's line, and the rest does not parse.
        let unclosed = "configurations:\n  splunk: {query: q,\n    rule_id::prod: a}\n";
        // The whole document is on the key's line.
        let one_line = "{configurations: {splunk: {rule_id::prod: a}}}\n";
        for text in [unclosed, one_line] {
            assert_eq!(
                refused(text),
                "configurations.splunk.rule_id::prod cannot be removed without rewriting other \
                 content (flow-style block?); remove the keys by hand"
            );
        }
    }

    #[test]
    fn a_shard_that_cannot_be_read_fails_the_rule() {
        let uuid = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        let fs = crate::MemoryFs::new();
        fs.write(format!("/ws/.opentide/states/deployment/{uuid}.json"), "{");
        let text = format!(
            "metadata:\n  uuid: {uuid}\nconfigurations:\n  sentinel_one:\n    rule_id::prod: 1\n    query: q\n"
        );
        let (mut rule, _) = plan(Path::new("r.yaml"), &text);
        assert!(rule.errors.is_empty(), "{rule:?}");
        assert!(check_shard(&mut rule, &fs, Path::new("/ws")).is_none());
        let [(code, message)] = rule.errors.as_slice() else {
            panic!("one failure: {rule:?}");
        };
        assert_eq!(*code, "deployment_state_shape");
        assert!(message.contains(&format!("{uuid}.json")), "{message}");
    }
}
