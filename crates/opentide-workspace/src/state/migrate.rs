//! Moving vendor rule ids off rules into deployment state (RFC 0010 §3): what
//! `opentide deploy migrate-state` plans (#1954).
//!
//! SentinelOne and CrowdStrike ids found on a rule are bound to a shard; the
//! YAML edit deletes whole lines located from the parsed node marks: the
//! `rule_id::<tenant>` line, or the `rule_id` / `rule_id_bundle` key and every
//! line of its mapping. Nothing else is rewritten, so comments, key order and
//! whitespace survive. The edited text is parsed again and must equal the
//! original document minus those keys, or the rule is left alone. Every other
//! platform addresses its rules without a vendor id, so its keys are removed
//! and reported, not copied into a shard. Reading a rule file ([`plan_file`])
//! and writing what changed, the shard and then the stripped rule
//! ([`apply`]), are here; finding the files, the log and the report are the
//! command line's.

use std::path::Path;

use opentide_core::json::Json;
use opentide_schema::configuration::merge::to_json;
use opentide_schema::node::{self, Node, Value};

use super::shard::{ExternalId, Shard};
use crate::fs::FileSystem;

/// Platforms whose ids move into shards (`MIGRATED_PLATFORMS`).
pub const MIGRATED_PLATFORMS: [&str; 2] = ["crowdstrike", "sentinel_one"];
/// Platform-block keys that used to carry the vendor id on the rule.
const LEGACY_MAP_KEYS: [&str; 2] = ["rule_id", "rule_id_bundle"];
/// The prefix of a one-tenant id key (`rule_id::<tenant>`).
const LEGACY_TENANT_PREFIX: &str = "rule_id::";

/// `rule_id`, `rule_id_bundle` or `rule_id::<tenant>`.
fn is_legacy_key(key: &str) -> bool {
    LEGACY_MAP_KEYS.contains(&key) || key.starts_with(LEGACY_TENANT_PREFIX)
}

/// Whether `platform`'s ids move into shards (`MIGRATED_PLATFORMS`).
pub fn migrated_platform(platform: &str) -> bool {
    MIGRATED_PLATFORMS.contains(&platform)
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
fn node_repr(node: &Node) -> String {
    Json::from_node(node).to_compact()
}

/// The node as a vendor id: a string or an integer (`normalise_external_id`
/// refuses anything else, a boolean included).
fn external_id(node: &Node) -> Option<super::shard::ExternalId> {
    match &node.value {
        Value::Int(integer) => Some(super::shard::ExternalId::Int(*integer)),
        Value::Str(text) => Some(super::shard::ExternalId::Text(text.to_string())),
        _ => None,
    }
}

/// The text as characters, for the marks (offsets in code points).
struct Source {
    chars: Vec<char>,
}

impl Source {
    /// Whether the collection that starts at `node.start` is written in flow
    /// style (`[a, b]`, `{a: 1}`), after its anchor and tag if any.
    fn is_flow(&self, node: &Node) -> bool {
        let mut index = node.start.index();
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
    fn last_line(&self, node: &Node) -> usize {
        let (start, end) = (
            node.start.line().saturating_sub(1),
            node.end.line().saturating_sub(1),
        );
        match &node.value {
            Value::Seq(items) if !items.is_empty() && !self.is_flow(node) => items
                .iter()
                .map(|item| self.last_line(item))
                .max()
                .unwrap_or(end),
            Value::Map(entries) if !entries.is_empty() && !self.is_flow(node) => entries
                .iter()
                .flat_map(|entry| [self.last_line(&entry.key), self.last_line(&entry.value)])
                .max()
                .unwrap_or(end),
            Value::Seq(_) | Value::Map(_) => end,
            _ if end > start && self.at_line_start(node.end.index()) => end - 1,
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
    id: &Node,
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
fn collect(rule: &mut RuleIds, source: &Source, root: &Node) {
    let Some(configurations) = root.get("configurations") else {
        return;
    };
    let Value::Map(blocks) = &configurations.value else {
        return;
    };
    let mut seen = Vec::new();
    for block_entry in blocks {
        let Value::Map(keys) = &block_entry.value.value else {
            continue;
        };
        let platform = block_entry.key.value.to_string();
        for entry in keys {
            let Some(key) = entry.key.value.as_str().filter(|key| is_legacy_key(key)) else {
                continue;
            };
            rule.removed.push((platform.clone(), key.to_owned()));
            rule.spans.push((
                entry.key.start.line().saturating_sub(1),
                source.last_line(&entry.value),
            ));
            if LEGACY_MAP_KEYS.contains(&key) {
                let Value::Map(tenants) = &entry.value.value else {
                    rule.fail(
                        "external_id_shape",
                        format!("configurations.{platform}.{key} is not a mapping of tenant to id"),
                    );
                    continue;
                };
                for tenant in tenants {
                    if matches!(tenant.value.value, Value::Seq(_) | Value::Map(_)) {
                        rule.fail(
                            "external_id_shape",
                            format!("configurations.{platform}.{key}: the id is not a scalar"),
                        );
                        continue;
                    }
                    bind(
                        rule,
                        &platform,
                        tenant.key.value.as_str(),
                        &node_repr(&tenant.key),
                        &tenant.value,
                        &mut seen,
                    );
                }
            } else {
                if matches!(entry.value.value, Value::Seq(_) | Value::Map(_)) {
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
                    &entry.value,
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

/// The document as plain values, with every legacy key removed from the
/// platform blocks when `strip`.
fn plain(document: &node::Document, strip: bool) -> serde_json::Value {
    let Some(root) = document.root() else {
        return serde_json::Value::Null;
    };
    let mut value = to_json(root);
    if strip && let Some(serde_json::Value::Object(blocks)) = value.get_mut("configurations") {
        for block in blocks.values_mut() {
            if let serde_json::Value::Object(keys) = block {
                keys.retain(|key, _| !is_legacy_key(key));
            }
        }
    }
    value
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
    let Some(root) = document.root() else {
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
        .filter(|uuid| !matches!(uuid.value, Value::Seq(_) | Value::Map(_)));
    if rule.shard_bindings().next().is_some() {
        let canonical = raw_uuid.and_then(|uuid| match &uuid.value {
            Value::Str(text) => super::shard::canonical(text),
            Value::Int(integer) => super::shard::canonical(&integer.to_string()),
            _ => None,
        });
        match canonical {
            Some(uuid) => rule.object_uuid = Some(uuid),
            None => {
                let shown = raw_uuid.map_or_else(|| "null".to_owned(), |uuid| node_repr(uuid));
                rule.fail(
                    "invalid_uuid",
                    format!("metadata.uuid {shown} is not a UUID"),
                );
            }
        }
    } else if let Some(uuid) = raw_uuid.filter(|uuid| uuid.value != Value::Null) {
        rule.object_uuid = Some(match &uuid.value {
            Value::Str(text) => text.to_string(),
            other => other.to_string(),
        });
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
        Ok(reparsed) => plain(&reparsed, false) == plain(&document, true),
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
    let read = fs
        .read(path)
        .map_err(|error| error.to_string())
        .and_then(|bytes| String::from_utf8(bytes).map_err(|error| error.to_string()));
    match read {
        Ok(text) => plan(path, &text),
        Err(error) => {
            let mut rule = RuleIds::default();
            rule.fail(
                "yaml_parse",
                format!("cannot read {}: {error}", path.display()),
            );
            (rule, None)
        }
    }
}

/// What [`apply`] wrote.
#[derive(Debug)]
pub struct Applied {
    /// The shard the rule's ids are in, when it has ids to keep.
    pub shard: Option<std::path::PathBuf>,
    /// Whether the shard was written: an id it did not hold was set.
    pub shard_written: bool,
}

/// Writes the shard, when an id changed, then the stripped rule *edited* to
/// `path`, each durably, the shard first: a crash between the two leaves both
/// copies, which agree, so the next run strips the rule and succeeds.
///
/// # Errors
///
/// The reason a write failed, naming the file, or an id the shard refuses.
pub fn apply(
    shard: Option<Shard>,
    bindings: &[&Binding],
    path: &Path,
    edited: &str,
) -> Result<Applied, String> {
    let mut applied = Applied {
        shard: None,
        shard_written: false,
    };
    if let Some(mut shard) = shard
        && !bindings.is_empty()
    {
        for binding in bindings {
            if shard.get(&binding.platform, &binding.tenant) != Some(binding.stored.as_str()) {
                shard
                    .set(
                        &binding.platform,
                        &binding.tenant,
                        &ExternalId::Text(binding.stored.clone()),
                    )
                    .map_err(|error| error.to_string())?;
                applied.shard_written = true;
            }
        }
        if applied.shard_written {
            shard
                .save()
                .map_err(|error| format!("{}: {error}", shard.path.display()))?;
        }
        applied.shard = Some(shard.path);
    }
    crate::fs::write_durable(path, edited)
        .map_err(|error| format!("{}: {error}", path.display()))?;
    Ok(applied)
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
        let root = document.root().unwrap();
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
        let root = document.root().unwrap();
        assert_eq!(
            node_repr(root.get("a").unwrap()),
            r#"[1,null,1.5,"x",{"k":false}]"#
        );
        assert_eq!(node_repr(root.get("b").unwrap()), r#""2024-01-01""#);
    }

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn rule_text() -> String {
        format!(
            "name: Rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.1\nconfigurations:\n  \
             sentinel_one:\n    rule_id::prod: 12345\n    query: q\ndetection_model: x\n"
        )
    }

    #[test]
    fn a_file_that_cannot_be_read_is_a_yaml_parse_failure_naming_it() {
        let dir = tempfile::tempdir().unwrap();
        let missing = dir.path().join("gone.yaml");
        let (rule, edited) = plan_file(&crate::OsFs, &missing);
        assert!(edited.is_none());
        assert_eq!(rule.errors.len(), 1);
        assert_eq!(rule.errors[0].0, "yaml_parse");
        assert!(rule.errors[0].1.starts_with("cannot read "), "{rule:?}");
        assert!(rule.errors[0].1.contains("gone.yaml"), "{rule:?}");
        let binary = dir.path().join("binary.yaml");
        std::fs::write(&binary, [0xff, 0xfe, 0x00]).unwrap();
        let (rule, edited) = plan_file(&crate::OsFs, &binary);
        assert!(edited.is_none());
        assert_eq!(rule.errors[0].0, "yaml_parse");
    }

    #[test]
    fn apply_writes_the_shard_before_the_stripped_rule_and_only_when_an_id_is_new() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".opentide")).unwrap();
        let path = dir.path().join("rule.yaml");
        let text = rule_text();
        std::fs::write(&path, &text).unwrap();
        let (mut rule, edited) = plan_file(&crate::OsFs, &path);
        let edited = edited.expect("an edit");
        let shard = check_shard(&mut rule, &crate::OsFs, dir.path());
        assert!(rule.errors.is_empty(), "{rule:?}");
        let bindings: Vec<&Binding> = rule.shard_bindings().collect();
        let applied = apply(shard, &bindings, &path, &edited).unwrap();
        assert!(applied.shard_written);
        let shard_path = applied.shard.expect("the shard's path");
        assert!(shard_path.is_file());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), edited);
        assert!(!edited.contains("rule_id"));
        let kept = Shard::load(&crate::OsFs, dir.path(), UUID).unwrap();
        assert_eq!(kept.get("sentinel_one", "prod"), Some("12345"));
        // The same ids again: the shard holds them, so it is not written.
        let again = apply(Some(kept), &bindings, &path, &edited).unwrap();
        assert!(!again.shard_written);
        assert_eq!(again.shard.as_deref(), Some(shard_path.as_path()));
    }

    #[test]
    fn apply_leaves_the_rule_alone_when_the_shard_cannot_be_written() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".opentide")).unwrap();
        let path = dir.path().join("rule.yaml");
        let text = rule_text();
        std::fs::write(&path, &text).unwrap();
        let (mut rule, edited) = plan_file(&crate::OsFs, &path);
        let shard = check_shard(&mut rule, &crate::OsFs, dir.path());
        // A file where the shard folder must go: the save fails.
        let states = dir.path().join(".opentide/states");
        std::fs::create_dir_all(&states).unwrap();
        std::fs::write(states.join("deployment"), "in the way").unwrap();
        let bindings: Vec<&Binding> = rule.shard_bindings().collect();
        let error = apply(shard, &bindings, &path, &edited.unwrap()).unwrap_err();
        assert!(error.contains("deployment"), "{error}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), text);
    }

    #[test]
    fn line_breaks_the_edit_cannot_split_are_refused() {
        assert!(unsupported_breaks("a\u{2028}b"));
        assert!(unsupported_breaks("a\rb"));
        assert!(!unsupported_breaks("a\r\nb\n"));
    }
}
