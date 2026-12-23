//! The exclusion entries written before exclusions 1.0, rewritten
//! (exclusions 1.0, "Upgrade"; `opentide migrate`): `query` becomes `raw`,
//! `tenant: a` becomes `tenants: [a]`, `let` stays, and `name`, `owner` and,
//! with a tenant, `expires` are added. Only Sentinel and Defender blocks had
//! `exclusions`.
//!
//! The text is edited where it stands, so comments, key order and line
//! endings survive: a key or a tenant is replaced over its own characters,
//! and the new keys go in before the entry's first key. The edited text is
//! read again and must be the document with those changes and no other, with
//! entries the reader of [`crate::objects::platform::exclusion`] takes.
//!
//! Verus: out of scope (rule 3): a fixed table of key edits, each read back and compared

use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value as Plain;

use crate::configuration::merge::to_json;
use crate::error::PathSegment;
use crate::node;
use crate::objects::platform::exclusion;
use crate::tree::{Node, Value};

/// The platforms whose blocks could hold the old form.
const PLATFORMS: [&str; 2] = ["sentinel", "microsoft_defender"];

/// What a person gives for what the old form does not hold.
#[derive(Debug, Clone, Copy)]
pub struct Fill<'a> {
    /// `owner` of an entry that has none.
    pub owner: Option<&'a str>,
    /// `expires` (`YYYY-MM-DD`) of an entry with a tenant that has none.
    pub expires: Option<&'a str>,
    /// Names a generated one must not take: those of `exclusions.toml`.
    pub taken: &'a BTreeSet<String>,
}

/// What a file with old entries needs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Migrated {
    /// The rewritten text; `None` while an owner or an expiry is needed.
    pub text: Option<String>,
    /// The old entries found.
    pub entries: usize,
    /// An entry needs an owner and none was given.
    pub needs_owner: bool,
    /// An entry with a tenant needs an expiry and none was given.
    pub needs_expires: bool,
}

/// One old entry and what it becomes.
struct Old<'t> {
    platform: &'static str,
    index: usize,
    node: Node<'t>,
    name: Option<String>,
    add_owner: bool,
    add_expires: bool,
}

/// The value of `key` in the mapping `node`, as written.
fn pair<'t>(node: Node<'t>, key: &str) -> Option<(Node<'t>, Node<'t>)> {
    let Value::Map(pairs) = node.value() else {
        return None;
    };
    pairs
        .iter()
        .find(|pair| pair.key.as_str() == Some(key))
        .map(|pair| (pair.key, pair.value))
}

fn is_null(node: Node<'_>) -> bool {
    matches!(node.value(), Value::Null)
}

/// The tenant an old entry names; `None` for every tenant (no key, `null` or
/// an empty string, as they were read).
///
/// # Errors
///
/// A tenant that is no text: it applied to no tenant, which the new form
/// cannot say.
fn tenant(entry: Node<'_>) -> Result<Option<&str>, &'static str> {
    match pair(entry, "tenant").map(|(_, value)| value.value()) {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Str(name)) => Ok((!name.is_empty()).then_some(name)),
        Some(_) => Err("`tenant` is not a tenant name"),
    }
}

/// The old entries of the document, each with the name it gets.
fn find<'t>(root: Node<'t>, fill: &Fill<'_>) -> Result<Vec<Old<'t>>, String> {
    let mut found = Vec::new();
    for platform in PLATFORMS {
        let Some(list) = root
            .get("configurations")
            .and_then(|blocks| blocks.get(platform))
            .and_then(|block| block.get("exclusions"))
            .and_then(Node::items)
        else {
            continue;
        };
        let items: Vec<Node<'t>> = list.into_iter().collect();
        let mut names: BTreeSet<String> = items
            .iter()
            .filter_map(|item| pair(*item, "name")?.1.as_str().map(str::to_owned))
            .collect();
        // Entries compile in name order, so a position is padded to the width
        // of the count: `legacy-02` sorts before `legacy-10`.
        let width = items.len().to_string().len();
        for (index, item) in items.iter().copied().enumerate() {
            if pair(item, "query").is_none() && pair(item, "tenant").is_none() {
                continue;
            }
            let at = format!("configurations.{platform}.exclusions.{index}");
            for (old, new) in [("query", "raw"), ("tenant", "tenants")] {
                if pair(item, old).is_some() && pair(item, new).is_some() {
                    return Err(format!("{at}: it has both `{old}` and `{new}`"));
                }
            }
            let tenant = tenant(item).map_err(|reason| format!("{at}: {reason}"))?;
            let scoped = tenant.is_some() || pair(item, "tenants").is_some_and(|p| !is_null(p.1));
            let add_expires = scoped && pair(item, "expires").is_none();
            if scoped && pair(item, "expires").is_some_and(|p| is_null(p.1)) {
                return Err(format!("{at}: remove the empty `expires`"));
            }
            let name = pair(item, "name").is_none().then(|| {
                let base = format!("legacy-{:0width$}", index + 1);
                let mut name = base.clone();
                let mut again = 1_usize;
                while names.contains(&name) || fill.taken.contains(&name) {
                    again += 1;
                    name = format!("{base}-{again}");
                }
                names.insert(name.clone());
                name
            });
            found.push(Old {
                platform,
                index,
                node: item,
                name,
                add_owner: pair(item, "owner").is_none(),
                add_expires,
            });
        }
    }
    Ok(found)
}

/// Byte positions of the source.
struct Source<'s> {
    text: &'s str,
    /// The byte offset of each character, and of the end.
    starts: Vec<usize>,
}

impl<'s> Source<'s> {
    fn new(text: &'s str) -> Self {
        let mut starts: Vec<usize> = text.char_indices().map(|(at, _)| at).collect();
        starts.push(text.len());
        Self { text, starts }
    }

    fn byte(&self, index: usize) -> usize {
        self.starts.get(index).copied().unwrap_or(self.text.len())
    }

    /// The bytes of the scalar `node` alone, without tag, anchor or comment.
    fn span(&self, node: Node<'_>) -> (usize, usize) {
        let start = self.byte(node.start().index());
        let end = self.byte(node.end().index()).max(start);
        let start = node::value_start(self.text, start, end);
        (start, node::scalar_end(self.text, start, end))
    }

    fn get(&self, (start, end): (usize, usize)) -> &'s str {
        self.text.get(start..end).unwrap_or_default()
    }

    /// Whether the mapping `node` is written in braces, after its anchor and
    /// tag if any.
    fn is_flow(&self, node: Node<'_>) -> bool {
        let mut rest = self
            .text
            .get(self.byte(node.start().index())..)
            .unwrap_or_default();
        while rest.starts_with(['&', '!']) {
            rest = rest
                .trim_start_matches(|c: char| !c.is_whitespace())
                .trim_start();
        }
        rest.starts_with('{')
    }

    /// The characters before byte `at` on its line.
    fn column(&self, at: usize) -> usize {
        let before = self.text.get(..at).unwrap_or_default();
        before
            .rsplit('\n')
            .next()
            .unwrap_or_default()
            .chars()
            .count()
    }
}

/// `value` as YAML writes it inside braces or brackets as well as on a line
/// of its own: as it is when it reads back as that text, else double-quoted.
fn scalar(value: &str) -> String {
    let plain = value.starts_with(|c: char| c.is_alphanumeric())
        && value
            .chars()
            .all(|c| c.is_alphanumeric() || "_-. @/".contains(c))
        && !value.ends_with(' ')
        && node::load_keeping_repeated_keys(&format!("k: {value}")).is_ok_and(|document| {
            document
                .root_node()
                .and_then(|root| root.get("k"))
                .is_some_and(|read| matches!(read.value(), Value::Str(text) if text == value))
        });
    if plain {
        value.to_owned()
    } else {
        Plain::String(value.to_owned()).to_string()
    }
}

/// One replacement of the bytes `start..end`.
type Edit = (usize, usize, String);

/// The edits of one old entry.
fn edit(
    source: &Source<'_>,
    old: &Old<'_>,
    fill: &Fill<'_>,
    newline: &str,
    edits: &mut Vec<Edit>,
) -> Result<(), String> {
    let at = format!("configurations.{}.exclusions.{}", old.platform, old.index);
    if let Some((key, _)) = pair(old.node, "query") {
        let (start, end) = source.span(key);
        edits.push((start, end, "raw".to_owned()));
    }
    if let Some((key, value)) = pair(old.node, "tenant") {
        let (start, end) = source.span(key);
        edits.push((start, end, "tenants".to_owned()));
        if let Value::Str(name) = value.value() {
            let span = source.span(value);
            let written = source.get(span);
            if written.starts_with(['|', '>']) || written.contains('\n') {
                return Err(format!("{at}: write `tenant` on one line"));
            }
            let listed = if name.is_empty() {
                "~".to_owned()
            } else if written.starts_with(['"', '\'']) {
                format!("[{written}]")
            } else {
                format!("[{}]", scalar(name))
            };
            edits.push((span.0, span.1, listed));
        }
    }
    let mut added = Vec::new();
    if let Some(name) = &old.name {
        added.push(format!("name: {name}"));
    }
    if old.add_owner {
        added.push(format!("owner: {}", scalar(fill.owner.unwrap_or_default())));
    }
    if old.add_expires {
        added.push(format!("expires: {}", fill.expires.unwrap_or_default()));
    }
    let Value::Map(pairs) = old.node.value() else {
        return Ok(());
    };
    if let Some(first) = pairs.iter().next()
        && !added.is_empty()
    {
        let (start, _) = source.span(first.key);
        let between = if source.is_flow(old.node) {
            ", ".to_owned()
        } else {
            format!("{newline}{}", " ".repeat(source.column(start)))
        };
        let mut text = added.join(&between);
        text.push_str(&between);
        edits.push((start, start, text));
    }
    Ok(())
}

/// The plain document with each old entry rewritten: what the edited text
/// must read back as.
fn expected(document: Node<'_>, old: &[Old<'_>], fill: &Fill<'_>) -> Plain {
    let mut plain = to_json(document);
    for old in old {
        let Some(Plain::Object(entry)) = plain.pointer_mut(&format!(
            "/configurations/{}/exclusions/{}",
            old.platform, old.index
        )) else {
            continue;
        };
        if let Some(query) = entry.remove("query") {
            entry.insert("raw".into(), query);
        }
        if let Some(tenant) = entry.remove("tenant") {
            let tenants = match tenant {
                Plain::String(name) if !name.is_empty() => Plain::from(vec![name]),
                _ => Plain::Null,
            };
            entry.insert("tenants".into(), tenants);
        }
        if let Some(name) = &old.name {
            entry.insert("name".into(), name.as_str().into());
        }
        if old.add_owner {
            entry.insert("owner".into(), fill.owner.into());
        }
        if old.add_expires {
            entry.insert("expires".into(), fill.expires.into());
        }
    }
    plain
}

/// Why `updated` is not the rewrite of the old entries, or `None`.
fn verify(document: Node<'_>, old: &[Old<'_>], fill: &Fill<'_>, updated: &str) -> Option<String> {
    let after = match node::load_keeping_repeated_keys(updated) {
        Ok(after) => after,
        Err(error) => return Some(format!("the rewrite does not parse: {error}")),
    };
    let Some(root) = after.root_node() else {
        return Some("the rewrite is empty".to_owned());
    };
    if to_json(root) != expected(document, old, fill) {
        return Some("the entry cannot be rewritten where it stands".to_owned());
    }
    // What the reader of an entry still refuses, such as a missing `reason`.
    let mut migrated: BTreeMap<&str, BTreeSet<usize>> = BTreeMap::new();
    for old in old {
        migrated.entry(old.platform).or_default().insert(old.index);
    }
    for (platform, indexes) in migrated {
        let list = root
            .get("configurations")
            .and_then(|blocks| blocks.get(platform))
            .and_then(|block| block.get("exclusions"))?;
        let refused = exclusion::read(list, platform)
            .faults
            .into_iter()
            .find_map(|fault| match fault.path.first() {
                Some(PathSegment::Index(index))
                    if fault.code == exclusion::INVALID && indexes.contains(index) =>
                {
                    Some(format!(
                        "configurations.{platform}.exclusions.{index}: {}",
                        fault.message
                    ))
                }
                _ => None,
            });
        if refused.is_some() {
            return refused;
        }
    }
    None
}

/// `text`, a rule file, with its old exclusion entries rewritten; `Ok(None)`
/// when it holds none.
///
/// # Errors
///
/// Why the file is left as it is: it does not parse, an entry cannot be
/// carried over (both forms at once, no `reason`, a `tenant` that is no name),
/// or it cannot be edited where it stands (a merge key, a block scalar
/// tenant).
pub fn migrate(text: &str, fill: &Fill<'_>) -> Result<Option<Migrated>, String> {
    let document =
        node::load_keeping_repeated_keys(text).map_err(|error| format!("cannot parse: {error}"))?;
    let Some(root) = document.root_node() else {
        return Ok(None);
    };
    let old = find(root, fill)?;
    if old.is_empty() {
        return Ok(None);
    }
    let mut migrated = Migrated {
        text: None,
        entries: old.len(),
        needs_owner: fill.owner.is_none() && old.iter().any(|old| old.add_owner),
        needs_expires: fill.expires.is_none() && old.iter().any(|old| old.add_expires),
    };
    if migrated.needs_owner || migrated.needs_expires {
        return Ok(Some(migrated));
    }
    let source = Source::new(document.source());
    let newline = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let mut edits = Vec::new();
    for old in &old {
        edit(&source, old, fill, newline, &mut edits)?;
    }
    // From the end, so earlier positions hold; at one position the
    // replacement goes before the insertion. An alias is found at its
    // anchor's text: it is edited once.
    edits.sort_by_key(|edit| std::cmp::Reverse((edit.0, edit.1)));
    edits.dedup_by(|a, b| (a.0, a.1) == (b.0, b.1));
    let mut out = document.source().to_owned();
    for (start, end, rendered) in &edits {
        out.replace_range(*start..*end, rendered);
    }
    if let Some(problem) = verify(root, &old, fill, &out) {
        return Err(problem);
    }
    migrated.text = Some(out);
    Ok(Some(migrated))
}

#[cfg(test)]
mod tests;
