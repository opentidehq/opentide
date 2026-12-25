//! Carbon Black Cloud process search fields (#162): the catalog the Carbon
//! Black dialect checks fields against and documents them from
//! (`data/catalogs/carbon_black/fields.toml`, with its sources).

use crate::check::Cx;
use crate::tree::Node;
use opentide_core::{CompletionItem, CompletionKind, Diagnostic, codes};
use serde::Deserialize;
use std::borrow::Cow;
use std::sync::OnceLock;

fn fields_toml() -> &'static str {
    opentide_dataset::text!("data/catalogs/carbon_black/fields.toml")
}

/// One process search field.
#[derive(Debug, Clone, Deserialize)]
pub struct Field {
    pub name: String,
    #[serde(rename = "type")]
    pub kind: String,
    #[serde(default)]
    pub list: bool,
    /// Carbon Black lower-cases the tokens of the field, so a regexp with an upper-case letter
    /// never matches there (the hint of `lucene_regexp`).
    #[serde(default)]
    pub tokenized: bool,
    pub description: String,
    #[serde(default)]
    pub values: Vec<String>,
}

/// The whole of `fields.toml`; only the test reads it as one document.
#[cfg(test)]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Catalog {
    field: Vec<Field>,
}

/// Reads the compiled-in file item by item ([`opentide_core::catalog`]).
fn read_fields() -> Vec<Field> {
    use opentide_core::catalog::{array_items, compiled_in};
    compiled_in(
        "data/catalogs/carbon_black/fields.toml",
        array_items(fields_toml(), "field"),
    )
}

/// The process search fields, read once.
pub fn fields() -> &'static [Field] {
    static FIELDS: OnceLock<Vec<Field>> = OnceLock::new();
    FIELDS.get_or_init(read_fields)
}

pub fn field(name: &str) -> Option<&'static Field> {
    fields().iter().find(|f| f.name == name)
}

/// The catalog field a name is a near miss of: within two edits (strsim's
/// optimal string alignment distance, a swapped pair one edit, ignoring
/// case), chosen among those by the shared rule
/// ([`opentide_core::suggest::best`]). A name far from every field may be one
/// the catalog lacks, and is left alone.
pub fn near_miss(name: &str) -> Option<&'static Field> {
    if field(name).is_some() || name.contains('*') || name.len() < 4 {
        return None;
    }
    let lower = name.to_ascii_lowercase();
    let near = fields()
        .iter()
        .filter(|f| strsim::osa_distance(&lower, &f.name) <= 2)
        .map(|f| f.name.as_str());
    let best = opentide_core::suggest::best(name, near)?;
    field(best)
}

/// The fields whose value may be an IPv4 network, written bare.
const IPV4_FIELDS: [&str; 4] = [
    "netconn_ipv4:",
    "netconn_local_ipv4:",
    "netconn_remote_ipv4:",
    "netconn_proxy_ipv4:",
];

/// `text` with the `/` of each IPv4 network on a netconn field written `_`, at
/// the same byte offsets. Carbon Black Cloud documents
/// `netconn_ipv4:192.168.0.0/24` (Developer Network, "Search Fields"); read by
/// Lucene's grammar, that `/` would open a regular expression that never
/// closes.
pub(crate) fn mask_networks(text: Cow<'_, str>) -> Cow<'_, str> {
    let slashes: Vec<usize> = IPV4_FIELDS
        .iter()
        .flat_map(|field| text.match_indices(field))
        .filter_map(|(at, field)| network_slash(&text, at, at + field.len()))
        .collect();
    if slashes.is_empty() {
        return text;
    }
    let masked = text
        .char_indices()
        .map(|(at, c)| if slashes.contains(&at) { '_' } else { c })
        .collect();
    Cow::Owned(masked)
}

/// Where the `/` stands in the network after the field at `at`, whose value
/// starts at `value`: `None` when the clause is not `<field>:a.b.c.d/n`, whole.
fn network_slash(text: &str, at: usize, value: usize) -> Option<usize> {
    let before = text.get(..at)?.chars().next_back();
    if before.is_some_and(|c| !(c.is_whitespace() || "(-+!".contains(c))) {
        return None;
    }
    let rest = text.get(value..)?;
    let end = rest
        .find(|c: char| c.is_whitespace() || c == ')' || c == '^')
        .unwrap_or(rest.len());
    let (address, prefix) = rest.get(..end)?.split_once('/')?;
    address.parse::<std::net::Ipv4Addr>().ok()?;
    let digits = !prefix.is_empty() && prefix.bytes().all(|b| b.is_ascii_digit());
    let bits = prefix.parse::<u8>().ok()?;
    (digits && bits <= 32).then_some(value + address.len())
}

/// `cbc_unknown_field` on a `field_name` node that misspells a catalog field.
pub(crate) fn check_field(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let name = node.text(cx.source);
    let Some(f) = near_miss(name) else {
        return;
    };
    out.push(
        Diagnostic::warning(
            codes::CBC_UNKNOWN_FIELD,
            format!(
                "`{name}` is not a Carbon Black Cloud process search field; did you mean `{}`?",
                f.name
            ),
            cx.range(opentide_core::ByteSpan::new(node.start(), node.end())),
        )
        .with_suggestion(f.name.clone()),
    );
}

/// A field's documentation, as hover shows it.
pub fn markdown(f: &Field) -> String {
    let kind = if f.list {
        format!("{} (several values)", f.kind)
    } else {
        f.kind.clone()
    };
    let mut out = format!(
        "**`{}`** `{kind}` (Carbon Black Cloud process search)\n\n{}",
        f.name, f.description
    );
    if !f.values.is_empty() {
        let values: Vec<String> = f.values.iter().map(|v| format!("`{v}`")).collect();
        out.push_str(&format!("\n\nValues: {}", values.join(", ")));
    }
    out
}

/// Completion in a Carbon Black query: the values of the field before the
/// cursor (`device_os:`), else every field.
pub fn completions(before: &str) -> Vec<CompletionItem> {
    let token = before
        .rsplit(|c: char| c.is_whitespace() || matches!(c, '(' | ')'))
        .next()
        .unwrap_or("")
        .trim_start_matches(['-', '+']);
    if let Some((name, _)) = token.split_once(':') {
        return field(name)
            .map(|f| {
                f.values
                    .iter()
                    .map(|v| {
                        CompletionItem::new(v.clone(), CompletionKind::Enum)
                            .with_detail(f.name.clone())
                    })
                    .collect()
            })
            .unwrap_or_default();
    }
    fields()
        .iter()
        .map(|f| {
            CompletionItem::new(f.name.clone(), CompletionKind::Property)
                .with_detail(f.kind.clone())
                .with_docs(markdown(f))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The item-by-item read is field for field the whole-file parse (ADR 0013).
    #[test]
    fn the_catalogs_read_item_by_item_are_the_whole_files() {
        let whole: Catalog = toml::from_str(fields_toml()).unwrap();
        assert_eq!(format!("{:?}", read_fields()), format!("{:?}", whole.field));
    }

    #[test]
    fn the_catalog_loads_and_names_each_field_once() {
        let names: std::collections::BTreeSet<&str> =
            fields().iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names.len(), fields().len());
        assert!(field("process_name").is_some());
        assert_eq!(
            field("device_os").unwrap().values,
            ["WINDOWS", "LINUX", "MAC"]
        );
    }

    #[test]
    fn the_tokenized_fields_are_those_the_vendor_marks() {
        let tokenized: Vec<&str> = fields()
            .iter()
            .filter(|f| f.tokenized)
            .map(|f| f.name.as_str())
            .collect();
        assert_eq!(
            tokenized,
            [
                "process_name",
                "process_cmdline",
                "process_username",
                "process_original_filename",
                "process_product_name",
                "process_company_name",
                "process_file_description",
                "parent_name",
                "parent_cmdline",
                "childproc_name",
                "childproc_cmdline",
                "modload_name",
                "filemod_name",
                "regmod_name",
                "netconn_domain",
                "netconn_location",
                "device_name",
                "device_os_version",
            ]
        );
        assert!(!field("process_guid").unwrap().tokenized);
    }

    #[test]
    fn near_misses_suggest_the_field() {
        assert_eq!(near_miss("process_nmae").unwrap().name, "process_name");
        assert_eq!(near_miss("parent_nme").unwrap().name, "parent_name");
        assert!(near_miss("process_name").is_none());
        assert!(near_miss("my_custom_field").is_none());
        assert!(near_miss("process_*").is_none());
    }

    #[test]
    fn completion_offers_fields_or_a_fields_values() {
        assert!(completions("").iter().any(|i| i.label == "process_cmdline"));
        let os: Vec<String> = completions("device_os:")
            .into_iter()
            .map(|i| i.label)
            .collect();
        assert_eq!(os, ["WINDOWS", "LINUX", "MAC"]);
    }
}
