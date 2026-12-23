//! The OCSF checks and assists of `@ocsf.*` attributes (a domain module, ADR 0017).
//!
//! Datadog Cloud SIEM puts the Open Cybersecurity Schema Framework's event under the dedicated
//! `ocsf` attribute (`@ocsf.src_endpoint.ip`, `@ocsf.class_uid:3002`;
//! <https://docs.datadoghq.com/security/cloud_siem/ingest_and_enrich/open_cybersecurity_schema_framework/>).
//! OCSF fixes every attribute name, so the namespace under `@ocsf.` is closed
//! ([`opentide_ocsf`], generated from the schema): a path that is not an attribute of any class or
//! object is `datadog_ocsf_attribute` (a warning, with the near miss when there is one), and a
//! literal that an enum attribute (`class_uid`, `severity_id`, any `*_id`) cannot take is
//! `datadog_ocsf_value`. The checks are called from the one walk of `check.rs` and read the nodes
//! it hands them; they never walk the tree themselves. Wildcards, comparisons and ranges are
//! never checked as values, nor are the uids of an OCSF extension the catalogue lacks, a
//! vendor's ([`is_unheld_extension_uid`]); the Windows, Linux and macOS extensions are in the
//! catalogue and checked.
//!
//! Verus: out of scope (rule 1): a near-miss and enum check over OCSF's catalogue: no exact spec ("a good suggestion"), held by unit tests and the pipeline paths.

use crate::ast;
use crate::catalog::Sources;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_core::CompletionItem;
use opentide_core::codes;
use opentide_ocsf::{EnumValue, Resolved, ValueKind};
use opentide_parse::ast::AstNode;
use rowan::{NodeOrToken, TextRange};
use std::collections::HashSet;
use std::sync::OnceLock;

/// The prefix of an OCSF attribute.
pub(crate) const PREFIX: &str = "@ocsf.";

/// Paths Datadog's own content uses under `ocsf` that neither OCSF nor a pipeline's targets name
/// (`@ocsf.metadata.environment.ide_flavor` in the `ide_shepherd` integration's dashboards, which
/// OCSF 1.10 lacks), each spared with everything under it. A published query is the evidence for
/// an entry: add one only for a path Datadog's published queries use.
const DATADOG_EXTENSIONS: [&str; 1] = ["metadata.environment"];

/// Whether `number` of the event's uid attribute `name` belongs to an OCSF extension the
/// catalogue does not hold, so it cannot be checked ([`opentide_ocsf`] holds the core schema and
/// the Windows, Linux and macOS extensions; a vendor's own is not in it).
///
/// An extension's class is numbered `extension_uid * 100000 + category_uid * 1000 + uid` (the
/// Windows extension, uid 2, has `registry_key_activity` as class 201001) and its type
/// `class_uid * 100 + activity_id`; the platform extensions are uids 1 to 3 and a vendor's are
/// registered from 4 to 999 (`extensions.md` of ocsf-schema). The core schema's classes are four
/// digits and its types six or seven, so a class from 100000 and a type from 10000000 are an
/// extension's, and the extension is the number divided by 100000 (a class) or 10000000 (a
/// type). One the catalogue holds is checked like a core value (`201001` is a class,
/// `201099` is not, and neither is `101001`, for Linux defines no class); one it does not hold
/// is never reported: whether it exists is that extension's to say. An extension's category is
/// defined with an id of 30 or more (the README of ocsf-schema's `extensions/`: "Category IDs
/// must be >= 30 to avoid collisions with core"; the core ones are 1 to 8, and no platform
/// extension defines one), so a category from 30 is a vendor's and is spared too.
fn is_unheld_extension_uid(name: &str, number: i64) -> bool {
    let unheld = |first: i64| {
        // The extension's uid: 0 is a core value, and one the catalogue holds is checked.
        u32::try_from(number / first)
            .ok()
            .filter(|&extension| extension > 0)
            .is_some_and(|extension| opentide_ocsf::extension_by_uid(extension).is_none())
    };
    match name {
        "class_uid" => unheld(EXTENSION_CLASS_UID),
        "type_uid" => unheld(EXTENSION_TYPE_UID),
        "category_uid" => number >= EXTENSION_CATEGORY_UID,
        _ => false,
    }
}

/// The first `class_uid` of an OCSF extension (extension uid 1, category 0, class 0), and the
/// divisor that gives the extension's uid.
const EXTENSION_CLASS_UID: i64 = 100_000;
/// The first `type_uid` of an OCSF extension: [`EXTENSION_CLASS_UID`] times 100, and the divisor
/// that gives the extension's uid.
const EXTENSION_TYPE_UID: i64 = 10_000_000;
/// The first `category_uid` an extension defines.
const EXTENSION_CATEGORY_UID: i64 = 30;

/// The longest enum a message lists whole.
const LIST_LIMIT: usize = 12;

/// One finding of an OCSF check: its code, what it says, where, and the text that fixes it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Issue {
    pub code: &'static str,
    pub message: String,
    pub range: TextRange,
    pub suggestion: Option<String>,
}

/// The OCSF path of the attribute `text` (`@ocsf.src_endpoint.ip` → `src_endpoint.ip`), when it
/// is one worth checking: no escape, no wildcard, no empty segment (a path being typed).
fn path_of(text: &str) -> Option<&str> {
    let path = text.strip_prefix(PREFIX)?;
    // No escape, no wildcard; and no empty segment: nothing before the first dot or after the
    // last, no two dots in a row, and something at all.
    let bytes = path.as_bytes();
    let plain = !bytes.is_empty()
        && !bytes.iter().any(|b| matches!(b, b'\\' | b'*' | b'?'))
        && bytes.first() != Some(&b'.')
        && bytes.last() != Some(&b'.')
        && !bytes.windows(2).any(|pair| pair == b"..");
    plain.then_some(path)
}

/// The `@ocsf.*` paths the integration pipelines of Datadog's own catalogue set
/// (`data/catalogs/datadog/sources.toml`), without `ocsf.`, and every ancestor of each: Datadog
/// writes them into the `ocsf` attribute, so a query on one matches events even where the schema
/// lacks the name (`tmp_*` scratch attributes, `nat_ip`, `hash_md5_ev`): precision over recall.
/// What lies beneath such a path is spared too ([`attribute_issue`]): OCSF does not govern it.
fn pipeline_paths() -> &'static HashSet<String> {
    static PATHS: OnceLock<HashSet<String>> = OnceLock::new();
    PATHS.get_or_init(|| {
        let mut paths = HashSet::new();
        for source in &Sources::cached().sources {
            for path in source
                .attributes
                .iter()
                .filter_map(|p| p.strip_prefix("ocsf."))
            {
                let segments: Vec<&str> = path.split('.').collect();
                for end in 1..=segments.len() {
                    paths.insert(segments[..end].join("."));
                }
            }
        }
        paths
    })
}

/// `path` up to and including its `index`th dot-separated segment (the whole path when it has no
/// more): the slice a pipeline path is looked up by, with no joined copy.
fn through_segment(path: &str, index: usize) -> &str {
    path.match_indices('.')
        .nth(index)
        .and_then(|(end, _)| path.get(..end))
        .unwrap_or(path)
}

/// `datadog_ocsf_attribute` for the attribute `text` at `range`, when it is neither in the
/// schema nor set by one of Datadog's own pipelines.
pub(crate) fn attribute_issue(text: &str, range: TextRange) -> Option<Issue> {
    let path = path_of(text)?;
    // The segment that failed decides whether the path is spared, so the verdict is read first,
    // with no near-miss search: most findings are spared, and none of them needs a suggestion.
    let missed = opentide_ocsf::first_miss(path)?;
    let extension = |root: &&str| {
        path == *root
            || path
                .strip_prefix(*root)
                .is_some_and(|rest| rest.starts_with('.'))
    };
    // A pipeline path outside the schema is a name Datadog writes, and OCSF does not govern what
    // lies beneath it: the path up to the segment that failed decides, so `tmp_org` and
    // `tmp_org.anything` are spared, and `src_endpoint.ipp` (under a schema object) is not.
    if pipeline_paths().contains(through_segment(path, missed))
        || DATADOG_EXTENSIONS.iter().any(extension)
    {
        return None;
    }
    let error = opentide_ocsf::resolve(path).err()?;
    let version = opentide_ocsf::catalog().version();
    let segment = &error.segment;
    let place = match (error.parent, error.parent_is_scalar) {
        (_, true) => {
            let owner = path
                .split('.')
                .take(error.segment_index)
                .collect::<Vec<_>>()
                .join(".");
            format!("`{owner}` is a plain value and has no `{segment}`")
        }
        (Some(object), false) => format!("the `{object}` object has no `{segment}`"),
        (None, false) => format!("no OCSF {version} class has a `{segment}` attribute"),
    };
    let suggestion = error.suggestion.map(|s| format!("{PREFIX}{s}"));
    let hint = suggestion
        .as_ref()
        .map(|s| format!("; did you mean `{s}`?"))
        .unwrap_or_default();
    Some(Issue {
        code: codes::DATADOG_OCSF_ATTRIBUTE,
        message: format!(
            "`{text}` is not an OCSF {version} attribute: {place}{hint} (OCSF fixes its attribute \
             names, so this is a warning; a producer's own fields belong under `@ocsf.unmapped`)"
        ),
        range,
        suggestion,
    })
}

/// The text of a term or phrase as the search compares it: the escapes resolved, the quotes of a
/// closed phrase dropped.
fn literal(node: &SyntaxNode, source: &str) -> Option<String> {
    let range = node.text_range();
    let text = source.get(usize::from(range.start())..usize::from(range.end()))?;
    let mut out = String::with_capacity(text.len());
    let body = if node.kind() == K::PHRASE {
        let inner = text.strip_prefix('"')?.strip_suffix('"')?;
        // A phrase holds no wildcard operator: `*` is text inside quotes.
        inner
    } else {
        // A wildcard term is a pattern, never one value.
        let wildcard = node.children_with_tokens().any(
            |e| matches!(e, NodeOrToken::Token(t) if matches!(t.kind(), K::STAR | K::QUESTION)),
        );
        if wildcard {
            return None;
        }
        text
    };
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            out.push(chars.next()?);
        } else {
            out.push(c);
        }
    }
    Some(out)
}

/// The values a field clause compares: each term and phrase of its value, the comparisons and
/// ranges and the wildcard terms left out.
fn literals(value: &ast::FieldValue, source: &str) -> Vec<(String, TextRange)> {
    value
        .syntax()
        .descendants()
        .filter(|n| matches!(n.kind(), K::TERM | K::PHRASE))
        // A comparison's operand is a term, and not a value of the field.
        .filter(|n| n.parent().is_none_or(|p| p.kind() != K::COMPARISON))
        .filter_map(|n| Some((literal(&n, source)?, n.text_range())))
        .collect()
}

/// How an enum's values read in a message: all of them when they are few.
fn listed(values: &[&EnumValue]) -> String {
    if values.len() > LIST_LIMIT {
        return format!("{} values", values.len());
    }
    values
        .iter()
        .map(|v| v.value.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

/// `value` as a spelling a query takes for the caption: quoted when it holds a space.
fn spelled(caption: &str) -> String {
    if caption.contains(|c: char| c.is_whitespace()) {
        format!("\"{caption}\"")
    } else {
        caption.to_owned()
    }
}

/// `datadog_ocsf_value` for each literal of `value` that the OCSF attribute `field` cannot take.
pub(crate) fn value_issues(field: &str, value: &ast::FieldValue, source: &str) -> Vec<Issue> {
    let Some(path) = path_of(field) else {
        return Vec::new();
    };
    let Ok(resolved) = opentide_ocsf::resolve(path) else {
        return Vec::new();
    };
    if resolved.free_form {
        return Vec::new();
    }
    let version = opentide_ocsf::catalog().version();
    let mut issues = Vec::new();
    let enum_values = resolved.enum_values();
    let id =
        matches!(resolved.kind, ValueKind::Integer | ValueKind::Long) && !enum_values.is_empty();
    let captions = resolved.caption_values();
    if !id && captions.is_none() {
        return issues;
    }
    for (text, range) in literals(value, source) {
        if id {
            if let Some(issue) = id_issue(field, &resolved, &enum_values, &text, range, version) {
                issues.push(issue);
            }
        } else if let Some(captions) = &captions
            && let Some(issue) = name_issue(field, &resolved, captions, &text, range, version)
        {
            issues.push(issue);
        }
    }
    issues
}

/// A literal of an `*_id` attribute: a number of its enum.
fn id_issue(
    field: &str,
    resolved: &Resolved,
    values: &[&EnumValue],
    text: &str,
    range: TextRange,
    version: &str,
) -> Option<Issue> {
    let name = resolved.name();
    if let Ok(number) = text.parse::<i64>() {
        if values.iter().any(|v| v.number() == Some(number))
            || is_unheld_extension_uid(name, number)
        {
            return None;
        }
        return Some(Issue {
            code: codes::DATADOG_OCSF_VALUE,
            message: format!(
                "`{number}` is not a value of `{name}` in OCSF {version} (`{field}` takes {}): it \
                 never matches an event",
                listed(values)
            ),
            range,
            suggestion: None,
        });
    }
    // The caption, written where the id is: `severity_id:High`.
    let caption = values
        .iter()
        .find(|v| v.caption.eq_ignore_ascii_case(text))
        .map(|v| format!("`{}` is the caption of {}: ", text, v.value));
    let sibling = resolved
        .sibling()
        .map(|s| format!(" (the caption belongs in `{}`)", field.replace(name, s)));
    Some(Issue {
        code: codes::DATADOG_OCSF_VALUE,
        message: format!(
            "{}`{name}` holds a number in OCSF {version} (`{field}` takes {}), and `{text}` is \
             not one{}",
            caption.unwrap_or_default(),
            listed(values),
            sibling.unwrap_or_default()
        ),
        range,
        suggestion: None,
    })
}

/// A literal of a name attribute whose captions are closed (`class_name`, `category_name`).
fn name_issue(
    field: &str,
    resolved: &Resolved,
    captions: &[&EnumValue],
    text: &str,
    range: TextRange,
    version: &str,
) -> Option<Issue> {
    if captions
        .iter()
        .any(|v| v.caption.eq_ignore_ascii_case(text))
    {
        return None;
    }
    let name = resolved.name();
    let near = opentide_ocsf::near_miss(text, captions.iter().map(|v| v.caption.as_str()));
    let hint = near
        .map(|c| format!("; did you mean `{}`?", spelled(c)))
        .unwrap_or_default();
    Some(Issue {
        code: codes::DATADOG_OCSF_VALUE,
        message: format!(
            "`{text}` is not a caption `{name}` takes in OCSF {version} (`{field}`){hint}"
        ),
        range,
        suggestion: near.map(spelled),
    })
}

/// The hover of the OCSF attribute `text` (`@ocsf.src_endpoint.ip`), from the catalog's facts.
pub(crate) fn hover_attribute(text: &str) -> Option<String> {
    let path = path_of(text)?;
    let resolved = opentide_ocsf::resolve(path).ok()?;
    let catalog = opentide_ocsf::catalog();
    let mut out = format!(
        "**{text}** ({}): OCSF {} attribute, {}.",
        resolved.type_label(),
        catalog.version(),
        resolved.attribute.caption
    );
    if resolved.free_form {
        out.push_str(" Free-form: any child is allowed.");
        return Some(out);
    }
    let values = resolved.enum_values();
    if !values.is_empty() && values.len() <= LIST_LIMIT * 2 {
        let list = values
            .iter()
            .map(|v| format!("`{}` {}", v.value, v.caption))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!(" Values: {list}."));
    } else if !values.is_empty() {
        out.push_str(&format!(" {} values.", values.len()));
    }
    if let Some(sibling) = resolved.sibling() {
        out.push_str(&format!(" Its caption is `{sibling}`."));
    }
    Some(out)
}

/// The hover of a literal of an OCSF enum attribute: `4` of `severity_id` is `High`.
pub(crate) fn hover_value(field: &str, text: &str) -> Option<String> {
    let resolved = opentide_ocsf::resolve(path_of(field)?).ok()?;
    if resolved.free_form || !matches!(resolved.kind, ValueKind::Integer | ValueKind::Long) {
        return None;
    }
    let number: i64 = text.parse().ok()?;
    let values = resolved.enum_values();
    let value = values.iter().find(|v| v.number() == Some(number))?;
    Some(format!(
        "**{number}** ({}): {}, a value of OCSF {} `{}`.",
        value.caption,
        field,
        opentide_ocsf::catalog().version(),
        resolved.name()
    ))
}

/// The completions of the word being typed when it starts with `@ocsf`: `@ocsf.` offers the
/// event's attributes, `@ocsf.actor.` the attributes of the `actor` object, and so on.
pub(crate) fn complete_path(word: &str) -> Vec<CompletionItem> {
    let Some(typed) = word.strip_prefix("@ocsf") else {
        return Vec::new();
    };
    let Some(typed) = typed.strip_prefix('.') else {
        // `@ocsf` alone: the namespace itself.
        return vec![CompletionItem::new("@ocsf", "module").with_detail("OCSF event")];
    };
    // The object the path is inside: everything before the last dot.
    let parent = typed.rsplit_once('.').map_or("", |(parent, _)| parent);
    opentide_ocsf::children(parent)
        .into_iter()
        .map(|a| {
            let path = if parent.is_empty() {
                a.name.clone()
            } else {
                format!("{parent}.{}", a.name)
            };
            let kind = match opentide_ocsf::resolve(&path).map(|r| r.kind) {
                Ok(ValueKind::Object(_)) => "module",
                _ => "property",
            };
            CompletionItem::new(format!("{PREFIX}{path}"), kind).with_detail(format!(
                "{} ({})",
                a.caption,
                opentide_ocsf::resolve(&path)
                    .map(|r| r.type_label())
                    .unwrap_or_default()
            ))
        })
        .collect()
}

/// The completions after `<attribute>:` of an OCSF enum attribute: the ids, or the captions of a
/// closed name attribute.
pub(crate) fn complete_values(field: &str) -> Vec<CompletionItem> {
    let Some(path) = path_of(field) else {
        return Vec::new();
    };
    let Ok(resolved) = opentide_ocsf::resolve(path) else {
        return Vec::new();
    };
    if let Some(captions) = resolved.caption_values() {
        return captions
            .iter()
            .map(|v| CompletionItem::new(spelled(&v.caption), "enum").with_detail(v.value.clone()))
            .collect();
    }
    resolved
        .enum_values()
        .iter()
        .map(|v| CompletionItem::new(v.value.clone(), "enum").with_detail(v.caption.clone()))
        .collect()
}

#[cfg(test)]
mod tests {
    use crate::check::Profile;
    use crate::{analyze_with, assist, findings};
    use opentide_core::{Severity, codes};

    fn ocsf(source: &str) -> Vec<crate::Finding> {
        findings(source, Profile::Search)
            .into_iter()
            .filter(|f| f.code.starts_with("datadog_ocsf"))
            .collect()
    }

    fn clean(source: &str) {
        assert!(ocsf(source).is_empty(), "{source}: {:?}", ocsf(source));
        assert!(
            ocsf(source).is_empty()
                && findings(source, Profile::Rule)
                    .iter()
                    .all(|f| !f.code.starts_with("datadog_ocsf")),
            "{source}"
        );
    }

    #[test]
    fn path_of_reads_a_plain_path_and_nothing_being_typed() {
        use super::path_of;
        assert_eq!(path_of("@ocsf.a"), Some("a"));
        assert_eq!(path_of("@ocsf.src_endpoint.ip"), Some("src_endpoint.ip"));
        for text in [
            "@ocsf.",
            "@ocsf..a",
            "@ocsf.a.",
            "@ocsf.a..b",
            "@ocsf.a.\\b",
            "@ocsf.a*",
            "@ocsf.a?b",
            "@ocsf.*",
            "ocsf.a",
            "@other.a",
        ] {
            assert_eq!(path_of(text), None, "{text}");
        }
    }

    #[test]
    fn through_segment_cuts_at_the_dot_after_the_segment() {
        use super::through_segment;
        assert_eq!(through_segment("a.b.c", 0), "a");
        assert_eq!(through_segment("a.b.c", 1), "a.b");
        assert_eq!(through_segment("a.b.c", 2), "a.b.c");
        assert_eq!(through_segment("a", 0), "a");
        assert_eq!(through_segment("a.b", 5), "a.b");
    }

    #[test]
    fn a_spared_path_is_still_spared_and_a_miss_under_an_object_still_reported() {
        // An extension path is spared whatever lies beneath it; a miss under a schema object is not.
        clean("@ocsf.metadata.environment.ide_flavor:x");
        assert_eq!(ocsf("@ocsf.src_endpoint.ipp:1").len(), 1);
    }

    // ---- datadog_ocsf_attribute ------------------------------------------------------------

    #[test]
    fn a_known_path_is_clean() {
        for source in [
            "@ocsf.src_endpoint.ip:10.0.0.1",
            "@ocsf.actor.user.name:alice",
            "@ocsf.evidences.actor.user.name:alice",
            "@ocsf.class_uid:3002",
            "@ocsf.unmapped.anything.at.all:x",
            "CIDR(@ocsf.src_endpoint.ip, 10.0.0.0/8)",
            "@ocsf.metadata.product.name:*",
            "-@ocsf.severity_id:1",
        ] {
            clean(source);
        }
    }

    #[test]
    fn a_misspelt_path_is_a_warning_with_its_near_miss() {
        let f = ocsf("@ocsf.src_endpoint.ipp:10.0.0.1");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].code, codes::DATADOG_OCSF_ATTRIBUTE);
        assert_eq!(f[0].severity, Severity::Warning);
        assert_eq!(f[0].suggestion.as_deref(), Some("@ocsf.src_endpoint.ip"));
        assert!(
            f[0].message
                .contains("did you mean `@ocsf.src_endpoint.ip`?"),
            "{}",
            f[0].message
        );
        assert!(
            f[0].message
                .contains("`network_endpoint` object has no `ipp`"),
            "{}",
            f[0].message
        );
        // The span is the attribute, not the clause.
        assert_eq!(
            (f[0].span.start, f[0].span.end),
            (0, "@ocsf.src_endpoint.ipp".len())
        );
        let f = ocsf("@ocsf.severty_id:1");
        assert_eq!(f[0].suggestion.as_deref(), Some("@ocsf.severity_id"));
        assert!(
            f[0].message
                .contains("no OCSF 1.10.0 class has a `severty_id` attribute")
        );
    }

    #[test]
    fn a_far_path_is_a_warning_without_a_suggestion() {
        let f = ocsf("@ocsf.frobnicate:1");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].suggestion, None);
        assert!(!f[0].message.contains("did you mean"));
        let f = ocsf("@ocsf.src_endpoint.zzzzzz:1");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].suggestion, None);
    }

    #[test]
    fn a_child_of_a_plain_value_is_not_a_typo() {
        let f = ocsf("@ocsf.class_uid.extra:1");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].suggestion, None);
        assert!(
            f[0].message
                .contains("`class_uid` is a plain value and has no `extra`"),
            "{}",
            f[0].message
        );
    }

    #[test]
    fn a_path_in_cidr_and_in_both_profiles_is_checked() {
        let f = ocsf("CIDR(@ocsf.src_endpoint.ipp, 10.0.0.0/8)");
        assert_eq!(f.len(), 1);
        let rule = findings("@ocsf.src_endpoint.ipp:1", Profile::Rule);
        assert!(rule.iter().any(|f| f.code == codes::DATADOG_OCSF_ATTRIBUTE));
    }

    #[test]
    fn what_is_not_a_path_is_left_alone() {
        // Not the OCSF namespace, an escape, a wildcard, an empty segment, the namespace itself.
        for source in [
            "@ocsfx.nope:1",
            "@OCSF.nope:1",
            "@network.client.ip:1",
            "@ocsf.src\\.x:1",
            "@ocsf.src_*:1",
            "@ocsf.:1",
            "@ocsf..ip:1",
            "@ocsf:*",
            "ocsf.nope:1",
        ] {
            assert!(ocsf(source).is_empty(), "{source}: {:?}", ocsf(source));
        }
    }

    // ---- datadog_ocsf_value ----------------------------------------------------------------

    #[test]
    fn an_enum_literal_outside_its_enum_is_a_warning() {
        let f = ocsf("@ocsf.severity_id:7");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].code, codes::DATADOG_OCSF_VALUE);
        assert_eq!(f[0].severity, Severity::Warning);
        assert!(
            f[0].message.contains("`7` is not a value of `severity_id`"),
            "{}",
            f[0].message
        );
        assert!(
            f[0].message.contains("0, 1, 2, 3, 4, 5, 6, 99"),
            "{}",
            f[0].message
        );
        assert_eq!(
            (f[0].span.start, f[0].span.end),
            ("@ocsf.severity_id:".len(), "@ocsf.severity_id:7".len())
        );
        // A long enum is counted, not listed.
        let f = ocsf("@ocsf.class_uid:9999");
        assert_eq!(f.len(), 1);
        assert!(f[0].message.contains(" values)"), "{}", f[0].message);
        assert_eq!(ocsf("@ocsf.activity_id:100").len(), 1);
        assert_eq!(ocsf("@ocsf.actor.user.type_id:5").len(), 1);
        assert_eq!(ocsf("@ocsf.type_uid:300201").len(), 0);
        assert_eq!(ocsf("@ocsf.type_uid:300250").len(), 1);
    }

    #[test]
    fn twelve_values_are_listed_and_thirteen_are_counted() {
        let values: Vec<_> = (1..=13)
            .map(|n| opentide_ocsf::EnumValue::from((n.to_string(), String::new())))
            .collect();
        let values: Vec<_> = values.iter().collect();
        assert_eq!(
            super::listed(&values[..12]),
            "1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12"
        );
        assert_eq!(super::listed(&values), "13 values");
    }

    #[test]
    fn a_vendor_extension_uid_is_never_reported() {
        // An extension the catalogue lacks (4 and up: a vendor's) says what it defines.
        for source in [
            "@ocsf.class_uid:401001",
            "@ocsf.type_uid:40100101",
            "@ocsf.class_uid:(401001 OR 201001)",
            "@ocsf.category_uid:30",
            "@ocsf.category_uid:200",
            "@ocsf.type_uid:40000000",
            "-@ocsf.class_uid:400000",
            "@ocsf.class_uid:99999999",
            "@ocsf.type_uid:999999999999",
        ] {
            clean(source);
        }
    }

    #[test]
    fn a_platform_extension_uid_is_checked() {
        // `win/registry_key_activity` (extension 2, category 1, class 1), its Create type, and
        // `win/prefetch_query` (category 5, class 19) are in the catalogue.
        for source in [
            "@ocsf.class_uid:201001",
            "@ocsf.type_uid:20100101",
            "@ocsf.class_uid:205019",
            "@ocsf.type_uid:20501901",
            "@ocsf.class_uid:(201001 OR 205004)",
        ] {
            clean(source);
        }
        // Windows has no class 99, no activity 10 of the registry key and no class 101.
        assert_eq!(ocsf("@ocsf.class_uid:201099").len(), 1);
        assert_eq!(ocsf("@ocsf.type_uid:20100110").len(), 1);
        assert_eq!(ocsf("@ocsf.type_uid:20109999").len(), 1);
        assert_eq!(ocsf("@ocsf.class_uid:(201001 OR 201099)").len(), 1);
        assert_eq!(ocsf("@ocsf.class_uid:(201099 OR 201098)").len(), 2);
        // Linux and macOS define no class.
        assert_eq!(ocsf("@ocsf.class_uid:101001").len(), 1);
        assert_eq!(ocsf("@ocsf.class_uid:301001").len(), 1);
        assert_eq!(ocsf("@ocsf.type_uid:10100101").len(), 1);
        let f = ocsf("@ocsf.class_uid:201099");
        assert_eq!(f[0].code, codes::DATADOG_OCSF_VALUE);
        assert!(
            f[0].message
                .contains("`201099` is not a value of `class_uid`"),
            "{}",
            f[0].message
        );
    }

    #[test]
    fn an_extension_uid_is_told_from_a_core_one_at_its_boundary() {
        // Core classes are four digits, core types six or seven, core categories 1 to 8.
        assert_eq!(ocsf("@ocsf.class_uid:99999").len(), 1);
        assert_eq!(ocsf("@ocsf.type_uid:9999999").len(), 1);
        assert_eq!(ocsf("@ocsf.category_uid:29").len(), 1);
        assert_eq!(ocsf("@ocsf.category_uid:30").len(), 0);
        // From 100000 the extension is the number over 100000 (a type: over 10000000): Linux (1)
        // to macOS (3) are held, so a class that is not theirs is reported; 4 is a vendor's.
        assert_eq!(ocsf("@ocsf.class_uid:100000").len(), 1);
        assert_eq!(ocsf("@ocsf.class_uid:199999").len(), 1);
        assert_eq!(ocsf("@ocsf.class_uid:399999").len(), 1);
        assert_eq!(ocsf("@ocsf.class_uid:400000").len(), 0);
        assert_eq!(ocsf("@ocsf.type_uid:10000000").len(), 1);
        assert_eq!(ocsf("@ocsf.type_uid:39999999").len(), 1);
        assert_eq!(ocsf("@ocsf.type_uid:40000000").len(), 0);
        // A core value that does not exist is still reported, beside an extension's.
        assert_eq!(ocsf("@ocsf.class_uid:(401001 OR 9999)").len(), 1);
        assert_eq!(ocsf("@ocsf.class_uid:(201001 OR 9999)").len(), 1);
        // Another enum of the event is not an extension's by its size.
        assert_eq!(ocsf("@ocsf.severity_id:100000").len(), 1);
        assert_eq!(ocsf("@ocsf.severity_id:400000").len(), 1);
        assert_eq!(ocsf("@ocsf.activity_id:100000").len(), 1);
    }

    #[test]
    fn an_extension_attribute_is_in_the_schema() {
        for source in [
            "@ocsf.reg_key.path:*Run*",
            "@ocsf.reg_value.name:x",
            "@ocsf.prev_reg_key.path:x",
            "@ocsf.win_service.service_start_type_id:3",
            "@ocsf.process.token_elevation_type_id:1",
            "@ocsf.actor.process.token_elevation_type_id:3",
            "@ocsf.process.euid:0",
            "@ocsf.actor.process.auid:1000",
            "@ocsf.evidences.reg_key.path:x",
        ] {
            clean(source);
        }
        // An enum value of an extension attribute is checked too.
        let f = ocsf("@ocsf.process.token_elevation_type_id:7");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].code, codes::DATADOG_OCSF_VALUE);
        assert!(f[0].message.contains("0, 1, 2, 3, 99"), "{}", f[0].message);
        assert_eq!(ocsf("@ocsf.win_service.service_type_id:5").len(), 1);
        // A near miss of one is suggested.
        let f = ocsf("@ocsf.reg_key.pathh:x");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].code, codes::DATADOG_OCSF_ATTRIBUTE);
        assert_eq!(f[0].suggestion.as_deref(), Some("@ocsf.reg_key.path"));
        let f = ocsf("@ocsf.process.token_elevation_typ:1");
        assert_eq!(f.len(), 1);
        assert_eq!(
            f[0].suggestion.as_deref(),
            Some("@ocsf.process.token_elevation_type")
        );
        // Where it does not belong.
        assert_eq!(ocsf("@ocsf.user.token_elevation_type_id:1").len(), 1);
    }

    #[test]
    fn every_value_of_an_enum_is_accepted() {
        for source in [
            "@ocsf.severity_id:0",
            "@ocsf.severity_id:6",
            "@ocsf.severity_id:99",
            "@ocsf.class_uid:3002",
            "@ocsf.class_uid:0",
            "@ocsf.category_uid:3",
            "@ocsf.status_id:2",
            "@ocsf.activity_id:1",
            "@ocsf.type_uid:300201",
            "@ocsf.actor.user.type_id:99",
        ] {
            clean(source);
        }
    }

    #[test]
    fn a_group_checks_each_of_its_values() {
        assert!(ocsf("@ocsf.severity_id:(4 OR 5)").is_empty());
        let f = ocsf("@ocsf.severity_id:(4 OR 8 OR 9)");
        assert_eq!(f.len(), 2);
        assert!(f[0].message.contains("`8`") && f[1].message.contains("`9`"));
        assert_eq!(ocsf("@ocsf.severity_id:(4 -8)").len(), 1);
        assert_eq!(ocsf("-@ocsf.severity_id:8").len(), 1);
    }

    #[test]
    fn wildcards_comparisons_and_ranges_skip_the_value_check() {
        for source in [
            "@ocsf.severity_id:*",
            "@ocsf.severity_id:?",
            "@ocsf.severity_id:1*",
            "@ocsf.class_uid:30*",
            "@ocsf.severity_id:>=4",
            "@ocsf.severity_id:>8",
            "@ocsf.severity_id:[4 TO 8]",
            "@ocsf.severity_id:[0 TO *]",
            "@ocsf.severity_id:(>=4 <99)",
            "@ocsf.activity_id:{1 TO 500}",
        ] {
            assert!(ocsf(source).is_empty(), "{source}: {:?}", ocsf(source));
        }
        // A literal beside a comparison is still checked.
        assert_eq!(ocsf("@ocsf.severity_id:(>=4 OR 8)").len(), 1);
    }

    #[test]
    fn a_caption_where_the_id_goes_is_explained() {
        let f = ocsf("@ocsf.severity_id:High");
        assert_eq!(f.len(), 1);
        assert!(
            f[0].message.contains("`High` is the caption of 4"),
            "{}",
            f[0].message
        );
        assert!(
            f[0].message.contains("`@ocsf.severity`"),
            "{}",
            f[0].message
        );
        let f = ocsf("@ocsf.severity_id:nonsense");
        assert_eq!(f.len(), 1);
        assert!(!f[0].message.contains("is the caption"));
        assert_eq!(
            ocsf("@ocsf.severity_id:\"4\"").len(),
            0,
            "a quoted number is the number"
        );
        assert_eq!(ocsf("@ocsf.severity_id:\"8\"").len(), 1);
    }

    #[test]
    fn the_class_and_category_names_take_their_captions() {
        for source in [
            "@ocsf.class_name:Authentication",
            "@ocsf.class_name:authentication",
            "@ocsf.class_name:\"File System Activity\"",
            "@ocsf.class_name:File\\ System\\ Activity",
            "@ocsf.class_name:(Authentication OR \"Network Activity\")",
            "@ocsf.category_name:\"Identity & Access Management\"",
            "@ocsf.class_name:Auth*",
        ] {
            assert!(ocsf(source).is_empty(), "{source}: {:?}", ocsf(source));
        }
        let f = ocsf("@ocsf.class_name:Authentcation");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].code, codes::DATADOG_OCSF_VALUE);
        assert_eq!(f[0].suggestion.as_deref(), Some("Authentication"));
        assert!(
            f[0].message.contains("did you mean `Authentication`?"),
            "{}",
            f[0].message
        );
        let f = ocsf("@ocsf.class_name:\"File System Activty\"");
        assert_eq!(f[0].suggestion.as_deref(), Some("\"File System Activity\""));
        let f = ocsf("@ocsf.class_name:Frobnicate");
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].suggestion, None);
    }

    #[test]
    fn an_open_name_takes_any_label() {
        // `severity` and `status` carry a producer's own label when the id is 99 (Other).
        for source in [
            "@ocsf.severity:Whatever",
            "@ocsf.status:Failed",
            "@ocsf.activity_name:Logon",
            "@ocsf.message:hello",
            "@ocsf.unmapped.severity_id:77",
        ] {
            assert!(ocsf(source).is_empty(), "{source}: {:?}", ocsf(source));
        }
    }

    #[test]
    fn a_misspelt_attribute_gets_no_value_check() {
        assert_eq!(
            ocsf("@ocsf.severty_id:77").len(),
            1,
            "the path, not the value"
        );
    }

    #[test]
    fn findings_become_diagnostics_with_the_suggestion() {
        let result = analyze_with("@ocsf.src_endpoint.ipp:1", &crate::Context::SEARCH);
        let d = result
            .diagnostics
            .iter()
            .find(|d| d.code == codes::DATADOG_OCSF_ATTRIBUTE)
            .expect("diagnostic");
        assert_eq!(d.severity, Severity::Warning);
        assert_eq!(d.suggestion.as_deref(), Some("@ocsf.src_endpoint.ip"));
    }

    // ---- The pipelines' own paths ----------------------------------------------------------

    /// Every `ocsf.*` path the integration pipelines set (`sources.toml`) passes the check: they
    /// are what Datadog writes into the attribute. Of the 400 and more, the schema lacks the
    /// 57 pinned here (the pipelines' `tmp_*` scratch, `*_ev` evidence copies, and names OCSF
    /// never had), which the check spares because a query on them matches.
    #[test]
    fn the_pipelines_paths_pass_the_check() {
        let sources = crate::catalog::Sources::cached();
        let mut checked = 0;
        let mut outside_the_schema = Vec::new();
        for source in &sources.sources {
            for path in source.attributes.iter().filter(|p| p.starts_with("ocsf.")) {
                checked += 1;
                assert!(
                    ocsf(&format!("@{path}:x"))
                        .iter()
                        .all(|f| f.code != codes::DATADOG_OCSF_ATTRIBUTE),
                    "{}: {path}",
                    source.integration
                );
                if opentide_ocsf::resolve(path.strip_prefix("ocsf.").unwrap_or(path)).is_err() {
                    outside_the_schema.push(path.as_str());
                }
            }
        }
        assert!(checked > 400, "{checked}");
        assert_eq!(outside_the_schema.len(), 57, "{outside_the_schema:#?}");
        assert!(
            outside_the_schema
                .iter()
                .any(|p| p.starts_with("ocsf.tmp_"))
        );
        assert!(outside_the_schema.contains(&"ocsf.src_endpoint.nat_ip"));
    }

    #[test]
    fn a_pipelines_path_is_spared_with_its_ancestors_and_what_lies_beneath_it() {
        // `tmp_org`, the ancestors of a pipeline path and what lies beneath one OCSF lacks are
        // spared; a sibling is not.
        assert!(ocsf("@ocsf.tmp_org:x").is_empty());
        assert!(ocsf("@ocsf.tmp_evidence_actor:x").is_empty());
        assert!(ocsf("@ocsf.tmp_evidence_actor.actor:x").is_empty());
        assert!(ocsf("@ocsf.src_endpoint.nat_ip:x").is_empty());
        assert_eq!(ocsf("@ocsf.tmp_org2:x").len(), 1);
        assert_eq!(ocsf("@ocsf.src_endpoint.nat_ipp:x").len(), 1);
        // Beneath a pipeline path that OCSF lacks, the schema has nothing to say (#4132 review).
        assert!(ocsf("@ocsf.tmp_org.child:x").is_empty());
        assert!(ocsf("@ocsf.tmp_hashes.value:x").is_empty());
        assert!(ocsf("@ocsf.dst_endpoint.nat_ip.x:x").is_empty());
        // Beneath a pipeline path that is a schema object, the schema still decides.
        assert_eq!(ocsf("@ocsf.src_endpoint.ipp:x").len(), 1);
        assert!(ocsf("@ocsf.tmp_evidence_actor.actor.usr:x").is_empty());
        // Datadog's own dashboards query `metadata.environment.*`, which OCSF 1.10 lacks.
        assert!(ocsf("@ocsf.metadata.environment.ide_flavor:cursor").is_empty());
        assert!(ocsf("@ocsf.metadata.environment:*").is_empty());
        assert_eq!(ocsf("@ocsf.metadata.environments:x").len(), 1);
        assert_eq!(ocsf("@ocsf.metadata.envronment.x:x").len(), 1);
    }

    // ---- Hover and completion --------------------------------------------------------------

    #[test]
    fn hover_names_an_ocsf_attribute() {
        let text = assist::hover("@ocsf.src_endpoint.ip:1.2.3.4", 10).expect("hover");
        assert!(
            text.starts_with("**@ocsf.src_endpoint.ip** (string (ip_t)): OCSF 1.10.0 attribute,"),
            "{text}"
        );
        let text = assist::hover("@ocsf.severity_id:4", 10).expect("hover");
        assert!(
            text.contains("`4` High") && text.contains("`99` Other"),
            "{text}"
        );
        assert!(text.contains("Its caption is `severity`."), "{text}");
        let text = assist::hover("@ocsf.unmapped.x:1", 10).expect("hover");
        assert!(text.contains("Free-form"), "{text}");
        let text = assist::hover("@ocsf.class_uid:3002", 10).expect("hover");
        assert!(text.contains("values."), "a long enum is counted: {text}");
        assert_eq!(assist::hover("@ocsf.nope.nope:1", 10), None);
    }

    #[test]
    fn hover_names_an_extension_attribute_and_class() {
        let text = assist::hover("@ocsf.reg_key.path:x", 10).expect("hover");
        assert!(
            text.starts_with("**@ocsf.reg_key.path** (string)"),
            "{text}"
        );
        let text = assist::hover("@ocsf.process.token_elevation_type_id:1", 10).expect("hover");
        assert!(
            text.contains("`2` Full") && text.contains("Its caption is `token_elevation_type`."),
            "{text}"
        );
        let source = "@ocsf.class_uid:201001";
        assert!(
            assist::hover(source, source.len() - 1)
                .is_some_and(|t| t.contains("(Registry Key Activity)"))
        );
        let items = labels("@ocsf.reg_key.", "@ocsf.reg_key.".len());
        assert_eq!(
            items,
            [
                "@ocsf.reg_key.is_system",
                "@ocsf.reg_key.modified_time",
                "@ocsf.reg_key.path",
                "@ocsf.reg_key.security_descriptor"
            ]
        );
    }

    #[test]
    fn hover_names_an_enum_value() {
        let source = "@ocsf.severity_id:4";
        let text = assist::hover(source, source.len() - 1).expect("hover");
        assert_eq!(
            text,
            "**4** (High): @ocsf.severity_id, a value of OCSF 1.10.0 `severity_id`."
        );
        let source = "@ocsf.class_uid:3002";
        assert!(
            assist::hover(source, source.len() - 1).is_some_and(|t| t.contains("(Authentication)"))
        );
        // Not a value of the enum, and not an enum attribute.
        assert_eq!(assist::hover("@ocsf.severity_id:8", 18), None);
        assert_eq!(assist::hover("@ocsf.time:4", 11), None);
        assert_eq!(assist::hover("@network.client.port:4", 21), None);
    }

    fn labels(source: &str, offset: usize) -> Vec<String> {
        assist::completions(source, offset)
            .into_iter()
            .map(|i| i.label)
            .collect()
    }

    #[test]
    fn completion_after_ocsf_dot_lists_the_event_attributes() {
        let items = labels("@ocsf.", 6);
        assert!(items.contains(&"@ocsf.src_endpoint".to_owned()));
        assert!(items.contains(&"@ocsf.class_uid".to_owned()));
        assert!(items.iter().all(|l| l.starts_with("@ocsf.")));
        assert!(!items.contains(&"@network.client.ip".to_owned()));
        let items = labels("@ocsf.src_endpoint.", "@ocsf.src_endpoint.".len());
        assert!(items.contains(&"@ocsf.src_endpoint.ip".to_owned()));
        assert!(!items.contains(&"@ocsf.class_uid".to_owned()));
        let items = labels("@ocsf.actor.user.na", "@ocsf.actor.user.na".len());
        assert!(items.contains(&"@ocsf.actor.user.name".to_owned()));
        assert!(
            labels("@ocsf.class_uid.", 16).is_empty(),
            "a plain value has no children"
        );
        assert!(labels("@ocsf.nope.", 11).is_empty());
        let kinds: Vec<_> = assist::completions("@ocsf.", 6)
            .into_iter()
            .filter(|i| i.label == "@ocsf.src_endpoint" || i.label == "@ocsf.time")
            .map(|i| (i.label, i.kind))
            .collect();
        assert!(kinds.contains(&("@ocsf.src_endpoint".to_owned(), "module".to_owned())));
        assert!(kinds.contains(&("@ocsf.time".to_owned(), "property".to_owned())));
    }

    #[test]
    fn completion_of_the_bare_namespace_and_the_general_list() {
        assert_eq!(labels("@ocsf", 5), ["@ocsf"]);
        let items = labels("@net", 4);
        assert!(items.contains(&"@network.client.ip".to_owned()));
    }

    #[test]
    fn completion_after_an_enum_attribute_lists_its_values() {
        let source = "@ocsf.severity_id:";
        let items = assist::completions(source, source.len());
        let labels: Vec<_> = items.iter().map(|i| i.label.as_str()).collect();
        assert_eq!(labels, ["0", "1", "2", "3", "4", "5", "6", "99"]);
        assert_eq!(items[4].detail.as_deref(), Some("High"));
        let source = "@ocsf.severity_id:(4 OR ";
        assert!(
            assist::completions(source, source.len())
                .iter()
                .all(|i| i.label != "99"),
            "inside a group is not read"
        );
        let source = "@ocsf.class_name:";
        let items = labels_of(source);
        assert!(items.contains(&"Authentication".to_owned()));
        assert!(items.contains(&"\"File System Activity\"".to_owned()));
        // A partial value, and a later clause.
        assert!(labels_of("@ocsf.activity_id:1").contains(&"1".to_owned()));
        assert!(labels_of("@ocsf.time:").is_empty());
        assert!(labels_of("@ocsf.nope:").is_empty());
        assert!(
            labels_of("@network.client.port:")
                .iter()
                .all(|l| !l.starts_with('"'))
        );
    }

    fn labels_of(source: &str) -> Vec<String> {
        labels(source, source.len())
    }
}
