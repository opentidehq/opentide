//! A Microsoft Defender block against what its query returns (#1885).
//!
//! Every column the block names is a column of the query's output: the
//! `entities` fields, the action columns, the `alert.custom_details` values
//! and the `{{Column}}` placeholders of `alert.title` and
//! `alert.description`. The KQL engine infers the output offline
//! ([`opentide_kql::output`]); when it cannot, nothing is reported.
//!
//! - `microsoft_defender_column_not_in_output` (error), on the field: a
//!   column the output does not have, with the output column it most likely
//!   means. When the output is a table's documented columns (no `project`),
//!   which the table may outgrow, only a near miss of one is reported, as
//!   `kql_unknown_column` reports one.
//! - `microsoft_defender_required_columns` (error), on the query's last
//!   operator: a complete output lacks a column a custom detection needs for
//!   the Defender XDR tables the query names (the table `validate query
//!   --live` checks a run's columns against, opentide-schema's
//!   `required_columns`). Offline, only when the query names one of those
//!   tables: without one the table family, and so the columns, are unknown.
//! - `microsoft_defender_column_type` (warning), on the field: an entity
//!   field or action column mapped from an output column whose type the
//!   engine knows is `dynamic`, `datetime`, `bool` or `timespan`, none of
//!   which holds an identifier, a name or an address.
//! - `microsoft_defender_unprojected_output` (note), on the query's last
//!   operator: the output has columns nothing in the block uses, from which
//!   Defender derives entity mappings of its own. Its suggestion is the
//!   `| project` to append after that operator (none after a `render`, or in
//!   a single-quoted YAML scalar it would need escaping in).
//!
//! Column names compare as KQL's do: case-sensitively.
//!
//! The findings go with the block's query ([`crate::tide::attach_to_queries`]):
//! `opentide validate`'s and `lint`'s `queries` check and the editor report
//! them, and a placeholder query carries none.

use opentide_core::tree::{Node, Value};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, codes, suggest};
use opentide_kql::Dialect;
use opentide_kql::output::Output;
use opentide_schema::objects::platform::microsoft_defender::required_columns::{
    defender_xdr_tables_in_query, missing_required_column_groups, required_column_groups,
};
use opentide_schema::objects::platform::microsoft_defender::{
    DEVICE_GROUPS, ISOLATION_TYPE, action, entity_kind,
};

use crate::tide::yaml_scalar::{mapping_keys, scalar_at};
use crate::tide::{InjectedQuery, ScalarPlace, ScalarStyle};

/// The block's key.
pub(crate) const PLATFORM: &str = "microsoft_defender";

/// The block's query.
pub(crate) const QUERY: [&str; 3] = ["configurations", PLATFORM, "query"];

/// How many unused columns a message names before "and N more".
const NAMED: usize = 5;

/// The types `microsoft_defender_column_type` reports: none holds an
/// identifier, a name or an address. A number may (`ApplicationId`).
const NOT_AN_ENTITY: [&str; 5] = ["dynamic", "datetime", "bool", "boolean", "timespan"];

/// A column the block names.
#[derive(Debug)]
struct Named {
    /// The column, as written (trimmed).
    column: String,
    /// Where its name is in the source.
    span: ByteSpan,
    /// The field that names it, list items by index.
    field_path: Vec<String>,
    /// The field, as a message names it (`entities.hosts[0].device_id`).
    label: String,
    /// Whether the source text at `span` is the column's name as written,
    /// so a suggestion can replace it (no escape or line break inside).
    replaceable: bool,
    /// An entity field or an action column, which holds text: a custom
    /// detail or a placeholder shows any type.
    textual: bool,
    /// The scalar's text, and the name's bytes in it: what a fix's edit
    /// must read back as (#3125).
    value: String,
    local: (usize, usize),
    /// The style of the scalar that names it.
    style: ScalarStyle,
    /// Whether the name starts the scalar.
    at_start: bool,
    /// Where its scalar is, which a fix re-reads.
    place: Option<ScalarPlace>,
}

impl Named {
    /// `meant` as the quick fix writes it over the name: for the name's
    /// scalar, and only when the edited file reads back with `meant` in
    /// the name's place ([`crate::tide::yaml_fix`]).
    fn fix(&self, source: &str, meant: &str) -> Option<String> {
        let (start, end) = self.local;
        let expected = format!(
            "{}{meant}{}",
            self.value.get(..start)?,
            self.value.get(end..)?
        );
        let place = self.place?;
        crate::tide::yaml_fix(
            source,
            (self.style, Some(place)),
            self.span,
            (meant, &expected),
            self.at_start,
            &mut crate::tide::ReadBack::of(place),
        )
    }
}

/// The findings of the Defender block of `configurations` against its query.
pub(crate) fn output_findings(
    source: &str,
    configurations: Node<'_>,
    query: &InjectedQuery,
) -> Vec<Diagnostic> {
    let Some(block) = configurations.get(PLATFORM) else {
        return Vec::new();
    };
    let Some(output) = opentide_kql::output::output(&query.inner, Dialect::Defender) else {
        return Vec::new();
    };
    let lines = LineIndex::new(source);
    let named = named_columns(source, block);
    let mut out = Vec::new();
    // Each column the output lacks, with the one it most likely means.
    let mut missing: Vec<(&str, Option<&str>)> = Vec::new();
    for name in &named {
        if let Some(column) = output.column(&name.column) {
            if let Some(type_name) = column
                .type_name
                .as_deref()
                .filter(|t| NOT_AN_ENTITY.contains(t))
                && name.textual
            {
                out.push(
                    Diagnostic::warning(
                        codes::MICROSOFT_DEFENDER_COLUMN_TYPE,
                        format!(
                            "{} maps '{}', a {type_name} column, which holds no identifier, \
                             name or address: map the column that does, or extract it as text \
                             in the query (tostring(...))",
                            name.label, name.column
                        ),
                        lines.range(name.span),
                    )
                    .with_field_path(name.field_path.clone()),
                );
            }
            continue;
        }
        let candidates = output.columns.iter().map(|c| c.name.as_str());
        let meant = suggest::closest(&name.column, candidates).filter(|m| *m != name.column);
        // A table's documented columns: only a near miss is certainly wrong.
        if !output.complete && meant.is_none() {
            continue;
        }
        missing.push((&name.column, meant));
        let mut message = format!(
            "{} names the unknown column '{}': the query's output has no such column",
            name.label, name.column
        );
        if let Some(meant) = meant {
            message.push_str(&format!("; did you mean '{meant}'?"));
        }
        let mut diagnostic = Diagnostic::error(
            codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT,
            message,
            lines.range(name.span),
        )
        .with_field_path(name.field_path.clone());
        if let Some(written) = meant
            .filter(|_| name.replaceable)
            .and_then(|meant| name.fix(source, meant))
        {
            diagnostic = diagnostic.with_suggestion(written);
        }
        out.push(diagnostic);
    }
    let at = lines.range(crate::tide::remap_span(query, output.last_operator));
    let returned: Vec<&str> = output.columns.iter().map(|c| c.name.as_str()).collect();
    // The family of the tables the query reads, which the required columns
    // follow; unknown (no Defender XDR table named), nothing is required
    // offline. `validate query --live` checks what the tenant returns.
    let family_known = !defender_xdr_tables_in_query(&query.inner).is_empty();
    let required = missing_required_column_groups(&query.inner, &returned);
    if family_known && output.complete && !required.is_empty() {
        out.push(
            Diagnostic::error(
                codes::MICROSOFT_DEFENDER_REQUIRED_COLUMNS,
                format!(
                    "the query's output lacks a column a custom detection needs: {}",
                    required.join("; ")
                ),
                at,
            )
            .with_field_path(QUERY.iter().map(ToString::to_string).collect()),
        );
    }
    let found = Found {
        named: &named,
        missing: &missing,
        family_known,
    };
    if let Some(diagnostic) = unprojected(source, query, &output, &found, at) {
        out.push(diagnostic);
    }
    out
}

/// What the block's columns came to, for the `| project` suggestion.
struct Found<'f> {
    named: &'f [Named],
    /// Each column the output lacks, with the one it most likely means.
    missing: &'f [(&'f str, Option<&'f str>)],
    /// Whether the query names a Defender XDR table, so its required
    /// columns are known.
    family_known: bool,
}

/// The `| project` clause as the quick fix appends it after the query's
/// last operator `last` (opentide-lsp's `suggestion_edit` inserts
/// ` {written}` at the end of the finding, which is `last` placed in the
/// file): written for the query's scalar, and kept only when the edited
/// file reads back as the query with ` {project}` in that place (#3125).
fn appended(source: &str, query: &InjectedQuery, last: ByteSpan, project: &str) -> Option<String> {
    let written = crate::tide::host_suggestion(query.style, project, false)?;
    let at = crate::tide::remap_span(query, last).end;
    let end = last.end;
    let expected = format!(
        "{} {project}{}",
        query.inner.get(..end)?,
        query.inner.get(end..)?
    );
    let place = query.place?;
    crate::tide::reads_back(
        source,
        (place, ByteSpan::new(at, at)),
        &format!(" {written}"),
        &expected,
        &mut crate::tide::ReadBack::of(place),
    )
    .then_some(written)
}

/// `microsoft_defender_unprojected_output` when the output has columns no
/// field of the block and no required column uses, with the `| project` of
/// the ones that are.
fn unprojected(
    source: &str,
    query: &InjectedQuery,
    output: &Output,
    found: &Found<'_>,
    at: opentide_core::Range,
) -> Option<Diagnostic> {
    let named = found.named;
    let groups = required_column_groups(&query.inner);
    let used = |column: &str| {
        named.iter().any(|n| n.column == column)
            || found
                .missing
                .iter()
                .any(|(_, meant)| *meant == Some(column))
            || groups.iter().any(|group| group.contains(&column))
    };
    let unused: Vec<&str> = output
        .columns
        .iter()
        .map(|c| c.name.as_str())
        .filter(|c| !used(c))
        .collect();
    if unused.is_empty() {
        return None;
    }
    let mut shown = unused
        .iter()
        .take(NAMED)
        .copied()
        .collect::<Vec<_>>()
        .join(", ");
    if unused.len() > NAMED {
        shown.push_str(&format!(" and {} more", unused.len() - NAMED));
    }
    let lead = if output.complete {
        format!(
            "the query returns {} column{} nothing in the block uses ({shown})",
            unused.len(),
            if unused.len() == 1 { "" } else { "s" }
        )
    } else {
        format!(
            "the query ends without a project, so it returns every column of its tables, \
             {} of which nothing in the block uses ({shown})",
            unused.len()
        )
    };
    let mut diagnostic = Diagnostic::information(
        codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT,
        format!(
            "{lead}: Defender derives entity mappings from result columns, beyond the ones the \
             block declares; project the columns the rule uses"
        ),
        at,
    )
    .with_field_path(QUERY.iter().map(ToString::to_string).collect());
    // After a `render`, a project would change what is drawn, not what the
    // rule returns: no edit is offered there.
    let ends_in_render = query
        .inner
        .get(output.last_operator.start..output.last_operator.end)
        .is_some_and(|op| op.trim_start().starts_with("render"));
    if !ends_in_render
        && let Some(project) = project_clause(output, found, &groups)
        && let Some(written) = appended(source, query, output.last_operator, &project)
    {
        diagnostic = diagnostic.with_suggestion(written);
    }
    Some(diagnostic)
}

/// `| project` of the required columns (of each group, the first the
/// output has; when the output is a table's documented columns and has none
/// of a one-column group, that column, which the table has undocumented),
/// then the columns the block names, a misspelt one as the column it most
/// likely means, each once; `None` when there is none, or a name cannot be
/// written as a KQL column name.
fn project_clause(
    output: &Output,
    found: &Found<'_>,
    groups: &[Vec<&'static str>],
) -> Option<String> {
    let mut columns: Vec<&str> = Vec::new();
    for group in groups {
        match group.iter().find(|c| output.column(c).is_some()) {
            Some(column) => columns.push(column),
            None if found.family_known && !output.complete && group.len() == 1 => {
                columns.extend(group.first().copied());
            }
            None => {}
        }
    }
    for name in found.named {
        match found
            .missing
            .iter()
            .find(|(column, _)| *column == name.column)
        {
            // The column it most likely means, which the output has.
            Some((_, Some(meant))) => columns.push(meant),
            // A column the output lacks would be an unknown column of the
            // project.
            Some((_, None)) => {}
            None if output.lacks(&name.column) => {}
            None => columns.push(&name.column),
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut written = Vec::new();
    for column in columns {
        if seen.insert(column) {
            written.push(kql_name(column)?);
        }
    }
    (!written.is_empty()).then(|| format!("| project {}", written.join(", ")))
}

/// `name` as a KQL column name: bare when it is an identifier, else
/// `['name']`; `None` when it holds a quote, a backslash or a control
/// character, which a bracketed name would need escaped.
fn kql_name(name: &str) -> Option<String> {
    let identifier = name
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if identifier {
        return Some(name.to_owned());
    }
    if name.is_empty()
        || name
            .chars()
            .any(|c| matches!(c, '\'' | '\\') || c.is_control())
    {
        return None;
    }
    Some(format!("['{name}']"))
}

/// Every column the block names, in source order.
fn named_columns(source: &str, block: Node<'_>) -> Vec<Named> {
    let mut out = Vec::new();
    for key in mapping_keys(source) {
        let Some(at) = key.scalar else {
            continue;
        };
        let path: Vec<&str> = key.path.iter().map(String::as_str).collect();
        let ["configurations", PLATFORM, rest @ ..] = path.as_slice() else {
            continue;
        };
        let Some(value) = node_at(block, rest) else {
            continue;
        };
        let Value::Str(text) = value.value() else {
            continue;
        };
        let Some(scalar) = scalar_at(source, at, key.column) else {
            continue;
        };
        if scalar.text() != text {
            continue;
        }
        let field_path = key.path.clone();
        let before = out.len();
        match rest {
            ["entities", kind, index, field]
                if is_index(index)
                    && entity_kind(kind).is_some_and(|k| k.graph_field(field).is_some()) =>
            {
                let label = format!("entities.{kind}[{index}].{field}");
                out.extend(whole(&scalar, field_path, label, true));
            }
            ["actions", name, index, field]
                if is_index(index)
                    && !matches!(*field, ISOLATION_TYPE | DEVICE_GROUPS)
                    && action(name).is_some_and(|a| a.graph_field(field).is_some()) =>
            {
                let label = format!("actions.{name}[{index}].{field}");
                out.extend(whole(&scalar, field_path, label, true));
            }
            ["alert", "custom_details", detail] => {
                let label = format!("custom detail '{detail}'");
                out.extend(whole(&scalar, field_path, label, false));
            }
            ["alert", field @ ("title" | "description")] => {
                out.extend(placeholders(&scalar, &field_path, field));
            }
            _ => {}
        }
        let style = source
            .get(at..)
            .and_then(|tail| tail.chars().next())
            .map_or(ScalarStyle::Plain, ScalarStyle::of);
        for name in out.get_mut(before..).unwrap_or_default() {
            name.style = style;
            name.at_start = name.span.start == at;
            name.place = Some(ScalarPlace {
                start: at,
                end: scalar.end(),
                indent: key.column,
            });
        }
    }
    out
}

/// The node at `path` under `block`, list items by index.
fn node_at<'n>(block: Node<'n>, path: &[&str]) -> Option<Node<'n>> {
    let mut node = block;
    for step in path {
        node = match node.value() {
            Value::Seq(items) => items.get(step.parse::<usize>().ok()?)?,
            _ => node.get(step)?,
        };
    }
    Some(node)
}

fn is_index(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit())
}

/// The column a whole scalar names: its text, trimmed; none when blank
/// (`microsoft_defender_column`, the block's own check).
fn whole(
    scalar: &crate::tide::yaml_scalar::Scalar,
    field_path: Vec<String>,
    label: String,
    textual: bool,
) -> Option<Named> {
    let text = scalar.text();
    let start = text.len() - text.trim_start().len();
    let end = text.trim_end().len();
    if start >= end {
        return None;
    }
    named(scalar, start, end, field_path, label, textual)
}

/// The `{{Column}}` placeholders of an alert's `field`.
fn placeholders(
    scalar: &crate::tide::yaml_scalar::Scalar,
    field_path: &[String],
    field: &str,
) -> Vec<Named> {
    let text = scalar.text();
    let mut out = Vec::new();
    let mut rest = text;
    while let Some((_, opened)) = rest.split_once("{{") {
        let inner_start = text.len() - opened.len();
        let Some((inner, after)) = opened.split_once("}}") else {
            break;
        };
        rest = after;
        let column = inner.trim();
        let start = inner_start + (inner.len() - inner.trim_start().len());
        let end = start + column.len();
        if column.is_empty() || column.contains(['{', '}']) {
            continue;
        }
        let label = format!("alert.{field}'s placeholder {{{{{column}}}}}");
        out.extend(named(scalar, start, end, field_path.to_vec(), label, false));
    }
    out
}

/// The column `scalar.text[start..end]` names, placed through the scalar's
/// map onto the source.
fn named(
    scalar: &crate::tide::yaml_scalar::Scalar,
    start: usize,
    end: usize,
    field_path: Vec<String>,
    label: String,
    textual: bool,
) -> Option<Named> {
    let first = *scalar.map().get(start)?;
    let after = scalar.host_end(end.checked_sub(1)?)?;
    let span = ByteSpan::new(first, after);
    // Each byte of the name is the source byte after the one before.
    let replaceable = scalar
        .map()
        .get(start..end)?
        .windows(2)
        .all(|pair| pair[1] == pair[0] + 1);
    Some(Named {
        column: scalar.text().get(start..end)?.to_owned(),
        span,
        field_path,
        label,
        replaceable,
        textual,
        value: scalar.text().to_owned(),
        local: (start, end),
        // `named_columns` sets where the scalar is.
        style: ScalarStyle::Plain,
        at_start: false,
        place: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn findings(yaml: &str) -> Vec<Diagnostic> {
        crate::tide::analyze_queries(yaml, &[])
            .into_iter()
            .flat_map(|q| q.diagnostics)
            .filter(|d| d.code.starts_with("microsoft_defender_"))
            .collect()
    }

    fn rule(query: &str, block: &str) -> String {
        let query: String = query.lines().flat_map(|l| ["      ", l, "\n"]).collect();
        format!("name: Rule\nconfigurations:\n  microsoft_defender:\n    query: |\n{query}{block}")
    }

    fn codes_of(found: &[Diagnostic]) -> Vec<&str> {
        found.iter().map(|d| d.code.as_str()).collect()
    }

    fn covered<'s>(yaml: &'s str, d: &Diagnostic) -> &'s str {
        let lines = LineIndex::new(yaml);
        yaml.get(lines.offset(d.range.start)..lines.offset(d.range.end))
            .unwrap()
    }

    const PROJECTED: &str = "DeviceEvents\n| where ActionType == 'x'\n\
         | project Timestamp, ReportId, DeviceId, InitiatingProcessAccountUpn";

    #[test]
    fn the_issue_s_clean_case_is_clean() {
        let yaml = rule(
            PROJECTED,
            "    entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n",
        );
        assert_eq!(findings(&yaml), []);
    }

    #[test]
    fn an_entity_column_the_final_project_drops_is_not_in_the_output() {
        let yaml = rule(
            PROJECTED,
            "    entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n      \
             files:\n        - name: FileName\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT]
        );
        let d = &found[0];
        assert_eq!(covered(&yaml, d), "FileName");
        assert_eq!(
            d.field_path.as_deref().unwrap(),
            [
                "configurations",
                "microsoft_defender",
                "entities",
                "files",
                "0",
                "name"
            ]
        );
        assert!(
            d.message.contains("entities.files[0].name"),
            "{}",
            d.message
        );
    }

    #[test]
    fn a_misspelt_column_is_reported_with_its_suggestion() {
        let yaml = rule(
            PROJECTED,
            "    entities:\n      hosts:\n        - device_id: DevicId\n      \
             accounts:\n        - upn: InitiatingProcessAccountUpn\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT]
        );
        assert_eq!(found[0].suggestion.as_deref(), Some("DeviceId"));
        assert_eq!(covered(&yaml, &found[0]), "DevicId");
    }

    #[test]
    fn without_a_project_only_a_near_miss_of_a_documented_column_is_reported() {
        let yaml = rule(
            "DeviceEvents | where ActionType == 'x'",
            "    entities:\n      hosts:\n        - device_id: DevicId\n        \
             - name: SomeColumnTheReferenceDoesNotList\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [
                codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT,
                codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT
            ]
        );
        assert_eq!(found[0].suggestion.as_deref(), Some("DeviceId"));
    }

    #[test]
    fn a_custom_detail_naming_a_missing_column() {
        let yaml = rule(
            PROJECTED,
            "    alert:\n      custom_details:\n        Who: \"InitiatingProcessAccountUpn\"\n        \
             Where: FolderPath\n    entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT]
        );
        assert_eq!(covered(&yaml, &found[0]), "FolderPath");
        assert!(found[0].message.contains("custom detail 'Where'"));
    }

    #[test]
    fn an_alert_placeholder_naming_a_missing_column() {
        let yaml = rule(
            PROJECTED,
            "    alert:\n      title: \"Odd event on {{ DeviceId }} by {{AccountUpn}}\"\n      \
             description: |\n        Seen {{Timestamp}}.\n    entities:\n      accounts:\n        \
             - upn: InitiatingProcessAccountUpn\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT]
        );
        assert_eq!(covered(&yaml, &found[0]), "AccountUpn");
        assert_eq!(
            found[0]
                .field_path
                .as_deref()
                .unwrap()
                .last()
                .map(String::as_str),
            Some("title")
        );
    }

    #[test]
    fn an_action_column_missing_from_the_output() {
        let yaml = rule(
            PROJECTED,
            "    entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n    \
             actions:\n      isolate_devices:\n        - device_id: DeviceId\n          \
             isolation_type: full\n      block_files:\n        - sha1: SHA1\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT]
        );
        assert_eq!(covered(&yaml, &found[0]), "SHA1");
    }

    #[test]
    fn column_names_compare_with_their_case() {
        let yaml = rule(
            PROJECTED,
            "    entities:\n      hosts:\n        - device_id: deviceid\n      \
             accounts:\n        - upn: InitiatingProcessAccountUpn\n",
        );
        let found = findings(&yaml);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].suggestion.as_deref(), Some("DeviceId"));
    }

    #[test]
    fn an_output_without_the_required_columns() {
        let yaml = rule(
            "DeviceEvents | project Timestamp, InitiatingProcessAccountUpn",
            "    entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_REQUIRED_COLUMNS]
        );
        assert!(
            found[0].message.contains("DeviceId; ReportId"),
            "{}",
            found[0].message
        );
        assert_eq!(
            covered(&yaml, &found[0]),
            "project Timestamp, InitiatingProcessAccountUpn"
        );
    }

    #[test]
    fn a_query_without_a_project_warns_and_suggests_one() {
        let yaml = rule(
            "DeviceEvents\n| where ActionType == 'x' // keep",
            "    entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n    \
             alert:\n      custom_details:\n        File: FileName\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT]
        );
        let d = &found[0];
        assert_eq!(d.severity, opentide_core::Severity::Information);
        assert_eq!(covered(&yaml, d), "where ActionType == 'x'");
        assert_eq!(
            d.suggestion.as_deref(),
            Some("| project Timestamp, DeviceId, ReportId, InitiatingProcessAccountUpn, FileName")
        );
        assert!(d.message.contains("without a project"), "{}", d.message);
    }

    #[test]
    fn a_project_with_an_unused_column_warns() {
        let yaml = rule(
            "DeviceEvents | project Timestamp, ReportId, DeviceId, FolderPath",
            "    entities:\n      hosts:\n        - device_id: DeviceId\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT]
        );
        assert!(
            found[0].message.contains("1 column nothing"),
            "{}",
            found[0].message
        );
        assert!(found[0].message.contains("FolderPath"));
    }

    #[test]
    fn nothing_when_the_output_cannot_be_inferred() {
        for query in [
            "MyTable_CL | project A, B",
            "DeviceEvents | evaluate bag_unpack(AdditionalFields)",
            "MyFunction() | where x == 1",
            "DeviceEvents | project MyFunction(DeviceName)",
            "union DeviceEvents, Unknown_CL",
            "DeviceEvents | project",
        ] {
            let yaml = rule(
                query,
                "    entities:\n      hosts:\n        - device_id: Nope\n    alert:\n      \
                 title: \"{{Nada}}\"\n",
            );
            assert_eq!(findings(&yaml), [], "{query}");
        }
    }

    #[test]
    fn a_placeholder_query_carries_nothing() {
        let yaml = "name: Rule\nconfigurations:\n  microsoft_defender:\n    \
                    # opentide:placeholder\n    query: ...\n    entities:\n      hosts:\n        \
                    - device_id: Nope\n";
        assert_eq!(findings(yaml), []);
    }

    #[test]
    fn an_entity_mapped_from_a_column_that_is_not_text_warns() {
        let yaml = rule(
            "DeviceEvents | extend Seen = Timestamp \
             | project Timestamp, ReportId, DeviceId, Seen, AdditionalFields",
            "    entities:\n      hosts:\n        - device_id: DeviceId\n          name: Seen\n    \
             alert:\n      title: \"{{Seen}}\"\n      custom_details:\n        Extra: AdditionalFields\n",
        );
        let found = findings(&yaml);
        assert_eq!(codes_of(&found), [codes::MICROSOFT_DEFENDER_COLUMN_TYPE]);
        assert_eq!(found[0].severity, opentide_core::Severity::Warning);
        assert_eq!(covered(&yaml, &found[0]), "Seen");
        assert!(
            found[0].message.contains("datetime"),
            "{}",
            found[0].message
        );
    }

    /// `yaml` with the unprojected finding's suggestion appended after the
    /// query's last operator, as the editor's quick fix does.
    fn with_project(yaml: &str) -> String {
        let found = findings(yaml);
        let d = found
            .iter()
            .find(|d| d.code == codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT)
            .unwrap_or_else(|| panic!("{found:?}"));
        let suggestion = d.suggestion.clone().unwrap_or_else(|| panic!("{d:?}"));
        let at = LineIndex::new(yaml).offset(d.range.end);
        format!(
            "{} {suggestion}{}",
            yaml.get(..at).unwrap(),
            yaml.get(at..).unwrap()
        )
    }

    #[test]
    fn applying_the_project_leaves_the_rule_clean() {
        // #1885 review: the suggestion skipped a required column the
        // documented columns lacked, and turned a passing rule red.
        for (query, block) in [
            (
                "EmailAttachmentInfo | where FileType == \"html\"",
                "    entities:\n      mailboxes:\n        - primary_address: RecipientEmailAddress\n",
            ),
            (
                "DeviceEvents\n| where ActionType == 'x' // keep",
                "    entities:\n      accounts:\n        - upn: InitiatingProcessAccountUpn\n    \
                 alert:\n      title: \"On {{DeviceName}}\"\n",
            ),
            (
                "DeviceNetworkInfo | where NetworkAdapterStatus == \"Up\"",
                "    entities:\n      hosts:\n        - device_id: DeviceId\n",
            ),
        ] {
            let fixed = with_project(&rule(query, block));
            assert_eq!(findings(&fixed), [], "{fixed}");
        }
    }

    #[test]
    fn the_project_names_a_misspelt_column_as_the_one_it_means() {
        let yaml = rule(
            "DeviceEvents | where ActionType == 'x'",
            "    entities:\n      hosts:\n        - device_id: DevicId\n",
        );
        let found = findings(&yaml);
        let project = found
            .iter()
            .find_map(|d| d.suggestion.as_deref().filter(|s| s.starts_with('|')))
            .unwrap_or_else(|| panic!("{found:?}"));
        assert_eq!(project, "| project Timestamp, DeviceId, ReportId");
    }

    #[test]
    fn no_project_is_offered_after_a_render_and_quotes_are_doubled_in_single_quotes() {
        let yaml = rule(
            "DeviceEvents | where ActionType == 'x' | render table",
            "    entities:\n      hosts:\n        - device_id: DeviceId\n",
        );
        let found = findings(&yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT]
        );
        assert_eq!(found[0].suggestion, None);
        // A bracketed name in a single-quoted YAML scalar: its `'` doubled
        // (#3125), where the fix used to be dropped.
        let yaml = "name: Rule\nconfigurations:\n  microsoft_defender:\n    \
                    query: 'DeviceEvents | where ActionType == \"x\"'\n    entities:\n      \
                    hosts:\n        - name: Analyst Tag\n";
        let found = findings(yaml);
        assert_eq!(
            codes_of(&found),
            [codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT]
        );
        let written = found[0].suggestion.as_deref().unwrap_or_default();
        assert!(written.ends_with("[''Analyst Tag'']"), "{found:?}");
        let at = LineIndex::new(yaml).offset(found[0].range.end);
        let edited = applied(yaml, (at, at), &format!(" {written}"));
        assert!(
            loaded_query(&edited).is_some_and(|q| q.ends_with(" ['Analyst Tag']")),
            "{edited}"
        );
    }

    #[test]
    fn no_required_columns_without_a_defender_xdr_table() {
        let yaml = rule(
            "datatable(Account: string) ['a'] | project Account",
            "    entities:\n      accounts:\n        - name: Account\n",
        );
        assert_eq!(findings(&yaml), []);
    }

    #[test]
    fn a_numeric_id_is_an_entity_column() {
        let yaml = rule(
            "CloudAppEvents | project Timestamp, ReportId, ApplicationId, AccountObjectId",
            "    entities:\n      cloud_applications:\n        - app_id: ApplicationId\n      \
             accounts:\n        - aad_user_id: AccountObjectId\n",
        );
        assert_eq!(findings(&yaml), []);
    }

    #[test]
    fn a_project_keep_of_the_issue_s_columns_is_clean() {
        // #1885 review: project-keep only removed columns, so a kept one the
        // reference lacks was reported missing.
        let yaml = rule(
            "DeviceNetworkInfo | where NetworkAdapterStatus == \"Up\" \
             | project-keep Timestamp, ReportId, DeviceId, IPAddresses",
            "    entities:\n      hosts:\n        - device_id: DeviceId\n    \
             alert:\n      custom_details:\n        Addresses: IPAddresses\n",
        );
        assert_eq!(findings(&yaml), []);
    }

    #[test]
    fn applying_the_project_to_a_table_outside_the_families_leaves_it_clean() {
        // BehaviorEntities is not among the Defender XDR tables the
        // required columns know: nothing is required offline, and the
        // project names no Log Analytics column.
        let yaml = rule(
            "BehaviorEntities | where EntityType == \"User\"",
            "    entities:\n      accounts:\n        - upn: AccountUpn\n",
        );
        let found = findings(&yaml);
        let project = found
            .iter()
            .find_map(|d| d.suggestion.as_deref())
            .unwrap_or_else(|| panic!("{found:?}"));
        assert!(!project.contains("TimeGenerated"), "{project}");
        let fixed = with_project(&yaml);
        assert_eq!(findings(&fixed), [], "{fixed}");
    }

    #[test]
    fn an_arg_max_star_by_a_key_is_only_as_sure_as_its_table() {
        // Whether `*` repeats the `by` key (`DeviceId1`) is not something
        // to fail a rule on: from a table, the output is its documented
        // columns, so nothing beyond a near miss is reported.
        let yaml = rule(
            "DeviceProcessEvents | summarize arg_max(Timestamp, *) by DeviceId",
            "    entities:\n      hosts:\n        - device_id: DeviceId1\n      \
             accounts:\n        - upn: AccountUpn\n",
        );
        let found = findings(&yaml);
        assert!(
            !found
                .iter()
                .any(|d| matches!(d.code.as_str(), codes::MICROSOFT_DEFENDER_REQUIRED_COLUMNS)),
            "{found:?}"
        );
    }

    #[test]
    fn no_message_names_a_log_analytics_column() {
        for query in [
            "DeviceNetworkInfo | where NetworkAdapterStatus == \"Up\"",
            "EmailAttachmentInfo | where FileType == \"html\"",
            "IdentityLogonEvents | where ActionType == \"LogonFailed\"",
        ] {
            let yaml = rule(
                query,
                "    entities:\n      accounts:\n        - upn: AccountUpn\n",
            );
            for d in findings(&yaml) {
                let text = format!("{} {:?}", d.message, d.suggestion);
                for column in [
                    "TimeGenerated",
                    "TenantId",
                    "SourceSystem",
                    "_BilledSize",
                    "_IsBillable",
                ] {
                    assert!(!text.contains(column), "{query}: {text}");
                }
            }
        }
    }

    #[test]
    fn a_name_that_is_not_an_identifier_is_bracketed_or_left_out() {
        assert_eq!(kql_name("DeviceId").as_deref(), Some("DeviceId"));
        assert_eq!(kql_name("a b").as_deref(), Some("['a b']"));
        assert_eq!(kql_name("it's"), None);
        assert_eq!(kql_name(""), None);
    }

    /// #1946: placeholders among multi-byte text keep their source spans.
    #[test]
    fn placeholders_among_multi_byte_text() {
        let source = "t: é {{ Compté😀 }} 😀 {{}} {{a{b}} {{ X }}";
        let scalar = crate::tide::yaml_scalar::scalar_at(source, 3, 0).unwrap();
        let found = placeholders(&scalar, &["t".into()], "title");
        let columns: Vec<_> = found.iter().map(|n| n.column.as_str()).collect();
        assert_eq!(columns, ["Compté😀", "X"]);
        assert_eq!(
            source.get(found[0].span.start..found[0].span.end),
            Some("Compté😀")
        );
        assert_eq!(found[0].label, "alert.title's placeholder {{Compté😀}}");
    }

    /// A name that is its whole scalar starts it; a placeholder after other
    /// text does not (`at_start` is what keeps a fix from writing an
    /// indicator at a scalar's start).
    #[test]
    fn a_name_starts_its_scalar_only_when_nothing_comes_before_it() {
        let source = "configurations:\n  microsoft_defender:\n    alert:\n      \
                      title: see {{ Col }}\n      custom_details:\n        d: Col\n";
        let root = crate::tide::yaml::parse(source).unwrap();
        let block = root
            .node()
            .get("configurations")
            .and_then(|configurations| configurations.get(PLATFORM))
            .unwrap();
        let named = named_columns(source, block);
        let starts: Vec<_> = named
            .iter()
            .map(|name| (name.label.as_str(), name.at_start))
            .collect();
        assert_eq!(
            starts,
            [
                ("alert.title's placeholder {{Col}}", false),
                ("custom detail 'd'", true)
            ]
        );
    }

    /// The labels `named_columns` finds in the `entities` of a block.
    fn entity_labels(entities: &str) -> Vec<String> {
        let source = format!("configurations:\n  microsoft_defender:\n    entities:\n{entities}");
        let root = crate::tide::yaml::parse(&source).unwrap();
        let block = root
            .node()
            .get("configurations")
            .and_then(|configurations| configurations.get(PLATFORM))
            .unwrap();
        named_columns(&source, block)
            .into_iter()
            .map(|name| name.label)
            .collect()
    }

    /// An entity column is named only at `entities.<kind>[<index>].<field>`
    /// with a kind and a field Graph has: a key where an index goes, an
    /// unknown kind and an unknown field each name nothing.
    #[test]
    fn an_entity_column_is_named_only_on_a_kind_index_and_field_graph_has() {
        assert_eq!(
            entity_labels("      hosts:\n        - device_id: Col\n"),
            ["entities.hosts[0].device_id"]
        );
        // A key where the index goes.
        assert_eq!(
            entity_labels("      hosts:\n        first:\n          device_id: Col\n"),
            Vec::<String>::new()
        );
        // A kind Graph has none of, at an index.
        assert_eq!(
            entity_labels("      gadgets:\n        - device_id: Col\n"),
            Vec::<String>::new()
        );
        // A field the kind has none of, at an index.
        assert_eq!(
            entity_labels("      hosts:\n        - no_such_field: Col\n"),
            Vec::<String>::new()
        );
    }

    /// `yaml` with `text` written over bytes `start..end`, as the editor
    /// applies a fix.
    fn applied(yaml: &str, (start, end): (usize, usize), text: &str) -> String {
        let mut edited = yaml.to_owned();
        edited.replace_range(start..end, text);
        edited
    }

    /// The query of `yaml` as deploy's loader reads it.
    fn loaded_query(yaml: &str) -> Option<String> {
        let root = crate::tide::yaml::parse(yaml)?;
        let query = root
            .node()
            .get("configurations")?
            .get(PLATFORM)?
            .get("query")?;
        query.as_str().map(str::to_owned)
    }

    /// #3125 (review of #3178): the `| project` quick fix is written for the
    /// query's scalar and kept only when the edited file loads back as the
    /// query with the clause appended. A `"` in a mapped column's name broke a
    /// double-quoted query; in a plain one, ` #` cut the query and `: ` made
    /// the file fail to load.
    #[test]
    fn the_project_fix_reads_back_in_each_style() {
        let project = r#" | project Timestamp, DeviceId, ReportId, ['Analyst "Tag"']"#;
        for (name, query, entity, fixed) in [
            (
                "double-quoted, a quote in the name",
                "\"DeviceEvents | where ActionType == 'x'\"",
                "'Analyst \"Tag\"'",
                Some(format!("DeviceEvents | where ActionType == 'x'{project}")),
            ),
            (
                "plain, a hash in the name",
                "DeviceEvents | where ActionType == 'x'",
                "'Analyst #Tag'",
                None,
            ),
            (
                "plain, a colon in the name",
                "DeviceEvents | where ActionType == 'x'",
                "'Analyst: Tag'",
                None,
            ),
            // Review of #3178, nit 2: the query's last byte is a `''`; the
            // finding ended between its two quotes, so the clause was
            // inserted mid-escape and the fix dropped.
            (
                "single-quoted, ending in an escaped quote",
                "'DeviceEvents | where ActionType == ''x'''",
                "Analyst Tag",
                Some(
                    "DeviceEvents | where ActionType == 'x' | project Timestamp, DeviceId, ReportId, ['Analyst Tag']"
                        .to_owned(),
                ),
            ),
        ] {
            let yaml = format!(
                "name: Rule\nconfigurations:\n  microsoft_defender:\n    query: {query}\n    entities:\n      hosts:\n        - name: {entity}\n"
            );
            let found = findings(&yaml);
            let d = found
                .iter()
                .find(|d| d.code == codes::MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT)
                .unwrap_or_else(|| panic!("{name}: {found:?}"));
            let Some(fixed) = fixed else {
                assert_eq!(d.suggestion, None, "{name}");
                continue;
            };
            let written = d.suggestion.as_deref().unwrap_or_else(|| panic!("{name}"));
            // As the editor applies it (opentide-lsp's `suggestion_edit`).
            let at = LineIndex::new(&yaml).offset(d.range.end);
            let edited = applied(&yaml, (at, at), &format!(" {written}"));
            assert_eq!(loaded_query(&edited), Some(fixed), "{name}: {edited}");
        }
    }

    /// #3125: a near-miss column fix over an entity mapping is written for
    /// that value's scalar and read back with deploy's loader.
    #[test]
    fn a_column_fix_reads_back_in_its_scalar() {
        let query = "DeviceEvents | project DeviceId, ReportId, Timestamp, DeviceName";
        for (entity, kept) in [
            ("DeviceNme", true),
            ("\"DeviceNme\"", true),
            ("'DeviceNme'", true),
        ] {
            let yaml = format!(
                "name: Rule\nconfigurations:\n  microsoft_defender:\n    query: {query}\n    entities:\n      hosts:\n        - name: {entity}\n"
            );
            let found = findings(&yaml);
            let d = found
                .iter()
                .find(|d| d.code == codes::MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT)
                .unwrap_or_else(|| panic!("{entity}: {found:?}"));
            assert_eq!(d.suggestion.is_some(), kept, "{entity}");
            let written = d.suggestion.as_deref().unwrap_or_default();
            let lines = LineIndex::new(&yaml);
            let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
            let edited = applied(&yaml, (start, end), written);
            let root = crate::tide::yaml::parse(&edited).unwrap_or_else(|| panic!("{edited}"));
            let read = root
                .node()
                .get("configurations")
                .and_then(|c| c.get(PLATFORM))
                .and_then(|b| b.get("entities"))
                .and_then(|e| e.get("hosts"))
                .and_then(|h| h.items())
                .and_then(|items| items.get(0))
                .and_then(|i| i.get("name"))
                .and_then(|n| n.as_str().map(str::to_owned));
            assert_eq!(read.as_deref(), Some("DeviceName"), "{edited}");
        }
    }
}
