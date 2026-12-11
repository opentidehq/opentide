//! `.opentide/configurations/platforms/sysdig.toml`'s tenant policies
//! (`[[tenants.setup.policies]]`, sysdig-1.1 Tenant setup: a flat list of
//! `{ id, name, description }`, as an inline `policies = [...]` array or one
//! table each) against each tenant's own snapshot (`opentide sync sysdig`,
//! #3453), as [`crate::tide::sysdig_policies`] checks a rule's:
//!
//! - findings, at the entry's `id` (or `name`): an id the tenant's snapshot
//!   does not have (`sysdig_policy_missing`), a Sysdig-managed policy
//!   (`sysdig_policy_managed`), a disabled one (`sysdig_policy_disabled`, a
//!   warning), and a `name` that is not the policy's name on the tenant
//!   (`sysdig_policy_renamed`, a warning: the name is only a label). A listed
//!   policy's type is the tenant's and is no finding: a rule joins it only
//!   when its source has that type;
//! - hover over an id names the policy, its type and its state;
//! - completion inside `policies = [` offers the tenant's custom policies not
//!   listed yet, whatever their type, by name or id, and inserts
//!   `{ id = N, name = "…" }`; on the `id = ` of a `[[tenants.setup.policies]]`
//!   table it inserts the id, and a `name` line when the table has none.
//!
//! A tenant without a snapshot is not checked. Nothing here reads a file.

use opentide_core::{CompletionItem, Severity, codes};
use toml_edit::{Document, Item, TableLike};

use crate::ConfigIssue;
use crate::tide::sysdig_policies::{SysdigPolicy, SysdigTenantPolicies, markdown, one_line};

/// The path of the file this module reads, under `.opentide/configurations/`.
pub const SYSDIG_CONFIGURATION: &str = "platforms/sysdig.toml";

/// Whether `path` is a workspace's Sysdig platform configuration.
pub fn is_sysdig_configuration(path: &str) -> bool {
    path.replace('\\', "/")
        .ends_with(&format!(".opentide/configurations/{SYSDIG_CONFIGURATION}"))
}

/// One entry of a tenant's `[[tenants.setup.policies]]`, where it is.
struct Entry<'a> {
    tenant: usize,
    index: usize,
    id: Option<i64>,
    name: Option<&'a str>,
    /// The byte span of the `id` value.
    id_span: Option<std::ops::Range<usize>>,
}

fn table_like(item: &Item) -> Option<&dyn TableLike> {
    item.as_table_like()
}

/// The policies of one tenant's setup, as tables: the items of an inline
/// array or the tables of an array of tables.
fn policy_tables(item: &Item) -> Vec<Option<&dyn TableLike>> {
    if let Some(tables) = item.as_array_of_tables() {
        return tables
            .iter()
            .map(|table| Some(table as &dyn TableLike))
            .collect();
    }
    item.as_array()
        .map(|array| {
            array
                .iter()
                .map(|value| value.as_inline_table().map(|table| table as &dyn TableLike))
                .collect()
        })
        .unwrap_or_default()
}

/// Every tenant's name, in file order, and every entry of its policies.
fn entries<'a>(document: &'a Document<&'a str>) -> (Vec<Option<&'a str>>, Vec<Entry<'a>>) {
    let mut names = Vec::new();
    let mut found = Vec::new();
    let Some(tenants) = document.get("tenants").and_then(Item::as_array_of_tables) else {
        return (names, found);
    };
    for (tenant, table) in tenants.iter().enumerate() {
        names.push(table.get("name").and_then(Item::as_str));
        let Some(policies) = table
            .get("setup")
            .and_then(table_like)
            .and_then(|setup| setup.get("policies"))
        else {
            continue;
        };
        for (index, entry) in policy_tables(policies).into_iter().enumerate() {
            let Some(entry) = entry else {
                continue;
            };
            let id_item = entry.get("id");
            found.push(Entry {
                tenant,
                index,
                id: id_item.and_then(Item::as_integer),
                name: entry.get("name").and_then(Item::as_str),
                id_span: id_item.and_then(Item::span),
            });
        }
    }
    (names, found)
}

fn snapshot_of<'a>(
    name: Option<&str>,
    tenants: &'a [SysdigTenantPolicies],
) -> Option<&'a SysdigTenantPolicies> {
    let name = name?;
    tenants.iter().find(|tenant| tenant.tenant == name)
}

fn policy(tenant: &SysdigTenantPolicies, id: i64) -> Option<&SysdigPolicy> {
    tenant.policies.iter().find(|policy| policy.id == id)
}

/// The ids each tenant of `text` lists (`[[tenants.setup.policies]]`), by
/// the tenant's `name`, in file order; none for a file that does not parse.
/// The editor's `sysdig_policy_required` check reads them.
pub fn listed_policy_ids(text: &str) -> Vec<(String, Vec<i64>)> {
    let Ok(document) = Document::parse(text) else {
        return Vec::new();
    };
    let (names, entries) = entries(&document);
    names
        .iter()
        .enumerate()
        .filter_map(|(tenant, name)| {
            let ids = entries
                .iter()
                .filter(|entry| entry.tenant == tenant)
                .filter_map(|entry| entry.id)
                .collect();
            Some(((*name)?.to_owned(), ids))
        })
        .collect()
}

/// The findings of each tenant's policies against its snapshot, placed by
/// field path (`tenants.<n>.setup.policies.<m>.id`).
pub fn issues(text: &str, tenants: &[SysdigTenantPolicies]) -> Vec<ConfigIssue> {
    if tenants.is_empty() {
        return Vec::new();
    }
    let Ok(document) = Document::parse(text) else {
        return Vec::new();
    };
    let (names, entries) = entries(&document);
    let mut out = Vec::new();
    for entry in &entries {
        // An id below 1 is the setup model's finding, not a snapshot's.
        let Some(id) = entry.id.filter(|id| *id >= 1) else {
            continue;
        };
        let Some(snapshot) = snapshot_of(names.get(entry.tenant).copied().flatten(), tenants)
        else {
            continue;
        };
        let path = |key: &str| -> Vec<String> {
            [
                "tenants",
                &entry.tenant.to_string(),
                "setup",
                "policies",
                &entry.index.to_string(),
                key,
            ]
            .iter()
            .map(|part| (*part).to_owned())
            .collect()
        };
        let issue = |code: &str, severity: Severity, message: String, key: &str| ConfigIssue {
            code: code.to_owned(),
            field_path: path(key),
            severity,
            message,
        };
        let tenant = &snapshot.tenant;
        let Some(found) = policy(snapshot, id) else {
            out.push(issue(
                codes::SYSDIG_POLICY_MISSING,
                Severity::Warning,
                format!(
                    "policy {id} is not in the snapshot of `{tenant}`: name a policy the tenant has, or run `opentide sync sysdig` if it was created since"
                ),
                "id",
            ));
            continue;
        };
        if found.managed {
            out.push(issue(
                codes::SYSDIG_POLICY_MANAGED,
                Severity::Error,
                format!(
                    "policy {id} is Sysdig-managed on `{tenant}`: Sysdig does not take a custom rule into it; name a custom policy"
                ),
                "id",
            ));
        }
        if !found.enabled {
            out.push(issue(
                codes::SYSDIG_POLICY_DISABLED,
                Severity::Warning,
                format!(
                    "policy {id} is disabled on `{tenant}`: rules deploy into it but raise no event there until the policy is enabled"
                ),
                "id",
            ));
        }
        if let Some(label) = entry.name
            && label != found.name
        {
            out.push(issue(
                codes::SYSDIG_POLICY_RENAMED,
                Severity::Warning,
                format!(
                    "policy {id} is named `{}` on `{tenant}`, not `{label}`: the name is only a label",
                    one_line(&found.name)
                ),
                "name",
            ));
        }
    }
    out
}

/// Hover over the `id` of an entry: the policy's name, type and state on
/// the entry's tenant.
pub fn hover(text: &str, offset: usize, tenants: &[SysdigTenantPolicies]) -> Option<String> {
    if tenants.is_empty() {
        return None;
    }
    let document = Document::parse(text).ok()?;
    let (names, entries) = entries(&document);
    let entry = entries.iter().find(|entry| {
        entry
            .id_span
            .as_ref()
            .is_some_and(|span| span.start <= offset && offset <= span.end)
    })?;
    let id = entry.id?;
    let snapshot = snapshot_of(names.get(entry.tenant).copied().flatten(), tenants)?;
    Some(match policy(snapshot, id) {
        None => format!(
            "Sysdig policy {id}\n\nNot in the snapshot of `{}`.",
            snapshot.tenant
        ),
        Some(found) => {
            let mut state = if found.enabled { "enabled" } else { "disabled" }.to_owned();
            if found.managed {
                state.push_str(", Sysdig-managed");
            }
            format!(
                "**{}** · `{}` · {}\n\n`{}`: {state}",
                markdown(&found.name),
                found.kind,
                found.id,
                snapshot.tenant
            )
        }
    })
}

/// Which bytes of `text` are TOML code: not inside a string (basic,
/// literal, or their multi-line forms) and not in a `#` comment. A policy
/// name is anyone's text: a bracket or an `id` in a label is no structure.
fn code_mask(text: &str) -> Vec<bool> {
    let bytes = text.as_bytes();
    let mut mask = vec![true; bytes.len()];
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'#' => {
                while at < bytes.len() && bytes[at] != b'\n' {
                    mask[at] = false;
                    at += 1;
                }
            }
            quote @ (b'"' | b'\'') => {
                let triple = bytes.get(at..at + 3) == Some(&[quote, quote, quote][..]);
                let width = if triple { 3 } else { 1 };
                for flag in mask.iter_mut().skip(at).take(width) {
                    *flag = false;
                }
                at += width;
                while at < bytes.len() {
                    if quote == b'"' && bytes[at] == b'\\' {
                        for flag in mask.iter_mut().skip(at).take(2) {
                            *flag = false;
                        }
                        at += 2;
                        continue;
                    }
                    let closes = if triple {
                        bytes.get(at..at + 3) == Some(&[quote, quote, quote][..])
                    } else {
                        bytes[at] == quote || bytes[at] == b'\n'
                    };
                    if closes {
                        let end = if triple {
                            3
                        } else {
                            usize::from(bytes[at] == quote)
                        };
                        for flag in mask.iter_mut().skip(at).take(end) {
                            *flag = false;
                        }
                        at += end.max(1);
                        break;
                    }
                    mask[at] = false;
                    at += 1;
                }
            }
            _ => at += 1,
        }
    }
    mask
}

/// `line` without its comment, trimmed.
fn uncommented(line: &str) -> &str {
    let mask = code_mask(line);
    let end = line
        .char_indices()
        .find(|(at, c)| *c == '#' && !mask[*at])
        .map_or(line.len(), |(at, _)| at);
    line.get(..end).unwrap_or(line).trim()
}

/// Whether `line` is a table header (`[a.b]` or `[[a]]`), its comment aside.
fn is_header(line: &str) -> bool {
    let line = uncommented(line);
    line.starts_with('[') && line.ends_with(']') && !line.contains('=')
}

/// The key whose array the cursor is in, when it is between two entries
/// (not inside an inline table), with the text of the array so far.
fn array_at(before: &str) -> Option<(&str, &str)> {
    let mask = code_mask(before);
    // The array's opening: the last `<key> = [` whose bracket is still open.
    let mut depth_square = 0_i32;
    let mut depth_brace = 0_i32;
    for (at, character) in before.char_indices().rev() {
        if !mask[at] {
            continue;
        }
        match character {
            ']' => depth_square += 1,
            '}' => depth_brace += 1,
            '{' => depth_brace -= 1,
            '[' if depth_square > 0 => depth_square -= 1,
            '[' => {
                if depth_brace != 0 {
                    return None;
                }
                let head = before.get(..at)?.trim_end().strip_suffix('=')?.trim_end();
                // A bare key, or a quoted one (`"policies" = [`).
                let key = if let Some(quoted) = head.strip_suffix('"') {
                    quoted.get(quoted.rfind('"')? + 1..)?
                } else {
                    let key_start = head
                        .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .map_or(0, |at| at + 1);
                    head.get(key_start..)?
                };
                return (!key.is_empty()).then_some((key, before.get(at..)?));
            }
            '\n' if depth_square == 0 && depth_brace == 0 => {
                // A line that is a table header ends the search.
                let line = before.get(at + 1..)?.lines().next().unwrap_or_default();
                if is_header(line) {
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

/// The tenant section holding `offset`: the text from the last
/// `[[tenants]]` before it to the next one, and the section's tenant `name`,
/// whether written before or after the cursor.
fn tenant_section(text: &str, offset: usize) -> Option<&str> {
    let before = text.get(..offset)?;
    let start = before.rfind("[[tenants]]")?;
    let section = text.get(start + "[[tenants]]".len()..)?;
    let end = section.find("[[tenants]]").unwrap_or(section.len());
    section.get(..end)
}

fn tenant_at(text: &str, offset: usize) -> Option<String> {
    tenant_section(text, offset)?.lines().find_map(|line| {
        let value = uncommented(line)
            .strip_prefix("name")?
            .trim_start()
            .strip_prefix('=')?
            .trim();
        Some(value.trim_matches(['"', '\'']).to_owned())
    })
}

/// The last table header before `before`'s end, its comment and blanks aside.
fn last_header(before: &str) -> Option<String> {
    before
        .lines()
        .rev()
        .find(|line| is_header(line))
        .map(|header| uncommented(header).replace([' ', '\t'], ""))
}

/// Whether the last table header before the cursor is `header`.
fn under(before: &str, header: &str) -> bool {
    last_header(before).as_deref() == Some(header)
}

/// The ids written as an `id` key in `text`, outside strings and comments.
fn ids_in(text: &str) -> Vec<i64> {
    let mask = code_mask(text);
    text.match_indices("id")
        .filter(|(at, _)| mask[*at])
        .filter(|(at, _)| {
            text.get(..*at)
                .and_then(|before| before.chars().next_back())
                .is_none_or(|c| matches!(c, '{' | ',' | ' ' | '\t' | '\n'))
        })
        .filter_map(|(at, _)| {
            let digits: String = text
                .get(at + 2..)?
                .trim_start()
                .strip_prefix('=')?
                .trim_start()
                .chars()
                .take_while(char::is_ascii_digit)
                .collect();
            digits.parse().ok()
        })
        .collect()
}

/// The ids `tenant` lists: from the parsed file when it parses (every
/// entry, wherever written), else from the tenant's section as it stands.
fn listed_ids(text: &str, offset: usize, tenant: &str) -> Vec<i64> {
    if let Ok(document) = Document::parse(text) {
        let (names, entries) = entries(&document);
        return entries
            .iter()
            .filter(|entry| names.get(entry.tenant).copied().flatten() == Some(tenant))
            .filter_map(|entry| entry.id)
            .collect();
    }
    ids_in(tenant_section(text, offset).unwrap_or_default())
}

/// `text` as a TOML basic string's contents.
fn toml_string(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Whether the cursor, at the end of `before`, is on the value of an `id`
/// key: the current line reads `id = ` and the digits typed so far.
fn on_id_value(before: &str) -> bool {
    let line = before.rsplit('\n').next().unwrap_or_default();
    let Some(rest) = line.trim_start().strip_prefix("id") else {
        return false;
    };
    rest.trim_start()
        .strip_prefix('=')
        .is_some_and(|value| value.trim_start().chars().all(|c| c.is_ascii_digit()))
}

/// Whether the `[[tenants.setup.policies]]` table the cursor is in has a
/// `name` key, written above or below the cursor.
fn table_has_name(text: &str, offset: usize) -> bool {
    let before = text.get(..offset).unwrap_or_default();
    let start = before
        .match_indices('\n')
        .map(|(at, _)| at + 1)
        .filter(|at| {
            let line = text.get(*at..).unwrap_or_default().lines().next();
            line.is_some_and(is_header)
        })
        .last()
        .unwrap_or(0);
    let mut lines = text.get(start..).unwrap_or_default().lines();
    // The header itself, then the table's own lines up to the next header.
    let _ = lines.next();
    lines
        .take_while(|line| !is_header(line))
        .any(|line| {
            uncommented(line)
                .strip_prefix("name")
                .is_some_and(|rest| rest.trim_start().starts_with('='))
        })
}

/// A completion item for `policy` of `tenant`, inserting `insert`.
fn item(policy: &SysdigPolicy, tenant: &str, insert: String) -> CompletionItem {
    let detail = if policy.enabled {
        format!("Sysdig policy on {tenant}")
    } else {
        format!("Sysdig policy, disabled on {tenant}")
    };
    let name = one_line(&policy.name);
    CompletionItem::new(format!("{name} · {} · {}", policy.kind, policy.id), "value")
        .with_detail(detail)
        .with_filter_text(format!("{name} {}", policy.id))
        .with_insert_text(insert)
}

/// Completion of a tenant's `policies`: inside `policies = [` of
/// `[tenants.setup]`, the tenant's custom policies not listed yet, of every
/// type, inserting `{ id = N, name = "…" }`; on the `id = ` of a
/// `[[tenants.setup.policies]]` table, the same policies inserting the id,
/// and a `name` line when the table has none.
pub fn completions(
    text: &str,
    offset: usize,
    tenants: &[SysdigTenantPolicies],
) -> Option<Vec<CompletionItem>> {
    if tenants.is_empty() {
        return None;
    }
    let before = text.get(..offset)?;
    let inline = array_at(before)
        .filter(|(key, _)| *key == "policies")
        .is_some()
        && under(before, "[tenants.setup]");
    let in_table = !inline && on_id_value(before) && under(before, "[[tenants.setup.policies]]");
    if !inline && !in_table {
        return None;
    }
    let tenant = tenant_at(text, offset)?;
    let snapshot = tenants
        .iter()
        .find(|candidate| candidate.tenant == tenant)?;
    let listed = listed_ids(text, offset, &tenant);
    let named = in_table && table_has_name(text, offset);
    Some(
        snapshot
            .policies
            .iter()
            .filter(|policy| !policy.managed && !listed.contains(&policy.id))
            .map(|policy| {
                let name = toml_string(&one_line(&policy.name));
                let insert = if inline {
                    format!("{{ id = {}, name = \"{name}\" }}", policy.id)
                } else if named {
                    policy.id.to_string()
                } else {
                    format!("{}\nname = \"{name}\"", policy.id)
                };
                item(policy, &tenant, insert)
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn policy(id: i64, name: &str, kind: &str, enabled: bool, managed: bool) -> SysdigPolicy {
        SysdigPolicy {
            id,
            name: name.to_owned(),
            kind: kind.to_owned(),
            enabled,
            managed,
        }
    }

    fn tenants() -> Vec<SysdigTenantPolicies> {
        vec![
            SysdigTenantPolicies {
                tenant: "eu3".to_owned(),
                policies: vec![
                    policy(101, "Runtime", "falco", true, false),
                    policy(102, "Quiet", "falco", false, false),
                    policy(103, "Sysdig Runtime", "falco", true, true),
                    policy(104, "Say \"hi\"", "falco", true, false),
                    policy(201, "Cloud", "awscloudtrail", true, false),
                ],
                listed: None,
            },
            SysdigTenantPolicies {
                tenant: "lab".to_owned(),
                policies: vec![policy(101, "Lab runtime", "falco", true, false)],
                listed: None,
            },
        ]
    }

    /// The first tenant lists its policies as an inline array, the second as
    /// tables.
    const FILE: &str = r#"[[tenants]]
name = "eu3"
[tenants.setup]
url = "https://app.eu3.sysdig.com"
api_token = "$SYSDIG_SECURE_API_TOKEN"
policies = [{ id = 101, name = "Old name" }, { id = 103 }, { id = 201, description = "d" }, { id = 999 }, { id = 102, name = "Quiet" }]

[[tenants]]
name = "lab"
[tenants.setup]
url = "https://lab.invalid"
api_token = "$LAB"
[[tenants.setup.policies]]
id = 101
name = "Lab runtime"

[[tenants]]
name = "none"
[tenants.setup]
url = "https://none.invalid"
api_token = "$NONE"
[[tenants.setup.policies]]
id = 5
"#;

    #[test]
    fn each_entry_is_checked_against_its_own_tenant() {
        let found: Vec<(String, String)> = issues(FILE, &tenants())
            .into_iter()
            .map(|issue| (issue.code, issue.field_path.join(".")))
            .collect();
        let at = |entry: &str, key: &str| format!("tenants.0.setup.policies.{entry}.{key}");
        // Policy 201 is an `awscloudtrail` policy listed beside `falco`
        // ones: the type is the tenant's, no finding.
        assert_eq!(
            found,
            [
                ("sysdig_policy_renamed".to_owned(), at("0", "name")),
                ("sysdig_policy_managed".to_owned(), at("1", "id")),
                ("sysdig_policy_missing".to_owned(), at("3", "id")),
                ("sysdig_policy_disabled".to_owned(), at("4", "id")),
            ]
        );
    }

    /// An array of tables is read as the inline array is: the findings of a
    /// `[[tenants.setup.policies]]` table are at its `id` and its `name`.
    #[test]
    fn a_table_is_checked_as_an_inline_entry_is() {
        let text = "[[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://x\"\n\
                    [[tenants.setup.policies]]\nid = 101\nname = \"Old\"\n\
                    [[tenants.setup.policies]]\nid = 999\n\
                    [[tenants.setup.policies]]\nid = 102\ndescription = \"never compared\"\n";
        let found: Vec<(String, String, Severity)> = issues(text, &tenants())
            .into_iter()
            .map(|issue| (issue.code, issue.field_path.join("."), issue.severity))
            .collect();
        assert_eq!(
            found,
            [
                (
                    "sysdig_policy_renamed".to_owned(),
                    "tenants.0.setup.policies.0.name".to_owned(),
                    Severity::Warning
                ),
                (
                    "sysdig_policy_missing".to_owned(),
                    "tenants.0.setup.policies.1.id".to_owned(),
                    Severity::Warning
                ),
                (
                    "sysdig_policy_disabled".to_owned(),
                    "tenants.0.setup.policies.2.id".to_owned(),
                    Severity::Warning
                ),
            ]
        );
        // The old keyed table is the model's finding, not a snapshot's.
        let keyed = "[[tenants]]\nname = \"eu3\"\n[tenants.setup]\n[tenants.setup.policies]\nfalco = [{ id = 101 }]\n";
        assert!(issues(keyed, &tenants()).is_empty());
        assert!(
            listed_policy_ids(keyed)
                .iter()
                .all(|(_, ids)| ids.is_empty())
        );
    }

    #[test]
    fn severities_and_messages_name_the_tenant() {
        let found = issues(FILE, &tenants());
        let severity = |code: &str| {
            found
                .iter()
                .find(|issue| issue.code == code)
                .map(|issue| issue.severity)
        };
        assert_eq!(severity("sysdig_policy_missing"), Some(Severity::Warning));
        assert_eq!(severity("sysdig_policy_type_mismatch"), None);
        assert_eq!(severity("sysdig_policy_managed"), Some(Severity::Error));
        assert_eq!(severity("sysdig_policy_disabled"), Some(Severity::Warning));
        assert_eq!(severity("sysdig_policy_renamed"), Some(Severity::Warning));
        let renamed = found
            .iter()
            .find(|issue| issue.code == "sysdig_policy_renamed")
            .unwrap();
        assert_eq!(
            renamed.message,
            "policy 101 is named `Runtime` on `eu3`, not `Old name`: the name is only a label"
        );
    }

    #[test]
    fn the_listed_ids_are_each_tenants_in_file_order() {
        assert_eq!(
            listed_policy_ids(FILE),
            [
                ("eu3".to_owned(), vec![101, 103, 201, 999, 102]),
                ("lab".to_owned(), vec![101]),
                ("none".to_owned(), vec![5]),
            ]
        );
        assert!(listed_policy_ids("[[tenants]\nname =").is_empty());
    }

    #[test]
    fn nothing_without_snapshots_or_toml() {
        assert!(issues(FILE, &[]).is_empty());
        assert!(issues("[[tenants]\nname =", &tenants()).is_empty());
        assert!(hover(FILE, 10, &[]).is_none());
        assert!(completions(FILE, 10, &[]).is_none());
    }

    #[test]
    fn hover_names_the_policy_on_the_entrys_tenant() {
        let on = |needle: &str, nth: usize| {
            let offset = FILE.match_indices(needle).nth(nth).unwrap().0 + needle.len() - 1;
            hover(FILE, offset, &tenants())
        };
        assert_eq!(
            on("id = 101", 0).unwrap(),
            "**Runtime** · `falco` · 101\n\n`eu3`: enabled"
        );
        // The second tenant writes it as a table.
        assert_eq!(
            on("id = 101", 1).unwrap(),
            "**Lab runtime** · `falco` · 101\n\n`lab`: enabled"
        );
        assert_eq!(
            on("id = 103", 0).unwrap(),
            "**Sysdig Runtime** · `falco` · 103\n\n`eu3`: enabled, Sysdig-managed"
        );
        assert_eq!(
            on("id = 201", 0).unwrap(),
            "**Cloud** · `awscloudtrail` · 201\n\n`eu3`: enabled"
        );
        assert_eq!(
            on("id = 102", 0).unwrap(),
            "**Quiet** · `falco` · 102\n\n`eu3`: disabled"
        );
        assert_eq!(
            on("id = 999", 0).unwrap(),
            "Sysdig policy 999\n\nNot in the snapshot of `eu3`."
        );
        // An id of a tenant without a snapshot, and a place that is no id.
        assert!(on("id = 5", 0).is_none());
        assert!(on("Old name", 0).is_none());
    }

    fn complete(text: &str) -> Vec<CompletionItem> {
        completions(text, text.len(), &tenants()).unwrap_or_default()
    }

    const HEAD: &str = "[[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://x\"\n";

    /// Inside `policies = [` every type's custom policies not listed yet are
    /// offered, by name or id, as `{ id = N, name = "…" }`.
    #[test]
    fn completion_offers_every_types_custom_policies_by_name() {
        let items = complete(&format!("{HEAD}policies = [{{ id = 101 }}, "));
        let labels: Vec<&str> = items.iter().map(|item| item.label.as_str()).collect();
        assert_eq!(
            labels,
            [
                "Quiet · falco · 102",
                "Say \"hi\" · falco · 104",
                "Cloud · awscloudtrail · 201"
            ]
        );
        assert_eq!(
            items[0].insert_text.as_deref(),
            Some("{ id = 102, name = \"Quiet\" }")
        );
        assert_eq!(
            items[1].insert_text.as_deref(),
            Some("{ id = 104, name = \"Say \\\"hi\\\"\" }")
        );
        assert_eq!(items[0].filter_text.as_deref(), Some("Quiet 102"));
        assert_eq!(
            items[0].detail.as_deref(),
            Some("Sysdig policy, disabled on eu3")
        );
        assert_eq!(items[1].detail.as_deref(), Some("Sysdig policy on eu3"));
        let first = complete(&format!("{HEAD}policies = [\n  "));
        assert_eq!(first.len(), 5 - 1, "the managed policy is never offered");
    }

    /// On the `id = ` of a `[[tenants.setup.policies]]` table the policy's id
    /// is inserted, and a `name` line when the table has none.
    #[test]
    fn completion_on_a_tables_id_inserts_the_id_and_a_missing_name() {
        let typed = format!("{HEAD}[[tenants.setup.policies]]\nid = ");
        let items = complete(&typed);
        let labels: Vec<&str> = items.iter().map(|item| item.label.as_str()).collect();
        assert_eq!(
            labels,
            [
                "Runtime · falco · 101",
                "Quiet · falco · 102",
                "Say \"hi\" · falco · 104",
                "Cloud · awscloudtrail · 201"
            ]
        );
        assert_eq!(
            items[0].insert_text.as_deref(),
            Some("101\nname = \"Runtime\"")
        );
        assert_eq!(items[0].filter_text.as_deref(), Some("Runtime 101"));
        // Digits typed so far, and the id a previous table lists.
        let listed = format!(
            "{HEAD}[[tenants.setup.policies]]\nid = 101\nname = \"Runtime\"\n[[tenants.setup.policies]]\nid = 10"
        );
        let labels: Vec<String> = complete(&listed)
            .into_iter()
            .map(|item| item.label)
            .collect();
        assert_eq!(
            labels,
            [
                "Quiet · falco · 102",
                "Say \"hi\" · falco · 104",
                "Cloud · awscloudtrail · 201"
            ]
        );
        // A table that names itself already (below the cursor, too) takes the
        // id alone.
        let named = format!("{HEAD}[[tenants.setup.policies]]\nid = \nname = \"mine\"\n");
        let offset = named.find("id = ").unwrap() + 5;
        let items = completions(&named, offset, &tenants()).unwrap();
        assert_eq!(items[0].insert_text.as_deref(), Some("101"));
        let above = format!("{HEAD}[[tenants.setup.policies]]\nname = \"mine\"\nid = ");
        assert_eq!(complete(&above)[0].insert_text.as_deref(), Some("101"));
        // Another table's `name` does not count.
        let other = format!(
            "{HEAD}[[tenants.setup.policies]]\nid = 101\nname = \"a\"\n[[tenants.setup.policies]]\nid = "
        );
        assert_eq!(
            complete(&other)[0].insert_text.as_deref(),
            Some("102\nname = \"Quiet\"")
        );
        // Not on an id value: the key, or another key.
        assert!(complete(&format!("{HEAD}[[tenants.setup.policies]]\ni")).is_empty());
        assert!(complete(&format!("{HEAD}[[tenants.setup.policies]]\nname = ")).is_empty());
        assert!(complete(&format!("{HEAD}[tenants.setup]\nid = ")).is_empty());
    }

    /// The array is found past what an entry holds: a closed array inside
    /// it, and a line that only looks like a table header, inside braces.
    #[test]
    fn the_open_array_is_found_past_an_entrys_contents() {
        let nested = format!("{HEAD}policies = [{{ id = 101, x = [2] }}, ");
        assert_eq!(array_at(&nested).map(|(key, _)| key), Some("policies"));
        let wrapped = format!("{HEAD}policies = [{{ id = 101, x =\n[2] }}, ");
        assert_eq!(array_at(&wrapped).map(|(key, _)| key), Some("policies"));
        let deeper = format!("{HEAD}policies = [{{ id = 101, x = [\n[2]] }}, ");
        assert_eq!(array_at(&deeper).map(|(key, _)| key), Some("policies"));
    }

    /// A table header ends the search: an array left open in the table above
    /// is not the one the cursor is in.
    #[test]
    fn a_table_header_ends_the_search() {
        let above = "[[tenants]]\nname = \"eu3\"\n[tenants.setup]\ntags = [\n[[tenants.setup.policies]]\nid = 101\n";
        assert_eq!(array_at(above), None);
        assert!(completions(above, above.len(), &tenants()).is_none());
        // Another table's array is no policies array.
        let tags = "[[tenants]]\nname = \"eu3\"\n[tenants.setup]\ntags = [";
        assert_eq!(array_at(tags).map(|(key, _)| key), Some("tags"));
        assert!(completions(tags, tags.len(), &tenants()).is_none());
        assert!(under(tags, "[tenants.setup]"));
        // `policies = [` under another table is not the tenant's.
        let other = "[[tenants]]\nname = \"eu3\"\n[tenants.setup.http]\npolicies = [";
        assert!(completions(other, other.len(), &tenants()).is_none());
    }

    /// A bracket, a brace or an `id` inside a string or a comment is no
    /// structure: a label such as `[Team] runtime`, which completion itself
    /// inserts, does not end completion (#3495's review).
    #[test]
    fn strings_and_comments_are_not_structure() {
        for typed in [
            "policies = [{ id = 101, name = \"a [b\" }, ",
            "policies = [{ id = 101, name = \"a ]b\" }, ",
            "policies = [{ id = 101, name = '{x' }, ",
            "policies = [{ id = 101, name = \"q \\\" ]\" }, ",
            "policies = [ # note [\n  ",
            "policies = [ # note ]\n  ",
        ] {
            let text = format!("{HEAD}{typed}");
            assert_eq!(
                array_at(&text).map(|(key, _)| key),
                Some("policies"),
                "{typed:?}"
            );
        }
        // An `id` inside a label is not a listed id.
        let label = format!("{HEAD}policies = [{{ id = 101, name = \"id = 102\" }}, ");
        let labels: Vec<String> = complete(&label)
            .into_iter()
            .map(|item| item.label)
            .collect();
        assert!(labels.iter().any(|l| l.ends_with("· 102")), "{labels:?}");
        // A label completion inserts keeps the next completion working.
        let inserted = format!("{HEAD}policies = [{{ id = 7, name = \"[Team] runtime\" }}, ");
        assert_eq!(array_at(&inserted).map(|(key, _)| key), Some("policies"));
    }

    /// `text` with every byte that is not TOML code shown as `.`.
    fn code(text: &str) -> String {
        let mask = code_mask(text);
        text.bytes()
            .zip(mask)
            .map(|(byte, is_code)| if is_code { char::from(byte) } else { '.' })
            .collect()
    }

    /// Strings are masked from their opening quote through their closing
    /// one; a single-line string ends at its newline, one left open at the
    /// end of the text ends there.
    #[test]
    fn the_code_mask_covers_each_strings_quotes() {
        for (text, expected) in [
            ("x = \"a]b\" ]", "x = ..... ]"),
            ("x = 'a]b' ]", "x = ..... ]"),
            ("x = \"\"\"a \"]\" b\"\"\" ]", "x = ............. ]"),
            ("x = '''a ']' b''' ]", "x = ............. ]"),
            ("x = \"ab\n]", "x = ...\n]"),
            ("x = \"ab", "x = ..."),
            ("x = \"a\\", "x = ..."),
            ("x = 1 # [c\n]", "x = 1 ....\n]"),
        ] {
            assert_eq!(code(text), expected, "{text:?}");
        }
    }

    /// A line is a header only when it opens and closes as one.
    #[test]
    fn a_header_is_a_whole_bracketed_line() {
        assert!(is_header("[tenants.setup.policies] # c"));
        assert!(!is_header("[tenants.setup"));
        assert!(!is_header("tenants]"));
        assert!(!is_header("[a] = 1"));
    }

    /// A header-shaped line inside a closed array is no header.
    #[test]
    fn a_closed_arrays_lines_do_not_end_the_search() {
        let text = format!("{HEAD}policies = [\n  [\n[1]\n  ],\n  ");
        assert_eq!(array_at(&text).map(|(key, _)| key), Some("policies"));
    }

    /// While the file does not parse, the tenant's own section is read for
    /// the ids it lists: past a nested array and a bracket in a string, and
    /// not into the next tenant.
    #[test]
    fn an_unparsed_file_lists_the_tenants_section() {
        let typing = format!(
            "{HEAD}policies = [{{ id = 101 }}, \n  {{ name = \"x]\", tags = [1], id = 104 }},\n]\noops\n\
             [[tenants]]\nname = \"lab\"\n[[tenants.setup.policies]]\nid = 201\n"
        );
        assert!(Document::parse(typing.as_str()).is_err());
        let offset = typing.find("}, \n").unwrap() + 3;
        let mut ids = listed_ids(&typing, offset, "eu3");
        ids.sort_unstable();
        assert_eq!(ids, [101, 104]);
    }

    /// A header may carry a comment and blanks; a key may be quoted.
    #[test]
    fn headers_with_comments_and_quoted_keys() {
        let head = "[[tenants]]\nname = \"eu3\"#prod\n[ tenants.setup ] # prod = yes\n";
        let text = format!("{head}policies = [");
        assert!(under(&text, "[tenants.setup]"));
        assert_eq!(tenant_at(&text, text.len()).as_deref(), Some("eu3"));
        // eu3's custom policies: 101, 102, 104 and 201 (103 is managed).
        assert_eq!(complete(&text).len(), 4);
        let quoted = format!("{head}\"policies\" = [");
        assert_eq!(array_at(&quoted).map(|(key, _)| key), Some("policies"));
        assert_eq!(complete(&quoted).len(), 4);
        // A commented header with `=` still ends the search.
        let above = "[tenants.setup]\ntags = [\n[[tenants.setup.policies]] # a = b\nid = 1\n";
        assert_eq!(array_at(above), None);
        assert!(is_header("[[tenants]] # x"));
        assert!(!is_header("policies = [ # [x]"));
    }

    /// An id listed on a later line of the array is not offered again.
    #[test]
    fn ids_on_later_lines_are_listed() {
        let text = format!("{HEAD}policies = [\n  \n  {{ id = 104 }},\n]\n");
        let offset = text.find("[\n  \n").unwrap() + 4;
        let labels: Vec<String> = completions(&text, offset, &tenants())
            .unwrap()
            .into_iter()
            .map(|item| item.label)
            .collect();
        assert!(!labels.iter().any(|l| l.ends_with("· 104")), "{labels:?}");
        // While the file does not parse, the rest of the section counts too.
        let typing = format!("{HEAD}policies = [{{ id = 101 }}, \n  {{ id = 104 }}, name\n");
        let offset = typing.find("}, \n").unwrap() + 3;
        let ids = listed_ids(&typing, offset, "eu3");
        assert!(ids.contains(&101) && ids.contains(&104), "{ids:?}");
        assert_eq!(
            ids_in("{ id = 3 }, { xid = 4 }, \"id = 5\", # id = 6"),
            [3]
        );
    }

    #[test]
    fn completion_is_the_policies_only() {
        // Inside an entry's braces, after a closed array, under another
        // table, and with no tenant name.
        assert!(complete(&format!("{HEAD}policies = [{{ id = ")).is_empty());
        assert!(complete(&format!("{HEAD}policies = [{{ id = 101 }}]\n")).is_empty());
        assert!(complete("[[tenants]]\nname = \"eu3\"\n[tenants.setup]\ntags = [").is_empty());
        assert!(complete("[tenants.setup]\npolicies = [").is_empty());
        // The second tenant's name, written after the cursor's section start.
        let lab = format!("{FILE}\n[[tenants]]\n[tenants.setup]\npolicies = [");
        assert!(complete(&lab).is_empty(), "a tenant with no name");
        let named_after = "[[tenants]]\n[tenants.setup]\npolicies = [\n]\nname = \"lab\"\n";
        let offset = named_after.find("[\n").unwrap() + 1;
        let items = completions(named_after, offset, &tenants()).unwrap_or_default();
        assert_eq!(items.len(), 1);
    }

    #[test]
    fn a_snapshot_name_is_one_line_escaped_and_an_id_below_one_skipped() {
        let odd = vec![SysdigTenantPolicies {
            tenant: "eu3".to_owned(),
            policies: vec![policy(7, "Bad\nname *x*", "falco", true, false)],
            listed: None,
        }];
        let head = format!("{HEAD}policies = [");
        let items = completions(&head, head.len(), &odd).unwrap();
        assert_eq!(items[0].label, "Bad name *x* · falco · 7");
        assert_eq!(
            items[0].insert_text.as_deref(),
            Some("{ id = 7, name = \"Bad name *x*\" }")
        );
        let file = format!("{HEAD}policies = [{{ id = 7 }}, {{ id = 0 }}, {{ id = -2 }}]\n");
        let offset = file.find("id = 7").unwrap() + 5;
        assert_eq!(
            hover(&file, offset, &odd).unwrap(),
            "**Bad name \\*x\\*** · `falco` · 7\n\n`eu3`: enabled"
        );
        assert!(
            issues(&file, &odd).is_empty(),
            "0 and -2 are not the snapshot's"
        );
    }

    #[test]
    fn a_path_is_the_sysdig_configuration() {
        assert!(is_sysdig_configuration(
            "/ws/.opentide/configurations/platforms/sysdig.toml"
        ));
        assert!(is_sysdig_configuration(
            "C:\\ws\\.opentide\\configurations\\platforms\\sysdig.toml"
        ));
        assert!(!is_sysdig_configuration(
            "/ws/.opentide/configurations/platforms/elastic.toml"
        ));
        assert!(!is_sysdig_configuration("/ws/sysdig.toml"));
    }
}
