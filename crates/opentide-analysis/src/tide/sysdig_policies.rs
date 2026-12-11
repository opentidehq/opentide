//! A rule's Sysdig `policies` against the tenants' snapshots (#3453): the
//! policies `opentide sync sysdig` wrote into the workspace, which the host
//! hands over ([`WorkspaceHost::sysdig_policies`](crate::WorkspaceHost::sysdig_policies)).
//!
//! In `configurations.sysdig.policies` (policy ids, platform::sysdig::1.1):
//!
//! - completion offers the policies that fit the block's `source`
//!   ([`opentide_core::sysdig::policy_type`]: `syscall` and `observation` fit
//!   `falco`), managed ones left out, as `<name> · <type> · <id>`; accepting
//!   one inserts the id, with `  # <name>` after it in a block list (the
//!   comment `opentide migrate sysdig` writes);
//! - hover over an id names the policy and its state on each tenant;
//! - diagnostics: an id a tenant does not have (`sysdig_policy_unknown`), a
//!   type that does not fit the source (`sysdig_policy_type`), a managed
//!   policy (`sysdig_policy_managed`), and a disabled one
//!   (`sysdig_policy_disabled`, a warning: the rule deploys but raises no
//!   event there);
//! - an inlay hint gives the current name when a line's `# <name>` comment
//!   no longer says it.
//!
//! The tenants are the block's `tenants` when it lists any, else every
//! tenant with a snapshot, as `opentide migrate sysdig` reaches them. A
//! tenant without a snapshot is not checked. Nothing here reads a file.

use opentide_core::tree::{Node, Value};
use opentide_core::{CompletionItem, Diagnostic, Position, Range, codes};

use crate::tide::yaml_path::YamlCursor;

/// One policy of a tenant's snapshot (sysdig-1.1, `policies.json`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SysdigPolicy {
    /// The policy's id, which `policies` names.
    pub id: i64,
    /// Its name on the tenant.
    pub name: String,
    /// Its type (`falco`, `awscloudtrail`, ...).
    pub kind: String,
    /// Whether it is enabled on the tenant.
    pub enabled: bool,
    /// Whether Sysdig manages it.
    pub managed: bool,
}

/// The policies of one tenant's snapshot.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SysdigTenantPolicies {
    /// The tenant, as `sysdig.toml` names it.
    pub tenant: String,
    /// Its policies.
    pub policies: Vec<SysdigPolicy>,
}

impl SysdigTenantPolicies {
    fn policy(&self, id: i64) -> Option<&SysdigPolicy> {
        self.policies.iter().find(|policy| policy.id == id)
    }
}

/// A hint after a line whose `# <name>` comment is stale.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyHint {
    /// The end of the line.
    pub position: Position,
    /// The current name, or names, of the line's policies.
    pub label: String,
}

const PATH: [&str; 3] = ["configurations", "sysdig", "policies"];

/// The block's `source` when it writes none.
const DEFAULT_SOURCE: &str = "syscall";

/// An item of `policies`, where it is written.
struct Item {
    id: Option<i64>,
    index: usize,
    range: Range,
}

/// What the checks read of the block.
struct Block {
    source: String,
    tenants: Vec<String>,
    items: Vec<Item>,
}

/// The source range of a node, from its marks.
fn node_range(node: Node<'_>) -> Range {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "a Mark keeps its line and column in u32s: the cast loses nothing"
    )]
    let position = |mark: opentide_core::node::Mark| {
        Position::new(
            mark.line().saturating_sub(1) as u32,
            mark.column().saturating_sub(1) as u32,
        )
    };
    Range::new(position(node.start()), position(node.end()))
}

fn read_block(source: &str) -> Option<Block> {
    let root = crate::tide::yaml::parse(source)?;
    let node = root.node().get(PATH[0])?.get(PATH[1])?;
    let source_name = node
        .get("source")
        .and_then(Node::as_str)
        .unwrap_or(DEFAULT_SOURCE)
        .to_owned();
    let tenants = node
        .get("tenants")
        .and_then(Node::items)
        .map(|items| {
            items
                .iter()
                .filter_map(|tenant| tenant.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();
    let items = node
        .get(PATH[2])
        .and_then(Node::items)
        .map(|items| {
            items
                .iter()
                .enumerate()
                .map(|(index, item)| Item {
                    id: match item.value() {
                        Value::Int(id) => Some(id),
                        _ => None,
                    },
                    index,
                    range: node_range(item),
                })
                .collect()
        })
        .unwrap_or_default();
    Some(Block {
        source: source_name,
        tenants,
        items,
    })
}

/// The tenants the block reaches that have a snapshot.
fn reached<'a>(
    listed: &[String],
    all: &'a [SysdigTenantPolicies],
) -> Vec<&'a SysdigTenantPolicies> {
    all.iter()
        .filter(|tenant| listed.is_empty() || listed.contains(&tenant.tenant))
        .collect()
}

/// Whether a rule of `source` may join `policy`; `true` for a source Sysdig
/// does not run, which `sysdig_source_unknown` reports.
fn fits(source: &str, policy: &SysdigPolicy) -> bool {
    opentide_core::sysdig::policy_type(source).is_none_or(|kind| kind == policy.kind)
}

fn quoted(tenants: &[&str]) -> String {
    tenants
        .iter()
        .map(|tenant| format!("`{tenant}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The findings of the block's `policies` against the tenants' snapshots.
pub fn diagnostics(source: &str, tenants: &[SysdigTenantPolicies]) -> Vec<Diagnostic> {
    if tenants.is_empty() {
        return Vec::new();
    }
    let Some(block) = read_block(source) else {
        return Vec::new();
    };
    let reached = reached(&block.tenants, tenants);
    let mut out = Vec::new();
    for item in &block.items {
        let Some(id) = item.id else { continue };
        let path: Vec<String> = PATH
            .iter()
            .map(|part| (*part).to_owned())
            .chain([item.index.to_string()])
            .collect();
        let mut push = |finding: Diagnostic| out.push(finding.with_field_path(path.clone()));
        let missing: Vec<&str> = reached
            .iter()
            .filter(|tenant| tenant.policy(id).is_none())
            .map(|tenant| tenant.tenant.as_str())
            .collect();
        if !missing.is_empty() {
            push(Diagnostic::error(
                codes::SYSDIG_POLICY_UNKNOWN,
                format!(
                    "policy {id} is not in the snapshot of {}: name a policy the tenant has, or run `opentide sync sysdig` if it was created since",
                    quoted(&missing)
                ),
                item.range,
            ));
        }
        let found: Vec<(&str, &SysdigPolicy)> = reached
            .iter()
            .filter_map(|tenant| Some((tenant.tenant.as_str(), tenant.policy(id)?)))
            .collect();
        if let Some((_, policy)) = found
            .iter()
            .find(|(_, policy)| !fits(&block.source, policy))
        {
            let wanted = opentide_core::sysdig::policy_type(&block.source).unwrap_or_default();
            push(Diagnostic::error(
                codes::SYSDIG_POLICY_TYPE,
                format!(
                    "policy {id} ({}) is a `{}` policy: a rule of source `{}` joins a `{wanted}` policy",
                    policy.name, policy.kind, block.source
                ),
                item.range,
            ));
        }
        let managed: Vec<&str> = found
            .iter()
            .filter(|(_, policy)| policy.managed)
            .map(|(tenant, _)| *tenant)
            .collect();
        if !managed.is_empty() {
            push(Diagnostic::error(
                codes::SYSDIG_POLICY_MANAGED,
                format!(
                    "policy {id} is Sysdig-managed on {}: Sysdig does not take a custom rule into it; name a custom policy",
                    quoted(&managed)
                ),
                item.range,
            ));
        }
        let disabled: Vec<&str> = found
            .iter()
            .filter(|(_, policy)| !policy.enabled)
            .map(|(tenant, _)| *tenant)
            .collect();
        if !disabled.is_empty() {
            push(Diagnostic::warning(
                codes::SYSDIG_POLICY_DISABLED,
                format!(
                    "policy {id} is disabled on {}: the rule deploys but raises no event there until the policy is enabled",
                    quoted(&disabled)
                ),
                item.range,
            ));
        }
    }
    out
}

/// Whether the cursor is on a value of the block's `policies`.
fn in_policies(cursor: &YamlCursor) -> bool {
    !cursor.on_key && cursor.path.len() >= PATH.len() && cursor.path[..PATH.len()] == PATH
}

/// The line holding `offset`, and where it starts.
fn line_at(source: &str, offset: usize) -> (usize, &str) {
    let offset = offset.min(source.len());
    let start = source
        .get(..offset)
        .and_then(|before| before.rfind('\n'))
        .map_or(0, |at| at + 1);
    let end = source
        .get(offset..)
        .and_then(|after| after.find('\n'))
        .map_or(source.len(), |at| offset + at);
    let line = source.get(start..end).unwrap_or_default();
    (start, line.trim_end_matches('\r'))
}

/// The block's `source`, read from its lines when the YAML does not parse
/// yet (a flow list being typed).
fn source_by_lines(source: &str) -> String {
    let mut in_block = None;
    for line in opentide_core::text::lines(source) {
        let indent = line.len() - line.trim_start().len();
        let body = line.trim();
        match in_block {
            None if body == "sysdig:" => in_block = Some(indent),
            Some(base) if !body.is_empty() && indent <= base => break,
            Some(_) => {
                if let Some(value) = body.strip_prefix("source:") {
                    let value = value.split(" #").next().unwrap_or(value).trim();
                    let value = value.trim_matches(['"', '\'']);
                    if !value.is_empty() {
                        return value.to_owned();
                    }
                }
            }
            None => {}
        }
    }
    DEFAULT_SOURCE.to_owned()
}

/// Completion of a policy id in `configurations.sysdig.policies`; `None`
/// elsewhere, or when the workspace has no snapshot.
pub fn completions(
    source: &str,
    offset: usize,
    cursor: &YamlCursor,
    tenants: &[SysdigTenantPolicies],
) -> Option<Vec<CompletionItem>> {
    if tenants.is_empty() || !in_policies(cursor) {
        return None;
    }
    let block = read_block(source);
    let (block_source, listed, written) = match &block {
        Some(block) => (
            block.source.clone(),
            block.tenants.clone(),
            block.items.iter().filter_map(|item| item.id).collect(),
        ),
        None => (source_by_lines(source), Vec::new(), Vec::<i64>::new()),
    };
    let (start, line) = line_at(source, offset);
    let after = line.get(offset.saturating_sub(start)..).unwrap_or_default();
    // A comment goes after an item of a block list, and only where the line
    // has none yet: inside a flow list it would end the list.
    let commented =
        line.trim_start().starts_with('-') && !line.contains('[') && !after.contains('#');
    let mut seen: Vec<i64> = Vec::new();
    let mut items = Vec::new();
    let reached = reached(&listed, tenants);
    for tenant in &reached {
        for policy in &tenant.policies {
            if seen.contains(&policy.id)
                || written.contains(&policy.id)
                || policy.managed
                || !fits(&block_source, policy)
            {
                continue;
            }
            seen.push(policy.id);
            let disabled: Vec<&str> = reached
                .iter()
                .filter(|tenant| tenant.policy(policy.id).is_some_and(|found| !found.enabled))
                .map(|tenant| tenant.tenant.as_str())
                .collect();
            let holders: Vec<&str> = reached
                .iter()
                .filter(|tenant| tenant.policy(policy.id).is_some())
                .map(|tenant| tenant.tenant.as_str())
                .collect();
            let detail = if disabled.is_empty() {
                format!("Sysdig policy on {}", holders.join(", "))
            } else {
                format!("Sysdig policy, disabled on {}", disabled.join(", "))
            };
            let insert = if commented {
                format!("{}  # {}", policy.id, policy.name)
            } else {
                policy.id.to_string()
            };
            items.push(
                CompletionItem::new(
                    format!("{} · {} · {}", policy.name, policy.kind, policy.id),
                    "value",
                )
                .with_detail(detail)
                .with_filter_text(format!("{} {}", policy.name, policy.id))
                .with_insert_text(insert),
            );
        }
    }
    Some(items)
}

/// The integer written at `offset` on its line, if any.
fn id_at(source: &str, offset: usize) -> Option<i64> {
    let (start, line) = line_at(source, offset);
    let at = offset.saturating_sub(start).min(line.len());
    let bytes = line.as_bytes();
    let mut from = at;
    while from > 0 && bytes[from - 1].is_ascii_digit() {
        from -= 1;
    }
    let mut to = at;
    while to < bytes.len() && bytes[to].is_ascii_digit() {
        to += 1;
    }
    line.get(from..to)?.parse().ok()
}

/// Hover over a policy id in `configurations.sysdig.policies`.
pub fn hover(
    source: &str,
    offset: usize,
    cursor: &YamlCursor,
    tenants: &[SysdigTenantPolicies],
) -> Option<String> {
    if tenants.is_empty() || !in_policies(cursor) {
        return None;
    }
    let id = id_at(source, offset)?;
    let listed = read_block(source)
        .map(|block| block.tenants)
        .unwrap_or_default();
    let reached = reached(&listed, tenants);
    let known = reached.iter().find_map(|tenant| tenant.policy(id));
    let mut md = match known {
        Some(policy) => format!("**{}** · `{}` · {}\n", policy.name, policy.kind, policy.id),
        None => format!("Sysdig policy {id}\n"),
    };
    for tenant in &reached {
        let state = match tenant.policy(id) {
            None => "not in the snapshot".to_owned(),
            Some(policy) => {
                let mut state = if policy.enabled {
                    "enabled"
                } else {
                    "disabled"
                }
                .to_owned();
                if policy.managed {
                    state.push_str(", Sysdig-managed");
                }
                if known.is_some_and(|known| known.name != policy.name) {
                    state.push_str(&format!(", named {}", policy.name));
                }
                state
            }
        };
        md.push_str(&format!("\n- `{}`: {state}", tenant.tenant));
    }
    Some(md)
}

/// Hints after each line of `policies` whose `# <name>` comment does not
/// say its policies' current names, in the first tenant that has them.
pub fn inlay_hints(source: &str, tenants: &[SysdigTenantPolicies]) -> Vec<PolicyHint> {
    if tenants.is_empty() {
        return Vec::new();
    }
    let Some(block) = read_block(source) else {
        return Vec::new();
    };
    let reached = reached(&block.tenants, tenants);
    let lines: Vec<&str> = opentide_core::text::lines(source).collect();
    let mut out = Vec::new();
    let mut done: Vec<u32> = Vec::new();
    for item in &block.items {
        let row = item.range.start.line;
        if done.contains(&row) {
            continue;
        }
        done.push(row);
        let Some(line) = lines
            .get(row as usize)
            .map(|line| line.trim_end_matches('\r'))
        else {
            continue;
        };
        let Some((_, comment)) = line.split_once('#') else {
            continue;
        };
        let names: Option<Vec<&str>> = block
            .items
            .iter()
            .filter(|other| other.range.start.line == row)
            .map(|other| {
                let id = other.id?;
                reached
                    .iter()
                    .find_map(|tenant| tenant.policy(id))
                    .map(|policy| policy.name.as_str())
            })
            .collect();
        let Some(names) = names else { continue };
        let current = names.join(", ");
        if comment.trim() == current {
            continue;
        }
        #[expect(
            clippy::cast_possible_truncation,
            reason = "a line of a Tide object is far shorter than u32::MAX UTF-16 units"
        )]
        let end = line.encode_utf16().count() as u32;
        out.push(PolicyHint {
            position: Position::new(row, end),
            label: format!("now: {current}"),
        });
    }
    out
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
                    policy(201, "Cloud", "awscloudtrail", true, false),
                ],
            },
            SysdigTenantPolicies {
                tenant: "lab".to_owned(),
                policies: vec![policy(101, "Runtime", "falco", false, false)],
            },
        ]
    }

    fn rule(block: &str) -> String {
        format!("name: r\nconfigurations:\n  sysdig:\n    schema: platform::sysdig::1.1\n{block}")
    }

    fn found(source: &str) -> Vec<(String, String)> {
        diagnostics(source, &tenants())
            .into_iter()
            .map(|d| (d.code, d.field_path.unwrap_or_default().join(".")))
            .collect()
    }

    #[test]
    fn each_finding_names_its_item() {
        let source = rule("    policies:\n      - 101\n      - 103\n      - 201\n      - 999\n");
        let codes = found(&source);
        let has = |code: &str, index: usize| {
            codes.iter().any(|(c, path)| {
                c == code && *path == format!("configurations.sysdig.policies.{index}")
            })
        };
        // 101 is disabled on lab, and missing nowhere.
        assert!(has("sysdig_policy_disabled", 0), "{codes:?}");
        assert!(!has("sysdig_policy_unknown", 0), "{codes:?}");
        // 103 is managed, and lab has no 103.
        assert!(has("sysdig_policy_managed", 1), "{codes:?}");
        assert!(has("sysdig_policy_unknown", 1), "{codes:?}");
        // 201 is a cloudtrail policy for a syscall rule.
        assert!(has("sysdig_policy_type", 2), "{codes:?}");
        // 999 is nowhere.
        assert!(has("sysdig_policy_unknown", 3), "{codes:?}");
        assert_eq!(codes.len(), 6, "{codes:?}");
    }

    #[test]
    fn the_listed_tenants_are_the_ones_checked() {
        let source = rule("    tenants: [eu3]\n    policies: [101, 103]\n");
        let codes = found(&source);
        // lab is not listed: 101 is enabled on eu3, and 103 is there.
        assert_eq!(
            codes,
            [(
                "sysdig_policy_managed".to_owned(),
                "configurations.sysdig.policies.1".to_owned()
            )]
        );
    }

    #[test]
    fn a_fitting_source_and_no_snapshot_find_nothing() {
        let source = rule("    source: awscloudtrail\n    tenants: [eu3]\n    policies: [201]\n");
        assert!(found(&source).is_empty());
        assert!(diagnostics(&rule("    policies: [999]\n"), &[]).is_empty());
        // A source Sysdig does not run is another code's.
        let unknown = rule("    source: nope\n    tenants: [eu3]\n    policies: [201]\n");
        assert!(found(&unknown).is_empty());
    }

    #[test]
    fn a_message_names_the_tenants() {
        let source = rule("    policies: [103]\n");
        let messages: Vec<String> = diagnostics(&source, &tenants())
            .into_iter()
            .map(|d| d.message)
            .collect();
        assert!(
            messages
                .iter()
                .any(|m| m.contains("not in the snapshot of `lab`")),
            "{messages:?}"
        );
        assert!(
            messages
                .iter()
                .any(|m| m.contains("Sysdig-managed on `eu3`")),
            "{messages:?}"
        );
    }

    fn complete(source: &str, at: &str) -> Vec<CompletionItem> {
        let offset = source.find(at).unwrap() + at.len();
        let cursor = crate::tide::yaml_path::yaml_cursor(source, offset);
        completions(source, offset, &cursor, &tenants()).unwrap_or_default()
    }

    #[test]
    fn completion_offers_the_fitting_custom_policies() {
        let source = rule("    policies:\n      - 101\n      - \n");
        let items = complete(&source, "      - 101\n      - ");
        let labels: Vec<&str> = items.iter().map(|item| item.label.as_str()).collect();
        // 101 is written, 103 managed, 201 another type.
        assert_eq!(labels, ["Quiet · falco · 102"]);
        assert_eq!(items[0].insert_text.as_deref(), Some("102  # Quiet"));
        assert_eq!(items[0].filter_text.as_deref(), Some("Quiet 102"));
        assert_eq!(
            items[0].detail.as_deref(),
            Some("Sysdig policy, disabled on eu3")
        );
    }

    #[test]
    fn completion_in_a_flow_list_inserts_the_id_alone() {
        let source = rule("    source: awscloudtrail\n    policies: [\n");
        let items = complete(&source, "policies: [");
        let inserts: Vec<Option<&str>> = items
            .iter()
            .map(|item| item.insert_text.as_deref())
            .collect();
        assert_eq!(inserts, [Some("201")]);
        assert_eq!(items[0].detail.as_deref(), Some("Sysdig policy on eu3"));
    }

    #[test]
    fn completion_is_the_block_policies_only() {
        let source = rule("    priority: \n");
        let offset = source.find("priority: ").unwrap() + "priority: ".len();
        let cursor = crate::tide::yaml_path::yaml_cursor(&source, offset);
        assert!(completions(&source, offset, &cursor, &tenants()).is_none());
        let source = rule("    policies:\n      - \n");
        let offset = source.len() - 1;
        let cursor = crate::tide::yaml_path::yaml_cursor(&source, offset);
        assert!(completions(&source, offset, &cursor, &[]).is_none());
    }

    #[test]
    fn a_source_is_read_from_the_lines_of_a_block_being_typed() {
        let source = "configurations:\n  sysdig:\n    source: \"okta\"  # x\n    policies: [1,\n  other:\n    source: no\n";
        assert_eq!(source_by_lines(source), "okta");
        assert_eq!(
            source_by_lines("configurations:\n  sysdig:\n    policies: [\n"),
            "syscall"
        );
        // A sibling block ends the block, whatever the length of its name.
        for sibling in ["splunk", "carbon_black_cloud", "s1"] {
            let source = format!(
                "configurations:\n  sysdig:\n    priority: x\n  {sibling}:\n    source: y\n"
            );
            assert_eq!(source_by_lines(&source), "syscall", "{sibling}");
        }
    }

    #[test]
    fn a_line_and_an_id_are_read_at_an_offset() {
        assert_eq!(line_at("ab\ncd\r\nef", 4), (3, "cd"));
        assert_eq!(line_at("ab\ncd", 0), (0, "ab"));
        assert_eq!(line_at("ab\ncd", 99), (3, "cd"));
        assert_eq!(id_at("101", 0), Some(101));
        assert_eq!(id_at("101", 3), Some(101));
        assert_eq!(id_at("x\n  - 205  # a", 8), Some(205));
        assert_eq!(id_at("x\n  - 205  # a", 12), None);
    }

    #[test]
    fn a_block_item_with_a_comment_inserts_the_id_alone() {
        let source = rule("    policies:\n      -   # to pick\n");
        let items = complete(&source, "      - ");
        assert!(!items.is_empty());
        assert!(
            items.iter().all(|item| !item
                .insert_text
                .as_deref()
                .unwrap_or_default()
                .contains('#')),
            "{items:?}"
        );
    }

    fn hover_at(source: &str, at: &str) -> Option<String> {
        let offset = source.find(at).unwrap() + 1;
        let cursor = crate::tide::yaml_path::yaml_cursor(source, offset);
        hover(source, offset, &cursor, &tenants())
    }

    #[test]
    fn hover_names_the_policy_and_its_state_per_tenant() {
        let source = rule("    policies:\n      - 101  # Runtime\n      - 999\n");
        let md = hover_at(&source, "101").unwrap();
        assert_eq!(
            md,
            "**Runtime** · `falco` · 101\n\n- `eu3`: enabled\n- `lab`: disabled"
        );
        let md = hover_at(&source, "999").unwrap();
        assert_eq!(
            md,
            "Sysdig policy 999\n\n- `eu3`: not in the snapshot\n- `lab`: not in the snapshot"
        );
        assert!(hover_at(&source, "Runtime").is_none());
        // An integer outside `policies` is not a policy.
        assert!(hover_at(&source, "1.1").is_none());
    }

    #[test]
    fn hover_says_a_managed_policy_and_another_name() {
        let mut both = tenants();
        both[1]
            .policies
            .push(policy(103, "Renamed", "falco", true, true));
        let source = rule("    policies: [103]\n");
        let offset = source.find("103").unwrap();
        let cursor = crate::tide::yaml_path::yaml_cursor(&source, offset);
        let md = hover(&source, offset, &cursor, &both).unwrap();
        assert!(
            md.ends_with(
                "- `eu3`: enabled, Sysdig-managed\n- `lab`: enabled, Sysdig-managed, named Renamed"
            ),
            "{md}"
        );
    }

    #[test]
    fn a_stale_name_comment_gets_the_current_name() {
        let source = rule(
            "    policies:\n      - 101  # Old name\n      - 102  # Quiet\n      - 999  # Gone\n",
        );
        let hints = inlay_hints(&source, &tenants());
        assert_eq!(
            hints,
            [PolicyHint {
                // `      - 101  # Old name` is 23 characters.
                position: Position::new(5, 23),
                label: "now: Runtime".to_owned(),
            }]
        );
        let flow = rule("    policies: [101, 102]  # Runtime\n");
        let hints = inlay_hints(&flow, &tenants());
        assert_eq!(hints.len(), 1);
        assert_eq!(hints[0].label, "now: Runtime, Quiet");
        assert!(
            inlay_hints(
                &rule("    policies: [101, 102]  # Runtime, Quiet\n"),
                &tenants()
            )
            .is_empty()
        );
        assert!(inlay_hints(&rule("    policies:\n      - 101\n"), &tenants()).is_empty());
    }
}
