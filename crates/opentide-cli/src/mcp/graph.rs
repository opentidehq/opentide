//! The `graph` tool: the catalogue's threat -> objective -> rule funnel as
//! counts, and where it is blind, small whatever the catalogue's size.
//!
//! `coverage` answers per ATT&CK technique and `get_chaining` per object;
//! neither says which threats nothing covers, so this is its own tool.

use std::collections::{BTreeMap, HashMap, HashSet};

use opentide_compile::strategy::{StatusStrategy, Statuses};
use opentide_schema::objects::FieldRole;
use opentide_schema::tree::{Node, Value};
use opentide_workspace::coverage::{bucket, rule_coverage_index, rule_objective_uuid};
use opentide_workspace::index::ReferenceKind;
use opentide_workspace::{Index, Workspace, fields};

use super::args::Args;
use super::catalog::{block_statuses, summary};
use super::tools::Context;
use crate::json::Json;

/// The levels of detail `graph` answers.
pub const DETAILS: [&str; 1] = ["summary"];

/// How many objects each gap lists; its `count` is the full number.
pub const GAP_LIMIT: usize = 25;

/// The `detail` argument, refused unless it is one of [`DETAILS`].
pub fn detail(value: &str) -> Result<(), String> {
    if DETAILS.contains(&value) {
        return Ok(());
    }
    Err(format!(
        "argument detail must be one of {}, not {value:?}",
        DETAILS.join(", ")
    ))
}

/// The statuses whose rules are in production, in `[[statuses]]` order:
/// those `deployment.toml` maps to `RELEASE`, or to `UNIVERSAL`, which a
/// release run deploys as well (`PRODUCTION` in the bundled lifecycle).
/// `DISABLEMENT` and `DELETION` are deployed by a release run too, but to
/// take the rule away: not production.
///
/// A `deployment.toml` that does not match its model is the error
/// (`deployment.toml is invalid: ...`), as `deploy_rule` reports it: no
/// rule deploys under it, so none is in production.
fn release_statuses(workspace: &Workspace) -> Result<Vec<String>, String> {
    let Statuses(statuses, invalid) = Statuses::from_resolved(&workspace.configuration().resolved);
    if let Some(invalid) = invalid {
        return Err(invalid);
    }
    Ok(statuses
        .into_iter()
        .filter(|(_, strategy)| {
            matches!(
                strategy,
                StatusStrategy::Release | StatusStrategy::Universal
            )
        })
        .map(|(name, _)| name)
        .collect())
}

/// `{count, items}`: the first [`GAP_LIMIT`] objects as `search` lists them.
fn gap(family: &str, items: &[(&str, Node<'_>)], limit: usize) -> Json {
    Json::object([
        ("count", Json::from(items.len())),
        (
            "items",
            Json::Array(
                items
                    .iter()
                    .take(limit)
                    .map(|&(uuid, body)| summary(uuid, family, body))
                    .collect(),
            ),
        ),
    ])
}

fn counted(counts: BTreeMap<String, usize>) -> Json {
    Json::Object(
        counts
            .into_iter()
            .map(|(key, count)| (key, Json::from(count)))
            .collect(),
    )
}

/// Rules' platform blocks counted by status, overall and per platform; a
/// block without a status counts as `unset`.
#[derive(Default)]
struct BlockCounts {
    by_status: BTreeMap<String, usize>,
    by_platform: BTreeMap<String, BTreeMap<String, usize>>,
}

impl BlockCounts {
    /// The counts per platform, as `{platform: {status: count}}`.
    fn platforms(&self) -> Json {
        Json::Object(
            self.by_platform
                .iter()
                .map(|(platform, counts)| (platform.clone(), counted(counts.clone())))
                .collect(),
        )
    }

    fn add(&mut self, rule: Node<'_>) {
        let Some(Value::Map(blocks)) = rule.get("configurations").map(Node::value) else {
            return;
        };
        for block in blocks {
            if !matches!(block.value.value(), Value::Map(_)) {
                continue;
            }
            let status = opentide_compile::deploy::node_status(block.value.get("status"))
                .unwrap_or_else(|| "unset".to_owned());
            *self.by_status.entry(status.clone()).or_default() += 1;
            *self
                .by_platform
                .entry(block.key.to_string())
                .or_default()
                .entry(status)
                .or_default() += 1;
        }
    }
}

/// The members of `idle` (objectives) and `no_rule` (threats) that a rule
/// covers indirectly (RFC 0011), as gaps: partly covered, whatever their own
/// rules. A gap stays what it was; these are its members that this cover
/// reaches.
fn indirectly_covered<'i>(
    index: &Index,
    idle: &[(&'i str, Node<'i>)],
    no_rule: &[(&'i str, Node<'i>)],
    objectives_of: &HashMap<&str, Vec<&str>>,
) -> [Json; 2] {
    let indirect: HashSet<String> = rule_coverage_index(index)
        .into_values()
        .flat_map(|coverage| coverage.indirect)
        .map(|covered| covered.objective)
        .collect();
    let is_indirect = |uuid: &str| indirect.contains(opentide_core::ids::fold_case(uuid).as_ref());
    let objectives: Vec<_> = idle
        .iter()
        .copied()
        .filter(|(uuid, _)| is_indirect(uuid))
        .collect();
    let threats: Vec<_> = no_rule
        .iter()
        .copied()
        .filter(|(uuid, _)| {
            objectives_of
                .get(uuid)
                .is_some_and(|covering| covering.iter().any(|objective| is_indirect(objective)))
        })
        .collect();
    [
        gap("threat", &threats, GAP_LIMIT),
        gap("objective", &objectives, GAP_LIMIT),
    ]
}

/// `graph`: the `detail` argument checked, then [`summarise`].
pub fn tool(args: &Args<'_>, context: &Context<'_>) -> Result<Json, String> {
    detail(&args.string("detail", "summary")?)?;
    let workspace = super::catalog::require(context)?;
    summarise(&workspace)
}

/// The objectives that list each threat, by the threat's own UUID: `objective.threats`, as the
/// index read the references. A threat is named in any case (RFC 0011).
fn objectives_by_threat(index: &Index) -> HashMap<&str, Vec<&str>> {
    let mut objectives_of: HashMap<&str, Vec<&str>> = HashMap::new();
    for reference in &index.references {
        if reference.kind == ReferenceKind::Threat {
            let target = reference.target.as_str();
            objectives_of
                .entry(index.canonical(target).unwrap_or(target))
                .or_default()
                .push(reference.from.as_str());
        }
    }
    objectives_of
}

/// `graph` with `detail: "summary"`; the error is why `deployment.toml`
/// does not read ([`release_statuses`]).
pub fn summarise(workspace: &Workspace) -> Result<Json, String> {
    let limit = GAP_LIMIT;
    let index = workspace.index();
    let threats = bucket(index, "threat");
    let objectives = bucket(index, "objective");
    let rules = bucket(index, "rule");
    let release = release_statuses(workspace)?;

    let objectives_of = objectives_by_threat(index);
    // Each objective's rules, a signal's rules counted for its objective;
    // and whether one of them is in production.
    let mut rules_of: HashMap<&str, usize> = HashMap::new();
    let mut released: HashSet<&str> = HashSet::new();
    let mut blocks = BlockCounts::default();
    for &(_, rule) in &rules {
        let statuses = block_statuses(rule);
        if let Some(objective) = rule_objective_uuid(rule, index) {
            *rules_of.entry(objective).or_default() += 1;
            if statuses.iter().any(|status| release.contains(status)) {
                released.insert(objective);
            }
        }
        blocks.add(rule);
    }

    let mut no_objective = Vec::new();
    let mut no_rule = Vec::new();
    let mut no_production = Vec::new();
    for &(uuid, body) in &threats {
        let covering = objectives_of.get(uuid).map_or(&[][..], Vec::as_slice);
        if covering.is_empty() {
            no_objective.push((uuid, body));
        } else if !covering.iter().any(|o| rules_of.contains_key(o)) {
            no_rule.push((uuid, body));
        } else if !covering.iter().any(|o| released.contains(o)) {
            no_production.push((uuid, body));
        }
    }
    let idle: Vec<_> = objectives
        .iter()
        .copied()
        .filter(|(uuid, _)| !rules_of.contains_key(uuid))
        .collect();

    // The threats on either end of a chaining vector; a vector naming no
    // threat of the catalogue (dangling, or another kind) counts neither.
    let known: HashSet<&str> = threats.iter().map(|&(uuid, _)| uuid).collect();
    let mut chained: HashSet<&str> = HashSet::new();
    for (uuid, relation) in &index.chaining {
        for vector in relation.values().flatten() {
            let vector = index.canonical(vector).unwrap_or(vector);
            if known.contains(uuid.as_str()) && known.contains(vector) {
                chained.insert(uuid);
                chained.insert(vector);
            }
        }
    }
    let actors: HashSet<String> = threats
        .iter()
        .flat_map(|&(_, body)| fields::role_values(body, FieldRole::Actors))
        .map(|(_, actor)| actor)
        .collect();

    let [indirect_threats, indirect_objectives] =
        indirectly_covered(index, &idle, &no_rule, &objectives_of);
    Ok(Json::object([
        (
            "counts",
            Json::object([
                ("threats", Json::from(threats.len())),
                ("objectives", Json::from(objectives.len())),
                ("rules", Json::from(rules.len())),
                ("signals", Json::from(index.signals.len())),
                ("chained_threats", Json::from(chained.len())),
                ("actors", Json::from(actors.len())),
            ]),
        ),
        (
            "release_statuses",
            Json::Array(release.iter().map(Json::str).collect()),
        ),
        ("rule_blocks_by_status", counted(blocks.by_status.clone())),
        ("rule_blocks_by_platform", blocks.platforms()),
        (
            "threats_without_objectives",
            gap("threat", &no_objective, limit),
        ),
        ("threats_without_rules", gap("threat", &no_rule, limit)),
        (
            "threats_without_production_rules",
            gap("threat", &no_production, limit),
        ),
        ("objectives_without_rules", gap("objective", &idle, limit)),
        ("threats_indirectly_covered", indirect_threats),
        ("objectives_indirectly_covered", indirect_objectives),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_summary_is_a_detail() {
        assert_eq!(detail("summary"), Ok(()));
        assert_eq!(
            detail("full"),
            Err("argument detail must be one of summary, not \"full\"".to_owned())
        );
    }

    /// A reference to an object names it in any case (RFC 0011, #4071): a threat an objective
    /// lists in capitals is covered, and one a rule implements through that objective has a rule.
    #[test]
    fn a_reference_in_capitals_covers_its_threat_and_objective() {
        let threat = "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa";
        let objective = "bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb";
        let fs = opentide_workspace::MemoryFs::new();
        fs.write("/ws/.opentide/configurations/.keep", Vec::new());
        fs.write(
            "/ws/objects/threats/t.yaml",
            format!("name: T\nmetadata: {{uuid: {threat}, schema: threat::1.0}}\nthreat:\n  mitre_attack: [T1003]\n"),
        );
        fs.write(
            "/ws/objects/objectives/o.yaml",
            format!(
                "name: O\nmetadata: {{uuid: {objective}, schema: objective::1.0}}\nobjective:\n  threats: [{}]\n",
                threat.to_uppercase()
            ),
        );
        fs.write(
            "/ws/objects/rules/r.yaml",
            format!(
                "name: R\nmetadata: {{uuid: cccccccc-cccc-4ccc-8ccc-cccccccccccc, schema: rule::1.0}}\ndetection_model: {}\n",
                objective.to_uppercase()
            ),
        );
        let workspace = Workspace::open(
            std::sync::Arc::new(fs),
            opentide_workspace::Options {
                roots: opentide_workspace::RootOptions {
                    repo: Some("/ws".into()),
                    cwd: "/ws".into(),
                    ..opentide_workspace::RootOptions::default()
                },
            },
        )
        .unwrap();
        let graph = summarise(&workspace).unwrap();
        for gap in [
            "threats_without_objectives",
            "threats_without_rules",
            "objectives_without_rules",
        ] {
            assert_eq!(
                graph.get(gap).and_then(|gap| gap.get("count")),
                Some(&Json::from(0usize)),
                "{gap}: {graph:?}"
            );
        }
    }

    /// A workspace of `files` (path under `/ws`, text) in memory.
    fn workspace_of(files: &[(&str, String)]) -> Workspace {
        let fs = opentide_workspace::MemoryFs::new();
        fs.write("/ws/.opentide/configurations/.keep", Vec::new());
        for (path, text) in files {
            fs.write(format!("/ws/{path}"), text.clone());
        }
        Workspace::open(
            std::sync::Arc::new(fs),
            opentide_workspace::Options {
                roots: opentide_workspace::RootOptions {
                    repo: Some("/ws".into()),
                    cwd: "/ws".into(),
                    ..opentide_workspace::RootOptions::default()
                },
            },
        )
        .unwrap()
    }

    fn count(graph: &Json, gap: &str) -> Json {
        graph
            .get(gap)
            .and_then(|gap| gap.get("count"))
            .cloned()
            .unwrap_or_else(|| panic!("{gap}: {graph:?}"))
    }

    /// A reference is never trimmed (RFC 0011, #4071): a threat an objective lists with blanks
    /// around its UUID is listed by no objective, and an objective a rule names so has no rule.
    #[test]
    fn a_reference_with_blanks_around_it_covers_nothing() {
        let threat = "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa";
        let objective = "bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb";
        let files = |threats: &str, model: &str| {
            [
                (
                    "objects/threats/t.yaml",
                    format!(
                        "name: T\nmetadata: {{uuid: {threat}, schema: threat::1.0}}\nthreat:\n  mitre_attack: [T1003]\n"
                    ),
                ),
                (
                    "objects/objectives/o.yaml",
                    format!(
                        "name: O\nmetadata: {{uuid: {objective}, schema: objective::1.0}}\nobjective:\n  threats: [{threats}]\n"
                    ),
                ),
                (
                    "objects/rules/r.yaml",
                    format!(
                        "name: R\nmetadata: {{uuid: cccccccc-cccc-4ccc-8ccc-cccccccccccc, schema: rule::1.0}}\ndetection_model: {model}\n"
                    ),
                ),
            ]
        };
        let graph = summarise(&workspace_of(&files(threat, objective))).unwrap();
        for gap in [
            "threats_without_objectives",
            "threats_without_rules",
            "objectives_without_rules",
        ] {
            assert_eq!(count(&graph, gap), Json::from(0usize), "{gap}: {graph:?}");
        }
        // Padded, the threat is no objective's and the objective no rule's.
        let graph = summarise(&workspace_of(&files(
            &format!("' {threat} '"),
            &format!("' {objective} '"),
        )))
        .unwrap();
        assert_eq!(
            count(&graph, "threats_without_objectives"),
            Json::from(1usize),
            "{graph:?}"
        );
        assert_eq!(
            count(&graph, "objectives_without_rules"),
            Json::from(1usize),
            "{graph:?}"
        );
        // One reference padded does not take the other along.
        let graph = summarise(&workspace_of(&files(&format!("' {threat} '"), objective))).unwrap();
        assert_eq!(
            count(&graph, "threats_without_objectives"),
            Json::from(1usize),
            "{graph:?}"
        );
        assert_eq!(
            count(&graph, "objectives_without_rules"),
            Json::from(0usize),
            "{graph:?}"
        );
    }

    /// Letters beyond ASCII are their own (RFC 0011): of the objectives `X-\u{c9}` and
    /// `x-\u{e9}`, the one that binds a signal a rule implements is covered indirectly, and the
    /// other, which binds nothing, is not taken for it by a Unicode lower case.
    #[test]
    fn objectives_whose_uuids_differ_beyond_ascii_are_covered_apart() {
        let signal = "dddddddd-dddd-4ddd-8ddd-dddddddddddd";
        let objective = |name: &str, uuid: &str, signals: &str| {
            format!(
                "name: {name}\nmetadata: {{uuid: '{uuid}', schema: objective::1.1}}\nobjective:\n  signals:\n{signals}"
            )
        };
        let owner = objective(
            "Owner",
            "bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb",
            &format!("    - {{name: S, uuid: {signal}}}\n"),
        );
        let binder = objective("Binder", "X-\u{c9}", &format!("    - reuse: {signal}\n"));
        let idle = objective(
            "Idle",
            "x-\u{e9}",
            "    - {name: Own, uuid: eeeeeeee-eeee-4eee-8eee-eeeeeeeeeeee}\n",
        );
        let workspace = workspace_of(&[
            ("objects/objectives/owner.yaml", owner),
            ("objects/objectives/binder.yaml", binder),
            ("objects/objectives/idle.yaml", idle),
            (
                "objects/rules/r.yaml",
                format!(
                    "name: R\nmetadata: {{uuid: cccccccc-cccc-4ccc-8ccc-cccccccccccc, schema: rule::1.0}}\ndetection_model: {signal}\n"
                ),
            ),
        ]);
        let graph = summarise(&workspace).unwrap();
        let covered = graph.get("objectives_indirectly_covered").unwrap();
        assert_eq!(covered.get("count"), Some(&Json::from(1usize)), "{graph:?}");
        let listed = format!("{covered:?}");
        assert!(
            listed.contains("X-\u{c9}") && !listed.contains("x-\u{e9}"),
            "{listed}"
        );
    }

    #[test]
    fn a_platform_entry_that_is_not_a_block_is_not_counted() {
        let rule = "name: R\nmetadata: {uuid: cccccccc-cccc-4ccc-8ccc-cccccccccccc, schema: rule::1.0}\nconfigurations:\n  sentinel: soon\n  splunk: {status: DEVELOPMENT}\n";
        let graph = summarise(&workspace_of(&[("objects/rules/r.yaml", rule.to_owned())])).unwrap();
        assert_eq!(
            graph.get("rule_blocks_by_platform"),
            Some(&Json::parse(r#"{"splunk": {"DEVELOPMENT": 1}}"#).unwrap())
        );
        assert_eq!(
            graph.get("rule_blocks_by_status"),
            Some(&Json::parse(r#"{"DEVELOPMENT": 1}"#).unwrap())
        );
    }
}
