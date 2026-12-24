//! `opentide generate explorer`: the static
//! explorer site's two documents, `explorer.bundle.json` (every object, a
//! summary of each, the threat chains and the deployment statuses) and
//! `explorer.search.json` (one search document per summary), and, when asked
//! for, `explorer.visibility.json` ([`super::visibility`]).
//!
//! The explorer reads them as data: each is serde_json's compact line.

use std::collections::{HashMap, HashSet};
use std::path::Path;

use indexmap::IndexMap;
use opentide_workspace::Index;
use opentide_workspace::coverage::RuleTechniques;
use opentide_workspace::index::fold_uuid;

use super::{Cause, Output, PhaseError};
use crate::json::{Json, Object};

/// The bundle's file name.
pub const BUNDLE: &str = "explorer.bundle.json";
/// The search index's file name.
pub const SEARCH: &str = "explorer.search.json";
/// The visibility export's file name, written only when asked for.
pub const VISIBILITY: &str = "explorer.visibility.json";
/// The marking of the visibility export unless one is given.
pub const DEFAULT_TLP: &str = "amber";
/// The markings `--visibility-tlp` takes.
pub const TLP_CHOICES: [&str; 5] = ["clear", "green", "amber", "amber+strict", "red"];

/// How much of an object's JSON a search document carries.
const CONTENT_LIMIT: usize = 4000;

/// The families of the bundle's `models`, in its order.
const FAMILIES: [&str; 4] = ["threat", "objective", "signal", "rule"];

/// Every object of `index` as the bundle holds it: by family, then by UUID
/// in index order. A signal is its mapping with `owner`, the objective it is
/// defined in.
fn models(index: &Index) -> IndexMap<&'static str, Object> {
    let mut models: IndexMap<&'static str, Object> = IndexMap::new();
    for family in FAMILIES {
        let mut bucket = Object::new();
        if family == "signal" {
            for (uuid, signal) in &index.signals {
                let Json::Object(mut body) = Json::from_node(signal.node.node()) else {
                    continue;
                };
                body.insert("owner".into(), Json::Str(signal.owner.clone()));
                bucket.insert(uuid.clone(), Json::Object(body));
            }
        } else if let Some(objects) = index.objects.get(family) {
            for (uuid, object) in objects {
                if let Some(root) = object.root() {
                    bucket.insert(uuid.clone(), Json::from_node(root));
                }
            }
        }
        models.insert(family, bucket);
    }
    models
}

/// The object at *key* of *body*; anything else is no section.
fn section<'j>(body: &'j Json, key: &str) -> Option<&'j Object> {
    body.get(key).and_then(Json::as_object)
}

/// The type an object's body says it is: its schema's prefix,
/// else the first section it has.
fn infer_type(body: &Json) -> Option<String> {
    if let Some(Json::Str(schema)) = section(body, "metadata").and_then(|m| m.get("schema")) {
        return Some(schema.split("::").next().unwrap_or_default().to_owned());
    }
    let has = |key: &str| body.get(key).is_some_and(Json::is_filled);
    if has("configurations") {
        Some("rule".into())
    } else if has("objective") {
        Some("objective".into())
    } else if has("threat") {
        Some("threat".into())
    } else if has("signal") || has("owner") {
        Some("signal".into())
    } else {
        None
    }
}

/// A rule's deployment status: `PRODUCTION` when one platform
/// says so, else `STAGING`, else the first platform's.
fn status(body: &Json) -> Json {
    let statuses: Vec<String> = section(body, "configurations")
        .into_iter()
        .flat_map(|configurations| configurations.values())
        .map(|configuration| {
            configuration
                .get("status")
                .map(Json::to_text)
                .unwrap_or_default()
                .to_uppercase()
        })
        .collect();
    for wanted in ["PRODUCTION", "STAGING"] {
        if statuses.iter().any(|status| status == wanted) {
            return Json::from(wanted);
        }
    }
    statuses.into_iter().next().map_or(Json::Null, Json::Str)
}

/// A threat's actors' names, as written.
fn actors(body: &Json) -> Vec<Json> {
    let from_threat = section(body, "threat")
        .and_then(|threat| threat.get("actors"))
        .filter(|actors| actors.is_filled());
    let list = from_threat.or_else(|| body.get("actors").filter(|actors| actors.is_filled()));
    let Some(Json::Array(items)) = list else {
        return Vec::new();
    };
    items
        .iter()
        .filter_map(|actor| match actor.get("name") {
            Some(Json::Str(name)) if !name.is_empty() => Some(Json::Str(name.clone())),
            _ => None,
        })
        .collect()
}

/// The names a reference field writes: a list's strings, or the one string in its place. A
/// mapping, a number or a blank names nothing.
fn named(field: Option<&Json>) -> impl Iterator<Item = &str> {
    let items = match field {
        Some(Json::Array(items)) => items.as_slice(),
        Some(one) => std::slice::from_ref(one),
        None => &[],
    };
    items
        .iter()
        .filter_map(Json::as_str)
        .filter(|name| !name.is_empty())
}

/// The relations signal reuse adds (RFC 0011, "Coverage"): between objectives, one for each
/// distinct objective that owns a signal another binds, counted once however the two are tied
/// (a mutual binding is one relation, not two), and between a rule and each objective it covers
/// other than by naming it: those that include a signal it implements, and the owner of the
/// signal it names. Built once per bundle, by lower-case UUID.
#[derive(Debug, Default)]
struct Reuse {
    /// The objectives each objective binds a signal of, or has a signal of its own bound by.
    related: HashMap<String, HashSet<String>>,
    /// How many objectives each rule covers without naming them.
    rule_covered: HashMap<String, usize>,
    /// How many rules cover each objective without naming it.
    objective_covered: HashMap<String, usize>,
}

impl Reuse {
    fn new(index: &Index) -> Self {
        use opentide_workspace::coverage::{bound_owners, bucket, rule_coverage_index};
        let mut found = Self::default();
        for (uuid, objective) in bucket(index, "objective") {
            let uuid = opentide_core::ids::fold_case(uuid).into_owned();
            for owner in bound_owners(objective, index) {
                found
                    .related
                    .entry(owner.clone())
                    .or_default()
                    .insert(uuid.clone());
                found.related.entry(uuid.clone()).or_default().insert(owner);
            }
        }
        for (rule, covered) in rule_coverage_index(index) {
            // A rule that names a signal covers the signal's owner, which it does not name.
            let scoped = usize::from(covered.scope.is_some());
            found
                .rule_covered
                .insert(rule, covered.indirect.len() + scoped);
            if covered.scope.is_some() {
                *found.objective_covered.entry(covered.direct).or_default() += 1;
            }
            for entry in covered.indirect {
                *found.objective_covered.entry(entry.objective).or_default() += 1;
            }
        }
        found
    }

    /// What reuse adds to the related count of an object, by its type.
    fn count(&self, uuid: &str, kind: Option<&str>) -> usize {
        match kind {
            Some("objective") => {
                let lower = opentide_core::ids::fold_case(uuid);
                let lower = lower.as_ref();
                self.related.get(lower).map_or(0, HashSet::len)
                    + self.objective_covered.get(lower).copied().unwrap_or(0)
            }
            Some("rule") => self.rule_covered.get(uuid).copied().unwrap_or(0),
            _ => 0,
        }
    }
}

/// How many objects `uuid` is linked to: the threats an
/// objective names, a signal's or rule's parent, and every object that names
/// it as one of those.
fn related_count(uuid: &str, flat: &Object, reuse: &Reuse) -> i64 {
    let Some(body) = flat.get(uuid) else {
        return 0;
    };
    let parent = |body: &Json| -> [Option<String>; 2] {
        [
            body.get("owner")
                .and_then(|v| v.as_str())
                .map(str::to_owned),
            body.get("detection_model")
                .and_then(|v| v.as_str())
                .map(str::to_owned),
        ]
    };
    let mut count = 0i64;
    let folded = fold_uuid(uuid);
    let uuid = folded.as_ref();
    match infer_type(body).as_deref() {
        Some("objective") => {
            let threats = section(body, "objective").and_then(|o| o.get("threats"));
            count += i64::try_from(named(threats).count()).unwrap_or(i64::MAX);
        }
        Some("signal" | "rule") => {
            let owner = body.get("owner").filter(|v| v.is_name());
            if owner
                .or_else(|| body.get("detection_model"))
                .is_some_and(Json::is_name)
            {
                count += 1;
            }
        }
        _ => {}
    }
    for other in flat.values() {
        let links = match infer_type(other).as_deref() {
            // A reference names its object without regard to case (RFC 0011).
            Some("objective") => named(section(other, "objective").and_then(|o| o.get("threats")))
                .any(|threat| fold_uuid(threat) == uuid),
            Some("signal" | "rule") => parent(other)
                .iter()
                .flatten()
                .any(|parent| fold_uuid(parent) == uuid),
            _ => false,
        };
        count += i64::from(links);
    }
    count + i64::try_from(reuse.count(uuid, infer_type(body).as_deref())).unwrap_or(i64::MAX)
}

/// The deployment status of every rule on every platform.
fn staging_index(rules: &Object) -> Json {
    let mut deployments = Object::new();
    let mut summary: IndexMap<String, [i64; 3]> = IndexMap::new();
    let mut staging: Vec<String> = Vec::new();
    let mut production: Vec<String> = Vec::new();
    for (uuid, body) in rules {
        let mut statuses = Object::new();
        for (platform, configuration) in section(body, "configurations").into_iter().flatten() {
            let status = configuration
                .get("status")
                .map_or_else(|| "UNKNOWN".to_owned(), Json::to_text)
                .to_uppercase();
            let counts = summary.entry(platform.clone()).or_insert([0; 3]);
            match status.as_str() {
                "PRODUCTION" => {
                    counts[0] += 1;
                    production.push(uuid.clone());
                }
                "STAGING" => {
                    counts[1] += 1;
                    staging.push(uuid.clone());
                }
                _ => counts[2] += 1,
            }
            statuses.insert(platform.clone(), Json::Str(status));
        }
        deployments.insert(uuid.clone(), Json::Object(statuses));
    }
    let sorted_unique = |mut list: Vec<String>| -> Json {
        list.sort();
        list.dedup();
        Json::Array(list.into_iter().map(Json::Str).collect())
    };
    let mut platform_summary = Object::new();
    for (platform, [production, staging, other]) in summary {
        let mut counts = Object::new();
        counts.insert("production".into(), Json::Int(production));
        counts.insert("staging".into(), Json::Int(staging));
        counts.insert("other".into(), Json::Int(other));
        platform_summary.insert(platform, Json::Object(counts));
    }
    let mut index = Object::new();
    index.insert("deployments".into(), Json::Object(deployments));
    index.insert("platformSummary".into(), Json::Object(platform_summary));
    index.insert("stagingObjects".into(), sorted_unique(staging));
    index.insert("productionObjects".into(), sorted_unique(production));
    Json::Object(index)
}

/// `{threat: {relation: [vector, ...]}}` from each threat's
/// `threat.chaining`, keyed by its
/// `metadata.uuid`.
fn chaining(threats: &Object) -> Json {
    let mut chains: IndexMap<String, IndexMap<String, Vec<Json>>> = IndexMap::new();
    // A vector names its threat in any case: it is listed by the threat's own UUID, the first
    // of those that fold together.
    let mut own: HashMap<std::borrow::Cow<'_, str>, &str> = HashMap::new();
    for uuid in threats.keys() {
        own.entry(fold_uuid(uuid)).or_insert(uuid.as_str());
    }
    for threat in threats.values() {
        let Some(uuid) = section(threat, "metadata")
            .and_then(|metadata| metadata.get("uuid"))
            .filter(|uuid| uuid.is_name())
        else {
            continue;
        };
        let Some(Json::Array(links)) = section(threat, "threat")
            .and_then(|section| section.get("chaining"))
            .filter(|links| links.is_filled())
        else {
            continue;
        };
        let relations = chains.entry(uuid.to_text()).or_default();
        for link in links {
            let (Some(relation), Some(vector)) = (
                link.get("relation").filter(|value| value.is_name()),
                link.get("vector").filter(|value| value.is_name()),
            ) else {
                continue;
            };
            let vector = match vector {
                Json::Str(text) => own
                    .get(fold_uuid(text).as_ref())
                    .map_or_else(|| vector.clone(), |own| Json::Str((*own).to_owned())),
                other => other.clone(),
            };
            let vectors = relations.entry(relation.to_text()).or_default();
            if !vectors.contains(&vector) {
                vectors.push(vector);
            }
        }
    }
    Json::Object(
        chains
            .into_iter()
            .map(|(uuid, relations)| {
                (
                    uuid,
                    Json::Object(
                        relations
                            .into_iter()
                            .map(|(relation, vectors)| (relation, Json::Array(vectors)))
                            .collect(),
                    ),
                )
            })
            .collect(),
    )
}

fn strings(items: Vec<String>) -> Json {
    Json::Array(items.into_iter().map(Json::Str).collect())
}

/// One object's summary, its fields in a fixed order.
fn summary(
    walks: &crate::attack::Resolver<'_>,
    uuid: &str,
    body: &Json,
    kind: &str,
    flat: &Object,
    rules: &IndexMap<String, RuleTechniques>,
    reuse: &Reuse,
) -> Result<Json, Cause> {
    let metadata = |key: &str| {
        section(body, "metadata")
            .and_then(|metadata| metadata.get(key))
            .cloned()
            .unwrap_or(Json::Null)
    };
    let name = body
        .get("name")
        .filter(|name| name.is_name())
        .cloned()
        .unwrap_or_else(|| Json::from(uuid));
    // Resolved for every object, rules included (their techniques are read
    // below instead), so an object the walk cannot read fails the run.
    let resolved = walks.techniques(uuid).map_err(Cause::from)?;
    // A rule covers its own techniques and those it inherits, as `info coverage` counts them.
    let techniques = match rules.get(uuid).filter(|_| kind == "rule") {
        Some(found) => found.own.iter().chain(&found.inherited).cloned().collect(),
        None => resolved,
    };
    let platforms = if kind == "rule" {
        section(body, "configurations")
            .into_iter()
            .flat_map(|configurations| configurations.keys())
            .map(|key| key.replace('_', " "))
            .collect()
    } else {
        Vec::new()
    };
    let mut entry = Object::new();
    entry.insert("uuid".into(), Json::from(uuid));
    entry.insert("type".into(), Json::from(kind));
    entry.insert("name".into(), name);
    entry.insert("schema".into(), metadata("schema"));
    entry.insert("version".into(), metadata("version"));
    entry.insert("tlp".into(), metadata("tlp"));
    entry.insert(
        "status".into(),
        if kind == "rule" {
            status(body)
        } else {
            Json::Null
        },
    );
    entry.insert("techniques".into(), strings(techniques));
    entry.insert(
        "actors".into(),
        Json::Array(if kind == "threat" {
            actors(body)
        } else {
            Vec::new()
        }),
    );
    entry.insert(
        "relatedCount".into(),
        Json::Int(related_count(uuid, flat, reuse)),
    );
    entry.insert("platforms".into(), strings(platforms));
    Ok(Json::Object(entry))
}

/// The bundle, made at `generated_at`.
///
/// # Errors
///
/// An object whose techniques cannot be resolved (an objective without its
/// `objective` section): ``missing key `objective` while rendering <uuid>``.
pub fn bundle(index: &Index, generated_at: &str) -> Result<Json, PhaseError> {
    let models = models(index);
    let mut flat = Object::new();
    for bucket in models.values() {
        for (uuid, body) in bucket {
            flat.insert(uuid.clone(), body.clone());
        }
    }
    let empty = Object::new();
    let bucket = |family: &str| models.get(family).unwrap_or(&empty);
    let chains = chaining(bucket("threat"));
    let staging = staging_index(bucket("rule"));
    let rule_techniques = opentide_workspace::coverage::rule_technique_index(index);
    let walks = crate::attack::Resolver::new(index);
    let reuse = Reuse::new(index);
    let mut summaries = Vec::new();
    for (uuid, body) in &flat {
        let Some(kind) = infer_type(body) else {
            continue;
        };
        summaries.push(
            summary(&walks, uuid, body, &kind, &flat, &rule_techniques, &reuse)
                .map_err(|cause| PhaseError::rendering(uuid, &cause))?,
        );
    }
    let signals: Object = bucket("signal")
        .iter()
        .filter(|(_, body)| body.as_object().is_some())
        .map(|(uuid, body)| (uuid.clone(), body.clone()))
        .collect();
    let mut document = Object::new();
    document.insert("version".into(), Json::from("0.1.0"));
    document.insert("generatedAt".into(), Json::from(generated_at));
    document.insert(
        "models".into(),
        Json::Object(
            models
                .into_iter()
                .map(|(family, bucket)| (family.to_owned(), Json::Object(bucket)))
                .collect(),
        ),
    );
    document.insert("flatIndex".into(), Json::Object(flat));
    document.insert("chaining".into(), chains);
    document.insert("signals".into(), Json::Object(signals));
    document.insert("summaries".into(), Json::Array(summaries));
    document.insert("stagingIndex".into(), staging);
    Ok(Json::Object(document))
}

/// The search documents of a bundle: each
/// summary's fields and the first 4000 characters of its object's JSON.
pub fn search(bundle: &Json) -> Json {
    let empty = Object::new();
    let flat = bundle
        .get("flatIndex")
        .and_then(Json::as_object)
        .unwrap_or(&empty);
    let summaries = match bundle.get("summaries") {
        Some(Json::Array(items)) => items.as_slice(),
        _ => &[],
    };
    let documents = summaries
        .iter()
        .map(|summary| {
            let field = |key: &str| summary.get(key).cloned().unwrap_or(Json::Null);
            let uuid = field("uuid");
            let body = uuid
                .as_str()
                .and_then(|uuid| flat.get(uuid))
                .cloned()
                .unwrap_or_else(|| Json::Object(Object::new()));
            let content: String = body.to_compact().chars().take(CONTENT_LIMIT).collect();
            let status = summary
                .get("status")
                .filter(|status| status.is_filled())
                .cloned()
                .unwrap_or_else(|| Json::from(""));
            let mut document = Object::new();
            document.insert("id".into(), uuid.clone());
            document.insert("uuid".into(), uuid);
            document.insert("type".into(), field("type"));
            document.insert("name".into(), field("name"));
            document.insert("techniques".into(), field("techniques"));
            document.insert("actors".into(), field("actors"));
            document.insert("platforms".into(), field("platforms"));
            document.insert("status".into(), status);
            document.insert("relatedCount".into(), field("relatedCount"));
            document.insert("content".into(), Json::Str(content));
            Json::Object(document)
        })
        .collect();
    let mut index = Object::new();
    index.insert("documents".into(), Json::Array(documents));
    Json::Object(index)
}

/// The visibility export: `report` (a JSON object) after its marking and
/// when it was made.
pub fn visibility(report: Json, generated_at: &str, tlp: &str) -> Json {
    let mut document = Object::new();
    document.insert("version".into(), Json::from("1.0"));
    document.insert("generatedAt".into(), Json::from(generated_at));
    document.insert("tlp".into(), Json::from(tlp));
    if let Json::Object(report) = report {
        document.extend(report);
    }
    Json::Object(document)
}

/// The bundle and the search index, in `dir`, in the order they are written.
///
/// # Errors
///
/// See [`bundle`].
pub fn outputs(index: &Index, dir: &Path, generated_at: &str) -> Result<Vec<Output>, PhaseError> {
    let bundle = bundle(index, generated_at)?;
    let search = search(&bundle);
    Ok(vec![
        Output::text(dir.join(BUNDLE), bundle.to_compact()),
        Output::text(dir.join(SEARCH), search.to_compact()),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn index_of(objects: &[(&str, &str, &str)]) -> Index {
        let mut index = Index::default();
        for (family, uuid, text) in objects {
            index.objects.entry((*family).to_owned()).or_default();
            index.overlay(
                family,
                uuid,
                PathBuf::from(format!("{uuid}.yaml")),
                std::sync::Arc::new(opentide_schema::node::load(text).unwrap()),
            );
        }
        index.rebuild_signals();
        index
    }

    fn corpus() -> Index {
        index_of(&[
            (
                "threat",
                "t1",
                concat!(
                    "name: Threat\nmetadata: {uuid: t1, schema: 'threat::1.0', version: 1, tlp: clear}\n",
                    "threat: {mitre_attack: [T1059], actors: [{name: 'att&ck::G0006'}, {name: ''}, x], ",
                    "chaining: [{relation: leads_to, vector: t9}, {relation: leads_to, vector: t9}, {vector: t8}]}\n",
                ),
            ),
            (
                "objective",
                "o1",
                "name: Objective\nmetadata: {uuid: o1, schema: 'objective::1.0'}\n\
                 objective: {threats: [t1], signals: [{uuid: s1, name: Signal}]}\n",
            ),
            (
                "rule",
                "r1",
                "name: Rule é\nmetadata: {uuid: r1, schema: 'rule::1.0'}\ndetection_model: o1\n\
                 configurations: {sentinel: {status: staging}, carbon_black_cloud: {status: PRODUCTION}}\n",
            ),
            (
                "rule",
                "r2",
                "metadata: {uuid: r2}\ndetection_model: s1\nconfigurations: {splunk: {}}\n",
            ),
        ])
    }

    #[test]
    fn the_bundle_summarises_every_object_and_links() {
        let bundle = bundle(&corpus(), "now").unwrap();
        let summaries = match bundle.get("summaries") {
            Some(Json::Array(items)) => items.clone(),
            _ => panic!("no summaries"),
        };
        let uuids: Vec<&str> = summaries
            .iter()
            .map(|s| s.get("uuid").unwrap().as_str().unwrap())
            .collect();
        assert_eq!(uuids, ["t1", "o1", "s1", "r1", "r2"]);
        let by = |uuid: &str| summaries[uuids.iter().position(|u| *u == uuid).unwrap()].clone();
        assert_eq!(
            by("t1").get("actors"),
            Some(&Json::Array(vec![Json::from("att&ck::G0006")]))
        );
        // t1: named by o1's threats.
        assert_eq!(by("t1").get("relatedCount"), Some(&Json::Int(1)));
        // o1: its threat, s1's owner, r1's model, and r2, which implements s1 (RFC 0011).
        assert_eq!(by("o1").get("relatedCount"), Some(&Json::Int(4)));
        assert_eq!(by("s1").get("type"), Some(&Json::from("signal")));
        assert_eq!(
            by("s1").get("techniques"),
            Some(&strings(vec!["T1059".into()]))
        );
        assert_eq!(by("r1").get("status"), Some(&Json::from("PRODUCTION")));
        assert_eq!(
            by("r1").get("platforms"),
            Some(&strings(vec![
                "sentinel".into(),
                "carbon black cloud".into()
            ]))
        );
        assert_eq!(by("r2").get("name"), Some(&Json::from("r2")));
        assert_eq!(by("r2").get("status"), Some(&Json::from("")));
        let chains = bundle.get("chaining").unwrap();
        assert_eq!(chains.to_compact(), "{\"t1\":{\"leads_to\":[\"t9\"]}}");
        let staging = bundle.get("stagingIndex").unwrap();
        assert_eq!(
            staging.to_compact(),
            "{\"deployments\":{\"r1\":{\"sentinel\":\"STAGING\",\"carbon_black_cloud\":\"PRODUCTION\"},\"r2\":{\"splunk\":\"UNKNOWN\"}},\
             \"platformSummary\":{\"sentinel\":{\"production\":0,\"staging\":1,\"other\":0},\"carbon_black_cloud\":{\"production\":1,\"staging\":0,\"other\":0},\"splunk\":{\"production\":0,\"staging\":0,\"other\":1}},\
             \"stagingObjects\":[\"r1\"],\"productionObjects\":[\"r1\"]}"
        );
        let signal = bundle.get("signals").unwrap().get("s1").unwrap();
        assert_eq!(signal.get("owner"), Some(&Json::from("o1")));
    }

    /// Every reference in upper case reads as it does in lower case (RFC 0011, #4071): the same
    /// related counts, and a chaining vector listed by the threat's own UUID.
    #[test]
    fn a_reference_in_upper_case_counts_and_lists_as_one_in_lower_case() {
        let text = |threats: &str, vector: &str, model: &str| {
            index_of(&[
                (
                    "threat",
                    "t1",
                    &format!(
                        "name: T\nmetadata: {{uuid: t1, schema: 'threat::1.0'}}\nthreat: {{mitre_attack: [T1059], chaining: [{{relation: leads_to, vector: {vector}}}]}}\n"
                    ),
                ),
                (
                    "threat",
                    "t9",
                    "name: T9\nmetadata: {uuid: t9, schema: 'threat::1.0'}\nthreat: {mitre_attack: [T1059]}\n",
                ),
                (
                    "objective",
                    "o1",
                    &format!(
                        "name: O\nmetadata: {{uuid: o1, schema: 'objective::1.0'}}\nobjective: {{threats: [{threats}], signals: [{{uuid: s1}}]}}\n"
                    ),
                ),
                (
                    "rule",
                    "r1",
                    &format!(
                        "name: R\nmetadata: {{uuid: r1, schema: 'rule::1.0'}}\ndetection_model: {model}\n"
                    ),
                ),
            ])
        };
        let lower = text("t1", "t9", "o1");
        let upper = text("T1", "T9", "O1");
        assert_eq!(related_counts(&upper), related_counts(&lower));
        assert_eq!(related_counts(&upper)["t1"], Some(Json::Int(1)));
        assert_eq!(related_counts(&upper)["o1"], Some(Json::Int(3)));
        let chains = |index: &Index| {
            bundle(index, "now")
                .unwrap()
                .get("chaining")
                .unwrap()
                .to_compact()
        };
        assert_eq!(chains(&upper), "{\"t1\":{\"leads_to\":[\"t9\"]}}");
        assert_eq!(chains(&upper), chains(&lower));
    }

    fn related_counts(index: &Index) -> HashMap<String, Option<Json>> {
        let bundle = bundle(index, "now").unwrap();
        let Some(Json::Array(summaries)) = bundle.get("summaries") else {
            panic!("no summaries")
        };
        summaries
            .iter()
            .filter_map(|s| {
                Some((
                    s.get("uuid")?.as_str()?.to_owned(),
                    s.get("relatedCount").cloned(),
                ))
            })
            .collect()
    }

    #[test]
    fn a_reference_is_one_relation_between_the_consumer_and_the_owner() {
        let objective = |uuid: &str, threats: &str, signals: &str| {
            (
                "objective",
                uuid.to_owned(),
                format!(
                    "name: {uuid}\nmetadata: {{uuid: {uuid}, schema: 'objective::1.1'}}\n\
                     objective: {{threats: [{threats}], signals: [{signals}]}}\n"
                ),
            )
        };
        let objects = [
            objective("o1", "", "{uuid: s1, name: A}, {uuid: s2, name: B}"),
            // Three bindings of the owner's two signals (one in capitals), an empty one and one
            // that resolves to nothing: one relation, to o1.
            objective(
                "o2",
                "t1",
                "{reuse: S1}, {reuse: s1}, {reuse: s2}, {reuse: ''}, {reuse: gone}",
            ),
            objective("o3", "", "{reuse: s1}"),
            // An objective's binding of its own signal is no relation.
            objective("o4", "", "{uuid: s4, name: D}, {reuse: s4}"),
            (
                "rule",
                "r1".to_owned(),
                "name: r1\nmetadata: {uuid: r1, schema: 'rule::1.0'}\ndetection_model: o1\n"
                    .to_owned(),
            ),
        ];
        let objects: Vec<(&str, &str, &str)> = objects
            .iter()
            .map(|(family, uuid, text)| (*family, uuid.as_str(), text.as_str()))
            .collect();
        let counts = related_counts(&index_of(&objects));
        // o1: its two signals and the rule naming it, as before, and the two objectives that bind
        // them, once each however many signals they bind.
        assert_eq!(counts["o1"], Some(Json::Int(5)));
        // o2: one threat, one owner, and the rule that covers it through a shared signal.
        assert_eq!(counts["o2"], Some(Json::Int(3)));
        // o3: one owner, and the same rule.
        assert_eq!(counts["o3"], Some(Json::Int(2)));
        // o4: its own signal, and nothing for binding it.
        assert_eq!(counts["o4"], Some(Json::Int(1)));
        // r1: the objective it names, and each of the two it covers indirectly, once.
        assert_eq!(counts["r1"], Some(Json::Int(3)));
    }

    /// RFC 0011, Coverage: each covered objective is counted once. Two objectives that bind each
    /// other's signals are one relation each, not two.
    #[test]
    fn a_mutual_binding_is_one_relation() {
        let objective = |uuid: &str, signals: &str| {
            (
                "objective",
                uuid.to_owned(),
                format!(
                    "name: {uuid}\nmetadata: {{uuid: {uuid}, schema: 'objective::1.1'}}\n\
                     objective: {{threats: [], signals: [{signals}]}}\n"
                ),
            )
        };
        let objects = [
            objective("oa", "{uuid: sa, name: A}, {reuse: sb}"),
            objective("ob", "{uuid: sb, name: B}, {reuse: sa}"),
        ];
        let objects: Vec<(&str, &str, &str)> = objects
            .iter()
            .map(|(family, uuid, text)| (*family, uuid.as_str(), text.as_str()))
            .collect();
        let counts = related_counts(&index_of(&objects));
        // Its own signal, and the other objective once.
        assert_eq!(counts["oa"], Some(Json::Int(2)));
        assert_eq!(counts["ob"], Some(Json::Int(2)));
    }

    /// RFC 0011, Coverage: a rule that names a signal covers the signal's owner, which it does
    /// not name: the rule counts the objective, and the objective counts the rule, once.
    #[test]
    fn a_rule_that_names_a_signal_and_the_signals_owner_count_each_other() {
        let objects = [
            (
                "objective",
                "o1",
                "name: o1\nmetadata: {uuid: o1, schema: 'objective::1.1'}\n\
                 objective: {threats: [], signals: [{uuid: s1, name: A}]}\n",
            ),
            (
                "rule",
                "r1",
                "name: r1\nmetadata: {uuid: r1, schema: 'rule::1.0'}\ndetection_model: s1\n",
            ),
        ];
        let counts = related_counts(&index_of(&objects));
        // o1: its signal, and the rule that implements it.
        assert_eq!(counts["o1"], Some(Json::Int(2)));
        // s1: its owner, and the rule.
        assert_eq!(counts["s1"], Some(Json::Int(2)));
        // r1: the signal it names, and the objective that owns it.
        assert_eq!(counts["r1"], Some(Json::Int(2)));
    }

    #[test]
    fn a_rules_summary_lists_its_own_techniques_then_those_it_inherits() {
        let index = index_of(&[
            (
                "objective",
                "o1",
                "name: o1\nmetadata: {uuid: o1, schema: 'objective::1.0'}\nobjective: {mitre_attack: [T1059]}\n",
            ),
            (
                "rule",
                "r1",
                "name: r1\nmetadata: {uuid: r1, schema: 'rule::1.0'}\ndetection_model: o1\ntechniques: [T1021]\n",
            ),
        ]);
        let bundle = bundle(&index, "now").unwrap();
        let Some(Json::Array(summaries)) = bundle.get("summaries") else {
            panic!("no summaries")
        };
        let rule = summaries
            .iter()
            .find(|summary| summary.get("uuid") == Some(&Json::from("r1")))
            .unwrap();
        assert_eq!(
            rule.get("techniques"),
            Some(&strings(vec!["T1021".into(), "T1059".into()]))
        );
    }

    #[test]
    fn a_search_document_carries_the_start_of_its_object() {
        let bundle = bundle(&corpus(), "now").unwrap();
        let search = search(&bundle);
        let Some(Json::Array(documents)) = search.get("documents") else {
            panic!("no documents");
        };
        let rule = &documents[3];
        assert_eq!(rule.get("id"), Some(&Json::from("r1")));
        let content = rule.get("content").unwrap().as_str().unwrap();
        assert!(
            content.starts_with("{\"name\":\"Rule \u{e9}\",\"metadata\":"),
            "{content}"
        );
        let long = "x".repeat(5000);
        let index = index_of(&[(
            "rule",
            "r",
            &format!("name: {long}\nconfigurations: {{a: {{}}}}\n"),
        )]);
        let search = super::search(&super::bundle(&index, "now").unwrap());
        let content = search.get("documents").and_then(|d| match d {
            Json::Array(items) => items[0].get("content").cloned(),
            _ => None,
        });
        assert_eq!(
            content.unwrap().as_str().unwrap().chars().count(),
            CONTENT_LIMIT
        );
    }

    /// `generate explorer` reads files `validate` has not passed: `threats` written as one
    /// string names one threat, not one per character, and a mapping or a blank names none, on
    /// both sides of the link.
    #[test]
    fn an_objectives_threats_count_the_same_on_both_sides() {
        let counts = |threats: &str| {
            let index = index_of(&[
                (
                    "threat",
                    "threat-1",
                    "name: T\nmetadata: {uuid: threat-1, schema: 'threat::1.0'}\nthreat: {mitre_attack: [T1059]}\n",
                ),
                (
                    "objective",
                    "o1",
                    &format!(
                        "name: O\nmetadata: {{uuid: o1, schema: 'objective::1.0'}}\nobjective: {{threats: {threats}}}\n"
                    ),
                ),
            ]);
            let bundle = bundle(&index, "now").unwrap();
            let Some(Json::Array(summaries)) = bundle.get("summaries") else {
                panic!("no summaries");
            };
            let related: Vec<Json> = summaries
                .iter()
                .map(|summary| summary.get("relatedCount").unwrap().clone())
                .collect();
            related
        };
        let linked = [Json::Int(1), Json::Int(1)];
        assert_eq!(counts("[threat-1]"), linked);
        assert_eq!(counts("threat-1"), linked);
        let unlinked = [Json::Int(0), Json::Int(0)];
        assert_eq!(counts("{threat-1: seen}"), unlinked);
        assert_eq!(counts("''"), unlinked);
    }

    #[test]
    fn an_objective_without_its_section_fails_on_the_key() {
        let index = index_of(&[(
            "objective",
            "o1",
            "name: Broken\nmetadata: {uuid: o1, schema: 'objective::1.0'}\n",
        )]);
        assert_eq!(
            bundle(&index, "now").unwrap_err().detail,
            "missing key `objective` while rendering o1"
        );
    }

    #[test]
    fn the_visibility_export_leads_with_its_marking() {
        let mut report = Object::new();
        report.insert("present".into(), Json::Bool(false));
        assert_eq!(
            visibility(Json::Object(report), "t", "red").to_compact(),
            "{\"version\":\"1.0\",\"generatedAt\":\"t\",\"tlp\":\"red\",\"present\":false}"
        );
    }
}
