//! Tide objects from the models: a rule, a threat vector, a detection
//! objective.
//!
//! [`rule`], [`threat`] and [`objective`] build a value that reads through
//! the models without a finding; [`finish`] breaks one field of about one in
//! five ([`fault`]) and writes the result as YAML.
//! [`object`] draws the kind too. A rule carries a block for any of the 14
//! platforms ([`pools`]: the blocks of the repository's
//! fixtures), with the block's own `status` and `enabled` varied.
//!
//! The fields that name another object (a rule's `detection_model`, a threat's
//! `chaining`, an objective's `threats`, a signal's `parent`) are left out:
//! only a workspace that holds the object resolves them, and a valid object
//! here is one `validate` accepts alone. #2775 draws them over a workspace.

use opentide_core::json::Json;

use super::fault::{self, Fault};
use super::{Draw, exclusions, pools, render};

/// What an object is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectKind {
    /// `rule::1.0`.
    RuleV1_0,
    /// `rule::1.1`.
    RuleV1_1,
    /// `threat::1.0`.
    ThreatV1_0,
    /// `objective::1.0`.
    ObjectiveV1_0,
    /// `objective::1.1`.
    ObjectiveV1_1,
}

impl ObjectKind {
    /// Every kind, newest rule last.
    pub const ALL: [ObjectKind; 5] = [
        ObjectKind::RuleV1_0,
        ObjectKind::RuleV1_1,
        ObjectKind::ThreatV1_0,
        ObjectKind::ObjectiveV1_0,
        ObjectKind::ObjectiveV1_1,
    ];

    /// The family `metadata.schema` names (`rule`, `threat`, `objective`).
    pub fn family(self) -> &'static str {
        match self {
            ObjectKind::RuleV1_0 | ObjectKind::RuleV1_1 => "rule",
            ObjectKind::ThreatV1_0 => "threat",
            ObjectKind::ObjectiveV1_0 | ObjectKind::ObjectiveV1_1 => "objective",
        }
    }

    /// The revision's identifier (`rule::1.1`).
    pub fn schema(self) -> &'static str {
        match self {
            ObjectKind::RuleV1_0 => "rule::1.0",
            ObjectKind::RuleV1_1 => "rule::1.1",
            ObjectKind::ThreatV1_0 => "threat::1.0",
            ObjectKind::ObjectiveV1_0 => "objective::1.0",
            ObjectKind::ObjectiveV1_1 => "objective::1.1",
        }
    }
}

/// A generated object.
#[derive(Debug, Clone)]
pub struct Object {
    /// Its kind.
    pub kind: ObjectKind,
    /// The tree, after the fault.
    pub value: Json,
    /// The field that was broken; `None` for a valid object.
    pub fault: Option<Fault>,
    /// The YAML text.
    pub text: String,
}

/// The rate of faults: one object in `FAULT_ONE_IN` has a field wrong.
pub const FAULT_ONE_IN: u8 = 5;

const TECHNIQUES: &[&str] = &[
    "T1059",
    "T1059.001",
    "T1003.001",
    "T1566.001",
    "T1078",
    "T1021.001",
    "T1047",
    "T1053.005",
    "T1105",
    "T1486",
    "T1218.011",
];

const STATUSES: &[&str] = &[
    "DESIGN",
    "DEVELOPMENT",
    "IMPROVING",
    "STAGING",
    "ACCEPTANCE",
    "PRODUCTION",
    "DISABLED",
];

const SEVERITIES: &[&str] = &["Informational", "Low", "Medium", "High", "Critical"];

fn pick_name(draw: &mut Draw<'_, '_>, field: &str, fallback: &'static str) -> String {
    let names = pools::vocabulary(field);
    if names.is_empty() {
        fallback.to_owned()
    } else {
        draw.pick_ref(names).clone()
    }
}

fn strings(draw: &mut Draw<'_, '_>, max: usize, one: impl Fn(&mut Draw<'_, '_>) -> String) -> Json {
    let count = draw.count(max);
    Json::Array((0..count).map(|_| Json::Str(one(draw))).collect())
}

fn metadata(draw: &mut Draw<'_, '_>, schema: &str, rule: bool, reviewed: bool) -> Json {
    let created = draw.date();
    let modified = if draw.flip() {
        created.clone()
    } else {
        // A later or equal date: the same year, a later month.
        let later = draw.date();
        if later > created {
            later
        } else {
            created.clone()
        }
    };
    let mut meta = Json::object([
        ("uuid", Json::Str(draw.uuid())),
        ("schema", Json::str(schema)),
        (
            "version",
            if draw.chance(1, 4) {
                Json::Str(format!("{}.{}", draw.range(1, 9), draw.range(0, 9)))
            } else {
                Json::Int(draw.range(1, 40))
            },
        ),
        ("created", Json::Str(created)),
        ("modified", Json::Str(modified)),
        ("tlp", Json::Str(pick_name(draw, "tlp", "clear"))),
    ]);
    if let Json::Object(map) = &mut meta {
        if rule {
            if draw.flip() {
                map.insert("author".to_owned(), Json::Str(draw.name()));
            }
            if draw.chance(1, 3) {
                let names = strings(draw, 3, |d| d.name());
                map.insert("contributors".to_owned(), names);
            }
            if draw.chance(1, 3) {
                map.insert(
                    "organisation".to_owned(),
                    Json::object([
                        ("uuid", Json::Str(draw.uuid())),
                        ("name", Json::Str(draw.name())),
                    ]),
                );
            }
        }
        if reviewed && draw.flip() {
            map.insert("reviewed".to_owned(), Json::Str(draw.date()));
        }
    }
    meta
}

fn references(draw: &mut Draw<'_, '_>) -> Json {
    let mut map = Json::object::<String>([]);
    if let Json::Object(m) = &mut map {
        if draw.flip() {
            let count = 1 + draw.below(3);
            let public = (0..count)
                .map(|i| ((i + 1).to_string(), Json::Str(draw.url())))
                .collect::<Vec<_>>();
            m.insert("public".to_owned(), Json::object(public));
        }
        if draw.chance(1, 3) {
            m.insert(
                "internal".to_owned(),
                Json::object([(draw.word().to_owned(), Json::Str(draw.url()))]),
            );
        }
        if draw.chance(1, 3) {
            m.insert("reports".to_owned(), strings(draw, 2, |d| d.url()));
        }
    }
    map
}

fn response(draw: &mut Draw<'_, '_>) -> Json {
    let mut map = Json::object([(
        "alert_severity",
        Json::Str(pick_name(draw, "alert_severity", "High")),
    )]);
    if let Json::Object(m) = &mut map {
        if draw.chance(1, 3) {
            m.insert("playbook".to_owned(), Json::Str(draw.url()));
        }
        if draw.chance(1, 3) {
            m.insert("responders".to_owned(), Json::Str(draw.word().to_owned()));
        }
        if draw.chance(1, 2) {
            let mut procedure = Json::object([("analysis", Json::Str(draw.paragraph()))]);
            if let Json::Object(p) = &mut procedure {
                if draw.flip() {
                    p.insert("containment".to_owned(), Json::Str(draw.text()));
                }
                if draw.flip() {
                    let count = 1 + draw.below(2);
                    let searches = (0..count)
                        .map(|_| {
                            Json::object([
                                ("purpose", Json::Str(draw.text())),
                                ("system", Json::str("sentinel")),
                                ("query", Json::Str(format!("{}\n", draw.word()))),
                            ])
                        })
                        .collect();
                    p.insert("searches".to_owned(), Json::Array(searches));
                }
            }
            m.insert("procedure".to_owned(), procedure);
        }
    }
    map
}

/// A platform block for `platform`, drawn from the pool, with its `enabled`
/// and `status` varied.
fn block(draw: &mut Draw<'_, '_>, platform: &str) -> Json {
    let blocks = pools::blocks_of(platform);
    let mut block = if blocks.is_empty() {
        Json::object([("enabled", Json::Bool(true))])
    } else {
        draw.pick_ref(blocks).clone()
    };
    if let Json::Object(map) = &mut block {
        if map.contains_key("status") && draw.chance(1, 2) {
            map.insert("status".to_owned(), Json::str(draw.pick(STATUSES)));
        }
        if map.contains_key("enabled") && draw.chance(1, 5) {
            map.insert("enabled".to_owned(), Json::Bool(false));
        }
    }
    block
}

/// A rule of revision `1.0` (`reviewed` false) or `1.1`: a block for each of
/// up to four platforms, drawn from the 14.
pub fn rule(draw: &mut Draw<'_, '_>, newest: bool) -> Json {
    let schema = if newest { "rule::1.1" } else { "rule::1.0" };
    let mut rule = Json::object([
        ("name", Json::Str(draw.name())),
        ("metadata", metadata(draw, schema, true, newest)),
        ("description", Json::Str(draw.paragraph())),
    ]);
    let platforms: Vec<&str> = opentide_schema::platforms::PLATFORMS
        .iter()
        .map(|platform| platform.id)
        .collect();
    let mut configurations = Json::object::<String>([]);
    let count = draw.below(5);
    if let Json::Object(blocks) = &mut configurations {
        for _ in 0..count {
            let platform = draw.pick(&platforms);
            let one = block(draw, platform);
            blocks.insert(platform.to_owned(), one);
        }
    }
    if let Json::Object(map) = &mut rule {
        if draw.flip() {
            map.insert("status".to_owned(), Json::str(draw.pick(STATUSES)));
        }
        if draw.flip() {
            map.insert("severity".to_owned(), Json::str(draw.pick(SEVERITIES)));
        }
        if draw.flip() {
            let techniques = strings(draw, 3, |d| d.pick(TECHNIQUES).to_owned());
            map.insert("techniques".to_owned(), techniques);
        }
        if draw.chance(1, 5) {
            map.insert(
                "platforms".to_owned(),
                Json::object([("legacy", Json::object([("key", Json::str("value"))]))]),
            );
        }
        if draw.flip() {
            map.insert("references".to_owned(), references(draw));
        }
        if draw.flip() {
            map.insert("response".to_owned(), response(draw));
        }
        map.insert("configurations".to_owned(), configurations);
    }
    rule
}

/// A threat vector.
pub fn threat(draw: &mut Draw<'_, '_>) -> Json {
    let mut body = Json::object([
        ("description", Json::Str(draw.paragraph())),
        ("severity", Json::Str(pick_name(draw, "severity", "High"))),
        (
            "impact",
            Json::Array(vec![Json::Str(pick_name(draw, "impact", "Data Breach"))]),
        ),
        (
            "leverage",
            Json::Array(vec![Json::Str(pick_name(draw, "leverage", "High"))]),
        ),
        ("viability", Json::Str(pick_name(draw, "viability", "High"))),
        ("terrain", Json::Str(draw.text())),
        (
            "surface",
            Json::Array(vec![Json::str(draw.pick(&[
                "OS::Windows::Desktop",
                "OS::Windows::Server",
                "OS::Linux::Server",
            ]))]),
        ),
        (
            "mitre_attack",
            Json::Array(vec![Json::str(draw.pick(TECHNIQUES))]),
        ),
    ]);
    if let Json::Object(map) = &mut body {
        if draw.flip() {
            map.insert(
                "actors".to_owned(),
                Json::Array(vec![Json::object([
                    ("name", Json::str("att&ck::G0006")),
                    ("sighting", Json::Str(draw.text())),
                    ("references", strings(draw, 2, |d| d.url())),
                ])]),
            );
        }
        if draw.flip() {
            map.insert(
                "killchain".to_owned(),
                Json::Str(pick_name(draw, "killchain", "Exploitation")),
            );
        }
        if draw.chance(1, 3) {
            map.insert(
                "cve".to_owned(),
                Json::Array(vec![Json::Str(format!(
                    "CVE-{}-{:04}",
                    draw.range(2015, 2026),
                    draw.range(1, 9999)
                ))]),
            );
        }
    }
    let mut threat = Json::object([
        ("name", Json::Str(draw.name())),
        (
            "criticality",
            Json::Str(pick_name(draw, "criticality", "High")),
        ),
        ("metadata", metadata(draw, "threat::1.0", false, false)),
        ("threat", body),
    ]);
    if let Json::Object(map) = &mut threat
        && draw.flip()
    {
        map.insert("references".to_owned(), references(draw));
    }
    threat
}

fn signal(draw: &mut Draw<'_, '_>) -> Json {
    let mut signal = Json::object([
        ("name", Json::Str(draw.name())),
        ("uuid", Json::Str(draw.uuid())),
        ("description", Json::Str(draw.text())),
        ("severity", Json::str(draw.pick(&["Low", "Medium", "High"]))),
        (
            "methodology",
            Json::Str(pick_name(draw, "detection.methodology", "analytics")),
        ),
        ("entities", Json::Array(vec![Json::str("Host::Process")])),
        (
            "data",
            Json::object([
                ("availability", Json::str("Complete")),
                ("requirements", Json::Str(draw.text())),
            ]),
        ),
    ]);
    if let Json::Object(map) = &mut signal {
        if draw.flip() {
            map.insert("effort".to_owned(), Json::Int(draw.range(1, 5)));
        }
        if draw.chance(1, 3) {
            map.insert(
                "examples".to_owned(),
                Json::Array(vec![Json::object([
                    ("description", Json::Str(draw.text())),
                    ("link", Json::Str(draw.url())),
                    ("language", Json::str("kql")),
                    ("query", Json::Str(draw.text())),
                ])]),
            );
        }
    }
    signal
}

/// A binding: an entry of `objective::1.1`'s signals that reuses a signal another objective
/// defines. The UUID names no signal here: only a workspace resolves it (#2775).
fn binding(draw: &mut Draw<'_, '_>) -> Json {
    Json::object([("reuse", Json::Str(draw.uuid()))])
}

/// One entry of an `objective::1.1`'s signals: a binding about one time in three, else a
/// definition.
fn signal_entry(draw: &mut Draw<'_, '_>) -> Json {
    if draw.chance(1, BINDING_ONE_IN) {
        binding(draw)
    } else {
        signal(draw)
    }
}

/// How often an `objective::1.1` entry is a binding: one in this many.
const BINDING_ONE_IN: u8 = 3;

/// A detection objective, `objective::1.0`, with one to three signals.
pub fn objective(draw: &mut Draw<'_, '_>) -> Json {
    objective_of(draw, "objective::1.0", signal)
}

/// A detection objective, `objective::1.1`, with one to three entries, each a definition or a
/// binding.
pub fn objective_v1_1(draw: &mut Draw<'_, '_>) -> Json {
    objective_of(draw, "objective::1.1", signal_entry)
}

/// An objective of revision `schema`, with one to three entries drawn by `entry`.
fn objective_of(
    draw: &mut Draw<'_, '_>,
    schema: &str,
    entry: fn(&mut Draw<'_, '_>) -> Json,
) -> Json {
    let count = 1 + draw.below(3);
    let signals = (0..count).map(|_| entry(draw)).collect();
    let mut body = Json::object([
        ("priority", Json::str(draw.pick(&["Low", "Medium", "High"]))),
        ("type", Json::str("Threat")),
        ("description", Json::Str(draw.paragraph())),
        (
            "composition",
            Json::object([
                ("strategy", Json::str("synergetic")),
                ("description", Json::Str(draw.text())),
            ]),
        ),
        ("signals", Json::Array(signals)),
    ]);
    if let Json::Object(map) = &mut body {
        if draw.flip() {
            map.insert("investment".to_owned(), Json::str("Medium"));
        }
        if draw.flip() {
            map.insert(
                "mitre_attack".to_owned(),
                Json::Array(vec![Json::str(draw.pick(TECHNIQUES))]),
            );
        }
    }
    let mut objective = Json::object([
        ("name", Json::Str(draw.name())),
        ("metadata", metadata(draw, schema, false, false)),
        ("objective", body),
    ]);
    if let Json::Object(map) = &mut objective
        && draw.flip()
    {
        map.insert("references".to_owned(), references(draw));
    }
    objective
}

/// The valid value of `kind`.
pub fn valid(draw: &mut Draw<'_, '_>, kind: ObjectKind) -> Json {
    match kind {
        ObjectKind::RuleV1_0 => rule(draw, false),
        ObjectKind::RuleV1_1 => rule(draw, true),
        ObjectKind::ThreatV1_0 => threat(draw),
        ObjectKind::ObjectiveV1_0 => objective(draw),
        ObjectKind::ObjectiveV1_1 => objective_v1_1(draw),
    }
}

/// Breaks one field of one value in [`FAULT_ONE_IN`] and writes it as YAML.
pub fn finish(draw: &mut Draw<'_, '_>, kind: ObjectKind, mut value: Json) -> Object {
    let fault = if draw.chance(1, FAULT_ONE_IN) {
        fault::inject(draw, &mut value)
    } else {
        None
    };
    let text = render::yaml(draw, &value);
    Object {
        kind,
        value,
        fault,
        text,
    }
}

/// `value` written as YAML with no field broken.
pub fn finish_without_fault(draw: &mut Draw<'_, '_>, kind: ObjectKind, value: Json) -> Object {
    let text = render::yaml(draw, &value);
    Object {
        kind,
        value,
        fault: None,
        text,
    }
}

/// An object of `kind`, valid or with one field wrong.
pub fn of_kind(draw: &mut Draw<'_, '_>, kind: ObjectKind) -> Object {
    let value = valid(draw, kind);
    finish(draw, kind, value)
}

/// An object of any kind. Half of the valid rules also carry exclusions
/// ([`exclusions::alone`]), some of them with one thing wrong.
pub fn object(draw: &mut Draw<'_, '_>) -> Object {
    let kind = draw.pick(&ObjectKind::ALL);
    let mut object = of_kind(draw, kind);
    // After every other choice, so that an input saved before this one reads as it did (#5470).
    if kind.family() == "rule" && object.fault.is_none() && draw.flip() {
        let flaw = exclusions::alone(draw, &mut object.value);
        object.fault = flaw.map(|(platform, flaw)| Fault {
            path: vec![
                "configurations".to_owned(),
                platform,
                "exclusions".to_owned(),
            ],
            kind: if flaw == exclusions::Flaw::UnknownKey {
                fault::Kind::UnknownKey
            } else {
                fault::Kind::WrongType
            },
        });
        object.text = render::yaml(draw, &object.value);
    }
    object
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use arbitrary::Unstructured;

    use super::*;

    fn seeded(seed: u32) -> Vec<u8> {
        let mut x = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..512)
            .map(|_| {
                x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                x.to_be_bytes()[0]
            })
            .collect()
    }

    /// `f` over 300 seeds, then over no bytes and over all ones.
    fn over_seeds<T>(mut f: impl FnMut(&mut Draw<'_, '_>) -> T) -> Vec<T> {
        let mut all: Vec<T> = (0..300)
            .map(|seed| {
                let data = seeded(seed);
                let mut u = Unstructured::new(&data);
                f(&mut Draw::new(&mut u))
            })
            .collect();
        for data in [&[][..], &[0xff; 512][..]] {
            let mut u = Unstructured::new(data);
            all.push(f(&mut Draw::new(&mut u)));
        }
        all
    }

    fn len_of(value: &Json, key: &str) -> usize {
        value.get(key).and_then(Json::as_array).map_or(0, Vec::len)
    }

    #[test]
    fn modified_is_never_before_created_and_is_sometimes_after() {
        let mut later = false;
        for meta in over_seeds(|d| metadata(d, "rule::1.1", true, true)) {
            let created = meta.get("created").and_then(Json::as_str).expect("created");
            let modified = meta
                .get("modified")
                .and_then(Json::as_str)
                .expect("modified");
            assert!(modified >= created, "{created} {modified}");
            later |= modified > created;
        }
        assert!(later);
    }

    #[test]
    fn public_references_are_numbered_from_one() {
        let mut counts = BTreeSet::new();
        for refs in over_seeds(references) {
            let Some(public) = refs.get("public").and_then(Json::as_object) else {
                continue;
            };
            let keys: Vec<&str> = public.iter().map(|(k, _)| k.as_str()).collect();
            let want: Vec<String> = (1..=keys.len()).map(|n| n.to_string()).collect();
            assert_eq!(keys, want);
            counts.insert(keys.len());
        }
        assert_eq!(counts, [1, 2, 3].into());
    }

    #[test]
    fn a_response_has_a_severity_and_one_or_two_searches_when_it_has_any() {
        let all = over_seeds(response);
        let mut searches = BTreeSet::new();
        for value in &all {
            assert!(value.get("alert_severity").and_then(Json::as_str).is_some());
            if let Some(found) = value.get("procedure").and_then(|p| p.get("searches")) {
                searches.insert(found.as_array().expect("searches").len());
            }
        }
        assert_eq!(searches, [1, 2].into());
    }

    #[test]
    fn a_block_keeps_the_keys_of_a_block_of_the_pool_and_varies_its_values() {
        for platform in opentide_schema::platforms::PLATFORMS {
            let pool = pools::blocks_of(platform.id);
            let shapes: BTreeSet<Vec<String>> = pool
                .iter()
                .map(|b| {
                    b.as_object()
                        .expect("object")
                        .iter()
                        .map(|(k, _)| k.clone())
                        .collect()
                })
                .collect();
            // No bytes: no chance comes up, so the first block comes back as it is.
            let first = block(&mut Draw::new(&mut Unstructured::new(&[])), platform.id);
            assert_eq!(first, pool[0], "{}", platform.id);
            let blocks = over_seeds(|d| block(d, platform.id));
            let mut unchanged = false;
            for block in &blocks {
                let keys: Vec<String> = block
                    .as_object()
                    .expect("object")
                    .iter()
                    .map(|(k, _)| k.clone())
                    .collect();
                assert!(shapes.contains(&keys), "{}: {keys:?}", platform.id);
                unchanged |= pool.contains(block);
            }
            assert!(unchanged, "{}", platform.id);
            if pool.iter().any(|b| b.get("enabled").is_some()) {
                assert!(
                    blocks
                        .iter()
                        .any(|b| b.get("enabled") == Some(&Json::Bool(false)))
                );
            }
        }
        let fallback = block(
            &mut Draw::new(&mut Unstructured::new(&[])),
            "no such platform",
        );
        assert_eq!(fallback, Json::object([("enabled", Json::Bool(true))]));
    }

    #[test]
    fn an_objective_has_one_to_three_signals() {
        let counts: BTreeSet<usize> = over_seeds(objective)
            .iter()
            .map(|o| len_of(o.get("objective").expect("body"), "signals"))
            .collect();
        assert_eq!(counts, [1, 2, 3].into());
    }
}
