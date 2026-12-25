//! The migration chain (UC-1.7, #813): the one-step `From` impls, the walk
//! along the chain, `path`, `stamp_schema_identifier`, and the properties of
//! the issue: composing steps equals migrating directly, migration is
//! idempotent on the newest revision, and a valid object migrates to a valid
//! object of the target revision.

use garde::Validate;
use proptest::prelude::*;

use super::*;
use crate::node::{self, Document};
use crate::objects::{
    DetectionSignal, ObjectReferences, ObjectiveBody, ObjectiveComposition, Organisation,
    RuleConfigurations, RuleResponse, SignalBinding, SignalData, SignalEntry, ThreatVectorV1_1,
    Version,
};
use crate::pins::Pins;
use crate::revisions::{self, Kind, REVISIONS, Selection};

/// Any text, with the shapes a YAML reader takes for something else when
/// unquoted mixed in (as `tests/round_trip_property.rs`).
fn text() -> impl Strategy<Value = String> {
    prop_oneof![
        2 => any::<String>(),
        3 => "[a-zA-Z0-9 _.:#'\"-]{0,12}",
        1 => prop::sample::select(vec![
            "yes", "No", "on", "~", "null", "", " ", "017", "true", "12", "1.5", "0x1F",
            "2026-01-01", ".inf", "<<", "- a", "a: b", "#c", "\t", "\u{feff}x", "\r\n",
        ])
        .prop_map(str::to_owned),
    ]
}

/// A date `created` and `modified` take (`2026-01-01`).
fn date() -> impl Strategy<Value = String> {
    (1u16..=9999, 1u8..=12, 1u8..=28)
        .prop_map(|(year, month, day)| format!("{year:04}-{month:02}-{day:02}"))
}

fn metadata_v1_0() -> impl Strategy<Value = ObjectMetadata> {
    (
        (text(), date(), date(), text()),
        prop_oneof![
            text().prop_map(Version::Str),
            any::<i64>().prop_map(Version::Int)
        ],
        prop::option::of(text()),
        prop::option::of(prop::collection::vec(text(), 0..3)),
        prop::option::of((text(), text()).prop_map(|(uuid, name)| Organisation { uuid, name })),
    )
        .prop_map(
            |((uuid, created, modified, tlp), version, author, contributors, organisation)| {
                ObjectMetadata {
                    uuid,
                    schema_id: RuleV1_0::SCHEMA_IDENTIFIER.to_owned(),
                    version,
                    created,
                    modified,
                    tlp,
                    author,
                    contributors,
                    organisation,
                }
            },
        )
}

fn references() -> impl Strategy<Value = ObjectReferences> {
    (
        prop::option::of(prop::collection::btree_map(any::<i64>(), text(), 0..3)),
        prop::option::of(prop::collection::btree_map(text(), text(), 0..3)),
        prop::option::of(prop::collection::vec(text(), 0..3)),
    )
        .prop_map(|(public, internal, reports)| ObjectReferences {
            public,
            internal: internal.map(|internal| internal.into_iter().collect()),
            reports,
        })
}

fn response() -> impl Strategy<Value = RuleResponse> {
    (text(), prop::option::of(text()), prop::option::of(text())).prop_map(
        |(alert_severity, playbook, responders)| RuleResponse {
            alert_severity,
            playbook,
            responders,
            procedure: None,
        },
    )
}

fn empty_configurations() -> RuleConfigurations {
    RuleConfigurations {
        sentinel: None,
        microsoft_defender: None,
        splunk: None,
        sentinel_one: None,
        crowdstrike: None,
        harfanglab: None,
        carbon_black_cloud: None,
        elastic: None,
        sysdig: None,
        bitdefender: None,
        exabeam: None,
        google_secops: None,
        graylog: None,
        datadog: None,
        rapid7: None,
    }
}

/// A `rule::1.0` object of any content the model accepts. `configurations`
/// is absent or empty: migration copies it whole, and the platform blocks'
/// own content is proved by `objects::platform`'s table.
fn rule_v1_0() -> impl Strategy<Value = RuleV1_0> {
    (
        (text(), metadata_v1_0(), text()),
        (prop::option::of(text()), prop::option::of(text())),
        prop::collection::vec(text(), 0..3),
        prop::option::of(references()),
        prop::option::of(text()),
        prop::option::of(response()),
        any::<bool>(),
    )
        .prop_map(
            |(
                (name, metadata, description),
                (status, severity),
                techniques,
                references,
                detection_model,
                response,
                configured,
            )| RuleV1_0 {
                name,
                metadata,
                description,
                status,
                severity,
                techniques,
                platforms: indexmap::IndexMap::new(),
                references,
                detection_model,
                response,
                configurations: configured.then(empty_configurations),
                file: None,
            },
        )
}

/// A `rule::1.1` object: a migrated `rule::1.0` with any valid `reviewed`.
fn rule_v1_1() -> impl Strategy<Value = RuleV1_1> {
    (
        rule_v1_0(),
        prop::option::of(prop::sample::select(vec![
            "2026-03-01",
            "2026-03-01T10:00:00Z",
            "2026-03-01T10:00:00+02:00",
            "2026-03-01 10:00:00.5-01:30",
        ])),
    )
        .prop_map(|(rule, reviewed)| {
            let mut rule = RuleV1_1::from(rule);
            rule.metadata.reviewed = reviewed.map(str::to_owned);
            rule
        })
}

/// A UUID v4, as `objective::1.1` requires of a definition.
fn uuid_v4() -> impl Strategy<Value = String> {
    "[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}"
}

fn signal() -> BoxedStrategy<DetectionSignal> {
    (
        (text(), uuid_v4(), text(), text(), text()),
        prop::collection::vec(text(), 0..3),
        prop::option::of(any::<i64>()),
        prop::option::of(text()),
        (
            text(),
            text(),
            prop::option::of(prop::collection::vec(text(), 0..2)),
        ),
    )
        .prop_map(
            |(
                (name, uuid, description, severity, methodology),
                entities,
                effort,
                parent,
                (availability, requirements, logsources),
            )| DetectionSignal {
                name,
                uuid,
                description,
                severity,
                data: SignalData {
                    availability,
                    requirements,
                    logsources,
                },
                methodology,
                entities,
                effort,
                detectors: None,
                examples: None,
                parent,
            },
        )
        .boxed()
}

/// An `objective::1.0` object: signals are definitions.
fn objective_v1_0() -> BoxedStrategy<ObjectiveV1_0> {
    (
        (text(), metadata_v1_0(), text(), text(), text(), text()),
        prop::collection::vec(signal(), 1..4),
        (text(), text()),
        prop::option::of(text()),
        prop::option::of(prop::collection::vec(text(), 0..3)),
        prop::option::of(references()),
    )
        .prop_map(
            |(
                (name, mut metadata, priority, r#type, description, _),
                signals,
                (strategy, composition_description),
                investment,
                threats,
                references,
            )| {
                metadata.schema_id = ObjectiveV1_0::SCHEMA_IDENTIFIER.to_owned();
                ObjectiveV1_0 {
                    name,
                    metadata,
                    objective: ObjectiveBody {
                        priority,
                        r#type,
                        description,
                        signals,
                        composition: ObjectiveComposition {
                            strategy,
                            description: composition_description,
                        },
                        investment,
                        threats,
                        mitre_attack: None,
                    },
                    references,
                }
            },
        )
        .boxed()
}

/// An `objective::1.1` object: a migrated `objective::1.0` with bindings
/// interleaved among the definitions.
fn objective_v1_1() -> BoxedStrategy<ObjectiveV1_1> {
    (
        objective_v1_0(),
        prop::collection::vec(
            (
                0usize..4,
                "[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}",
            ),
            0..3,
        ),
    )
        .prop_map(|(objective, bindings)| {
            let mut objective = ObjectiveV1_1::from(objective);
            for (at, reuse) in bindings {
                let at = at.min(objective.objective.signals.len());
                objective
                    .objective
                    .signals
                    .insert(at, SignalEntry::Binding(SignalBinding { reuse }));
            }
            objective
        })
        .boxed()
}

fn object() -> impl Strategy<Value = TideObject> {
    prop_oneof![
        rule_v1_0().prop_map(|rule| TideObject::RuleV1_0(Box::new(rule))),
        rule_v1_1().prop_map(|rule| TideObject::RuleV1_1(Box::new(rule))),
        objective_v1_0().prop_map(|objective| TideObject::ObjectiveV1_0(Box::new(objective))),
        objective_v1_1().prop_map(|objective| TideObject::ObjectiveV1_1(Box::new(objective))),
    ]
}

/// The object written as YAML and read back through the registry.
fn reread(object: &TideObject) -> Result<(Selection, TideObject), TestCaseError> {
    let yaml = node::to_yaml(object).map_err(|error| TestCaseError::fail(error.to_string()))?;
    let document: Document = node::load(&yaml)
        .map_err(|error| TestCaseError::fail(format!("{error:?} reading\n{yaml}")))?;
    let family = object.revision().id().family().to_owned();
    let read = revisions::read(&document, &family)
        .map_err(|rejection| TestCaseError::fail(format!("{rejection} reading\n{yaml}")))?;
    let object = read
        .result
        .map_err(|errors| TestCaseError::fail(format!("{errors:#?} reading\n{yaml}")))?;
    Ok((read.selection, object))
}

fn valid(object: &TideObject) -> Result<(), garde::Report> {
    let pins = Pins::default();
    match object {
        TideObject::RuleV1_0(rule) => rule.validate_with(&pins),
        TideObject::RuleV1_1(rule) => rule.validate_with(&pins),
        TideObject::ThreatV1_0(threat) => threat.validate_with(&pins),
        TideObject::ThreatV1_1(threat) => threat.validate_with(&pins),
        TideObject::ObjectiveV1_0(objective) => objective.validate_with(&pins),
        TideObject::ObjectiveV1_1(objective) => objective.validate_with(&pins),
    }
}

/// Every registered object identifier of the object's family.
fn family_revisions(object: &TideObject) -> Vec<&'static str> {
    revisions::revisions_of(object.revision().id().family())
        .iter()
        .map(|revision| revision.identifier)
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn migration_of_a_valid_object_yields_a_valid_object_of_the_target_revision(object in object()) {
        // The generated object is valid: it reads back as itself.
        let (selection, read) = reread(&object)?;
        prop_assert_eq!(selection.revision(), object.revision());
        prop_assert_eq!(&read, &object);
        prop_assert!(valid(&object).is_ok());
        for target in family_revisions(&object) {
            let Ok(migrated) = object.clone().migrate_to(target) else {
                // Older than the object: a migration never goes backwards.
                prop_assert!(revisions::lookup(target).unwrap().id() < object.revision().id());
                continue;
            };
            prop_assert_eq!(migrated.schema_identifier(), target);
            let (selection, read) = reread(&migrated)?;
            prop_assert_eq!(selection, Selection::Registered(revisions::lookup(target).unwrap()));
            prop_assert_eq!(&read, &migrated);
            prop_assert!(valid(&migrated).is_ok(), "{:?}", valid(&migrated));
        }
    }

    #[test]
    fn migration_steps_composed_equal_migrating_directly(object in object()) {
        let identifiers = family_revisions(&object);
        for (index, middle) in identifiers.iter().enumerate() {
            for target in &identifiers[index..] {
                let Ok(first) = object.clone().migrate_to(middle) else { continue };
                let composed = first.migrate_to(target).unwrap();
                let direct = object.clone().migrate_to(target).unwrap();
                prop_assert_eq!(composed, direct);
            }
        }
        // One step at a time, to the end, is the walk to the newest.
        let newest = revisions::newest(object.revision().id().family()).unwrap();
        let mut stepped = object.clone();
        while let Ok(next) = stepped.clone().step() {
            stepped = next;
        }
        prop_assert_eq!(&stepped, &object.clone().migrate_to(newest.identifier).unwrap());
        prop_assert_eq!(stepped, object.into_newest());
    }

    #[test]
    fn migration_is_idempotent_on_the_newest_revision(object in object()) {
        let newest = object.clone().into_newest();
        prop_assert_eq!(
            newest.schema_identifier(),
            revisions::newest(object.revision().id().family()).unwrap().identifier
        );
        prop_assert_eq!(&newest.clone().into_newest(), &newest);
        prop_assert_eq!(&newest.clone().migrate_to(newest.schema_identifier()).unwrap(), &newest);
        prop_assert_eq!(newest.clone().step(), Err(newest.clone()));
        // Its own revision returns any object as it is.
        prop_assert_eq!(object.clone().migrate_to(object.schema_identifier()).unwrap(), object);
    }
}

// --- Unit cases ---------------------------------------------------------------

const RULE_1_0: &str = "name: Rule\nmetadata:\n  uuid: 00000000-0000-4000-8000-000000000001\n  \
                        schema: rule::1.0\n  version: '2.1'\n  created: '2026-01-01'\n  \
                        modified: '2026-01-02'\n  tlp: amber\n  author: A\n  contributors: [B]\n  \
                        organisation: {uuid: o, name: Org}\ndescription: d\nstatus: s\n\
                        severity: High\ntechniques: [T1059]\nplatforms: {splunk: {a: 1}}\n\
                        references: {public: {1: https://x}}\ndetection_model: m\n\
                        response: {alert_severity: Low}\nconfigurations: {splunk: {status: STAGING, query: q}}\n";

/// Two definitions, with a threat and a technique, in an objective of `objective::1.0`.
const OBJECTIVE_1_0: &str = "name: Objective\nmetadata:\n  \
    uuid: 00000000-0000-4000-8000-000000000003\n  schema: objective::1.0\n  version: '2.1'\n  \
    created: '2026-01-01'\n  modified: '2026-01-02'\n  tlp: amber\n  author: A\n  \
    contributors: [B]\n  organisation: {uuid: o, name: Org}\n\
    objective:\n  priority: High\n  type: Threat\n  description: obj\n  investment: Low\n  \
    threats: [00000000-0000-4000-8000-0000000000aa]\n  mitre_attack: [T1059]\n  \
    composition:\n    strategy: synergetic\n    description: compose\n  signals:\n    \
    - name: First\n      uuid: 00000000-0000-4000-8000-000000000011\n      description: one\n      \
    severity: Medium\n      methodology: analytics\n      entities: [Host::Process]\n      \
    effort: 3\n      parent: 00000000-0000-4000-8000-000000000012\n      \
    data:\n        availability: Complete\n        requirements: logs\n    \
    - name: Second\n      uuid: 00000000-0000-4000-8000-000000000012\n      description: two\n      \
    severity: High\n      methodology: analytics\n      entities: [Host::Process]\n      \
    data:\n        availability: Partial\n        requirements: more logs\n\
    references: {public: {1: https://x}}\n";

/// A `threat::1.0` with four chaining links: bare and scoped `preceeds`, `succeeds`, and a
/// relation `chaining_relations::2.0` does not rename.
const THREAT_1_0: &str = "name: TVM\ncriticality: High\nmetadata:\n  \
    uuid: 00000000-0000-4000-8000-000000000004\n  schema: threat::1.0\n  version: '2.1'\n  \
    created: '2026-01-01'\n  modified: '2026-01-02'\n  tlp: amber\n  author: A\n\
    threat:\n  description: d\n  severity: Significant incident\n  impact: [Data Breach]\n  \
    leverage: [Repudiation]\n  viability: Likely\n  terrain: t\n  \
    surface: ['OS::Windows::Desktop']\n  mitre_attack: [T1059]\n  chaining:\n    \
    - {vector: 00000000-0000-4000-8000-000000000001, relation: preceeds, description: first}\n    \
    - {vector: 00000000-0000-4000-8000-000000000002, relation: 'Sequence::Preceeds'}\n    \
    - {vector: 00000000-0000-4000-8000-000000000003, relation: sequence::succeeds}\n    \
    - {vector: 00000000-0000-4000-8000-000000000005, relation: precedes}\n\
    references: {public: {1: https://x}}\n";

fn read_object(text: &str, family: &str) -> TideObject {
    let document = node::load(text).unwrap();
    revisions::read(&document, family).unwrap().result.unwrap()
}

#[test]
fn rule_1_0_migrates_to_rule_1_1_field_for_field() {
    let TideObject::RuleV1_0(source) = read_object(RULE_1_0, "rule") else {
        panic!("rule::1.0")
    };
    let migrated = RuleV1_1::from((*source).clone());
    assert_eq!(migrated.metadata.schema_id, "rule::1.1");
    assert_eq!(migrated.metadata.reviewed, None);
    // The same document, as rule::1.1, reads as the migrated object.
    let TideObject::RuleV1_1(expected) =
        read_object(&RULE_1_0.replace("rule::1.0", "rule::1.1"), "rule")
    else {
        panic!("rule::1.1")
    };
    assert_eq!(migrated, *expected);
    assert_eq!(
        serde_json::to_value(&migrated).unwrap()["metadata"]["schema"],
        "rule::1.1"
    );
}

#[test]
fn objective_1_0_migrates_to_objective_1_1_with_every_signal_a_definition() {
    let TideObject::ObjectiveV1_0(source) = read_object(OBJECTIVE_1_0, "objective") else {
        panic!("objective::1.0")
    };
    let migrated = ObjectiveV1_1::from((*source).clone());
    // Only `metadata.schema` changes: `metadata.version` is the instance's content version.
    assert_eq!(migrated.metadata.schema_id, "objective::1.1");
    assert_eq!(migrated.metadata.version, source.metadata.version);
    assert_eq!(migrated.metadata.uuid, source.metadata.uuid);
    assert_eq!(migrated.metadata.created, source.metadata.created);
    assert_eq!(migrated.metadata.tlp, source.metadata.tlp);
    assert_eq!(migrated.objective.signals.len(), 2);
    for (entry, signal) in migrated
        .objective
        .signals
        .iter()
        .zip(&source.objective.signals)
    {
        assert_eq!(entry, &SignalEntry::Definition(signal.clone()));
    }
    assert_eq!(migrated.bindings().count(), 0);
    assert_eq!(
        migrated.signal_uuids(),
        [
            "00000000-0000-4000-8000-000000000011",
            "00000000-0000-4000-8000-000000000012"
        ]
    );
    // The same document, as objective::1.1, reads as the migrated object.
    let TideObject::ObjectiveV1_1(expected) = read_object(
        &OBJECTIVE_1_0.replace("objective::1.0", "objective::1.1"),
        "objective",
    ) else {
        panic!("objective::1.1")
    };
    assert_eq!(migrated, *expected);
    // Through the registry: the document's text differs in `metadata.schema` only.
    let step = read_object(OBJECTIVE_1_0, "objective").step().unwrap();
    assert_eq!(step, TideObject::ObjectiveV1_1(Box::new(migrated)));
    assert_eq!(
        serde_json::to_value(&step).unwrap()["metadata"]["schema"],
        "objective::1.1"
    );
}

/// The relations of a threat's chaining, in order.
fn relations(threat: &TideObject) -> Vec<String> {
    let json = serde_json::to_value(threat).unwrap();
    json["threat"]["chaining"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["relation"].as_str().unwrap().to_owned())
        .collect()
}

#[test]
fn threat_1_0_migrates_to_threat_1_1_renaming_preceeds_and_nothing_else() {
    let TideObject::ThreatV1_0(source) = read_object(THREAT_1_0, "threat") else {
        panic!("threat::1.0")
    };
    let migrated = ThreatVectorV1_1::from((*source).clone());
    assert_eq!(migrated.metadata.schema_id, "threat::1.1");
    assert_eq!(migrated.metadata.version, source.metadata.version);
    assert_eq!(migrated.metadata.uuid, source.metadata.uuid);
    assert_eq!(migrated.metadata.tlp, source.metadata.tlp);
    // The stage stays as written; the other relations and each entry's other keys are untouched.
    let step = read_object(THREAT_1_0, "threat").step().unwrap();
    assert_eq!(step, TideObject::ThreatV1_1(Box::new(migrated)));
    assert_eq!(
        relations(&step),
        [
            "precedes",
            "Sequence::precedes",
            "sequence::succeeds",
            "precedes"
        ]
    );
    let chaining = &serde_json::to_value(&step).unwrap()["threat"]["chaining"];
    assert_eq!(chaining[0]["description"], "first");
    assert_eq!(
        chaining[0]["vector"],
        "00000000-0000-4000-8000-000000000001"
    );
    // The migrated object is the document written as threat::1.1 with the relations renamed.
    let text = THREAT_1_0
        .replace("threat::1.0", "threat::1.1")
        .replace("relation: preceeds", "relation: precedes")
        .replace("Sequence::Preceeds", "Sequence::precedes");
    assert_eq!(step, read_object(&text, "threat"));
    // And it reads back valid as threat::1.1.
    let (selection, read) = reread(&step).unwrap();
    assert_eq!(
        selection,
        Selection::Registered(revisions::lookup("threat::1.1").unwrap())
    );
    assert_eq!(read, step);
    assert!(valid(&step).is_ok());
}

#[test]
fn a_threat_without_chaining_migrates_to_a_threat_without_chaining() {
    let text = THREAT_1_0.split("  chaining:").next().unwrap().to_owned() + "references: {}\n";
    let TideObject::ThreatV1_0(source) = read_object(&text, "threat") else {
        panic!("threat::1.0")
    };
    assert_eq!(source.threat.chaining, None);
    let migrated = ThreatVectorV1_1::from(*source);
    assert_eq!(migrated.threat.chaining, None);
}

#[test]
fn only_the_deprecated_relations_have_a_replacement() {
    use crate::objects::threat::replacement_chaining_relation as replacement;
    assert_eq!(replacement("preceeds").as_deref(), Some("precedes"));
    assert_eq!(
        replacement("sequence::preceeds").as_deref(),
        Some("sequence::precedes")
    );
    // The stage is kept as written, even a wrong one: the rename is the relation's.
    assert_eq!(
        replacement("support::Preceeds").as_deref(),
        Some("support::precedes")
    );
    for relation in [
        "precedes",
        "sequence::precedes",
        "succeeds",
        "",
        "::",
        "preceed",
    ] {
        assert_eq!(replacement(relation), None, "{relation:?}");
    }
}

#[test]
fn an_objective_without_signals_migrates_to_an_objective_without_entries() {
    let TideObject::ObjectiveV1_0(mut source) = read_object(OBJECTIVE_1_0, "objective") else {
        panic!("objective::1.0")
    };
    source.objective.signals.clear();
    let migrated = ObjectiveV1_1::from(*source);
    assert!(migrated.objective.signals.is_empty());
    assert!(migrated.signal_uuids().is_empty());
}

#[test]
fn a_signal_uuid_that_objective_1_0_let_through_is_invalid_uuid_once_migrated() {
    // `objective::1.0` does not check a definition's `uuid`; migration only rewrites
    // `metadata.schema`, so the migrated object carries the finding `objective::1.1` makes.
    let v1 = "00000000-0000-1000-8000-000000000011";
    let text = OBJECTIVE_1_0.replace("00000000-0000-4000-8000-000000000011", v1);
    let TideObject::ObjectiveV1_0(source) = read_object(&text, "objective") else {
        panic!("objective::1.0")
    };
    let migrated = ObjectiveV1_1::from(*source);
    assert_eq!(migrated.signal_uuids()[0], v1);
    let yaml = node::to_yaml(&migrated).unwrap();
    let document = node::load(&yaml).unwrap();
    let errors = revisions::read(&document, "objective")
        .unwrap()
        .result
        .unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(
        errors[0].field_path(),
        ["objective", "signals", "0", "uuid"]
    );
    assert_eq!(errors[0].code(crate::Surface::Object), "invalid_uuid");
}

#[test]
fn every_revision_but_the_newest_has_one_step_to_the_next() {
    let samples = [
        read_object(RULE_1_0, "rule"),
        read_object(&RULE_1_0.replace("rule::1.0", "rule::1.1"), "rule"),
        read_object(OBJECTIVE_1_0, "objective"),
        read_object(
            &OBJECTIVE_1_0.replace("objective::1.0", "objective::1.1"),
            "objective",
        ),
        read_object(THREAT_1_0, "threat"),
        read_object(&THREAT_1_0.replace("threat::1.0", "threat::1.1"), "threat"),
    ];
    for revision in REVISIONS
        .iter()
        .filter(|revision| revision.kind == Kind::Object)
    {
        let family = revisions::revisions_of(revision.id().family());
        let position = family.iter().position(|r| r == &revision).unwrap();
        let Some(sample) = samples
            .iter()
            .find(|sample| sample.schema_identifier() == revision.identifier)
        else {
            // A revision with no sample has no sibling: nothing to step.
            assert_eq!(family.len(), 1, "{}", revision.identifier);
            continue;
        };
        match (sample.clone().step(), family.get(position + 1)) {
            (Ok(next), Some(expected)) => assert_eq!(next.schema_identifier(), expected.identifier),
            (Err(same), None) => assert_eq!(&same, sample),
            (step, next) => panic!(
                "{}: {step:?} but the registry's next is {next:?}",
                revision.identifier
            ),
        }
    }
}

#[test]
fn migrate_to_refuses_backwards_across_families_and_unregistered() {
    let newer = read_object(&RULE_1_0.replace("rule::1.0", "rule::1.1"), "rule");
    assert_eq!(
        newer.clone().migrate_to("rule::1.0"),
        Err(MigrationError::Backwards {
            source_id: "rule::1.1".into(),
            target: "rule::1.0".into()
        })
    );
    assert_eq!(
        newer.clone().migrate_to("threat::1.0"),
        Err(MigrationError::CrossFamily {
            source_id: "rule::1.1".into(),
            target: "threat::1.0".into()
        })
    );
    assert_eq!(
        newer.migrate_to("rule::9.0"),
        Err(MigrationError::Unregistered("rule::9.0".into()))
    );
    assert_eq!(
        MigrationError::Unregistered("rule::9.0".into()).to_string(),
        "unknown schema identifier: \"rule::9.0\""
    );
}

#[test]
fn path_lists_the_chain_as_schema_version_chain_does() {
    let ids = |source: &str, target: &str| {
        path(source, target).map(|revisions| {
            revisions
                .iter()
                .map(|revision| revision.identifier)
                .collect::<Vec<_>>()
        })
    };
    assert_eq!(
        ids("rule::1.0", "rule::1.1"),
        Ok(vec!["rule::1.0", "rule::1.1"])
    );
    assert_eq!(ids("rule::1.1", "rule::1.1"), Ok(vec!["rule::1.1"]));
    assert_eq!(ids("threat::1.0", "threat::1.0"), Ok(vec!["threat::1.0"]));
    assert_eq!(
        ids("threat::1.0", "threat::1.1"),
        Ok(vec!["threat::1.0", "threat::1.1"])
    );
    assert!(matches!(
        ids("rule::1.1", "rule::1.0"),
        Err(MigrationError::Backwards { .. })
    ));
    assert!(matches!(
        ids("rule::1.0", "objective::1.0"),
        Err(MigrationError::CrossFamily { .. })
    ));
    assert_eq!(
        ids("rule::0.9", "rule::1.1"),
        Err(MigrationError::Unregistered("rule::0.9".into()))
    );
}

/// The chain is the versions within the range, each once, oldest first,
/// whatever the order (or the repeats) of the versions it is given.
#[test]
fn a_chain_is_the_range_in_ascending_order() {
    use crate::vocab::Version;
    let v = Version::new;
    let versions = [v(1, 1), v(0, 9), v(1, 0), v(2, 0), v(1, 0), v(1, 10)];
    let on = |from, to| {
        super::chain(&versions, from, to)
            .into_iter()
            .map(|at| versions[at])
            .collect::<Vec<_>>()
    };
    assert_eq!(on(v(1, 0), v(1, 10)), [v(1, 0), v(1, 1), v(1, 10)]);
    assert_eq!(
        on(v(0, 0), v(9, 0)),
        [v(0, 9), v(1, 0), v(1, 1), v(1, 10), v(2, 0)]
    );
    assert_eq!(on(v(1, 2), v(1, 9)), []);
    assert_eq!(on(v(2, 0), v(1, 0)), []);
    assert_eq!(super::chain(&[], v(1, 0), v(1, 0)), Vec::<usize>::new());
}

/// `stamp_schema_identifier`'s cases, input and result written as YAML.
#[test]
fn stamp_schema_identifier_keeps_its_semantics() {
    let cases = [
        // A metadata mapping keeps its keys and their order.
        (
            "name: x\nmetadata: {uuid: u, schema: rule::1.0, version: 1}\nb: 2\n",
            "rule::1.1",
            "name: x\nmetadata: {uuid: u, schema: rule::1.1, version: 1}\nb: 2\n",
        ),
        // `schema` comes last when it was missing.
        (
            "metadata: {uuid: u}\n",
            "rule::1.1",
            "metadata: {uuid: u, schema: rule::1.1}\n",
        ),
        // A metadata that is not a mapping is replaced in place.
        (
            "a: 1\nmetadata: 3\nb: 2\n",
            "rule::1.1",
            "a: 1\nmetadata: {schema: rule::1.1}\nb: 2\n",
        ),
        // A missing metadata is added last.
        (
            "a: 1\n",
            "rule::1.1",
            "a: 1\nmetadata: {schema: rule::1.1}\n",
        ),
        // An empty identifier changes nothing.
        (
            "metadata: {schema: rule::1.0}\n",
            "",
            "metadata: {schema: rule::1.0}\n",
        ),
        // Neither does a root that is not a mapping.
        ("[1, 2]\n", "rule::1.1", "[1, 2]\n"),
    ];
    for (input, schema_id, expected) in cases {
        let input = node::load(input).unwrap();
        let expected = node::load(expected).unwrap();
        let stamped = stamp_schema_identifier(input.root_node().unwrap(), schema_id);
        assert!(
            crate::objects::Any(stamped.clone())
                == crate::objects::Any(expected.root_ref().unwrap()),
            "{schema_id}: {stamped:#?}"
        );
    }
}
