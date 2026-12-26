//! The validity tests of the generators (#2774): about four objects in five
//! are valid, and the rest have exactly one field wrong. "Valid" is the
//! models' word: the object reads through its revision without a finding,
//! a configuration folder resolves without one.

use arbitrary::Unstructured;
use opentide_fuzz::generate::config::{self, Config};
use opentide_fuzz::generate::exclusions::{self, Added};
use opentide_fuzz::generate::objects::{self, Object, ObjectKind};
use opentide_fuzz::generate::{Draw, pools, render};
use opentide_schema::configuration::checks::{self, Layers};
use opentide_schema::configuration::resolve::{Instance, resolve};
use opentide_schema::node;
use opentide_schema::revisions;

/// `len` pseudo-random bytes from `seed` (xorshift): the same on every run.
fn bytes(seed: u64, len: usize) -> Vec<u8> {
    let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u8::try_from((state >> 24) & 0xff).unwrap_or(0)
        })
        .collect()
}

const CASES: u64 = 600;

/// What reading `object` through its revision reports: the number of errors.
fn findings(object: &Object) -> usize {
    let document = node::load(&object.text).unwrap_or_else(|e| panic!("{e:?}\n{}", object.text));
    match revisions::read(&document, object.kind.family()) {
        Err(_) => 1,
        Ok(read) => match read.result {
            Ok(_) => 0,
            Err(errors) => errors.len().max(1),
        },
    }
}

#[test]
fn every_valid_object_reads_without_a_finding() {
    let mut invalid = Vec::new();
    for kind in ObjectKind::ALL {
        for seed in 0..CASES {
            let data = bytes(seed, 600);
            let mut u = Unstructured::new(&data);
            let mut draw = Draw::new(&mut u);
            let value = objects::valid(&mut draw, kind);
            let object = objects::finish_without_fault(&mut draw, kind, value);
            if findings(&object) != 0 {
                invalid.push(format!("{kind:?} seed {seed}:\n{}", object.text));
            }
        }
    }
    assert!(
        invalid.is_empty(),
        "{} invalid, the first:\n{}",
        invalid.len(),
        invalid.first().unwrap()
    );
}

#[test]
fn about_one_object_in_five_has_one_field_wrong_and_it_shows() {
    let mut faulted = 0;
    let mut shown = 0;
    let mut total = 0;
    for seed in 0..CASES * 2 {
        let data = bytes(seed + 10_000, 600);
        let mut u = Unstructured::new(&data);
        let object = objects::object(&mut Draw::new(&mut u));
        total += 1;
        let found = findings(&object);
        if object.fault.is_some() {
            faulted += 1;
            if found > 0 {
                shown += 1;
            }
        } else {
            assert_eq!(found, 0, "{:?}\n{}", object.kind, object.text);
        }
    }
    let share = f64::from(faulted) / f64::from(total);
    assert!((0.1..0.3).contains(&share), "{faulted} of {total}");
    // A fault can land where the models take anything (a free-form text).
    assert!(
        f64::from(shown) / f64::from(faulted) > 0.7,
        "{shown} of {faulted} faults are found by the models"
    );
}

#[test]
fn every_kind_and_every_platform_is_drawn() {
    let mut kinds = std::collections::BTreeSet::new();
    let mut platforms = std::collections::BTreeSet::new();
    for seed in 0..CASES {
        let data = bytes(seed + 77, 600);
        let mut u = Unstructured::new(&data);
        let object = objects::object(&mut Draw::new(&mut u));
        kinds.insert(object.kind.schema());
        if let Some(opentide_core::json::Json::Object(blocks)) = object.value.get("configurations")
        {
            platforms.extend(blocks.keys().cloned());
        }
    }
    assert_eq!(kinds.len(), 5, "{kinds:?}");
    for platform in opentide_schema::platforms::PLATFORMS {
        assert!(
            platforms.contains(platform.id),
            "{} never drawn",
            platform.id
        );
        assert!(!pools::blocks_of(platform.id).is_empty());
    }
}

/// What resolving the folder reports: `Err` when resolution stops, else the
/// number of findings.
fn resolved(config: &Config) -> Result<usize, String> {
    let folder = config.folder("<root>/ws/.opentide/configurations");
    let instance = Instance {
        workspace: Some(&folder),
        skip_parent: true,
        ..Instance::default()
    };
    let mut count = 0;
    for file in &config.files {
        let path = format!("/ws/.opentide/configurations/{}", file.path);
        count += checks::text_issues(&path, &file.text, &Layers::default()).len();
    }
    match resolve(&instance) {
        Err(error) => Err(format!("{error:?}")),
        Ok(resolved) => Ok(count + resolved.issues().len()),
    }
}

#[test]
fn every_valid_configuration_resolves_without_a_finding() {
    let mut bad = Vec::new();
    for seed in 0..CASES {
        let data = bytes(seed + 5, 800);
        let mut u = Unstructured::new(&data);
        let config = config::configuration_without_fault(&mut Draw::new(&mut u));
        match resolved(&config) {
            Ok(0) => {}
            other => bad.push(format!(
                "seed {seed}: {other:?}\n{}",
                config.files.iter().fold(String::new(), |mut all, f| {
                    all.push_str(&format!("--- {}\n{}", f.path, f.text));
                    all
                })
            )),
        }
    }
    assert!(
        bad.is_empty(),
        "{} invalid, the first:\n{}",
        bad.len(),
        bad.first().unwrap()
    );
}

#[test]
fn a_faulted_configuration_is_usually_found() {
    let (mut faulted, mut shown) = (0, 0);
    for seed in 0..CASES * 2 {
        let data = bytes(seed + 20_000, 800);
        let mut u = Unstructured::new(&data);
        let config = config::configuration(&mut Draw::new(&mut u));
        let outcome = resolved(&config);
        if config.fault.is_some() {
            faulted += 1;
            if !matches!(outcome, Ok(0)) {
                shown += 1;
            }
        } else {
            assert!(matches!(outcome, Ok(0)), "{outcome:?}");
        }
    }
    assert!(faulted > 50, "{faulted}");
    assert!(
        f64::from(shown) / f64::from(faulted) > 0.6,
        "{shown} of {faulted} faults are found"
    );
}

/// A valid rule is also valid for the whole of `validate`: the models, the
/// platform checks, the compile check and the query engines, in a workspace
/// that enables every platform. A block the pool holds can fail a check the
/// models do not make (a query that a platform's engine refuses once the
/// rule's other fields are drawn), so the bar is a share, not all.
#[test]
fn most_valid_rules_pass_the_whole_of_validate() {
    use opentide_fuzz::targets::tide::semantic_run_in;
    let (mut total, mut clean) = (0, 0);
    let mut first = None;
    for seed in 0..120 {
        let data = bytes(seed + 40_000, 600);
        let mut u = Unstructured::new(&data);
        let mut draw = Draw::new(&mut u);
        let kind = if seed % 2 == 0 {
            ObjectKind::RuleV1_1
        } else {
            ObjectKind::RuleV1_0
        };
        let value = objects::valid(&mut draw, kind);
        let rule = objects::finish_without_fault(&mut draw, kind, value);
        let (validation, _) = semantic_run_in(rule.text.as_bytes(), None).unwrap();
        total += 1;
        if validation.report.issues.is_empty() {
            clean += 1;
        } else if first.is_none() {
            first = Some(format!("{:?}\n{}", validation.report.issues, rule.text));
        }
    }
    assert!(
        f64::from(clean) / f64::from(total) > 0.8,
        "{clean} of {total} valid rules are clean; the first that is not:\n{}",
        first.unwrap_or_default()
    );
}

/// Exclusions drawn without a flaw are ones `validate` takes: it compiles
/// each into the query of its platform, and reports no error of theirs. An
/// expired one is a warning.
#[test]
fn every_exclusion_without_a_flaw_is_one_validate_takes() {
    use opentide_fuzz::targets::tide::semantic_run_in;
    let mut platforms = std::collections::BTreeSet::new();
    let mut bad = std::collections::BTreeMap::new();
    for seed in 0..1_500 {
        let data = bytes(seed + 60_000, 900);
        let mut u = Unstructured::new(&data);
        let mut draw = Draw::new(&mut u);
        let mut rule = objects::rule(&mut draw, seed % 2 == 0);
        let mut config = Config::default();
        if exclusions::add(&mut draw, &mut [&mut rule], &mut config) != Added::default() {
            continue;
        }
        let text = render::yaml(&mut draw, &rule);
        let (validation, _) = semantic_run_in(text.as_bytes(), Some(&config)).unwrap();
        if let Some(opentide_core::json::Json::Object(blocks)) = rule.get("configurations") {
            for (platform, block) in blocks {
                if block.get("exclusions").is_some() {
                    platforms.insert(platform.clone());
                }
            }
        }
        for issue in &validation.report.issues {
            let code = issue.code.clone();
            if code.starts_with("exclusion")
                && !matches!(code.as_str(), "exclusion_expired" | "exclusion_expiring")
            {
                let shared = config
                    .text("exclusions.toml")
                    .unwrap_or_default()
                    .to_owned();
                bad.entry(format!("{code}: {}", issue.message))
                    .or_insert_with(|| format!("seed {seed}\n{text}\n{shared}"));
            }
        }
    }
    assert_eq!(platforms.len(), exclusions::DIALECTS.len(), "{platforms:?}");
    assert!(bad.is_empty(), "{} findings: {bad:#?}", bad.len());
}
