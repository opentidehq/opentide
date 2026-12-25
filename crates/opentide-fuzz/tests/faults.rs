//! The faults the `semantic` and `from_node` targets found, each named by a
//! unit test (the replay holds the inputs; these say what the fault was).
//! They moved here from opentide-cli's and opentide-schema's replay files
//! when those files' loops did (#2760).

#![expect(
    clippy::unwrap_used,
    reason = "a test: an unreadable seed is a failure"
)]

use std::time::{Duration, Instant};

use opentide_compile::dry_run::Outcome;
use opentide_core::json::Json;
use opentide_fuzz::saved::crate_dir;
use opentide_fuzz::targets::tide::{from_node, semantic, semantic_check, semantic_run};
use opentide_workspace::validate::Validation;

/// The fuzzer's `-timeout` in CI is 10 s per input; a debug build gets more.
const BUDGET: Duration = Duration::from_secs(30);

/// The rule a `semantic` seed holds: its bytes after the mode byte (format 2
/// puts a `0`, raw, in front of what the target reads).
fn seed(name: &str) -> Vec<u8> {
    let bytes = std::fs::read(crate_dir().join("seeds/semantic").join(name)).unwrap();
    assert_eq!(
        bytes.first(),
        Some(&0),
        "{name}: a format 2 seed starts with 0"
    );
    bytes[1..].to_vec()
}

/// Each issue's code and field path (`code at a.b.c`).
fn issues(validation: &Validation) -> Vec<String> {
    validation
        .report
        .issues
        .iter()
        .map(|issue| format!("{} at {}", issue.code, issue.field_path.join(".")))
        .collect()
}

/// The platforms the dry run compiled a payload for.
fn compiled(outcome: &Outcome) -> Vec<String> {
    match outcome.payload.get("payloads") {
        Some(Json::Object(payloads)) => payloads.keys().cloned().collect(),
        _ => Vec::new(),
    }
}

/// The seed every mutation starts from validates and compiles a payload for
/// every platform opentide deploys to: the fuzzer reaches each one's compile.
#[test]
fn the_template_validates_and_compiles_a_payload_for_every_platform() {
    let run = semantic_run(&seed("template.yaml")).unwrap();
    assert!(
        run.validation.report.issues.is_empty(),
        "{:?}",
        issues(&run.validation)
    );
    assert_eq!(run.dry_run.exit_code, 0);
    let platforms: Vec<String> = opentide_schema::platforms::PLATFORMS
        .iter()
        .filter(|platform| platform.deploys)
        .map(|platform| platform.id.to_owned())
        .collect();
    assert_eq!(compiled(&run.dry_run), platforms);
}

/// #1926: a Defender frequency whose last character is multi-byte is a
/// finding on the field, and the dry run fails that block, not the run.
#[test]
fn a_multi_byte_defender_frequency_is_a_finding_not_a_panic() {
    for name in [
        "defender-frequency-multibyte.yaml",
        "defender-frequency-emoji.yaml",
    ] {
        let run = semantic_run(&seed(name)).unwrap();
        assert_eq!(
            issues(&run.validation),
            [
                "microsoft_defender_frequency at configurations.microsoft_defender.schedule.frequency"
            ],
            "{name}"
        );
        assert_eq!(run.dry_run.exit_code, 1, "{name}");
    }
}

/// #1928: a Splunk lookback whose minutes overflow is a finding, and the dry
/// run writes no wrapped earliest time.
#[test]
fn an_overflowing_splunk_lookback_is_a_finding_not_a_wrapped_time() {
    let run = semantic_run(&seed("splunk-lookback-overflow.yaml")).unwrap();
    assert_eq!(
        issues(&run.validation),
        ["schema_validation at configurations.splunk.scheduling.timerange.lookback"]
    );
    let payload = Json::Object(run.dry_run.payload.clone()).to_compact();
    assert!(!payload.contains("\"--"), "{payload}");
}

/// #2991: the value oracle of `semantic` passes on what the product writes for the
/// #1928 seed, and fails on what a release build wrapped it into (`--4046744073709553152m@m`)
/// and on a time that is non-negative but not the lookback's minutes.
#[test]
fn the_value_oracle_catches_a_wrapped_lookback() {
    let rule = seed("splunk-lookback-overflow.yaml");
    semantic(&rule);
    let mut rule_ok = rule.clone();
    let text = String::from_utf8(rule_ok.clone()).unwrap();
    rule_ok = text.replace("9999999999999999d", "90m").into_bytes();
    semantic(&rule_ok);
    let run = semantic_run(&rule_ok).unwrap();
    let wrong = |time: &str| {
        let mut payload = Json::Object(run.dry_run.payload.clone()).to_compact();
        assert!(payload.contains("-90m@m"), "{payload}");
        payload = payload.replace("-90m@m", time);
        let mut outcome = run.dry_run.clone();
        outcome.payload = match Json::parse(&payload).unwrap() {
            Json::Object(object) => object,
            other => panic!("{other:?}"),
        };
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            semantic_check(&rule_ok, &run.validation, Some(&outcome), true);
        }))
        .is_err()
    };
    assert!(
        wrong("--4046744073709553152m@m"),
        "a wrapped time is caught"
    );
    assert!(
        wrong("-91m@m"),
        "minutes that are not the lookback's are caught"
    );
    assert!(!wrong("-90m@m"), "the lookback's own minutes pass");
}

/// #2991: a rule `validate` refuses for another reason (a mangled uuid) has no issue at its
/// lookback and no Splunk payload: the value oracle holds nothing to it.
#[test]
fn the_value_oracle_leaves_a_rule_validate_refused_for_another_reason() {
    let path = crate_dir().join("regressions/semantic/splunk-lookback-with-a-mangled-uuid.yaml");
    let bytes = std::fs::read(path).unwrap();
    assert_eq!(bytes.first(), Some(&0));
    let run = semantic_run(&bytes[1..]).unwrap();
    assert!(!run.validation.report.issues.is_empty());
    assert!(
        !issues(&run.validation)
            .iter()
            .any(|issue| issue.ends_with("lookback")),
        "{:?}",
        issues(&run.validation)
    );
    semantic(&bytes[1..]);
}

/// #1927: nested aliases past the loader's budget are a YAML error for
/// validate and for the dry run; within it, the dry run copies them out and
/// compiles every block.
#[test]
fn nested_aliases_past_the_budget_are_refused_and_within_it_compile() {
    let run = semantic_run(&seed("nested-alias-expansion.yaml")).unwrap();
    assert_eq!(issues(&run.validation), ["yaml_parse at "]);
    assert_eq!(run.dry_run.exit_code, 1);
    assert!(compiled(&run.dry_run).is_empty());

    let run = semantic_run(&seed("nested-alias-within-budget.yaml")).unwrap();
    assert!(
        !issues(&run.validation)
            .iter()
            .any(|issue| issue.starts_with("yaml_parse")),
        "{:?}",
        issues(&run.validation)
    );
    assert_eq!(
        compiled(&run.dry_run).len(),
        opentide_schema::platforms::PLATFORMS
            .iter()
            .filter(|platform| platform.deploys)
            .count()
    );
}

/// An input over the cap is not run: a rule file is a few kilobytes.
#[test]
fn an_input_over_the_cap_is_skipped() {
    let big = vec![b'#'; opentide_fuzz::targets::tide::SEMANTIC_MAX_INPUT + 1];
    assert!(semantic_run(&big).is_none());
}

/// A billion laughs: aliases nested so the tree expands to 2^40 values. The
/// loader shares aliased nodes and the conversion stops at its budget.
#[test]
fn nested_aliases_neither_hang_nor_exhaust_memory() {
    use std::fmt::Write as _;
    let mut text = String::from("a0: &a0 [x, x]\n");
    for level in 1..40 {
        let previous = level - 1;
        writeln!(text, "a{level}: &a{level} [*a{previous}, *a{previous}]").unwrap();
    }
    text.push_str("tags: *a39\nexamples: [*a39, *a39]\n");
    let started = Instant::now();
    from_node(text.as_bytes());
    assert!(started.elapsed() < BUDGET, "{:?}", started.elapsed());
}

/// Each saved session (seeds and regressions of `protocol`) is served to its
/// end (after the four bytes of the plainest `Init` draw): `serve` returns `Ok`, and `shutdown` is answered. A random session may
/// send `exit` early, so the target itself checks only for `-32603`.
#[test]
fn saved_protocol_sessions_end_and_answer_shutdown() {
    let mut ran = 0;
    for input in opentide_fuzz::saved::inputs("protocol", None, &[]) {
        let (result, output) =
            opentide_fuzz::targets::lsp::run_session(input.bytes.get(4..).unwrap_or_default());
        let text = String::from_utf8_lossy(&output);
        assert!(result.is_ok(), "{}: {result:?}", input.path.display());
        assert!(
            text.contains("\"id\":999999"),
            "{}: no shutdown reply: {text}",
            input.path.display()
        );
        ran += 1;
    }
    assert!(ran >= 3, "only {ran} sessions");
}

/// #2997: `**` is a secret, `*` the mask, and `b1` twice: the masks of the two
/// `b1` stand next to each other and spell `**`. Masking cannot hide a secret
/// made of the mask's own bytes (`opentide_core::mask` proves nothing for it),
/// so the `core` target must not demand its removal. The input is the saved
/// one; the fault was in the check, the product is right.
#[test]
fn a_secret_spelled_by_the_mask_is_not_one_masking_can_remove() {
    let input =
        std::fs::read(crate_dir().join("regressions/core/mask-secret-spelled-by-mask")).unwrap();
    let target = opentide_fuzz::find("core").unwrap();
    let mut u = arbitrary::Unstructured::new(&input);
    (target.run)(&mut u).unwrap();
    // The product's side of it: the secret is in the output, and that is all
    // the masks can do.
    let out = opentide_core::mask::mask_secrets("b1b1", &["**", "b1"], "*");
    assert_eq!(out, "**");
}
