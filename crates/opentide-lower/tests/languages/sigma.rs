//! Sigma: its modifiers, the attributes of its three kinds of document, and its correlations.
#![expect(
    clippy::unwrap_used,
    reason = "helpers outside #[test] functions: a panic fails the test"
)]

use opentide_lower::session::{Lowered, Refused};
use opentide_lower::sigma::{Context, lower, profile};
use opentide_sigma::Dialect;
use opentide_sigma::catalog::{Catalog, CatalogKind, Document, Spec};
use serde::Deserialize;

use crate::common::{Case, census, corpus, modules, root, rows_of_part};

#[test]
fn every_entry_has_a_row() {
    let spec = Spec::cached();
    let modifiers = spec
        .modifiers()
        .iter()
        .map(|m| ("modifier", m.name.clone()));
    let own = Catalog::cached(CatalogKind::HarfangLab)
        .dialect_only_modifiers()
        .map(|m| ("modifier", m.name.clone()));
    let types = spec
        .correlation_types()
        .iter()
        .map(|t| ("correlation type", t.name.clone()));
    let attributes = [
        ("detection", Document::Detection),
        ("correlation", Document::Correlation),
        ("filter", Document::Filter),
    ]
    .into_iter()
    .flat_map(|(of, document)| spec.attributes(document).map(move |a| (of, a.path.clone())));
    census(
        profile(),
        modifiers.chain(own).chain(types).chain(attributes),
        &[],
    );
}

/// What a case gives beside its rule.
#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct With {
    /// The rule is HarfangLab's.
    harfanglab: bool,
    /// Other files.
    files: Vec<(String, String)>,
}

/// Lowers a case as `with` says.
fn lowered(case: &Case) -> Result<Lowered, Refused> {
    let with: With = if case.with.is_null() {
        With::default()
    } else {
        serde_json::from_value(case.with.clone()).unwrap()
    };
    let files: Vec<(&str, &str)> = with
        .files
        .iter()
        .map(|(name, text)| (name.as_str(), text.as_str()))
        .collect();
    let dialect = if with.harfanglab {
        Dialect::HarfangLab
    } else {
        Dialect::Standard
    };
    lower(
        &case.query,
        &Context {
            dialect,
            files: &files,
        },
    )
}

#[test]
fn every_case_gives_its_module() {
    modules(profile(), lowered);
}

/// How many tests share the rows: together they are too slow for a pull request (#5329).
const PARTS: usize = 4;

#[test]
fn every_case_gives_its_rows_part_0() {
    rows_of_part(profile(), 0, PARTS, lowered);
}

#[test]
fn every_case_gives_its_rows_part_1() {
    rows_of_part(profile(), 1, PARTS, lowered);
}

#[test]
fn every_case_gives_its_rows_part_2() {
    rows_of_part(profile(), 2, PARTS, lowered);
}

#[test]
fn every_case_gives_its_rows_part_3() {
    rows_of_part(profile(), PARTS - 1, PARTS, lowered);
}

/// The rules of a folder of the repository's test data, by name.
fn rules(folder: &str) -> Vec<(String, String)> {
    let mut all: Vec<(String, String)> = std::fs::read_dir(root().join(folder))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "sigma" || e == "yml"))
        .map(|path| {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read_to_string(&path).unwrap())
        })
        .filter(|(name, _)| !name.contains(".broken.") && !name.contains("__invalid"))
        .collect();
    all.sort();
    assert!(!all.is_empty(), "{folder}");
    all
}

fn alone(source: &str) -> Result<Lowered, Refused> {
    lower(source, &Context::default())
}

#[test]
fn every_public_rule_lowers() {
    let mut all = rules("crates/testdata/conformance/external/sigma");
    all.extend(rules("crates/testdata/conformance/sigma/valid"));
    all.extend(rules("crates/testdata/corpus/sigma"));
    // HarfangLab's have a test of their own, and a filter alone finds nothing.
    all.retain(|(name, _)| !name.contains(".harfanglab.") && !name.starts_with("filter"));
    corpus(profile(), &all, alone);
}

#[test]
fn every_harfanglab_rule_lowers() {
    let mut all = rules("crates/testdata/conformance/sigma/valid");
    all.retain(|(name, _)| name.contains(".harfanglab."));
    assert!(!all.is_empty());
    for (name, rule) in all {
        let context = Context {
            dialect: Dialect::HarfangLab,
            files: &[],
        };
        let lowered = lower(&rule, &context).unwrap();
        assert_eq!(lowered.gave_up, None, "{name}");
    }
}

/// What random edits of the cases showed to be left out of a module, or in it twice.
#[test]
fn a_broken_rule_keeps_its_parts() {
    let rule =
        "title: r\nname: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n    g: b\n";
    let whole = format!("{rule}  condition: s\n");
    let count = |by: &str, more: &str| {
        format!(
            "title: c\ncorrelation:\n  type: event_count\n  rules: [r]\n  group-by: {by}\n  timespan: 1m\n  condition:\n    gte: 2\n{more}---\n{whole}"
        )
    };
    for broken in [
        // No condition, so no search has a place in one.
        rule.to_owned(),
        // No log source.
        whole.replace("product", "prod uct"),
        // Written twice.
        format!("detection:\n{whole}"),
        // A key named twice.
        count("[u, u]", ""),
        // A correlation with the name of the rule it is of, which is then its own.
        count("[u]", "name: r\n"),
        // A part of a collection of Sigma 1.
        format!("action: global\n{whole}"),
    ] {
        let lowered = alone(&broken).unwrap();
        assert_eq!(lowered.gave_up, None, "{broken}");
    }
}

/// A module nests 64 levels, so what nests deeper is a box, and a chain of plans is cut.
#[test]
fn a_deep_rule_keeps_its_parts() {
    let rule = |condition: &str| {
        format!(
            "title: r\nname: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n    g: b\n  u:\n    f: c\n  condition: {condition}\n"
        )
    };
    let condition = (0..20).fold("s".to_owned(), |inner, n| {
        let by = if n % 2 == 0 { "and" } else { "or" };
        format!("(u {by} {inner})")
    });
    let filters: Vec<String> = (0..40)
        .map(|n| {
            format!(
                "---\ntitle: f{n}\nlogsource:\n  product: t\nfilter:\n  rules: any\n  s:\n    u: x\n  condition: not s\n"
            )
        })
        .collect();
    let chain: Vec<String> = (0..20)
        .map(|n| {
            let of = if n == 19 { "r".to_owned() } else { format!("c{}", n + 1) };
            format!(
                "title: c\nname: c{n}\ncorrelation:\n  type: value_count\n  rules: [{of}]\n  timespan: 1m\n  condition:\n    gte: 2\n    field: x\n---\n"
            )
        })
        .collect();
    for deep in [
        rule(&condition),
        rule("s") + &filters.concat(),
        chain.concat() + &rule(&condition),
    ] {
        let lowered = alone(&deep).unwrap();
        assert_eq!(lowered.gave_up, None, "{deep}");
    }
}

/// A document with `action` is a part of a collection of Sigma 1, which pySigma merges into the
/// documents after it: one with a filter is a question too, and no filter of the rule.
#[test]
fn a_filter_with_action_is_a_question() {
    let file = |action: &str| {
        format!(
            "{action}title: f\nlogsource:\n  product: t\nfilter:\n  rules: any\n  u:\n    u: admin\n  condition: not u\n---\ntitle: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  condition: s\n"
        )
    };
    for (action, asks) in [("action: global\n", true), ("", false)] {
        let lowered = alone(&file(action)).unwrap();
        assert_eq!(lowered.gave_up, None);
        let module = lowered.module.write();
        assert_eq!(module.contains("\"action: global\""), asks, "{module}");
        assert_eq!(module.contains("admin"), !asks, "{module}");
    }
}

/// The conditions of a rule alone can stand for more searches than are written out.
#[test]
fn a_rule_too_large_by_itself_is_a_question() {
    let rule = |conditions: usize| {
        let of = "    - 1 of s*\n".repeat(conditions);
        let searches: Vec<String> = (0..40).map(|n| format!("  s{n}:\n    u: x{n}\n")).collect();
        let searches = searches.concat();
        format!("title: r\nlogsource:\n  product: t\ndetection:\n{searches}  condition:\n{of}")
    };
    for (conditions, whole) in [(50, true), (51, false)] {
        let lowered = alone(&rule(conditions)).unwrap();
        assert_eq!(lowered.gave_up, None);
        assert_eq!(
            lowered.module.write().contains("x39"),
            whole,
            "{conditions}"
        );
    }
}

/// The filters for a rule are written once for each of its conditions, so many of both would make a
/// module that is their product: past a limit each condition is one question, and says so.
#[test]
fn a_rule_too_large_with_its_filters_is_a_question() {
    let rule = |conditions: usize| {
        let of = "    - s\n".repeat(conditions);
        let searches: Vec<String> = (0..40).map(|n| format!("  s{n}:\n    u: x{n}\n")).collect();
        let searches = searches.concat();
        format!(
            "title: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  condition:\n{of}---\ntitle: f\nlogsource:\n  product: t\nfilter:\n  rules: any\n{searches}  condition: not 1 of s*\n"
        )
    };
    let whole = alone(&rule(40)).unwrap();
    assert_eq!(whole.gave_up, None);
    let whole = whole.module.write();
    assert!(whole.contains("x39"));
    let large = alone(&rule(400)).unwrap();
    assert_eq!(large.gave_up, None);
    let large = large.module.write();
    assert!(!large.contains("x39"));
    assert_eq!(large.matches("\"condition\"").count(), 400);
    assert!(large.len() < whole.len(), "{} bytes", large.len());
}

#[test]
fn a_filter_alone_is_no_query() {
    for (name, rule) in rules("crates/testdata/conformance/sigma/valid") {
        if name.starts_with("filter") {
            assert!(matches!(alone(&rule), Err(Refused::Empty)), "{name}");
        }
    }
}

/// What pySigma refuses, where opentide's checks report it or a modifier cannot take what the one
/// before it made, is a question to the product, a box, and never a test that one reading of it
/// would make (#5441).
#[test]
fn what_is_refused_is_a_question() {
    // Some that pySigma 2.5.0 refuses are tests all the same, and are not asked here: opentide's
    // checks report nothing for them, so the meaning reads each modifier over what the one before
    // it made.
    // - `re|cased`: a regular expression that has its letter case, as each has without `cased`.
    // - `cidr|cased`: the network, which has no letter case.
    // - `gt|hour`: the hour is more than the number, as of `hour|gt`, which pySigma loads.
    // - `neq|exists: true`: the field is not there, as of `exists|neq`, which pySigma loads.
    // - the keyword `true`: the text `true`. pySigma loads it, and only its matcher refuses it.
    for entry in [
        "f|contains|re: a",
        "f|all|re:\n      - a\n      - b",
        "f|neq|re: a",
        "f|cased|re: a",
        "f|gt|lt: 5",
        "f|cased: 5",
        "f|contains: true",
        "f|windash|cidr: 10.0.0.0/8",
        // The checks report nothing here: `windash` takes a text, and `cidr` made a network.
        "f|cidr|windash: 10.0.0.0/8",
    ] {
        let rule = format!(
            "title: r\nlogsource:\n  product: t\ndetection:\n  s:\n    {entry}\n  condition: s\n"
        );
        let lowered = alone(&rule).unwrap();
        assert_eq!(lowered.gave_up, None, "{entry}");
        let module: serde_json::Value = serde_json::from_str(&lowered.module.write()).unwrap();
        let entry_says = &module["plans"]["main"]["where"];
        assert!(
            entry_says["truth"]["box"].is_string(),
            "{entry}: {entry_says}"
        );
    }
}

/// Only `temporal` and `temporal_ordered` look for events near each other. What a correlation of
/// another type finds has the fields that are asked of it, as the meaning says, so the one that
/// names it reads them, however that type begins.
#[test]
fn a_type_that_only_starts_with_temporal_is_not_temporal() {
    let rule =
        "title: r\nname: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  condition: s\n";
    let inner =
        "title: i\nname: i\ncorrelation:\n  type: temporal_other\n  rules: [r]\n  timespan: 1m\n";
    let outer = "title: o\ncorrelation:\n  type: value_count\n  rules: [i]\n  timespan: 1h\n  condition:\n    field: user\n    gte: 2\n";
    let lowered = alone(&format!("{outer}---\n{inner}---\n{rule}")).unwrap();
    assert_eq!(lowered.gave_up, None);
    let module = lowered.module.write();
    assert!(module.contains("sigma::value::user"), "{module}");
}

/// A condition of `temporal` or `temporal_ordered` counts rules, not the values of a field, so a
/// `field` there says nothing, as in pySigma.
#[test]
fn a_field_in_a_temporal_condition_is_not_read() {
    let rule =
        "title: r\nname: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  condition: s\n";
    for kind in ["temporal", "temporal_ordered"] {
        let correlation = format!(
            "title: c\ncorrelation:\n  type: {kind}\n  rules: [r]\n  timespan: 1m\n  condition:\n    field: user\n    gte: 1\n"
        );
        let lowered = alone(&format!("{correlation}---\n{rule}")).unwrap();
        assert_eq!(lowered.gave_up, None, "{kind}");
        let module: serde_json::Value = serde_json::from_str(&lowered.module.write()).unwrap();
        let main = &module["plans"]["main"];
        assert_eq!(main["node"], "keep", "{kind}: {module}");
        assert_eq!(main["input"]["node"], "sequence", "{kind}: {module}");
        assert!(!module.to_string().contains("user"), "{kind}: {module}");
    }
}

/// A correlation that groups by a field without a name is a box, over the rows of its rules. The
/// rule beside it stays a filter.
#[test]
fn a_field_without_a_name_makes_a_box_of_its_correlation_alone() {
    let rule = |name: &str| {
        format!(
            "---\ntitle: {name}\nname: {name}\nlogsource:\n  product: t\ndetection:\n  s:\n    f: {name}\n  condition: s\n"
        )
    };
    let correlations = [
        (
            "type: event_count\n  group-by: ['']\n  condition: {gte: 2}",
            "correlation.group-by",
        ),
        (
            "type: value_count\n  group-by: [u]\n  condition: {gte: 2, field: ''}",
            "correlation.condition.field",
        ),
        (
            "type: temporal\n  group-by: [w]\n  aliases: {w: {r: ''}}",
            "correlation.aliases",
        ),
    ];
    for (correlation, name) in correlations {
        let source = format!(
            "title: c\ncorrelation:\n  rules: [r]\n  timespan: 1m\n  {correlation}\n{}{}",
            rule("r"),
            rule("beside")
        );
        let lowered = alone(&source).unwrap();
        assert_eq!(lowered.gave_up, None, "{correlation}");
        assert!(lowered.mended.is_empty(), "{:?}", lowered.mended);
        let module = lowered.module.write();
        assert_eq!(module.matches(r#""node":"box""#).count(), 1, "{module}");
        assert_eq!(module.matches(r#""node":"filter""#).count(), 2, "{module}");
        assert_eq!(boxes(&module), [name], "{module}");
    }
}

/// The names of the boxes of a module, in its order.
fn boxes(module: &str) -> Vec<&str> {
    let named = module.split(r#""box":""#).skip(1);
    named.filter_map(|rest| rest.split('"').next()).collect()
}

/// Nobody says how many rows a correlation is, so not what the values of its rows add up to. The
/// different values of them are as many, whatever the number of rows.
#[test]
fn what_adds_up_the_rows_of_a_correlation_is_a_box() {
    let of = |kind: &str, rules: &str| {
        let source = format!(
            "title: c\ncorrelation:\n  type: {kind}\n  rules: [{rules}]\n  group-by: [u]\n  timespan: 1m\n  condition: {{gte: 1, field: n, percentile: 50}}\n---\ntitle: many\nname: many\ncorrelation:\n  type: event_count\n  rules: [r]\n  group-by: [u]\n  timespan: 1m\n  condition: {{gte: 2}}\n---\ntitle: r\nname: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  condition: s\n"
        );
        let lowered = alone(&source).unwrap();
        assert_eq!(lowered.gave_up, None, "{kind}");
        lowered.module.write()
    };
    for kind in ["value_sum", "value_avg", "value_median", "value_percentile"] {
        assert_eq!(boxes(&of(kind, "many")), [kind], "{kind}");
        assert_eq!(boxes(&of(kind, "r, many")), [kind], "{kind}");
    }
    assert_eq!(boxes(&of("value_count", "many")), Vec::<&str>::new());
}

/// A correlation of these entries, and a rule for each of these names, of which `a` has an id too.
fn correlated(entries: &str, rules: &[&str]) -> String {
    let mut source = format!("title: c\ncorrelation:\n  timespan: 1m\n  {entries}\n");
    for name in rules {
        let id = if *name == "a" {
            "id: 5638f7c0-ac70-491d-8465-2a65075e0d86\n"
        } else {
            ""
        };
        source.push_str(&format!(
            "---\ntitle: {name}\n{id}name: {name}\nlogsource:\n  product: t\ndetection:\n  s:\n    f: {name}\n  condition: s\n"
        ));
    }
    source
}

/// What a module leaves out of its text, and why.
fn left<'s>(source: &'s str, lowered: &Lowered) -> Vec<(&'s str, &'static str)> {
    let left = lowered.left_out.iter();
    left.map(|out| (source.get(out.at.start..out.at.end).unwrap(), out.because))
        .collect()
}

/// An alias whose entry can have the other name of a rule that nobody supplied does not say that it
/// leaves the rule out.
#[test]
fn an_alias_says_nothing_of_a_rule_that_nobody_supplied() {
    let of = |rule: &str, entry: &str| {
        let source = correlated(
            &format!(
                "type: event_count\n  rules: [{rule}]\n  group-by: [who]\n  aliases: {{who: {{{entry}: u}}}}\n  condition: {{gte: 2}}"
            ),
            &["a", "b"],
        );
        alone(&source).unwrap().module.write()
    };
    let unknown = "99999999-ac70-491d-8465-2a65075e0d86";
    let module = of(unknown, "other");
    assert!(boxes(&module).contains(&"correlation.aliases"), "{module}");
    // Of one that is there its names are known, and so it is of a UUID in another spelling; and an
    // entry for one that is there is for no other.
    for (rule, entry, field) in [
        ("a", "other", "who"),
        ("a", "5638F7C0-AC70-491D-8465-2A65075E0D86", "u"),
        (unknown, "99999999-AC70-491D-8465-2A65075E0D86", "u"),
        (unknown, "b", "who"),
    ] {
        let module = of(rule, entry);
        assert!(!boxes(&module).contains(&"correlation.aliases"), "{module}");
        let reads = format!(r#""field":"{field}""#);
        assert!(module.contains(&reads), "{field}: {module}");
    }
}

/// A rule that nobody supplied counts once too, by its one word or the two spellings of a UUID.
#[test]
fn a_rule_that_nobody_supplied_counts_once() {
    for again in [
        "other, other",
        "99999999-ac70-491d-8465-2a65075e0d86, 99999999-AC70-491D-8465-2A65075E0D86",
    ] {
        let source = correlated(
            &format!("type: temporal\n  rules: [{again}, b]\n  condition: {{gte: 2}}"),
            &["b"],
        );
        let module = alone(&source).unwrap().module.write();
        assert_eq!(boxes(&module).len(), 1, "{module}");
    }
}

/// A correlation of another file names each of its rules once too.
#[test]
fn a_correlation_of_the_context_names_a_rule_once() {
    let inner = |rules: &str| {
        let text = correlated(
            &format!("type: temporal\n  rules: [{rules}]\n  condition: {{gte: 2}}"),
            &[],
        );
        text.replacen("title: c\n", "title: inner\nname: inner\n", 1)
    };
    let module = |rules: &str| {
        let source = correlated(
            "type: temporal\n  rules: [inner, b]\n  condition: {gte: 2}",
            &["a", "b"],
        );
        let beside = inner(rules);
        let context = Context {
            files: &[("inner.yml", beside.as_str())],
            ..Context::default()
        };
        lower(&source, &context).unwrap().module.write()
    };
    let shape = |module: &str| module.matches(r#""node":"#).count();
    let once = module("a, b");
    let twice = module("a, 5638f7c0-ac70-491d-8465-2a65075e0d86, b");
    assert_eq!(shape(&once), shape(&twice), "{twice}");
    assert_eq!(boxes(&twice), Vec::<&str>::new());
}

/// Only a condition that holds for all rules and not for one by itself says what the order of a
/// `temporal_ordered` asks for, and none does where a rule comes again.
#[test]
fn a_condition_that_leaves_the_order_open_is_a_question() {
    let of = |rules: &str, condition: &str| {
        let source = correlated(
            &format!("type: temporal_ordered\n  rules: [{rules}]\n  condition: {{{condition}}}"),
            &["a", "b", "c"],
        );
        let module = alone(&source).unwrap().module.write();
        !boxes(&module).is_empty()
    };
    for asked in ["gte: 2", "gte: 3", "gt: 1, lte: 3", "eq: 3"] {
        assert!(!of("a, b, c", asked), "{asked}");
    }
    for open in ["gte: 1", "lte: 3", "lt: 3", "eq: 2", "gte: 4"] {
        assert!(of("a, b, c", open), "{open}");
    }
    let id = "5638f7c0-ac70-491d-8465-2a65075e0d86";
    assert!(of("a, b, a", "gte: 2"));
    assert!(of(&format!("a, {id}, b"), "gte: 3"));
}

/// What the plan of a correlation does not read is told, with why.
#[test]
fn what_a_correlation_does_not_read_is_left_out() {
    let of = |entries: &str| {
        let source = correlated(entries, &["a", "b", "c"]);
        let lowered = alone(&source).unwrap();
        let left = left(&source, &lowered);
        let own = |text: &str| !text.starts_with("title: ");
        let mine = left.into_iter().filter(|(text, _)| own(text));
        mine.map(|(text, why)| (text.to_owned(), why))
            .collect::<Vec<_>>()
    };
    let field = "a type that counts events or rules reads no field";
    for kind in ["event_count", "temporal", "temporal_ordered"] {
        let left = of(&format!(
            "type: {kind}\n  rules: [a, b]\n  condition: {{gte: 2, field: v}}"
        ));
        assert_eq!(left, [("v".to_owned(), field)], "{kind}");
    }
    assert_eq!(
        of("type: value_count\n  rules: [a, b]\n  condition: {gte: 2, field: v}"),
        []
    );
    let id = "5638f7c0-ac70-491d-8465-2a65075e0d86";
    assert_eq!(
        of(&format!("type: temporal\n  rules: [a, {id}, b, c]")),
        [(id.to_owned(), "`rules` names this rule before")]
    );
    assert_eq!(of("type: temporal_ordered\n  rules: [a, b, a, c]"), []);
    let ordered = of("type: temporal_ordered\n  rules: [a, b, c]\n  condition: {gte: 2}");
    assert_eq!(ordered.len(), 1, "{ordered:?}");
    assert!(ordered[0].0.contains("{gte: 2}"), "{ordered:?}");
    assert_eq!(
        of("type: temporal_ordered\n  rules: [a, b, c]\n  condition: {gte: 3}"),
        []
    );
    // Of a box the whole correlation is asked.
    for boxed in [
        "type: temporal_ordered\n  rules: [a, b, c]\n  group-by: ['']\n  condition: {gte: 2}",
        "type: temporal\n  rules: [a, b, c]\n  group-by: ['']\n  condition: {gte: 2, field: v}",
        "type: temporal_ordered\n  rules: [a, b, a, c]\n  condition: {gte: 2, field: v}",
        "type: event_count\n  rules: [a, b, c]\n  condition: {field: v}",
        "type: temporal\n  rules: [a, 5638f7c0-ac70-491d-8465-2a65075e0d86, b, c]\n  group-by: ['']",
    ] {
        assert_eq!(of(boxed), [], "{boxed}");
    }
}
