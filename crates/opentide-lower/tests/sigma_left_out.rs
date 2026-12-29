//! What the module of a Sigma file leaves out of its text, and why: the parts of a rule that
//! nothing reads, and of a filter, whose conditions are one question.

use opentide_lower::sigma::{Context, lower};

const NONE: &str = "no condition names this search";
const BOXED: &str = "only a part that is a box names this search";

/// The parts of the file that its module leaves out, as text with the reason.
fn left(source: &str) -> Vec<(String, &'static str)> {
    let lowered = lower(source, &Context::default()).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(lowered.gave_up, None, "{source}");
    let out = lowered.left_out.iter();
    out.map(|out| {
        let text = source.get(out.at.start..out.at.end).unwrap_or_default();
        (text.to_owned(), out.because)
    })
    .collect()
}

fn owned(of: &[(&str, &'static str)]) -> Vec<(String, &'static str)> {
    of.iter()
        .map(|&(text, why)| (text.to_owned(), why))
        .collect()
}

const RULE: &str =
    "title: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  condition: s\n";

/// A filter of the rule above, with these searches and this `condition`.
fn filter(searches: &str, condition: &str) -> String {
    format!(
        "title: f\nlogsource:\n  product: t\nfilter:\n  rules: any\n{searches}  condition:{condition}\n---\n{RULE}"
    )
}

const THREE: &str = "  a:\n    f: 1\n  b:\n    f: 2\n  c:\n    f: 3\n";

/// A filter of one condition is lowered: what it names is read, and what it does not is left out.
#[test]
fn a_filter_of_one_condition_leaves_out_the_searches_it_does_not_name() {
    assert_eq!(
        left(&filter(THREE, " a")),
        owned(&[("b:\n    f: 2", NONE), ("c:\n    f: 3", NONE)])
    );
}

/// A filter of several conditions is one question about no one of them: what they name is a part
/// of a box.
#[test]
fn a_filter_of_several_conditions_says_that_a_box_names_its_searches() {
    assert_eq!(
        left(&filter(THREE, "\n    - a\n    - b")),
        owned(&[
            ("a:\n    f: 1", BOXED),
            ("b:\n    f: 2", BOXED),
            ("c:\n    f: 3", NONE),
        ])
    );
}

/// An aggregation of a filter is a box in place of its condition; one of a rule is read.
#[test]
fn an_aggregation_is_a_box_in_a_filter_and_is_read_in_a_rule() {
    let searches = "  a:\n    f: 1\n  b:\n    f: 2\n";
    assert_eq!(
        left(&filter(searches, " a | count() > 2")),
        owned(&[("a:\n    f: 1", BOXED), ("b:\n    f: 2", NONE)])
    );
    let rule = "title: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  u:\n    f: 2\n  condition: s | count() > 2\n";
    assert_eq!(left(rule), owned(&[("u:\n    f: 2", NONE)]));
}

/// What a correlation reads of a rule is not left out of it, and the rule is not said to be a box's.
#[test]
fn a_rule_that_a_correlation_reads_leaves_nothing_out() {
    let correlation = "title: c\ncorrelation:\n  type: event_count\n  rules: [r]\n  group-by: u\n  timespan: 1m\n  condition:\n    gte: 2\n---\n";
    let named = RULE.replace("title: r\n", "title: r\nname: r\n");
    assert_eq!(left(&format!("{correlation}{named}")), owned(&[]));
    let defined = named.replace("product: t\n", "product: t\n  definition: how\n");
    assert_eq!(
        left(&format!("{correlation}{defined}")),
        owned(&[(
            "definition: how",
            "what must be configured for the log to exist, in words"
        )])
    );
    // A part of a collection of Sigma 1 is a box, whatever else it says.
    let part = format!("action: global\n{defined}");
    assert_eq!(left(&format!("{correlation}{part}")), owned(&[]));
}

/// A filter that no rule of the file is read by is said to be for none of them, and no rule is said
/// to be a box's.
#[test]
fn a_filter_for_none_of_the_rules_is_the_only_part_left_out() {
    let source = format!(
        "title: f\nlogsource:\n  product: t\nfilter:\n  rules: [zz]\n  a:\n    f: 1\n  condition: a\n---\n{RULE}"
    );
    let left = left(&source);
    assert_eq!(left.len(), 1, "{left:?}");
    assert_eq!(left[0].1, "a filter for none of these rules");
    assert!(left[0].0.starts_with("title: f"), "{left:?}");
}

/// A chain of correlations nests only so deep: the rest is one box, and what only it names is left
/// out. A filter is read where it is for a rule, and none of the rules is left out for it.
#[test]
fn a_rule_that_only_a_box_names_is_left_out_and_a_filter_is_not_one() {
    let chain = |links: usize, filter: &str| {
        let chain: Vec<String> = (0..links)
            .map(|n| {
                let of = if n == links - 1 { "r".to_owned() } else { format!("c{}", n + 1) };
                format!(
                    "title: c\nname: c{n}\ncorrelation:\n  type: value_count\n  rules: [{of}]\n  timespan: 1m\n  condition:\n    gte: 2\n    field: x\n---\n"
                )
            })
            .collect();
        let rule = RULE.replace("title: r\n", "title: r\nname: r\n");
        format!("{}{rule}{filter}", chain.concat())
    };
    let filter = "---\ntitle: f\nlogsource:\n  product: t\nfilter:\n  rules: any\n  a:\n    f: 1\n  condition: a\n";
    let boxed = "only a rule that is a box names this rule";
    let names = |source: &str| -> Vec<(String, &'static str)> {
        let found = left(source);
        let name = |text: &str| text.lines().nth(1).unwrap_or_default().to_owned();
        found
            .into_iter()
            .map(|(text, why)| (name(&text), why))
            .collect()
    };
    assert_eq!(names(&chain(3, "")), owned(&[]));
    let deep = [
        ("name: c17", boxed),
        ("name: c18", boxed),
        ("name: c19", boxed),
        ("name: r", boxed),
    ];
    assert_eq!(names(&chain(20, "")), owned(&deep));
    // The rule that the filter is for is in the box, so nothing reads the filter: it is said to be
    // for none of them, and not also a rule that only a box names.
    let mut with_filter = vec![("logsource:", "a filter for none of these rules")];
    with_filter.extend(deep);
    assert_eq!(names(&chain(20, filter)), owned(&with_filter));
    // A filter for none of the rules is the one part left out of a shallow file.
    let none = filter.replace("rules: any", "rules: [zz]");
    let found = left(&chain(3, &none));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1, "a filter for none of these rules");
}

/// A condition nests only so deep: what it names past that is a part of a box, and the parts of
/// each connective, above it, are read.
#[test]
fn a_search_named_past_the_depth_a_condition_is_read_to_is_a_part_of_a_box() {
    let rule = |condition: &str| {
        format!(
            "title: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n  u:\n    f: b\n  condition: {condition}\n"
        )
    };
    let unused = ("u:\n    f: b", NONE);
    let boxed = ("s:\n    f: a", BOXED);
    assert_eq!(left(&rule("s and u")), owned(&[]));
    assert_eq!(left(&rule("s or not u")), owned(&[]));
    let nots = |n: usize| rule(&format!("{}s", "not ".repeat(n)));
    assert_eq!(left(&nots(12)), owned(&[unused]));
    assert_eq!(left(&nots(13)), owned(&[boxed, unused]));
    let groups = |n: usize| {
        let condition = (0..n).fold("s".to_owned(), |inner, n| {
            let by = if n % 2 == 0 { "and" } else { "or" };
            format!("(u {by} {inner})")
        });
        rule(&condition)
    };
    assert_eq!(left(&groups(12)), owned(&[]));
    assert_eq!(left(&groups(13)), owned(&[boxed]));
}
