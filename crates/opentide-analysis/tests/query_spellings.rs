//! #4720: a query is checked however its YAML is written.
//!
//! What deploy sends is the loaded value, so the text the engines check is the loaded value too:
//! for every spelling of a key and every style of scalar, the generated files below are loaded
//! and the query extracted from each is compared with the one the loader read. A file that loads
//! and whose query is not extracted fails: a query is never skipped without a word.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::tide::{
    InjectedQuery, analyze_queries, extract_injections, remap_span, repairs,
};
use opentide_core::tree::{Node, Value};
use opentide_core::{ByteSpan, node};

const HEAD: &str =
    "name: Rule\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\n";

fn codes(source: &str) -> Vec<String> {
    node::load(source).unwrap_or_else(|error| panic!("{source}\n{error}"));
    analyze_queries(source, &[])
        .into_iter()
        .flat_map(|query| query.diagnostics)
        .map(|d| d.code.clone())
        .collect()
}

/// Every spelling of the entry `query: index=main | where (a=1` gives the same error, on the
/// same text.
#[test]
fn a_bad_query_is_an_error_in_every_spelling_of_its_key() {
    const QUERY: &str = "index=main | where (a=1";
    let plain = format!("{HEAD}configurations:\n  splunk:\n    query: {QUERY}\n");
    let expected = codes(&plain);
    assert_eq!(expected.len(), 1, "{expected:?}");
    for block in [
        format!("  splunk:\n    query:\t{QUERY}\n"),
        format!("  splunk:\n    &q query: {QUERY}\n"),
        format!("  splunk:\n    !!str query: {QUERY}\n"),
        format!("  splunk:\n    query : {QUERY}\n"),
        format!("  splunk:\n    \"query\" : {QUERY}\n"),
        format!("  splunk:\n    \"query\":\t{QUERY}\n"),
        format!("  splunk:\n    \"qu\\x65ry\": {QUERY}\n"),
        format!("  splunk:\n    ? query\n    : {QUERY}\n"),
        format!("  splunk:\n    ? query\n    : |\n     {QUERY}\n"),
        format!("  splunk:\n    query: &q {QUERY}\n"),
        format!("  splunk:\n    query:\n      &q\n      {QUERY}\n"),
        format!("  splunk:\n    query: # why\n      {QUERY}\n"),
        format!("  splunk: {{query: {QUERY}}}\n"),
        format!("  splunk: {{\"query\":\"{QUERY}\"}}\n"),
        format!("  &s splunk :\n    query: {QUERY}\n"),
        format!("  ? splunk\n  : query: {QUERY}\n"),
        format!("  splunk: &s\n    query: {QUERY}\n"),
    ] {
        let source = format!("{HEAD}configurations:\n{block}");
        assert_eq!(codes(&source), expected, "{source}");
        let found = &analyze_queries(&source, &[])[0];
        assert_eq!(&*found.query.inner, QUERY, "{source}");
        let written = source.get(found.query.host_span.start..).unwrap();
        assert!(written.starts_with(QUERY), "{source}");
    }
    // An alias of the value, and of the whole block: found where the anchor is.
    for (anchor, block) in [
        (format!("x: &q {QUERY}\n"), "  splunk:\n    query: *q\n"),
        (format!("x: &q\n  query: {QUERY}\n"), "  splunk: *q\n"),
        (
            format!("x:\n- &q |2-\n   {QUERY}\n"),
            "  splunk:\n    query: *q\n",
        ),
        (format!("x: [&q '{QUERY}']\n"), "  splunk:\n    query: *q\n"),
    ] {
        let source = format!("{HEAD}{anchor}configurations:\n{block}");
        assert_eq!(codes(&source), expected, "{source}");
        let query = &analyze_queries(&source, &[])[0].query;
        assert_eq!(query.inner.trim_start(), QUERY, "{source}");
        assert!(query.is_placed(), "{source}");
        assert!(
            source
                .get(query.host_span.start..)
                .unwrap()
                .trim_start()
                .starts_with(QUERY),
            "{source}"
        );
    }
}

/// The issue's opposite case: an anchor on a line of its own is no part of the query.
#[test]
fn a_good_query_under_an_anchor_of_its_own_line_is_no_error() {
    let source = format!(
        "{HEAD}configurations:\n  sentinel:\n    query:\n      &a\n      SecurityEvent | take 5\n"
    );
    let found = analyze_queries(&source, &[]);
    assert_eq!(found.len(), 1);
    assert_eq!(&*found[0].query.inner, "SecurityEvent | take 5");
    assert!(
        found[0].diagnostics.is_empty(),
        "{:?}",
        found[0].diagnostics
    );
}

/// A HarfangLab selection in flow form is a selection: a condition naming another is an error.
#[test]
fn a_flow_selection_is_checked_as_the_block_one() {
    let rule = |selection: &str| {
        format!(
            "{HEAD}configurations:\n  harfanglab:\n    sigma:\n      logsource: {{category: process_creation, product: windows}}\n      selections:\n{selection}      condition: s and missing\n"
        )
    };
    let block = codes(&rule(
        "        - name: s\n          field: Image\n          value: x\n",
    ));
    assert_eq!(block, ["sigma_unknown_identifier"]);
    assert_eq!(
        codes(&rule("        - {name: s, field: Image, value: x}\n")),
        block
    );
    assert_eq!(
        codes(&rule(
            "        [{\"name\":\"s\", field: Image, value: [x, 'y']}]\n"
        )),
        block
    );
}

/// A HarfangLab YARA body given by an alias is checked as the body written out.
#[test]
fn an_aliased_yara_condition_is_checked_as_the_one_written_out() {
    let rule = |condition: &str| {
        format!(
            "{HEAD}x: &c $a and and\nconfigurations:\n  harfanglab:\n    yara:\n      strings: $a = \"x\"\n      condition: {condition}\n"
        )
    };
    let written = codes(&rule("$a and and"));
    assert!(
        written.iter().any(|c| c == "yara_parse_error"),
        "{written:?}"
    );
    assert_eq!(codes(&rule("*c")), written);
}

/// Two platforms sharing one query by an alias are both checked, and its text is coloured once.
#[test]
fn a_query_two_blocks_share_is_checked_for_both_and_coloured_once() {
    let source = format!(
        "{HEAD}configurations:\n  sentinel:\n    query: &q SecurityEvent | wher x == 1\n  microsoft_defender:\n    query: *q\n"
    );
    let found = analyze_queries(&source, &[]);
    let platforms: Vec<&str> = found.iter().map(|q| q.query.platform.as_str()).collect();
    assert_eq!(platforms, ["sentinel", "microsoft_defender"]);
    assert!(found.iter().all(|q| !q.diagnostics.is_empty()));
    assert!(!found[0].tokens.is_empty());
    assert!(found[1].tokens.is_empty());
}

/// A quick fix inside a flow mapping keeps the mapping whole: one with a `,` is not offered in a
/// plain scalar.
#[test]
fn a_fix_in_a_flow_mapping_reads_back() {
    let source =
        format!("{HEAD}configurations:\n  sentinel: {{query: SecurityEvent | wher x == 1}}\n");
    let found = analyze_queries(&source, &[]);
    let d = &found[0].diagnostics[0];
    assert_eq!(d.suggestion.as_deref(), Some("where"), "{d:?}");
}

/// The value at `configurations.<platform>.query`.
fn loaded(source: &str, platform: &str) -> Option<String> {
    let document = node::load(source).ok()?;
    let query: Node<'_> = document
        .root_node()?
        .get("configurations")?
        .get(platform)?
        .get("query")?;
    match query.value() {
        Value::Str(text) => Some(text.to_owned()),
        _ => None,
    }
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0 >> 33).unwrap() % n
    }

    fn pick<'a>(&mut self, from: &[&'a str]) -> &'a str {
        from[self.below(from.len())]
    }
}

/// How a query's entry is written: `{K}` the key, `{V}` the value.
const ENTRIES: &[&str] = &[
    "configurations:\n  sentinel:\n    {K}{V}",
    "configurations:\n  sentinel:\n    status: x\n    {K}{V}\n    other: y",
    "configurations: &c\n  ? sentinel\n  : {K}{V}",
    "configurations: {sentinel: {{K}{V}}}",
    "configurations: {sentinel: {a: 1,\n    {K}{V}\n    , b: [x, y]}}",
    "x: &q {V}\nconfigurations:\n  sentinel:\n    {K}*q",
    "x:\n  - - &q {V}\nconfigurations:\n  sentinel:\n    {K}*q",
    "x: {y: [&q {V}]}\nconfigurations: {sentinel: {{K}*q }}",
    "x: &b\n  {K}{V}\nconfigurations:\n  sentinel: *b",
    // Holders whose column the parser's marks do not give: a sequence at its key's own column,
    // one after properties, one in another, and a mapping after an anchor of its own line.
    "x:\n- &q {V}\nconfigurations:\n  sentinel:\n    {K}*q",
    "x: !!seq\n- a\n- &q {V}\nconfigurations:\n  sentinel:\n    {K}*q",
    "x:\n- - a\n  - &q {V}\nconfigurations:\n  sentinel:\n    {K}*q",
    "x:\n    ? k\n    : &q {V}\nconfigurations:\n  sentinel:\n    {K}*q",
    "configurations:\n  sentinel:\n    &m\n    {K}{V}",
    // An absent value, which the parser marks at the token after it.
    "x: [ ? ,]\nconfigurations:\n  sentinel:\n    {K}{V}",
];

const KEYS: &[&str] = &[
    "query: ",
    "query:\t",
    "query:\n      ",
    "query: # why\n      ",
    "query : ",
    "'query': ",
    "\"query\" : ",
    "\"\\x71uery\": ",
    "? query\n    : ",
    "&k query: ",
    "!!str query: ",
    "&k !!str 'query' : ",
];

const PROPERTIES: &[&str] = &[
    "",
    "",
    "",
    "!!str ",
    "&a ",
    "! ",
    "&a !!str ",
    "&a\n      ",
    "!!str # why\n      ",
];

const HEADERS: &[&str] = &[
    "|",
    "|-",
    "|+",
    ">",
    ">-",
    ">+",
    "|1",
    "|2",
    "|2-",
    ">+2",
    "| # why",
    "|+3",
    ">1-\t# why",
];

const LINES: &[&str] = &[
    "", " ", "a", " b", "\tc", "é", "# x", "k: v", "- i", "a  ", "😀 | d",
];

const PLAIN: &[&str] = &[
    "a",
    "é",
    " ",
    "\t",
    "#",
    ":",
    ": ",
    "\n      ",
    "\n\n        ",
    "-",
    "'",
    "\"",
    ",",
    "]",
    "{",
    "\\",
    "|",
    "😀",
    "!",
    "*",
    "&",
];

const QUOTED: &[&str] = &[
    "a",
    "é",
    " ",
    "\t",
    "#",
    ": ",
    "\n      ",
    "\n\n        ",
    "\\n",
    "\\x41",
    "\\u00e9",
    "\\\n      ",
    "\\\"",
    "\\L",
    "\\\\",
    "''",
    "😀",
    ",",
    "}",
];

fn value(rng: &mut Lcg) -> String {
    let properties = rng.pick(PROPERTIES);
    let run = |rng: &mut Lcg, from: &[&str]| -> String {
        (0..=rng.below(6)).map(|_| rng.pick(from)).collect()
    };
    let text = match rng.below(4) {
        0 => {
            let header = rng.pick(HEADERS);
            let pad = " ".repeat(5 + rng.below(4));
            let lines: Vec<String> = (0..rng.below(5))
                .map(|_| match rng.pick(LINES) {
                    "" => String::new(),
                    line => format!("{pad}{line}"),
                })
                .collect();
            format!("{header}\n{}", lines.join("\n"))
        }
        1 => format!("'{}'", run(rng, QUOTED)),
        2 => format!("\"{}\"", run(rng, QUOTED)),
        _ => run(rng, PLAIN),
    };
    format!("{properties}{text}")
}

/// Holds one source to the loader: whether it had a query to compare.
fn hold(source: &str) -> bool {
    let Some(text) = loaded(source, "sentinel") else {
        return false;
    };
    let breaks = ['\n', '\r'];
    let want = text.trim_matches(breaks);
    let before = repairs();
    let queries: Vec<InjectedQuery> = extract_injections(source);
    assert_eq!(repairs(), before, "a decoder was mended: {source:?}");
    if want.trim().is_empty() {
        assert!(queries.is_empty(), "{source:?}");
        return false;
    }
    let [query] = queries.as_slice() else {
        panic!("not extracted: {source:?}\nloaded {want:?}");
    };
    assert_eq!(&*query.inner, want, "{source:?}");
    assert_eq!(query.host_map.len(), want.len(), "{source:?}");
    assert!(query.is_placed(), "not placed: {source:?}");
    // Each character stands on itself, on its escape or on the break folded into it.
    for (at, c) in want.char_indices() {
        let span = remap_span(query, ByteSpan::new(at, at + c.len_utf8()));
        let there = source.get(span.start..span.end).unwrap();
        assert!(
            there.starts_with(c)
                || there.starts_with(['\\', '\''])
                || (matches!(c, ' ' | '\n') && there.starts_with(breaks)),
            "{c:?} on {there:?}: {source:?}"
        );
    }
    true
}

/// Text checked == text loaded, over generated spellings. The seed is fixed, so a failure is
/// the same on every machine.
#[test]
fn the_text_checked_is_the_text_loaded_in_every_spelling() {
    let mut rng = Lcg(4720);
    let mut held = [0usize; ENTRIES.len()];
    for round in 0..100_000 {
        let entry = round % ENTRIES.len();
        let source = ENTRIES[entry]
            .replace("{K}", rng.pick(KEYS))
            .replace("{V}", &value(&mut rng));
        let source = match rng.below(6) {
            0 => format!("{source}\n").replace('\n', "\r\n"),
            1 => format!("{source}\n").replace('\n', "\r"),
            2 => source,
            _ => format!("{source}\n"),
        };
        held[entry] += usize::from(hold(&source));
    }
    // Every way to write the entry is compared often: the generator still makes files that load.
    assert!(held.iter().all(|&n| n > 300), "{held:?}");
}

/// A value two selections of a HarfangLab Sigma block share by an alias is coloured once.
#[test]
fn a_value_an_assembled_rule_reads_twice_is_coloured_once() {
    let source = format!(
        "{HEAD}configurations:\n  harfanglab:\n    sigma:\n      logsource:\n        category: process_creation\n        product: windows\n      selections:\n        - name: a\n          field: &f Image\n          value: &v cmd.exe\n        - name: b\n          field: *f\n          value: *v\n      condition: a or b\n"
    );
    let found = analyze_queries(&source, &[]);
    let [sigma] = found.as_slice() else {
        panic!("{found:?}")
    };
    let mut spans: Vec<(usize, usize)> = sigma
        .tokens
        .iter()
        .map(|token| (token.span.start, token.span.end))
        .collect();
    assert!(
        spans
            .iter()
            .any(|&(start, end)| source.get(start..end) == Some("Image"))
    );
    let count = spans.len();
    spans.sort_unstable();
    spans.dedup();
    assert_eq!(spans.len(), count);
}

/// A query an alias names is fixed where it is written, in a block scalar as in a plain one.
#[test]
fn a_fix_goes_into_the_block_scalar_an_alias_names() {
    for written in [
        "|\n  SecurityEvent | wher x == 1",
        "SecurityEvent | wher x == 1",
    ] {
        let source =
            format!("{HEAD}x: &q {written}\nconfigurations:\n  sentinel:\n    query: *q\n");
        let found = analyze_queries(&source, &[]);
        let [d] = found[0].diagnostics.as_slice() else {
            panic!("{found:?}")
        };
        assert_eq!(d.suggestion.as_deref(), Some("where"), "{source}");
    }
}
