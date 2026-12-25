//! What an enabled platform block finds, as a text two blocks can be compared
//! by (`query_copied`): its queries without their comments and spacing, and
//! every setting that decides what is found or when it alerts. The schedule,
//! suppression, and how the alert looks and is answered are left out
//! ([`silent`]).
//!
//! A field this module does not know counts, so it can only make two blocks
//! differ. #5148 compares the lowered plans in place of the queries' text.
//!
//! Verus: pending #5382

use opentide_core::json::Json;
use opentide_core::tree::{Node, Value};
use opentide_core::{ByteSpan, LanguageId};
use opentide_schema::platforms::PlatformId;

use super::{InjectedQuery, engines, injection, placeholder, remap_span, yaml};

/// An enabled block, and what it finds.
pub(crate) struct Block {
    pub(crate) platform: PlatformId,
    /// The path of its first query.
    pub(crate) field_path: Vec<String>,
    /// The first line of that query, in the file.
    pub(crate) span: ByteSpan,
    /// What it finds.
    pub(crate) runs: String,
}

/// The fields every block has that do not change what it finds: whether, where
/// and as what it is deployed, and what an exclusion says of itself.
const SHARED: [&str; 13] = [
    "contributors",
    "enabled",
    "exclusions.false_positive",
    "exclusions.name",
    "exclusions.owner",
    "exclusions.reason",
    "exclusions.ticket",
    "flags",
    "name",
    "schema",
    "status",
    "tags",
    "tenants",
];

/// The fields of a block of `platform` that do not change what it finds, the
/// items of a list as the list: its schedule, its suppression, and how the
/// alert looks, is grouped into incidents and is answered. A field that says
/// when a rule is active, where it runs or whether it alerts at all is none of
/// these.
// unproved(no-promise): a table of the vendors' field names, one row for each platform
const fn silent(platform: PlatformId) -> &'static [&'static str] {
    match platform {
        PlatformId::Sentinel => &[
            "alert",
            "entities",
            "grouping.alert",
            "scheduling",
            "template",
        ],
        PlatformId::MicrosoftDefender => &[
            "actions",
            "alert.custom_details",
            "alert.description",
            "alert.recommendation",
            "alert.severity",
            "alert.techniques",
            "alert.title",
            "entities",
            "incident",
            "schedule",
        ],
        PlatformId::Splunk => &[
            "actions",
            "scheduling",
            "trigger.severity",
            "trigger.throttling",
        ],
        PlatformId::SentinelOne => &["condition.cool_off", "details", "response"],
        PlatformId::Crowdstrike => &[
            "details.description",
            "details.name",
            "details.outcome",
            "details.severity",
            "details.tactic",
            "details.technique",
            "schedule",
        ],
        PlatformId::Harfanglab => &[
            "action",
            "confidence",
            "maturity",
            "sigma.false_positives",
            "yara.meta.classification",
            "yara.meta.score",
        ],
        PlatformId::CarbonBlackCloud => &["watchlist"],
        PlatformId::Elastic => &[
            "actions",
            "building_block",
            "false_positives",
            "guide",
            "highlighted_fields",
            "integration",
            "overrides.name",
            "required_fields",
            "risk",
            "scheduling",
            "severity",
            "suppression",
        ],
        PlatformId::Sysdig => &["minimum_engine_version", "output", "priority"],
        PlatformId::Bitdefender => &["actions", "severity"],
        PlatformId::Graylog => &[
            "backlog",
            "event_limit",
            "grace_period",
            "notifications",
            "priority",
            "remediation",
            "summary",
        ],
        PlatformId::Exabeam => &[
            "delay",
            "email",
            "sequences.name",
            "severity",
            "suppression",
        ],
        PlatformId::GoogleSecops => &[
            "export",
            "meta",
            "options.suppression_window",
            "priority",
            "run_frequency",
            "schedule",
            "setup",
            "severity",
        ],
        PlatformId::Datadog => &[
            "cases.name",
            "cases.notify",
            "cases.severity",
            "detection.default_notify",
            "detection.default_severity",
            "detection.signal_title",
            "message",
            "schedule",
            "signal",
        ],
    }
}

/// The enabled blocks of the object `document` was read from that have a
/// query. A block whose query is still a placeholder has none.
// unproved(pending #5382)
pub(crate) fn blocks(document: &opentide_core::node::Document) -> Vec<Block> {
    let source = document.source();
    let root = yaml::root_of(document);
    let Some(configurations) = root.node().get("configurations") else {
        return Vec::new();
    };
    let Value::Map(entries) = configurations.value() else {
        return Vec::new();
    };
    let enabled = |block: Node<'_>| {
        matches!(
            block.get("enabled").map(Node::value),
            Some(Value::Bool(true))
        )
    };
    if !entries.iter().any(|entry| enabled(entry.value)) {
        return Vec::new();
    }
    let queries = injection::injections_of(source, Some(root.node()));
    entries
        .iter()
        .filter(|entry| enabled(entry.value))
        .filter_map(|entry| {
            let platform = PlatformId::parse(&entry.key.to_string())?;
            let own: Vec<&InjectedQuery> = queries
                .iter()
                .filter(|query| {
                    matches!(query.field_path.as_slice(), [first, second, ..]
                        if first == "configurations" && second == platform.as_str())
                })
                .collect();
            let first = own.first()?;
            if own
                .iter()
                .any(|query| placeholder::is_placeholder_query(source, query))
            {
                return None;
            }
            let mut runs = String::new();
            let mut path = vec!["configurations".to_owned(), platform.as_str().to_owned()];
            Reader {
                queries: &own,
                silent: silent(platform),
                idle: idle(platform, entry.value),
            }
            .write(entry.value, &mut path, &mut runs);
            Some(Block {
                platform,
                field_path: first.field_path.clone(),
                span: remap_span(first, first_line(&first.inner)),
                runs,
            })
        })
        .collect()
}

/// The field of `block` that says nothing there: the `trigger` of a Sentinel
/// rule that alerts on any row, and the `schedule` of a Graylog one without an
/// `aggregation`, whose window decides how often a message is found and not
/// which.
// unproved(pending #5382)
fn idle(platform: PlatformId, block: Node<'_>) -> Option<&'static str> {
    match platform {
        PlatformId::Sentinel => any_row(block).then_some("trigger"),
        PlatformId::Graylog => block.get("aggregation").is_none().then_some("schedule"),
        _ => None,
    }
}

/// Whether the Sentinel `block` alerts on any row: as a near-real-time rule
/// does, whatever its `trigger` says, and a scheduled one without a `trigger`.
// unproved(vendor): what Sentinel does with a rule without a trigger
fn any_row(block: Node<'_>) -> bool {
    let nrt = block.get("scheduling").and_then(|it| it.get("nrt"));
    let trigger = |key: &str| Some(Json::from_node(block.get("trigger")?.get(key)?));
    matches!(nrt.map(Node::value), Some(Value::Bool(true)))
        || (trigger("operator") == Some(Json::Str("GreaterThan".to_owned()))
            && trigger("threshold") == Some(Json::Int(0)))
}

/// The first line of `query` that has a text, without the blanks around it.
// unproved(pending #5382)
fn first_line(query: &str) -> ByteSpan {
    let text = query.trim_start();
    let start = query.len() - text.len();
    let line = text.lines().next().unwrap_or_default();
    ByteSpan {
        start,
        end: start + line.trim_end().len(),
    }
}

/// Reads the settings of one block.
struct Reader<'a> {
    queries: &'a [&'a InjectedQuery],
    silent: &'static [&'static str],
    /// A field that says nothing in this block.
    idle: Option<&'static str>,
}

impl Reader<'_> {
    /// Adds what `node`, at `path`, says to `out`: a mapping by its keys in
    /// order, without the ones that are `null`, empty or do not count.
    // unproved(pending #5382)
    fn write(&self, node: Node<'_>, path: &mut Vec<String>, out: &mut String) {
        match node.value() {
            Value::Map(entries) => {
                let mut entries: Vec<_> = entries
                    .iter()
                    .map(|entry| (entry.key.to_string(), entry.value))
                    .filter(|(_, value)| !matches!(value.value(), Value::Null))
                    .collect();
                entries.sort_by(|(a, _), (b, _)| a.cmp(b));
                out.push('{');
                for (key, value) in entries {
                    path.push(key);
                    let mut said = String::new();
                    if self.counts(path) {
                        self.write(value, path, &mut said);
                    }
                    if !matches!(said.as_str(), "" | "{}") {
                        out.push_str(&format!("{:?}:{said},", path.last()));
                    }
                    path.pop();
                }
                out.push('}');
            }
            Value::Seq(items) => {
                out.push('[');
                for (at, item) in items.iter().enumerate() {
                    path.push(at.to_string());
                    self.write(item, path, out);
                    path.pop();
                    out.push(',');
                }
                out.push(']');
            }
            _ => match self.queries.iter().find(|query| {
                // An assembled rule holds the object's own UUID: its fields
                // are compared one by one.
                query.parts.is_empty() && query.field_path == *path
            }) {
                Some(query) => out.push_str(&format!("{:?}", units(query.language, &query.inner))),
                None => out.push_str(&format!("{:?}", Json::from_node(node))),
            },
        }
    }

    /// Whether the field at `path` changes what the block finds.
    // unproved(pending #5382)
    fn counts(&self, path: &[String]) -> bool {
        let own: Vec<&str> = path
            .iter()
            .skip(2)
            .map(String::as_str)
            .filter(|step| !step.bytes().all(|byte| byte.is_ascii_digit()))
            .collect();
        let field = own.join(".");
        let field = field.as_str();
        !(SHARED.contains(&field) || self.silent.contains(&field) || self.idle == Some(field))
    }
}

/// `query` in its lexical units, without comments and the spacing between
/// them. A Sigma rule is a YAML document, whose spacing has a meaning: it is
/// compared by its log source and its detection.
// unproved(pending #5382)
fn units(language: LanguageId, query: &str) -> Vec<String> {
    if language == LanguageId::Sigma {
        return sigma(query).unwrap_or_else(|| vec![query.to_owned()]);
    }
    let tokens = engines::engine(language).map_or_else(Vec::new, |engine| engine.highlight(query));
    let mut out = Vec::new();
    let mut at = 0;
    for token in tokens {
        let ByteSpan { start, end } = token.span;
        // A token inside the one before it has no text before it.
        let (Some(before), Some(text)) = (query.get(at..start), query.get(start..end)) else {
            continue;
        };
        between(before, &mut out);
        if token.capture != "comment" {
            out.push(text.to_owned());
        }
        at = end;
    }
    between(query.get(at..).unwrap_or_default(), &mut out);
    out
}

/// Adds the words of `text`, which the highlighter says nothing about. One with
/// a quote may be a part of a string, whose spacing counts: it is one unit.
// unproved(pending #5382)
fn between(text: &str, out: &mut Vec<String>) {
    if text.contains(['"', '\'', '`', '/']) {
        out.push(text.to_owned());
    } else {
        out.extend(text.split_whitespace().map(str::to_owned));
    }
}

/// The log source and the detection of the Sigma rule `query`; `None` for one
/// that does not load, or has no detection.
// unproved(library): the rule is read by `opentide_core::node::load`
fn sigma(query: &str) -> Option<Vec<String>> {
    let document = opentide_core::node::load(query).ok()?;
    let root = document.root_node()?;
    let part = |key: &str| Some(format!("{:?}", Json::from_node(root.get(key)?)));
    Some(vec![
        part("logsource").unwrap_or_default(),
        part("detection")?,
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Vec<Block> {
        blocks(&opentide_core::node::load(text).expect("valid YAML"))
    }

    /// What the enabled block `lines` of `platform` finds.
    fn runs(platform: &str, lines: &str) -> String {
        let mut text = format!("configurations:\n  {platform}:\n    enabled: true\n");
        for line in lines.lines() {
            text.push_str(&format!("    {line}\n"));
        }
        let mut found = read(&text);
        assert_eq!(found.len(), 1, "{text}");
        found.remove(0).runs
    }

    #[test]
    fn a_block_that_is_not_enabled_or_has_no_query_is_none() {
        let query = "query: SecurityEvent | take 1";
        assert!(read("name: a\n").is_empty());
        assert!(read("configurations: x\n").is_empty());
        for enabled in ["false", "'true'", "null"] {
            let text =
                format!("configurations:\n  sentinel:\n    enabled: {enabled}\n    {query}\n");
            assert!(read(&text).is_empty(), "{enabled}");
        }
        let text = format!(
            "configurations:\n  sentinel:\n    {query}\n  acme:\n    enabled: true\n    {query}\n  elastic:\n    enabled: true\n    type: machine_learning\n"
        );
        assert!(read(&text).is_empty());
        let marked = "configurations:\n  sentinel:\n    enabled: true\n    # opentide:placeholder\n    query: ...\n";
        assert!(read(marked).is_empty());
        assert_eq!(read(&marked.replace("...", "T")).len(), 1);
    }

    /// Each enabled block is one, placed at the first line of its query.
    #[test]
    fn a_block_is_placed_at_the_first_line_of_its_query() {
        let text = "configurations:\n  sentinel:\n    enabled: true\n    query: |\n\n      SecurityEvent  \n      | take 1\n  splunk:\n    enabled: true\n    query: index=main a\n";
        let found = read(text);
        let shown: Vec<(PlatformId, String, &str)> = found
            .iter()
            .map(|block| {
                let ByteSpan { start, end } = block.span;
                (
                    block.platform,
                    block.field_path.join("."),
                    text.get(start..end).unwrap(),
                )
            })
            .collect();
        assert_eq!(
            shown,
            [
                (
                    PlatformId::Sentinel,
                    "configurations.sentinel.query".to_owned(),
                    "SecurityEvent"
                ),
                (
                    PlatformId::Splunk,
                    "configurations.splunk.query".to_owned(),
                    "index=main a"
                ),
            ]
        );
    }

    /// The examples of the lint's page: the copy that kept its filter, and the
    /// one that was changed.
    #[test]
    fn the_examples_of_the_page() {
        let rule = |finding: &str| {
            let query = format!("query: |\n  Paths\n  | where Finding == \"{finding}\"\n");
            runs("sentinel", &query)
        };
        let remote = rule("LargeGroupsPSRemote");
        assert_eq!(rule("LargeGroupsPSRemote"), remote);
        assert_ne!(rule("LargeGroupsGenericAll"), remote);
    }

    #[test]
    fn comments_and_spacing_do_not_count() {
        let of = |query: &str| units(LanguageId::Kql, query);
        let plain = of("T\n| where a == \"x  y\"");
        assert_eq!(plain, of("// why\nT|where a==\"x  y\" // tail\n"));
        // The text of a string does, and so does each word.
        assert_ne!(plain, of("T\n| where a == \"x y\""));
        assert_ne!(plain, of("T\n| where b == \"x  y\""));
        assert_ne!(of("T | where ab"), of("T | where a b"));
        let of = |query: &str| units(LanguageId::Spl, query);
        assert_eq!(
            of("index=a ```why``` b | stats count"),
            of("index=a   b\n| stats count")
        );
        assert_ne!(of("index=a b"), of("index=a c"));
    }

    /// Text the highlighter leaves out is compared by its words, or as it is
    /// where it holds a quote.
    #[test]
    fn text_between_the_tokens_is_words_or_a_string() {
        let of = |text: &str| {
            let mut out = Vec::new();
            between(text, &mut out);
            out
        };
        assert_eq!(of("  a  b\n"), ["a", "b"]);
        assert!(of(" \n").is_empty());
        for quote in ['"', '\'', '`', '/'] {
            let text = format!(" {quote}a  b{quote}");
            assert_eq!(of(&text), [text]);
        }
    }

    /// A Sigma rule's title and layout do not count, and its nesting does.
    #[test]
    fn a_sigma_rule_is_its_log_source_and_detection() {
        let rule = "title: A\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: 1\n  condition: s\n";
        let of = |text: &str| units(LanguageId::Sigma, text);
        assert_eq!(
            of(rule),
            of(&rule
                .replace("title: A", "# why\ntitle: B")
                .replace("a: 1", "a:   1"))
        );
        assert_ne!(of(rule), of(&rule.replace("windows", "linux")));
        assert_ne!(of(rule), of(&rule.replace("a: 1", "a: 2")));
        // One without a detection, or that does not load, is its text.
        for text in ["title: A\n", "a: [", "- a\n"] {
            assert_eq!(of(text), [text]);
        }
    }

    /// What does not change the detections does not count; anything else does,
    /// a field opentide does not know included.
    #[test]
    fn only_what_decides_the_detections_counts() {
        let query = "query: T | take 1\n";
        let with = |lines: &str| runs("sentinel", &format!("{query}{lines}"));
        let plain = with("");
        for lines in [
            "name: A\nstatus: PRODUCTION\ntenants: [a]\nflags: [x]\ntags: [b]\nschema: platform::sentinel::1.0\ncontributors: [c]\n",
            "scheduling:\n  frequency: PT1H\n",
            "alert:\n  title: A\n  severity: High\n",
            "grouping:\n",
            "grouping:\n  alert:\n    enabled: true\n",
            "trigger:\n  operator: GreaterThan\n  threshold: 0\n",
            "scheduling:\n  nrt: true\ntrigger:\n  operator: LessThan\n  threshold: 4\n",
        ] {
            assert_eq!(with(lines), plain, "{lines}");
        }
        for lines in [
            "trigger:\n  operator: GreaterThan\n  threshold: 5\n",
            "trigger:\n  operator: LessThan\n  threshold: 0\n",
            "trigger:\n  operator: GreaterThan\n",
            "scheduling:\n  nrt: false\ntrigger:\n  operator: LessThan\n  threshold: 4\n",
            "grouping:\n  event: AlertPerResult\n",
            "exclusions:\n  - raw: a == 1\n",
            "unheard_of: 1\n",
        ] {
            assert_ne!(with(lines), plain, "{lines}");
        }
        assert_eq!(
            with("grouping:\n  event: A\n  alert:\n    enabled: true\n"),
            with("grouping:\n  event: A\n")
        );
        // The order of the keys does not count, that of a list does.
        assert_eq!(with("a: 1\nb: 2\n"), with("b: 2\na: 1\n"));
        assert_ne!(with("a: [1, 2]\n"), with("a: [2, 1]\n"));
        // A `trigger` of another platform is its own.
        let splunk = |lines: &str| runs("splunk", &format!("query: index=a\n{lines}"));
        assert_ne!(
            splunk("trigger:\n  operator: GreaterThan\n  threshold: 0\n"),
            splunk("")
        );
        assert_ne!(
            splunk("trigger:\n  threshold: 1\n"),
            splunk("trigger:\n  threshold: 2\n")
        );
        assert_eq!(
            splunk("trigger:\n  threshold: 1\n  severity: 2\n"),
            splunk("trigger:\n  threshold: 1\n")
        );
    }

    /// What a platform does with a field decides whether it counts, not what the
    /// field is called.
    #[test]
    fn a_setting_that_changes_the_alerts_counts() {
        let same = |platform: &str, rule: &str, a: &str, b: &str| {
            runs(platform, &format!("{rule}{a}")) == runs(platform, &format!("{rule}{b}"))
        };
        let count = "aggregation:\n  condition: count() > 9\n";
        let every = |window: &str| format!("schedule: {{every: 5m, window: {window}}}\n");
        let graylog = "query: a:b\n";
        assert!(same("graylog", graylog, &every("5m"), &every("1d")));
        let counted = format!("{graylog}{count}");
        assert!(!same("graylog", &counted, &every("5m"), &every("1d")));
        assert!(same("graylog", &counted, "priority: 1\n", ""));

        let exabeam = "sequences:\n  - query: a:\"b\"\n";
        for lines in [
            "outcome: none\n",
            "test_mode: true\n",
            "schedule: [{every: day}]\n",
        ] {
            assert!(!same("exabeam", exabeam, lines, ""), "{lines}");
        }
        let secops = "events: $e.metadata.id = \"a\"\ncondition: $e\n";
        assert!(!same("google_secops", secops, "alerting: false\n", ""));
        assert!(same(
            "google_secops",
            secops,
            "options: {suppression_window: 1h}\n",
            ""
        ));
        assert!(!same("sysdig", "condition: a = b\n", "policies: [x]\n", ""));
    }

    #[test]
    fn what_an_exclusion_says_of_itself_does_not_count() {
        let with = |entry: &str| {
            runs(
                "sentinel",
                &format!("query: T\nexclusions:\n  - raw: a == 1\n    {entry}\n"),
            )
        };
        for entry in [
            "name: b",
            "reason: b",
            "owner: b",
            "ticket: b",
            "false_positive: b",
        ] {
            assert_eq!(with(entry), with(""), "{entry}");
        }
        assert_ne!(with("expires: 2027-01-01"), with(""));
        assert_ne!(with("tenants: [b]"), with(""));
    }

    /// The queries in a list are compared as queries, and their names in the
    /// list do not hide a field of the same name.
    #[test]
    fn a_field_in_a_list_is_named_without_its_index() {
        let with = |query: &str, case: &str| {
            runs(
                "datadog",
                &format!(
                    "queries:\n  - query: {query}\n    name: a\ncases:\n  - condition: a > 1\n    {case}\n"
                ),
            )
        };
        let plain = with("service:web  status:error", "name: x");
        assert_eq!(plain, with("service:web status:error", "severity: high"));
        assert_ne!(plain, with("service:web status:ok", "name: x"));
        assert_ne!(plain, with("service:web status:error", "query: b"));
    }

    /// HarfangLab's own form of a rule is compared field by field: the rule
    /// deploy assembles holds the object's UUID.
    #[test]
    fn an_assembled_rule_is_its_fields() {
        let rule = |uuid: &str, strings: &str| {
            let text = format!(
                "metadata:\n  uuid: {uuid}\nconfigurations:\n  harfanglab:\n    enabled: true\n    yara:\n      meta:\n        score: 1\n        os: [windows]\n      strings: |\n        $a = \"{strings}\"\n      condition: $a\n"
            );
            let mut found = read(&text);
            assert_eq!(found.len(), 1);
            found.remove(0).runs
        };
        let (a, b) = (
            "11111111-1111-4111-8111-111111111111",
            "22222222-2222-4222-8222-222222222222",
        );
        assert_eq!(rule(a, "x"), rule(b, "x"));
        assert_ne!(rule(a, "x"), rule(a, "y"));
    }

    /// Each entry of the tables is a field of the rule's schema, so a renamed
    /// one cannot make two copies differ unseen.
    #[test]
    fn the_tables_name_fields_that_exist() {
        fn field<'a>(
            root: &'a serde_json::Value,
            node: &'a serde_json::Value,
            name: &str,
        ) -> Vec<&'a serde_json::Value> {
            let mut found = Vec::new();
            if let Some(target) = node["$ref"].as_str() {
                let target = root.pointer(target.trim_start_matches('#')).unwrap();
                return field(root, target, name);
            }
            found.extend(node["properties"].get(name));
            if node["items"].is_object() {
                found.extend(field(root, &node["items"], name));
            }
            for list in ["anyOf", "oneOf", "allOf"] {
                for part in node[list].as_array().into_iter().flatten() {
                    found.extend(field(root, part, name));
                }
            }
            found
        }
        let schema = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../data/catalogs/tide/schemas/rule.1.1.schema.json"
        ));
        let schema: serde_json::Value = serde_json::from_str(schema).unwrap();
        let exists = |platform: &str, path: &str| {
            let path = format!("configurations.{platform}.{path}");
            let mut nodes = vec![&schema];
            for step in path.split('.') {
                nodes = nodes
                    .iter()
                    .flat_map(|node| field(&schema, node, step))
                    .collect();
            }
            !nodes.is_empty()
        };
        let platforms = opentide_schema::platforms::PLATFORMS;
        for platform in platforms {
            for path in silent(PlatformId::parse(platform.id).unwrap()) {
                assert!(exists(platform.id, path), "{}.{path}", platform.id);
            }
        }
        // Not each platform has each of these: seven have no `tags`.
        for path in SHARED {
            assert!(platforms.iter().any(|it| exists(it.id, path)), "{path}");
        }
    }
}
