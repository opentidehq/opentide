//! A rule's queries: what a deploy of a rule sends to a platform, taken from
//! the rule's block in the order the deploy sends them, so that a search can
//! run them (`opentide query --rule`, `--file`) and a tenant can check them
//! (`opentide validate query --live`).
//!
//! A Sentinel or Defender query takes each tenant's exclusions, compiled as
//! deploy compiles them ([`RuleQuery::text_for`]); a Splunk search is the
//! saved search deploy creates; a SentinelOne correlation runs each
//! sub-query on its own, labelled; an Elastic rule names its language, its
//! indices or data view, and says what its rows are not.

use opentide_schema::configuration::exclusions::WorkspaceExclusions;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::platforms::PlatformId;

use crate::exclusions::{Target, Written};
use crate::json::Json;
use crate::rule::Rule;

/// Why a rule holds no query a search can run ([`rule_queries`]). The text
/// is the message the command line prints; `rule` is the rule's name.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum RuleQueryError {
    /// The rule has no block for the platform.
    #[error("rule {rule:?} has no {platform} configuration")]
    NoBlock {
        /// The rule's name.
        rule: String,
        /// The platform, as asked for.
        platform: String,
    },
    /// The platform's rules hold no query (Sysdig, Bitdefender, a plugin's).
    #[error("{platform} rules cannot be queried")]
    NotQueryable {
        /// The platform, as asked for.
        platform: String,
    },
    /// A query the deploy would send is empty.
    #[error("rule {rule:?} has an empty {platform} query")]
    EmptyQuery {
        /// The rule's name.
        rule: String,
        /// The platform.
        platform: String,
    },
    /// A SentinelOne correlation with no sub-query.
    #[error("rule {rule:?} has no SentinelOne sub-queries")]
    NoSubQueries {
        /// The rule's name.
        rule: String,
    },
    /// A SentinelOne block with neither a single event nor a correlation.
    #[error("rule {rule:?} has no SentinelOne query")]
    NoSentinelOneQuery {
        /// The rule's name.
        rule: String,
    },
    /// An Exabeam block with no sequence.
    #[error("rule {rule:?} has no Exabeam sequences")]
    NoSequences {
        /// The rule's name.
        rule: String,
    },
    /// A Datadog block with no query.
    #[error("rule {rule:?} has no Datadog queries")]
    NoDatadogQueries {
        /// The rule's name.
        rule: String,
    },
    /// An Elastic machine learning rule.
    #[error("rule {rule:?} is an Elastic machine_learning rule, which has no query")]
    MachineLearning {
        /// The rule's name.
        rule: String,
    },
    /// A HarfangLab rule, which the agents evaluate.
    #[error(
        "rule {rule:?} is a HarfangLab Sigma or YARA rule, which the agents evaluate: it holds no \
         query to search telemetry with. Pass a telemetry query instead, such as \
         'processes process_name=cmd.exe'"
    )]
    AgentRule {
        /// The rule's name.
        rule: String,
    },
    /// A Google SecOps rule, which runs in the detection engine.
    #[error(
        "rule {rule:?}: --rule is not supported for google_secops. A YARA-L rule runs in the \
         detection engine, whose results differ from a search's, and a retrohunt writes \
         detections; write the search as a hunt (response.procedure.searches) and pass it as \
         QUERY"
    )]
    DetectionRule {
        /// The rule's name.
        rule: String,
    },
}

/// One query a rule sends to a platform.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct RuleQuery {
    /// The query.
    pub text: String,
    /// Its language, when the rule says (Elastic).
    pub language: Option<String>,
    /// Elastic's indices, or Graylog's stream aliases.
    pub index: Vec<String>,
    /// Elastic's data view.
    pub data_view: Option<String>,
    /// Which of several queries (a SentinelOne correlation's sub-query).
    pub label: Option<String>,
    /// What the rows are not (a filter or a threshold the query omits).
    pub note: Option<String>,
    /// The rule has `filters` of its own, which deploy sends beside the query
    /// and the text leaves out (Elastic).
    pub filtered: bool,
    /// The block's `exclusions`, which deploy compiles into the query per
    /// tenant where the platform's compile ([`crate::exclusions::compiles`]).
    pub exclusions: Option<Json>,
    /// What `exclusions` compile into.
    pub target: Option<Target>,
    /// The entries of `exclusions.toml` that target the block
    /// ([`RuleQuery::share`]).
    pub shared: Vec<Exclusion>,
    /// Why the query cannot be written: `exclusions.toml` is faulty, or an
    /// entry applies on a platform that compiles none.
    pub faults: Vec<crate::exclusions::Finding>,
    /// Why the block's exclusions do not compile
    /// ([`crate::exclusions::refusal`]), when they do not.
    pub uncompiled: Option<String>,
}

impl RuleQuery {
    /// Says that a search does not apply the exclusions of a rule that takes
    /// them in its `filters`.
    fn note_filters(&mut self) {
        const BOTH: &str = "the rule's filters and exclusions are not applied";
        const ONE: &str = "the rule's exclusions are not applied";
        if !self.target.as_ref().is_some_and(Target::is_filters) {
            return;
        }
        self.note = Some(match self.note.take() {
            None => ONE.to_owned(),
            Some(note) if note.contains("exclusions are not applied") => note,
            Some(note) if note.contains("the rule's filters are not applied") => {
                note.replace("the rule's filters are not applied", BOTH)
            }
            Some(note) => format!("{note}; {ONE}"),
        });
    }

    /// Adds the entries of `file` (`exclusions.toml`) that target `rule`'s
    /// block of `platform`, which [`RuleQuery::text_for`] then writes.
    pub fn share(&mut self, file: &WorkspaceExclusions, rule: &Rule, platform: &str) {
        match crate::exclusions::targeting(file, &rule.uuid, rule.block(platform), platform) {
            Ok(found) => {
                self.shared = found.into_iter().map(|entry| entry.exclusion).collect();
                if let Some(id) = PlatformId::parse(platform).filter(|_| !self.shared.is_empty()) {
                    self.on(rule, id);
                    self.note_filters();
                }
            }
            Err(faults) => self.faults = faults,
        }
    }

    /// The query is `rule`'s for `platform`, whose exclusions it then writes,
    /// or refuses with the reason they do not compile.
    fn on(&mut self, rule: &Rule, platform: PlatformId) {
        self.target = Some(crate::exclusions::target(rule, platform));
        self.uncompiled =
            crate::exclusions::refusal(platform.as_str(), rule.block(platform.as_str()));
    }

    /// The query as a search runs it on `tenant` on `date`: with the
    /// exclusions that apply there. An Elastic rule whose entries go into its
    /// `filters` runs as written, as its filters are not applied either.
    ///
    /// # Errors
    ///
    /// What the exclusions cannot be compiled for
    /// ([`crate::exclusions::compile_with`]): the query is then not sent
    /// without them.
    pub fn text_for(
        &self,
        tenant: &str,
        date: jiff::civil::Date,
    ) -> Result<String, Vec<crate::exclusions::Finding>> {
        let compiled = self.compiled_for(tenant, date)?;
        Ok(if self.target.as_ref().is_some_and(Target::is_filters) {
            self.text.clone()
        } else {
            compiled
        })
    }

    /// What decides the rule's alerts on `tenant` on `date` and is not in
    /// [`RuleQuery::text_for`]'s text: an Elastic rule's `filters`, and the
    /// exclusions deploy adds to them. A search of the text alone reads more
    /// than the rule does. `None` when the text is all there is.
    ///
    /// # Errors
    ///
    /// [`RuleQuery::text_for`]'s.
    pub fn left_out(
        &self,
        tenant: &str,
        date: jiff::civil::Date,
    ) -> Result<Option<&'static str>, Vec<crate::exclusions::Finding>> {
        if self.filtered {
            return Ok(Some("filters"));
        }
        let excluded = self.target.as_ref().is_some_and(Target::is_filters)
            && self.compiled_for(tenant, date)? != self.text;
        Ok(excluded.then_some("exclusions"))
    }

    /// What deploy compiles of the query for `tenant` on `date`: the query
    /// with the entries in it, or, for an Elastic rule that takes `filters`,
    /// the filter the entries add to them (the query as it is with none).
    ///
    /// # Errors
    ///
    /// [`RuleQuery::text_for`]'s.
    pub fn compiled_for(
        &self,
        tenant: &str,
        date: jiff::civil::Date,
    ) -> Result<String, Vec<crate::exclusions::Finding>> {
        self.written_for(tenant, date).map(|written| written.query)
    }

    /// [`RuleQuery::compiled_for`], with whose each part of it is.
    ///
    /// # Errors
    ///
    /// [`RuleQuery::text_for`]'s.
    pub fn written_for(
        &self,
        tenant: &str,
        date: jiff::civil::Date,
    ) -> Result<Written, Vec<crate::exclusions::Finding>> {
        if !self.faults.is_empty() {
            return Err(self.faults.clone());
        }
        let own =
            |platform: PlatformId| crate::exclusions::read(self.exclusions.as_ref(), platform);
        match (&self.uncompiled, self.target.as_ref()) {
            (None, Some(target)) => crate::exclusions::written_with(
                &self.text,
                &own(target.platform())?,
                &self.shared,
                target,
                tenant,
                date,
            ),
            (None, None) => Ok(Written::alone(&self.text)),
            // A query whose exclusions do not compile is not sent without an
            // entry that applies.
            (Some(why), target) => {
                let own = target
                    .map(|target| own(target.platform()))
                    .transpose()?
                    .unwrap_or_default();
                match own
                    .iter()
                    .chain(&self.shared)
                    .find(|entry| crate::exclusions::applies(entry, tenant, date))
                {
                    Some(entry) => Err(vec![crate::exclusions::Finding {
                        code: opentide_core::codes::EXCLUSION_UNSUPPORTED,
                        index: None,
                        message: format!(
                            "{why}, so exclusion `{}` would not apply on tenant {tenant}",
                            entry.name
                        ),
                    }]),
                    None => Ok(Written::alone(&self.text)),
                }
            }
        }
    }
}

/// A block's value at `key`, unless absent or `null`: an explicit `null` reads as unset.
pub(crate) fn field<'j>(block: &'j Json, key: &str) -> Option<&'j Json> {
    block.get(key).filter(|value| !value.is_null())
}

/// Whether a block's value holds something: a non-empty list, string or
/// mapping, or a scalar.
fn filled(value: Option<&Json>) -> bool {
    value.is_some_and(Json::is_filled)
}

/// The query, stripped, or the refusal of an empty one.
fn required(text: Option<&Json>, rule: &Rule, platform: &str) -> Result<String, RuleQueryError> {
    match text.and_then(Json::as_str).map(str::trim) {
        Some(text) if !text.is_empty() => Ok(text.to_owned()),
        _ => Err(RuleQueryError::EmptyQuery {
            rule: rule.name.clone(),
            platform: platform.to_owned(),
        }),
    }
}

/// The queries a deploy of `rule` sends to `platform`, in the order it sends
/// them. A platform that is not built in (a plugin's), or whose rules hold
/// no query (Sysdig, Bitdefender), cannot be queried.
///
/// # Errors
///
/// The rule has no block for `platform`, or the block holds nothing a search
/// can run; the error's text is the message the command line prints.
pub fn rule_queries(rule: &Rule, platform: &str) -> Result<Vec<RuleQuery>, RuleQueryError> {
    let mut queries = block_queries(rule, platform)?;
    // What `text_for` needs: nothing for a platform that compiles none unless
    // the block writes entries, which `share` adds to.
    let exclusions = rule
        .block(platform)
        .and_then(|block| field(block, "exclusions"));
    let id = PlatformId::parse(platform)
        .filter(|id| crate::exclusions::compiles(*id) || exclusions.is_some());
    if let Some(id) = id {
        for query in &mut queries {
            query.exclusions = exclusions.cloned();
            query.on(rule, id);
            if exclusions.is_some() {
                query.note_filters();
            }
        }
    }
    Ok(queries)
}

/// [`rule_queries`], without what the block's exclusions add.
fn block_queries(rule: &Rule, platform: &str) -> Result<Vec<RuleQuery>, RuleQueryError> {
    let name = || rule.name.clone();
    let Some(block) = rule.block(platform) else {
        return Err(RuleQueryError::NoBlock {
            rule: name(),
            platform: platform.to_owned(),
        });
    };
    let plain = |text: String| RuleQuery {
        text,
        ..RuleQuery::default()
    };
    let Some(platform_id) = PlatformId::parse(platform) else {
        return Err(cannot_be_queried(platform));
    };
    match platform_id {
        PlatformId::Sentinel | PlatformId::MicrosoftDefender | PlatformId::Crowdstrike => {
            Ok(vec![plain(required(block.get("query"), rule, platform)?)])
        }
        // Deploy joins the lines of a multiline Lucene query with spaces.
        PlatformId::CarbonBlackCloud => Ok(vec![plain(
            required(block.get("query"), rule, platform)?
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" "),
        )]),
        PlatformId::Splunk => {
            required(block.get("query"), rule, platform)?;
            Ok(vec![plain(crate::splunk::create_query(block))])
        }
        PlatformId::SentinelOne => sentinel_one(block, rule),
        PlatformId::Elastic => elastic(block, rule).map(|query| vec![query]),
        PlatformId::Exabeam => exabeam(block, rule),
        PlatformId::Datadog => datadog(block, rule),
        // The event definition's search: its Lucene query on the block's
        // `streams` (aliases resolved per tenant, as deploy resolves them),
        // else the tenant's own.
        PlatformId::Graylog => Ok(vec![RuleQuery {
            language: Some("lucene".to_owned()),
            index: match field(block, "streams") {
                Some(Json::Str(one)) => vec![one.clone()],
                Some(Json::Array(items)) => items
                    .iter()
                    .filter_map(|item| item.as_str().map(str::to_owned))
                    .collect(),
                _ => Vec::new(),
            },
            ..plain(required(block.get("query"), rule, platform)?)
        }]),
        PlatformId::Harfanglab => Err(RuleQueryError::AgentRule { rule: name() }),
        PlatformId::GoogleSecops => Err(RuleQueryError::DetectionRule { rule: name() }),
        // Log Search is not wired yet (#5163).
        PlatformId::Sysdig | PlatformId::Bitdefender | PlatformId::Rapid7 => {
            Err(cannot_be_queried(platform))
        }
    }
}

/// The refusal of a platform whose rules hold no query.
fn cannot_be_queried(platform: &str) -> RuleQueryError {
    RuleQueryError::NotQueryable {
        platform: platform.to_owned(),
    }
}

/// A SentinelOne rule's query: its single event's, or each correlation
/// sub-query's, labelled.
fn sentinel_one(block: &Json, rule: &Rule) -> Result<Vec<RuleQuery>, RuleQueryError> {
    let name = || rule.name.clone();
    let condition = field(block, "condition");
    let kind = condition
        .and_then(|condition| condition.get("type"))
        .and_then(Json::as_str);
    let part = |key: &str| condition.and_then(|condition| field(condition, key));
    if kind == Some("Single Event")
        && let Some(single) = part("single_event")
    {
        return Ok(vec![RuleQuery {
            text: required(single.get("query"), rule, "sentinel_one")?,
            ..RuleQuery::default()
        }]);
    }
    if kind == Some("Correlation")
        && let Some(correlation) = part("correlation")
    {
        let subs = match correlation.get("sub_queries") {
            Some(Json::Array(items)) if !items.is_empty() => items,
            _ => return Err(RuleQueryError::NoSubQueries { rule: name() }),
        };
        return subs
            .iter()
            .enumerate()
            .map(|(at, sub)| {
                Ok(RuleQuery {
                    text: required(sub.get("query"), rule, "sentinel_one")?,
                    label: Some(format!("sub-query {}", at + 1)),
                    note: Some(
                        "one correlation sub-query: the correlation itself is not applied".into(),
                    ),
                    ..RuleQuery::default()
                })
            })
            .collect();
    }
    Err(RuleQueryError::NoSentinelOneQuery { rule: name() })
}

/// An Exabeam rule's queries: one per sequence, its filter as deploy sends
/// it (exabeam-1.0), with a note when the sequence also has a threshold or a
/// grouping the search leaves out.
fn exabeam(block: &Json, rule: &Rule) -> Result<Vec<RuleQuery>, RuleQueryError> {
    let sequences = match field(block, "sequences") {
        Some(Json::Array(items)) if !items.is_empty() => items,
        _ => {
            return Err(RuleQueryError::NoSequences {
                rule: rule.name.clone(),
            });
        }
    };
    let several = sequences.len() > 1;
    sequences
        .iter()
        .enumerate()
        .map(|(at, sequence)| {
            let filtered =
                field(sequence, "threshold").is_some() || filled(field(sequence, "group_by"));
            Ok(RuleQuery {
                text: required(sequence.get("query"), rule, "exabeam")?,
                language: Some("exabeam".into()),
                label: several.then(|| format!("sequence {}", at + 1)),
                note: filtered.then(|| {
                    "the sequence's filter only: its condition, window and grouping are not \
                     applied"
                        .into()
                }),
                ..RuleQuery::default()
            })
        })
        .collect()
}

/// A Datadog rule's queries: one per `queries[]` entry, its search as deploy
/// sends it, labelled by the name conditions call it, with a note that the
/// detection and the cases are not applied.
fn datadog(block: &Json, rule: &Rule) -> Result<Vec<RuleQuery>, RuleQueryError> {
    let queries = match field(block, "queries") {
        Some(Json::Array(items)) if !items.is_empty() => items,
        _ => {
            return Err(RuleQueryError::NoDatadogQueries {
                rule: rule.name.clone(),
            });
        }
    };
    queries
        .iter()
        .enumerate()
        .map(|(at, query)| {
            let name = query
                .get("name")
                .and_then(Json::as_str)
                .filter(|name| !name.is_empty())
                .map_or_else(
                    || opentide_schema::objects::platform::datadog::default_query_name(at),
                    str::to_owned,
                );
            Ok(RuleQuery {
                text: required(query.get("query"), rule, "datadog")?,
                language: Some("datadog".into()),
                label: Some(format!("query {name}")),
                note: Some(
                    "the query's search only: the detection method, its window and the cases \
                     are not applied"
                        .into(),
                ),
                ..RuleQuery::default()
            })
        })
        .collect()
}

/// An Elastic rule's event query, with its language, indices or data view,
/// and a note on what its rows are not.
fn elastic(block: &Json, rule: &Rule) -> Result<RuleQuery, RuleQueryError> {
    let kind = block.get("type").and_then(Json::as_str).unwrap_or("query");
    if kind == "machine_learning" {
        return Err(RuleQueryError::MachineLearning {
            rule: rule.name.clone(),
        });
    }
    let text = required(block.get("query"), rule, "elastic")?;
    let index: Vec<String> = match field(block, "index") {
        Some(Json::Array(items)) => items
            .iter()
            .map(|item| {
                item.as_str()
                    .map_or_else(|| item.to_compact(), str::to_owned)
            })
            .collect(),
        _ => Vec::new(),
    };
    let data_view = field(block, "data_view_id")
        .and_then(Json::as_str)
        .map(str::to_owned);
    let filtered = filled(field(block, "filters"));
    let query = RuleQuery {
        text,
        index,
        data_view,
        ..RuleQuery::default()
    };
    if kind == "esql" {
        return Ok(RuleQuery {
            language: Some(kind.to_owned()),
            ..query
        });
    }
    if kind == "eql" {
        return Ok(RuleQuery {
            language: Some(kind.to_owned()),
            note: filtered.then(|| "the rule's filters are not applied".to_owned()),
            filtered,
            ..query
        });
    }
    let language = field(block, "language")
        .and_then(Json::as_str)
        .filter(|language| !language.is_empty())
        .unwrap_or("kuery");
    let mut notes: Vec<String> = Vec::new();
    if kind != "query" {
        notes.push(format!(
            "the {kind} rule's event query only: the {kind} logic is not applied"
        ));
    }
    if filtered {
        notes.push("the rule's filters are not applied".into());
    }
    Ok(RuleQuery {
        language: Some(language.to_owned()),
        note: (!notes.is_empty()).then(|| notes.join("; ")),
        filtered,
        ..query
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(yaml: &str) -> Rule {
        let document = opentide_schema::node::load(yaml).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    /// The query a command runs holds the entries of `exclusions.toml` that
    /// target the block, and is not written where one applies and cannot be.
    #[test]
    fn a_rule_query_holds_the_files_entries_or_is_refused() {
        let file = opentide_schema::configuration::exclusions::read_layers([(
            "exclusions.toml",
            "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"o\"\n\
             expires = 2999-01-01\n[exclusions.conditions]\nrules = \
             [\"00000000-0000-4000-8000-00000000000a\"]\n\
             [[exclusions.match.microsoft_defender]]\nfield = \"DeviceName\"\nis = \"a\"\n\
             [[exclusions.match.splunk]]\nfield = \"host\"\nis = \"a\"\n\
             [[exclusions.match.crowdstrike]]\nfield = \"aid\"\nis = \"a\"\n\
             [[exclusions.match.carbon_black_cloud]]\nfield = \"device_name\"\nis = \"a\"\n",
        )]);
        let day = jiff::civil::date(2026, 1, 1);
        let shared = |platform: &str| {
            let rule = rule(&format!(
                "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8000-00000000000a\n\
                 configurations:\n  {platform}:\n    status: STAGING\n    query: T\n"
            ));
            let mut query = rule_queries(&rule, platform).unwrap().remove(0);
            query.share(&file, &rule, platform);
            query.text_for("lab", day)
        };
        assert_eq!(
            shared("microsoft_defender").unwrap(),
            "T\n| where not((DeviceName =~ \"a\"))"
        );
        assert_eq!(shared("splunk").unwrap(), "T\n| search NOT ((host=\"a\"))");
        assert_eq!(shared("crowdstrike").unwrap(), "T\n| !((aid=/^a$/i))");
        assert_eq!(
            shared("carbon_black_cloud").unwrap_err()[0].code,
            opentide_core::codes::EXCLUSION_OPERATOR_UNSUPPORTED
        );
    }

    /// An Elastic rule whose entries go into its `filters` is searched as
    /// written, which the note says; an `esql` rule's query holds them.
    #[test]
    fn an_elastic_search_says_what_it_leaves_out() {
        let day = jiff::civil::date(2026, 1, 1);
        let found = |body: &str| {
            let rule = rule(&format!(
                "{HEAD}configurations:\n  elastic:\n{body}    exclusions:\n      - name: a\n        \
                 reason: r\n        owner: o\n        match: [{{field: host.name, is: b}}]\n"
            ));
            rule_queries(&rule, "elastic").unwrap().remove(0)
        };
        let kuery = found("    type: query\n    query: a:1\n");
        assert_eq!(kuery.text_for("lab", day).unwrap(), "a:1");
        assert!(
            kuery
                .compiled_for("lab", day)
                .unwrap()
                .contains("opentide exclusions")
        );
        assert_eq!(
            kuery.note.as_deref(),
            Some("the rule's exclusions are not applied")
        );
        let filtered =
            found("    type: query\n    query: a:1\n    filters: [{field: f, value: v}]\n");
        assert_eq!(
            filtered.note.as_deref(),
            Some("the rule's filters and exclusions are not applied")
        );
        let threshold = found("    type: threshold\n    query: a:1\n");
        assert_eq!(
            threshold.note.as_deref(),
            Some(
                "the threshold rule's event query only: the threshold logic is not applied; \
                 the rule's exclusions are not applied"
            )
        );
        let esql = found("    type: esql\n    query: FROM logs\n");
        assert_eq!(esql.note, None);
        assert_eq!(
            esql.text_for("lab", day).unwrap(),
            "FROM logs\n| WHERE NOT COALESCE((TO_LOWER(TO_STRING(host.name)) == \"b\"), false)"
        );
    }

    /// What decides an Elastic rule's alerts and a search of its text leaves
    /// out: its own `filters`, or the exclusions deploy adds to them there.
    #[test]
    fn what_a_search_leaves_out_is_the_filters_or_the_exclusions() {
        let day = jiff::civil::date(2026, 1, 1);
        let left = |platform: &str, body: &str, tenant: &str| {
            let rule = rule(&format!("{HEAD}configurations:\n  {platform}:\n{body}"));
            let query = rule_queries(&rule, platform).unwrap().remove(0);
            query.left_out(tenant, day).unwrap()
        };
        let excluded = "    exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
                        match: [{field: host.name, is: b}]\n        tenants: [lab]\n";
        let filters = "    filters: [{field: f, value: v}]\n";
        for kind in ["query", "eql"] {
            let body = format!("    type: {kind}\n    query: a\n{filters}");
            assert_eq!(left("elastic", &body, "lab"), Some("filters"), "{kind}");
        }
        let kuery = format!("    type: query\n    query: a:1\n{excluded}");
        assert_eq!(left("elastic", &kuery, "lab"), Some("exclusions"));
        assert_eq!(left("elastic", &kuery, "prod"), None);
        let plain = "    type: query\n    query: a:1\n";
        assert_eq!(left("elastic", plain, "lab"), None);
        // An `esql` query and a Splunk search hold their exclusions.
        let esql = format!("    type: esql\n    query: FROM logs\n{excluded}");
        assert_eq!(left("elastic", &esql, "lab"), None);
        let splunk = format!("    status: STAGING\n    query: index=a\n{excluded}");
        assert_eq!(left("splunk", &splunk, "lab"), None);
    }

    /// The entries of `exclusions.toml` that a search of an Elastic rule does
    /// not apply are said once, beside the block's own, and not at all when
    /// none targets the rule.
    #[test]
    fn an_elastic_search_says_once_that_shared_exclusions_are_not_applied() {
        let file = opentide_schema::configuration::exclusions::read_layers([(
            "exclusions.toml",
            "[[exclusions]]\nname = \"scanner\"\nreason = \"r\"\nowner = \"o\"\n\
             expires = 2999-01-01\n[exclusions.conditions]\nrules = \
             [\"00000000-0000-4000-8000-0000000000ab\"]\n\
             [[exclusions.match.elastic]]\nfield = \"host.name\"\nis = \"a\"\n",
        )]);
        let note = |head: &str, body: &str| {
            let rule = rule(&format!(
                "{head}configurations:\n  elastic:\n    type: query\n    query: a:1\n{body}"
            ));
            let mut query = rule_queries(&rule, "elastic").unwrap().remove(0);
            query.share(&file, &rule, "elastic");
            assert_eq!(query.faults, []);
            query.note
        };
        let head = HEAD.replace("AA", "ab");
        let once = Some("the rule's exclusions are not applied");
        assert_eq!(note(&head, "").as_deref(), once);
        let own = "    exclusions:\n      - name: a\n        reason: r\n        owner: o\n        \
                   match: [{field: host.name, is: b}]\n";
        assert_eq!(note(&head, own).as_deref(), once);
        let other = head.replace("ab", "cd");
        assert_eq!(note(&other, ""), None);
    }

    fn texts(rule: &Rule, platform: &str) -> Vec<String> {
        rule_queries(rule, platform)
            .unwrap()
            .into_iter()
            .map(|query| query.text)
            .collect()
    }

    /// The refusal of `rule`'s queries for `platform`, as the command line
    /// prints it.
    fn refusal(rule: &Rule, platform: &str) -> String {
        rule_queries(rule, platform).unwrap_err().to_string()
    }

    const HEAD: &str = "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8000-0000000000AA\n";

    #[test]
    fn a_graylog_rule_runs_its_query_on_its_streams() {
        // Smoke E11 (#1654): Graylog's `--rule` runs the definition's query
        // in Lucene, on the block's stream aliases, else the tenant's.
        let listed = rule(&format!(
            "{HEAD}configurations:\n  graylog:\n    query: 'EventID:1'\n    streams: [sysmon, \
             endpoint]\n"
        ));
        assert_eq!(
            rule_queries(&listed, "graylog").unwrap(),
            vec![RuleQuery {
                text: "EventID:1".into(),
                language: Some("lucene".into()),
                index: vec!["sysmon".into(), "endpoint".into()],
                target: Some(crate::exclusions::target(&listed, PlatformId::Graylog)),
                ..RuleQuery::default()
            }]
        );
        let one = rule(&format!(
            "{HEAD}configurations:\n  graylog:\n    query: 'EventID:1'\n    streams: sysmon\n"
        ));
        assert_eq!(rule_queries(&one, "graylog").unwrap()[0].index, ["sysmon"]);
        let none = rule(&format!(
            "{HEAD}configurations:\n  graylog:\n    query: 'EventID:1'\n"
        ));
        assert!(rule_queries(&none, "graylog").unwrap()[0].index.is_empty());
        let empty = rule(&format!(
            "{HEAD}configurations:\n  graylog:\n    query: ' '\n"
        ));
        assert_eq!(
            refusal(&empty, "graylog"),
            "rule \"R\" has an empty graylog query"
        );
    }

    #[test]
    fn a_rule_without_the_platform_or_with_an_empty_query_is_refused() {
        let empty = rule(&format!(
            "{HEAD}configurations:\n  crowdstrike:\n    query: '  '\n"
        ));
        assert_eq!(
            refusal(&empty, "sentinel"),
            "rule \"R\" has no sentinel configuration"
        );
        assert_eq!(
            refusal(&empty, "crowdstrike"),
            "rule \"R\" has an empty crowdstrike query"
        );
        let harfanglab = rule(&format!(
            "{HEAD}configurations:\n  harfanglab:\n    maturity: x\n"
        ));
        assert!(refusal(&harfanglab, "harfanglab").contains("HarfangLab Sigma or YARA rule"));
        let sysdig = rule(&format!(
            "{HEAD}configurations:\n  sysdig:\n    condition: x\n"
        ));
        assert_eq!(refusal(&sysdig, "sysdig"), "sysdig rules cannot be queried");
        let secops = rule(&format!(
            "{HEAD}configurations:\n  google_secops:\n    condition: $e\n"
        ));
        assert!(
            refusal(&secops, "google_secops")
                .starts_with("rule \"R\": --rule is not supported for google_secops.")
        );
    }

    #[test]
    fn kql_takes_each_tenants_exclusions() {
        let sentinel = rule(&format!(
            "{HEAD}configurations:\n  sentinel:\n    query: |\n      SecurityEvent\n    \
             exclusions:\n      - name: svc\n        reason: r\n        owner: o\n        \
             raw: \"| where Account != 'svc'\"\n        tenants: [lab]\n"
        ));
        let queries = rule_queries(&sentinel, "sentinel").unwrap();
        assert_eq!(queries[0].text, "SecurityEvent");
        let day = jiff::civil::date(2026, 1, 1);
        assert_eq!(
            queries[0].text_for("lab", day).unwrap(),
            "SecurityEvent\n| where Account != 'svc'"
        );
        assert_eq!(queries[0].text_for("prod", day).unwrap(), "SecurityEvent");
        let bare = rule(&format!(
            "{HEAD}configurations:\n  microsoft_defender:\n    query: DeviceEvents\n"
        ));
        assert_eq!(
            rule_queries(&bare, "microsoft_defender").unwrap()[0]
                .text_for("lab", day)
                .unwrap(),
            "DeviceEvents"
        );
    }

    #[test]
    fn carbon_black_joins_lines_and_splunk_sends_its_query_as_written() {
        let both = rule(&format!(
            "{HEAD}configurations:\n  carbon_black_cloud:\n    query: |\n      a:1\n      \
             AND b:2\n  splunk:\n    status: STAGING\n    query: index=main\n"
        ));
        assert_eq!(texts(&both, "carbon_black_cloud"), ["a:1 AND b:2"]);
        let splunk = texts(&both, "splunk");
        assert_eq!(
            splunk,
            ["index=main"],
            "the query as written, nothing appended"
        );
    }

    #[test]
    fn exabeam_runs_each_sequence_filter_and_says_what_it_leaves_out() {
        let two = rule(&format!(
            "{HEAD}configurations:\n  exabeam:\n    sequences:\n      - query: ' a = 1 '\n        threshold: {{function: count, operator: more_than, value: 3}}\n      - query: b = 2\n"
        ));
        let queries = rule_queries(&two, "exabeam").unwrap();
        let note = "the sequence's filter only: its condition, window and grouping are not applied";
        let shown: Vec<String> = queries
            .iter()
            .map(|query| {
                format!(
                    "{}|{}|{}|{}",
                    query.text,
                    query.language.as_deref().unwrap_or(""),
                    query.label.as_deref().unwrap_or(""),
                    query.note.as_deref().unwrap_or(""),
                )
            })
            .collect();
        assert_eq!(
            shown,
            [
                format!("a = 1|exabeam|sequence 1|{note}"),
                "b = 2|exabeam|sequence 2|".to_owned(),
            ]
        );
        let one = rule(&format!(
            "{HEAD}configurations:\n  exabeam:\n    sequences:\n      - query: c\n        group_by: [user]\n"
        ));
        let query = rule_queries(&one, "exabeam").unwrap().remove(0);
        assert_eq!((query.label, query.note.as_deref()), (None, Some(note)));
        let no_sequences = rule(&format!(
            "{HEAD}configurations:\n  exabeam:\n    sequences: []\n"
        ));
        assert_eq!(
            refusal(&no_sequences, "exabeam"),
            "rule \"R\" has no Exabeam sequences"
        );
        let empty = rule(&format!(
            "{HEAD}configurations:\n  exabeam:\n    sequences:\n      - query: ''\n"
        ));
        assert_eq!(
            refusal(&empty, "exabeam"),
            "rule \"R\" has an empty exabeam query"
        );
    }

    #[test]
    fn sentinel_one_runs_each_correlation_sub_query() {
        let single = rule(&format!(
            "{HEAD}configurations:\n  sentinel_one:\n    condition:\n      type: Single \
             Event\n      single_event:\n        query: a = 1\n"
        ));
        assert_eq!(texts(&single, "sentinel_one"), ["a = 1"]);
        let correlation = rule(&format!(
            "{HEAD}configurations:\n  sentinel_one:\n    condition:\n      type: Correlation\n      \
             correlation:\n        sub_queries:\n          - query: a\n          - query: b\n"
        ));
        let queries = rule_queries(&correlation, "sentinel_one").unwrap();
        assert_eq!(queries.len(), 2);
        assert_eq!(queries[1].label.as_deref(), Some("sub-query 2"));
        assert!(queries[0].note.as_deref().unwrap().contains("correlation"));
        let none = rule(&format!(
            "{HEAD}configurations:\n  sentinel_one:\n    condition:\n      type: Correlation\n      \
             correlation:\n        sub_queries: []\n"
        ));
        assert_eq!(
            refusal(&none, "sentinel_one"),
            "rule \"R\" has no SentinelOne sub-queries"
        );
        let other = rule(&format!(
            "{HEAD}configurations:\n  sentinel_one:\n    condition:\n      type: Single Event\n"
        ));
        assert_eq!(
            refusal(&other, "sentinel_one"),
            "rule \"R\" has no SentinelOne query"
        );
    }

    #[test]
    fn elastic_names_its_language_indices_and_what_its_rows_are_not() {
        let elastic = |body: &str| {
            rule_queries(
                &rule(&format!("{HEAD}configurations:\n  elastic:\n{body}")),
                "elastic",
            )
        };
        let es_ql = elastic("    type: esql\n    query: FROM logs\n").unwrap();
        assert_eq!(es_ql[0].language.as_deref(), Some("esql"));
        let eql = elastic(
            "    type: eql\n    query: process where true\n    index: [logs-*]\n    filters: \
             [{a: 1}]\n",
        )
        .unwrap();
        assert_eq!(eql[0].index, ["logs-*"]);
        assert_eq!(
            eql[0].note.as_deref(),
            Some("the rule's filters are not applied")
        );
        let threshold = elastic(
            "    type: threshold\n    query: a:1\n    language: lucene\n    data_view_id: dv\n    \
             filters: [{a: 1}]\n",
        )
        .unwrap();
        assert_eq!(threshold[0].language.as_deref(), Some("lucene"));
        assert_eq!(threshold[0].data_view.as_deref(), Some("dv"));
        assert_eq!(
            threshold[0].note.as_deref(),
            Some(
                "the threshold rule's event query only: the threshold logic is not applied; the \
                 rule's filters are not applied"
            )
        );
        let kuery = elastic("    type: query\n    query: a:1\n").unwrap();
        assert_eq!(kuery[0].language.as_deref(), Some("kuery"));
        assert_eq!(kuery[0].note, None);
        assert!(
            elastic("    type: machine_learning\n")
                .unwrap_err()
                .to_string()
                .contains("machine_learning rule")
        );
    }

    /// Every built-in platform is matched by name, and a plugin's platform
    /// with a block cannot be queried; the rule's name is quoted as written.
    #[test]
    fn a_plugin_or_a_platform_without_queries_is_refused_by_name() {
        let plugin = rule(
            "name: Règle 😀\nmetadata:\n  uuid: 00000000-0000-4000-8000-0000000000AA\n\
             configurations:\n  acme_siem:\n    query: a\n  bitdefender:\n    query: a\n",
        );
        assert_eq!(
            refusal(&plugin, "acme_siem"),
            "acme_siem rules cannot be queried"
        );
        assert_eq!(
            refusal(&plugin, "bitdefender"),
            "bitdefender rules cannot be queried"
        );
        assert_eq!(
            refusal(&plugin, "Sentinel"),
            "rule \"Règle 😀\" has no Sentinel configuration"
        );
    }

    /// Each refusal is its variant, naming the rule as written.
    #[test]
    fn refusals_are_variants() {
        let plugin = rule(
            "name: Règle 😀\nmetadata:\n  uuid: 00000000-0000-4000-8000-0000000000AA\n\
             configurations:\n  acme_siem:\n    query: a\n  elastic:\n    type: \
             machine_learning\n  crowdstrike:\n    query: ' '\n",
        );
        assert_eq!(
            rule_queries(&plugin, "sentinel"),
            Err(RuleQueryError::NoBlock {
                rule: "Règle 😀".to_owned(),
                platform: "sentinel".to_owned(),
            })
        );
        assert_eq!(
            rule_queries(&plugin, "acme_siem"),
            Err(RuleQueryError::NotQueryable {
                platform: "acme_siem".to_owned(),
            })
        );
        assert_eq!(
            rule_queries(&plugin, "elastic"),
            Err(RuleQueryError::MachineLearning {
                rule: "Règle 😀".to_owned(),
            })
        );
        assert_eq!(
            rule_queries(&plugin, "crowdstrike"),
            Err(RuleQueryError::EmptyQuery {
                rule: "Règle 😀".to_owned(),
                platform: "crowdstrike".to_owned(),
            })
        );
    }

    /// An empty `single_event` mapping is the single event's, holding no
    /// query: `query --rule` and `validate query --live` say so alike.
    #[test]
    fn an_empty_sentinel_one_single_event_has_an_empty_query() {
        let empty = rule(&format!(
            "{HEAD}configurations:\n  sentinel_one:\n    condition:\n      type: Single \
             Event\n      single_event: {{}}\n"
        ));
        assert_eq!(
            refusal(&empty, "sentinel_one"),
            "rule \"R\" has an empty sentinel_one query"
        );
    }
}
