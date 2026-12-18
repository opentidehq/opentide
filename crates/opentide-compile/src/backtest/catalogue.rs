//! The checks of `backtest.toml` that need the workspace's catalogue
//! (`specs/backtest.md`, Validation): `backtest_unknown_selector`,
//! `backtest_peak_below_mean`, `backtest_exception_overlap` and
//! `backtest_exception_stale`.
//!
//! [`check`] is a pure function of the folded file, a [`Catalogue`] (what the
//! workspace knows: its platforms, tenants and statuses, and each rule with
//! the tenants its release reaches) and today's date. `validate` reads the
//! catalogue from the workspace ([`Catalogue::of_workspace`]); a test reads it
//! from the specifications repository's `catalogue.toml`.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use opentide_schema::configuration::Severity;
use opentide_schema::configuration::backtest::{BacktestConfig, Conditions};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::validate::backtest::{Array, BacktestFinding};

use super::budget::{self, matching_overrides};
use super::budget_types::{Key, ResolvedBudget, RuleFacts, Source};

/// The severities a rule has (`conditions.severity`, exact case).
pub const SEVERITIES: [&str; 5] = ["Informational", "Low", "Medium", "High", "Critical"];

/// One rule's platform block, and the tenants its release deploys it to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CatalogueRule {
    /// The rule's UUID, its platform, severity, status and flags, read from
    /// the rule at the head; `tenant` is empty.
    pub facts: RuleFacts,
    /// The tenants a `RELEASE` deploy of the block reaches.
    pub tenants: Vec<String>,
}

/// What the checks read of the workspace.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Catalogue {
    /// The platform ids that exist.
    pub platforms: BTreeSet<String>,
    /// Every tenant of the configuration.
    pub tenants: BTreeSet<String>,
    /// The statuses of `deployment.toml`.
    pub statuses: BTreeSet<String>,
    /// Each rule's platform blocks.
    pub rules: Vec<CatalogueRule>,
}

/// What [`check`] found, and what it cost.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Checked {
    /// The findings, in the order of the file: selectors, overlaps, stale
    /// exceptions, then peak below mean.
    pub findings: Vec<BacktestFinding>,
    /// How many budgets were resolved to check `daily_peak` against
    /// `daily_mean`: one per distinct set of overrides and exception that
    /// reaches a rule and tenant, never one per rule.
    pub resolutions: usize,
}

/// Every catalogue finding of `config` on `today`.
pub fn check(config: &BacktestConfig, catalogue: &Catalogue, today: jiff::civil::Date) -> Checked {
    let mut findings = unknown_selectors(config, catalogue);
    findings.extend(overlaps(config));
    findings.extend(stale(config, catalogue));
    let (peaks, resolutions) = peak_below_mean(config, catalogue, today);
    findings.extend(peaks);
    Checked {
        findings,
        resolutions,
    }
}

/// [`check`], reading the catalogue with `build` only when something needs it:
/// a file with no override, no exception and a `[budget]` whose peak is not
/// below its mean has nothing to check against the rules, so no rule is read
/// (reading every rule's blocks is the cost of the catalogue).
pub fn check_with(
    config: &BacktestConfig,
    today: jiff::civil::Date,
    build: impl FnOnce() -> Catalogue,
) -> Checked {
    if !needs_catalogue(config) {
        return Checked {
            findings: Vec::new(),
            resolutions: 0,
        };
    }
    check(config, &build(), today)
}

/// Whether any check reads the catalogue: an override (selectors), an
/// exception (stale, overlap, a resolved mean), or a `[budget]` that may
/// already have its peak below its mean.
fn needs_catalogue(config: &BacktestConfig) -> bool {
    #[expect(
        clippy::cast_precision_loss,
        reason = "a peak is compared with a mean, which is a float"
    )]
    let bundled_peak_below_mean = {
        let budget = ResolvedBudget::bundled();
        let mean = config.budget.daily_mean.unwrap_or(budget.daily_mean);
        let peak = config.budget.daily_peak.unwrap_or(budget.daily_peak);
        (peak as f64) < mean
    };
    !config.overrides.is_empty() || !config.exceptions.is_empty() || bundled_peak_below_mean
}

fn finding(code: &'static str, severity: Severity, message: String) -> BacktestFinding {
    BacktestFinding {
        code,
        severity,
        message,
        entry: None,
        path: Vec::new(),
    }
}

/// A condition key, the values an override lists under it, and the values that exist.
type Selector<'a> = (&'a str, &'a Option<Vec<String>>, &'a BTreeSet<String>);

/// `backtest_unknown_selector`: a platform, tenant, status or severity of an
/// override's `conditions` that does not exist. `flags` are free text.
fn unknown_selectors(config: &BacktestConfig, catalogue: &Catalogue) -> Vec<BacktestFinding> {
    let severities: BTreeSet<String> = SEVERITIES.iter().map(|text| (*text).to_owned()).collect();
    let mut out = Vec::new();
    for entry in &config.overrides {
        let Conditions {
            platforms,
            tenants,
            severity,
            status,
            ..
        } = &entry.conditions;
        let keys: [Selector<'_>; 4] = [
            ("platforms", platforms, &catalogue.platforms),
            ("tenants", tenants, &catalogue.tenants),
            ("severity", severity, &severities),
            ("status", status, &catalogue.statuses),
        ];
        for (key, values, known) in keys {
            for (at, value) in values.iter().flatten().enumerate() {
                if known.contains(value) {
                    continue;
                }
                out.push(BacktestFinding {
                    entry: Some((Array::Overrides, entry.name.clone())),
                    path: vec!["conditions".into(), key.into(), at.to_string()],
                    ..finding(
                        "backtest_unknown_selector",
                        Severity::Error,
                        format!(
                            "Override \"{}\" has `{key}` \"{value}\", which is not {}.",
                            entry.name,
                            expected(key),
                        ),
                    )
                });
            }
        }
    }
    out
}

fn expected(key: &str) -> &'static str {
    match key {
        "platforms" => "a platform",
        "tenants" => "a tenant of the configuration",
        "severity" => "a severity (Informational, Low, Medium, High or Critical, exact case)",
        _ => "a status of deployment.toml",
    }
}

/// `backtest_exception_overlap`: two exceptions for one rule that both list a
/// tenant, or both list none. One for every tenant and one that lists tenants
/// do not overlap: the listing one applies.
fn overlaps(config: &BacktestConfig) -> Vec<BacktestFinding> {
    let mut out = Vec::new();
    for (at, first) in config.exceptions.iter().enumerate() {
        for second in &config.exceptions[at + 1..] {
            if first.rule != second.rule {
                continue;
            }
            let both = match (&first.tenants, &second.tenants) {
                (None, None) => true,
                (Some(a), Some(b)) => a.iter().any(|tenant| b.contains(tenant)),
                _ => false,
            };
            if both {
                out.push(BacktestFinding {
                    entry: Some((Array::Exceptions, second.name.clone())),
                    ..finding(
                        "backtest_exception_overlap",
                        Severity::Error,
                        format!(
                            "Exceptions \"{}\" and \"{}\" both cover rule {} on the same tenant; \
                             keep one.",
                            first.name, second.name, first.rule
                        ),
                    )
                });
            }
        }
    }
    out
}

/// `backtest_exception_stale`: an exception for a rule the catalogue does not
/// have, or listing a tenant the rule does not deploy to. It applies to
/// nothing.
fn stale(config: &BacktestConfig, catalogue: &Catalogue) -> Vec<BacktestFinding> {
    let mut out = Vec::new();
    for exception in &config.exceptions {
        let blocks: Vec<&CatalogueRule> = catalogue
            .rules
            .iter()
            .filter(|rule| rule.facts.uuid == exception.rule)
            .collect();
        let entry = Some((Array::Exceptions, exception.name.clone()));
        if blocks.is_empty() {
            out.push(BacktestFinding {
                entry,
                ..finding(
                    "backtest_exception_stale",
                    Severity::Warning,
                    format!(
                        "Exception \"{}\" names rule {}, which is not in the catalogue, so it \
                         applies to nothing.",
                        exception.name, exception.rule
                    ),
                )
            });
            continue;
        }
        for (at, tenant) in exception.tenants.iter().flatten().enumerate() {
            if blocks.iter().any(|rule| rule.tenants.contains(tenant)) {
                continue;
            }
            out.push(BacktestFinding {
                entry: entry.clone(),
                path: vec!["tenants".into(), at.to_string()],
                ..finding(
                    "backtest_exception_stale",
                    Severity::Warning,
                    format!(
                        "Exception \"{}\" lists tenant \"{tenant}\", which rule {} does not \
                         deploy to, so it applies to nothing there.",
                        exception.name, exception.rule
                    ),
                )
            });
        }
    }
    out
}

/// What decides the resolved budget of a rule on a tenant: the overrides that
/// match and the exception that applies. Two results with one key have one
/// budget.
type Matching = (Vec<usize>, Option<usize>);

/// `backtest_peak_below_mean`: a budget resolved for some rule and tenant of
/// the catalogue has `daily_peak < daily_mean`. Resolved once per distinct
/// [`Matching`], so a file with no overrides and no exceptions costs one
/// resolution however many rules there are.
fn peak_below_mean(
    config: &BacktestConfig,
    catalogue: &Catalogue,
    today: jiff::civil::Date,
) -> (Vec<BacktestFinding>, usize) {
    let mut resolutions = 0;
    let mut seen: HashSet<Matching> = HashSet::new();
    let mut reported: BTreeSet<(String, String, u64, u64)> = BTreeSet::new();
    let mut out = Vec::new();
    for rule in &catalogue.rules {
        for tenant in &rule.tenants {
            let facts = RuleFacts {
                tenant: tenant.clone(),
                ..rule.facts.clone()
            };
            let key: Matching = (
                matching_overrides(config, &facts),
                budget::exception_for(config, &facts, today).0,
            );
            if !seen.insert(key) {
                continue;
            }
            resolutions += 1;
            let resolved = budget::resolve(config, &facts, today);
            #[expect(
                clippy::cast_precision_loss,
                reason = "a peak is compared with a mean, which is a float"
            )]
            if (resolved.daily_peak as f64) >= resolved.daily_mean {
                continue;
            }
            let (mean_from, peak_from) = (
                resolved.from[&Key::DailyMean].clone(),
                resolved.from[&Key::DailyPeak].clone(),
            );
            let distinct = (
                mean_from.text(),
                peak_from.text(),
                resolved.daily_mean.to_bits(),
                resolved.daily_peak,
            );
            if !reported.insert(distinct) {
                continue;
            }
            out.push(BacktestFinding {
                entry: match &mean_from {
                    Source::Override(name) => Some((Array::Overrides, name.clone())),
                    Source::Exception(name) => Some((Array::Exceptions, name.clone())),
                    Source::Budget | Source::AsBreach => None,
                },
                path: vec!["daily_mean".into()],
                ..finding(
                    "backtest_peak_below_mean",
                    Severity::Error,
                    peak_message(&resolved, &mean_from, &peak_from, rule, tenant),
                )
            });
        }
    }
    (out, resolutions)
}

fn peak_message(
    resolved: &ResolvedBudget,
    mean_from: &Source,
    peak_from: &Source,
    rule: &CatalogueRule,
    tenant: &str,
) -> String {
    format!(
        "daily_peak {} is below daily_mean {} for rule {} on {tenant}: the mean comes from {}, \
         the peak from {}.",
        resolved.daily_peak,
        resolved.daily_mean,
        rule.facts.uuid,
        mean_from.text(),
        peak_from.text(),
    )
}

/// The specifications repository's `catalogue.toml`, typed.
#[derive(serde::Deserialize)]
struct CatalogueFile {
    statuses: Vec<String>,
    platforms: BTreeMap<String, Vec<String>>,
    rules: Vec<RuleFile>,
}

/// One `[[rules]]` table of it.
#[derive(serde::Deserialize)]
struct RuleFile {
    uuid: String,
    platform: String,
    severity: String,
    status: String,
    #[serde(default)]
    flags: Vec<String>,
    tenants: Vec<String>,
}

impl Catalogue {
    /// A catalogue read from the specifications repository's `catalogue.toml`
    /// form: `statuses`, `[platforms]` (each platform's tenants) and
    /// `[[rules]]`. The tests read their catalogue so.
    ///
    /// # Errors
    ///
    /// The text is not that form, or a rule names a platform that does not
    /// exist.
    pub fn from_toml(text: &str) -> Result<Self, String> {
        let file: CatalogueFile = toml::from_str(text).map_err(|error| error.to_string())?;
        let mut catalogue = Self {
            statuses: file.statuses.into_iter().collect(),
            ..Self::default()
        };
        for (platform, tenants) in file.platforms {
            catalogue.platforms.insert(platform);
            catalogue.tenants.extend(tenants);
        }
        for rule in file.rules {
            let platform = PlatformId::parse(&rule.platform)
                .ok_or_else(|| format!("unknown platform {}", rule.platform))?;
            catalogue.rules.push(CatalogueRule {
                facts: RuleFacts {
                    uuid: rule.uuid,
                    severity: rule.severity,
                    status: rule.status,
                    flags: rule.flags,
                    platform,
                    tenant: String::new(),
                },
                tenants: rule.tenants,
            });
        }
        Ok(catalogue)
    }
}

impl Catalogue {
    /// The catalogue of the workspace `cx` reads: the registry's platforms,
    /// every configured tenant, `deployment.toml`'s statuses, and each rule's
    /// platform block whose status a `PREVIEW`, `RELEASE` or `UNIVERSAL` strategy
    /// deploys, with the tenants its `RELEASE` deploy reaches
    /// (`specs/backtest.md`, Rules and tenants).
    pub fn of_workspace(cx: &crate::Context<'_>) -> Self {
        let mut catalogue = Self {
            platforms: PlatformId::ALL
                .iter()
                .map(|platform| platform.as_str().to_owned())
                .collect(),
            statuses: cx.statuses.0.iter().map(|(name, _)| name.clone()).collect(),
            ..Self::default()
        };
        for platform in cx.config.platforms.values() {
            catalogue
                .tenants
                .extend(platform.tenants.iter().map(|tenant| tenant.name.clone()));
        }
        let mut rules: Vec<(String, Vec<CatalogueRule>)> = Vec::new();
        for (uuid, object) in cx.index.objects.get("rule").into_iter().flatten() {
            let Some(root) = object.root() else {
                continue;
            };
            let rule = crate::Rule::new(root, None);
            let blocks = PlatformId::ALL
                .iter()
                .filter_map(|platform| catalogue_rule(cx, &rule, *platform))
                .collect();
            rules.push((uuid.clone(), blocks));
        }
        // By UUID, so the findings do not depend on the order files were met.
        rules.sort_by(|a, b| a.0.cmp(&b.0));
        catalogue.rules = rules.into_iter().flat_map(|(_, blocks)| blocks).collect();
        catalogue
    }
}

/// The block of `rule` for `platform`, when a deploy of its release measures
/// it.
fn catalogue_rule(
    cx: &crate::Context<'_>,
    rule: &crate::Rule,
    platform: PlatformId,
) -> Option<CatalogueRule> {
    use crate::strategy::StatusStrategy;
    let block = rule.block(platform.as_str())?;
    let status = crate::deploy::status(block)?;
    let strategy = cx.statuses.strategy(&status).ok()?;
    if !matches!(
        strategy,
        StatusStrategy::Preview | StatusStrategy::Release | StatusStrategy::Universal
    ) {
        return None;
    }
    let key = opentide_schema::platforms::PlatformKey::from(platform);
    let tenants: Vec<crate::plan::Tenant> = crate::plan::tenants(cx.config, &key)
        .iter()
        .map(crate::plan::Tenant::from_config)
        .collect();
    let reached = crate::plan::rule_tenants(
        &tenants,
        block,
        StatusStrategy::Release,
        &[StatusStrategy::Release],
        false,
    );
    Some(CatalogueRule {
        facts: RuleFacts {
            uuid: rule.uuid.clone(),
            severity: rule.alert_severity().to_owned(),
            status,
            flags: crate::deploy::strings(block.get("flags")),
            platform,
            tenant: String::new(),
        },
        tenants: reached.iter().map(|tenant| tenant.name.clone()).collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use jiff::civil::{Date, date};
    use opentide_schema::configuration::backtest::{Exception, Override};
    use std::cell::Cell;

    const TODAY: Date = date(2026, 12, 13);
    const A: &str = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40";
    const B: &str = "5b8e1c70-3a64-4f0e-9d21-6c4a7e8b2f13";

    fn strings(values: &[&str]) -> Option<Vec<String>> {
        Some(values.iter().map(|value| (*value).to_owned()).collect())
    }

    fn rule(uuid: &str, severity: &str, tenants: &[&str]) -> CatalogueRule {
        CatalogueRule {
            facts: RuleFacts {
                severity: severity.into(),
                status: "PRODUCTION".into(),
                ..RuleFacts::new(uuid, PlatformId::Sentinel, "")
            },
            tenants: tenants.iter().map(|tenant| (*tenant).to_owned()).collect(),
        }
    }

    fn catalogue() -> Catalogue {
        Catalogue {
            platforms: ["sentinel", "splunk"].map(str::to_owned).into(),
            tenants: ["sentinel-prod", "sentinel-dev", "splunk-soc"]
                .map(str::to_owned)
                .into(),
            statuses: ["DEVELOPMENT", "PRODUCTION"].map(str::to_owned).into(),
            rules: vec![
                rule(A, "High", &["sentinel-prod", "sentinel-dev"]),
                rule(B, "Low", &["sentinel-prod"]),
            ],
        }
    }

    fn override_with(name: &str, conditions: Conditions) -> Override {
        let mut entry = Override::new(name, conditions);
        entry.budget.daily_mean = Some(2.0);
        entry
    }

    fn exception(name: &str, rule: &str, tenants: Option<&[&str]>) -> Exception {
        let mut entry = Exception::new(name, rule, "why", "owner", date(2027, 1, 15));
        entry.tenants = tenants.and_then(strings);
        entry.budget.daily_mean = Some(6.0);
        entry
    }

    fn config(overrides: Vec<Override>, exceptions: Vec<Exception>) -> BacktestConfig {
        BacktestConfig {
            overrides,
            exceptions,
            ..BacktestConfig::bundled()
        }
    }

    fn found(config: &BacktestConfig, code: &str) -> Vec<BacktestFinding> {
        check(config, &catalogue(), TODAY)
            .findings
            .into_iter()
            .filter(|finding| finding.code == code)
            .collect()
    }

    // --- backtest_unknown_selector ---------------------------------------------------------

    #[test]
    fn each_selector_that_exists_is_clean() {
        let conditions = Conditions {
            platforms: strings(&["sentinel", "splunk"]),
            tenants: strings(&["splunk-soc"]),
            severity: strings(&["Informational", "Low", "Medium", "High", "Critical"]),
            status: strings(&["DEVELOPMENT", "PRODUCTION"]),
            flags: strings(&["any free text"]),
        };
        let file = config(vec![override_with("all", conditions)], vec![]);
        assert_eq!(check(&file, &catalogue(), TODAY).findings, vec![]);
    }

    #[test]
    fn each_selector_kind_that_does_not_exist_is_reported_at_its_key_and_position() {
        let conditions = Conditions {
            platforms: strings(&["sentinel", "nope"]),
            tenants: strings(&["nope", "sentinel-prod"]),
            severity: strings(&["High", "Low", "high"]),
            status: strings(&["PRODUCTION", "DEVELOPMENT", "TESTING", "x"]),
            flags: None,
        };
        let file = config(vec![override_with("bad", conditions)], vec![]);
        let paths: Vec<Vec<String>> = found(&file, "backtest_unknown_selector")
            .into_iter()
            .map(|finding| {
                assert_eq!(finding.entry, Some((Array::Overrides, "bad".to_owned())));
                assert_eq!(finding.severity, Severity::Error);
                finding.path
            })
            .collect();
        let at = |key: &str, index: &str| {
            vec!["conditions".to_owned(), key.to_owned(), index.to_owned()]
        };
        assert_eq!(
            paths,
            [
                at("platforms", "1"),
                at("tenants", "0"),
                at("severity", "2"),
                at("status", "2"),
                at("status", "3"),
            ]
        );
    }

    #[test]
    fn a_selector_message_names_the_override_the_key_and_the_value() {
        let conditions = Conditions {
            severity: strings(&["high"]),
            ..Conditions::default()
        };
        let file = config(vec![override_with("lowercase", conditions)], vec![]);
        let message = &found(&file, "backtest_unknown_selector")[0].message;
        assert!(message.contains("\"lowercase\""), "{message}");
        assert!(message.contains("`severity` \"high\""), "{message}");
        assert!(
            message.contains("Informational, Low, Medium, High or Critical"),
            "{message}"
        );
    }

    #[test]
    fn each_selector_kind_says_what_it_takes() {
        let conditions = Conditions {
            platforms: strings(&["nope"]),
            tenants: strings(&["nope"]),
            severity: strings(&["nope"]),
            status: strings(&["nope"]),
            flags: None,
        };
        let file = config(vec![override_with("o", conditions)], vec![]);
        let messages: Vec<String> = found(&file, "backtest_unknown_selector")
            .into_iter()
            .map(|finding| finding.message)
            .collect();
        assert_eq!(
            messages,
            [
                "Override \"o\" has `platforms` \"nope\", which is not a platform.",
                "Override \"o\" has `tenants` \"nope\", which is not a tenant of the configuration.",
                "Override \"o\" has `severity` \"nope\", which is not a severity (Informational, Low, Medium, High or Critical, exact case).",
                "Override \"o\" has `status` \"nope\", which is not a status of deployment.toml.",
            ]
        );
    }

    // --- backtest_exception_overlap --------------------------------------------------------

    fn overlap(first: Exception, second: Exception) -> Vec<BacktestFinding> {
        found(
            &config(vec![], vec![first, second]),
            "backtest_exception_overlap",
        )
    }

    #[test]
    fn two_exceptions_for_every_tenant_overlap() {
        let reported = overlap(exception("X", A, None), exception("Y", A, None));
        assert_eq!(reported.len(), 1);
        assert_eq!(reported[0].entry, Some((Array::Exceptions, "Y".to_owned())));
        assert!(
            reported[0].message.contains("\"X\" and \"Y\""),
            "{}",
            reported[0].message
        );
    }

    #[test]
    fn two_exceptions_that_list_one_tenant_in_common_overlap() {
        let reported = overlap(
            exception("X", A, Some(&["sentinel-prod", "sentinel-dev"])),
            exception("Y", A, Some(&["sentinel-prod"])),
        );
        assert_eq!(reported.len(), 1);
    }

    #[test]
    fn two_exceptions_that_list_no_tenant_in_common_do_not_overlap() {
        assert_eq!(
            overlap(
                exception("X", A, Some(&["sentinel-dev"])),
                exception("Y", A, Some(&["sentinel-prod"])),
            ),
            vec![]
        );
    }

    #[test]
    fn an_exception_for_every_tenant_and_one_that_lists_tenants_do_not_overlap_either_way() {
        assert_eq!(
            overlap(
                exception("X", A, None),
                exception("Y", A, Some(&["sentinel-prod"]))
            ),
            vec![]
        );
        assert_eq!(
            overlap(
                exception("X", A, Some(&["sentinel-prod"])),
                exception("Y", A, None)
            ),
            vec![]
        );
    }

    #[test]
    fn exceptions_for_different_rules_do_not_overlap() {
        assert_eq!(
            overlap(exception("X", A, None), exception("Y", B, None)),
            vec![]
        );
    }

    #[test]
    fn overlap_is_reported_whatever_the_expiry_dates() {
        let mut expired = exception("X", A, None);
        expired.expires = date(2020, 1, 1);
        assert_eq!(overlap(expired, exception("Y", A, None)).len(), 1);
    }

    // --- backtest_exception_stale ----------------------------------------------------------

    #[test]
    fn an_exception_for_a_rule_in_the_catalogue_on_its_tenants_is_not_stale() {
        let file = config(
            vec![],
            vec![exception("X", A, Some(&["sentinel-prod", "sentinel-dev"]))],
        );
        assert_eq!(found(&file, "backtest_exception_stale"), vec![]);
    }

    #[test]
    fn an_exception_for_a_rule_not_in_the_catalogue_is_a_warning() {
        let file = config(
            vec![],
            vec![exception(
                "X",
                "00000000-0000-4000-8000-000000000000",
                Some(&["sentinel-prod"]),
            )],
        );
        let reported = found(&file, "backtest_exception_stale");
        assert_eq!(reported.len(), 1);
        assert_eq!(reported[0].severity, Severity::Warning);
        assert_eq!(reported[0].entry, Some((Array::Exceptions, "X".to_owned())));
        assert_eq!(reported[0].path, Vec::<String>::new());
        assert!(reported[0].message.contains("not in the catalogue"));
    }

    #[test]
    fn a_listed_tenant_the_rule_does_not_deploy_to_is_stale_at_its_position() {
        let file = config(
            vec![],
            vec![exception(
                "X",
                B,
                Some(&["sentinel-prod", "sentinel-dev", "splunk-soc"]),
            )],
        );
        let reported = found(&file, "backtest_exception_stale");
        let paths: Vec<_> = reported
            .iter()
            .map(|finding| finding.path.clone())
            .collect();
        assert_eq!(
            paths,
            [
                vec!["tenants".to_owned(), "1".to_owned()],
                vec!["tenants".to_owned(), "2".to_owned()],
            ]
        );
        assert!(reported[0].message.contains("\"sentinel-dev\""));
    }

    #[test]
    fn a_rule_with_two_platform_blocks_deploys_to_the_tenants_of_either() {
        let mut two = catalogue();
        let mut other = rule(B, "Low", &["splunk-soc"]);
        other.facts.platform = PlatformId::Splunk;
        two.rules.push(other);
        let file = config(
            vec![],
            vec![exception("X", B, Some(&["sentinel-prod", "splunk-soc"]))],
        );
        assert_eq!(
            check(&file, &two, TODAY)
                .findings
                .iter()
                .filter(|finding| finding.code == "backtest_exception_stale")
                .count(),
            0
        );
    }

    // --- backtest_peak_below_mean ----------------------------------------------------------

    #[test]
    fn the_bundled_budget_has_a_peak_above_its_mean() {
        assert_eq!(
            found(&BacktestConfig::bundled(), "backtest_peak_below_mean"),
            vec![]
        );
    }

    #[test]
    fn a_peak_equal_to_the_mean_is_not_below_it() {
        let mut file = BacktestConfig::bundled();
        file.budget.daily_mean = Some(25.0);
        assert_eq!(found(&file, "backtest_peak_below_mean"), vec![]);
        file.budget.daily_mean = Some(25.5);
        assert_eq!(found(&file, "backtest_peak_below_mean").len(), 1);
    }

    #[test]
    fn an_exception_with_a_mean_of_60_under_the_bundled_peak_of_25_names_the_exception() {
        let mut entry = exception("DET-4001", A, Some(&["sentinel-prod"]));
        entry.budget.daily_mean = Some(60.0);
        let reported = found(&config(vec![], vec![entry]), "backtest_peak_below_mean");
        assert_eq!(reported.len(), 1);
        assert_eq!(
            reported[0].entry,
            Some((Array::Exceptions, "DET-4001".to_owned()))
        );
        assert_eq!(reported[0].path, ["daily_mean"]);
        assert_eq!(reported[0].severity, Severity::Error);
        let message = &reported[0].message;
        assert!(
            message.contains("daily_peak 25 is below daily_mean 60"),
            "{message}"
        );
        assert!(
            message.contains("the mean comes from exception DET-4001, the peak from [budget]"),
            "{message}"
        );
        assert!(
            message.contains(A) && message.contains("sentinel-prod"),
            "{message}"
        );
    }

    #[test]
    fn an_override_that_raises_the_mean_is_named_and_one_that_matches_no_rule_breaks_nothing() {
        let high = Conditions {
            severity: strings(&["High"]),
            ..Conditions::default()
        };
        let mut loud = override_with("loud", high);
        loud.budget.daily_mean = Some(40.0);
        let critical = Conditions {
            severity: strings(&["Critical"]),
            ..Conditions::default()
        };
        let mut unused = override_with("unused", critical);
        unused.budget.daily_mean = Some(400.0);
        let reported = found(
            &config(vec![loud, unused], vec![]),
            "backtest_peak_below_mean",
        );
        assert_eq!(reported.len(), 1);
        assert_eq!(
            reported[0].entry,
            Some((Array::Overrides, "loud".to_owned()))
        );
    }

    #[test]
    fn a_mean_from_budget_is_a_finding_of_the_budget_table() {
        let mut file = BacktestConfig::bundled();
        file.budget.daily_mean = Some(30.0);
        let reported = found(&file, "backtest_peak_below_mean");
        assert_eq!(reported[0].entry, None);
        assert_eq!(reported[0].path, ["daily_mean"]);
    }

    #[test]
    fn one_cause_is_reported_once_however_many_rules_and_tenants_it_reaches() {
        let mut file = BacktestConfig::bundled();
        file.budget.daily_mean = Some(30.0);
        assert_eq!(found(&file, "backtest_peak_below_mean").len(), 1);
    }

    #[test]
    fn an_expired_exception_is_not_resolved() {
        let mut entry = exception("OLD", A, None);
        entry.budget.daily_mean = Some(60.0);
        entry.expires = date(2020, 1, 1);
        assert_eq!(
            found(&config(vec![], vec![entry]), "backtest_peak_below_mean"),
            vec![]
        );
    }

    // --- the cost --------------------------------------------------------------------------

    fn big(rules: usize) -> Catalogue {
        let mut big = catalogue();
        big.rules = (0..rules)
            .map(|at| {
                rule(
                    &format!("00000000-0000-4000-8000-{at:012}"),
                    "Low",
                    &["sentinel-prod", "sentinel-dev"],
                )
            })
            .collect();
        big
    }

    #[test]
    fn a_file_with_no_overrides_and_no_exceptions_resolves_one_budget_for_ten_thousand_rules() {
        let checked = check(&BacktestConfig::bundled(), &big(10_000), TODAY);
        assert_eq!(checked.resolutions, 1);
        assert_eq!(checked.findings, vec![]);
    }

    #[test]
    fn a_budget_is_resolved_once_per_distinct_set_of_overrides_and_exception() {
        let high = Conditions {
            severity: strings(&["High"]),
            ..Conditions::default()
        };
        let dev = Conditions {
            tenants: strings(&["sentinel-dev"]),
            ..Conditions::default()
        };
        let file = config(
            vec![override_with("high", high), override_with("dev", dev)],
            vec![exception("X", A, Some(&["sentinel-prod"]))],
        );
        let mut many = big(1_000);
        // Four kinds of result: none match; dev only; high only; high and dev.
        many.rules[0] = rule(A, "High", &["sentinel-prod", "sentinel-dev"]);
        many.rules[1] = rule(
            "00000000-0000-4000-8000-00000000ffff",
            "High",
            &["sentinel-prod"],
        );
        let checked = check(&file, &many, TODAY);
        // A on prod (high, exception X), A on dev (high, dev), the other high on prod,
        // and every low rule on prod (nothing) and on dev (dev).
        assert_eq!(checked.resolutions, 5);
    }

    #[test]
    fn a_catalogue_with_no_rule_resolves_nothing() {
        let mut empty = catalogue();
        empty.rules.clear();
        assert_eq!(
            check(&BacktestConfig::bundled(), &empty, TODAY).resolutions,
            0
        );
    }

    #[test]
    fn findings_come_in_the_order_selectors_overlaps_stale_then_peak() {
        let conditions = Conditions {
            severity: strings(&["nope"]),
            ..Conditions::default()
        };
        let mut file = config(
            vec![override_with("o", conditions)],
            vec![
                exception("X", A, None),
                exception("Y", A, None),
                exception("Z", "00000000-0000-4000-8000-000000000000", None),
            ],
        );
        file.budget.daily_mean = Some(30.0);
        let codes: Vec<&str> = check(&file, &catalogue(), TODAY)
            .findings
            .iter()
            .map(|f| f.code)
            .collect();
        assert_eq!(
            codes,
            [
                "backtest_unknown_selector",
                "backtest_exception_overlap",
                "backtest_exception_stale",
                "backtest_peak_below_mean",
            ]
        );
    }

    // --- the catalogue is read only when something needs it --------------------------------

    fn builds(config: &BacktestConfig) -> (usize, Checked) {
        let count = Cell::new(0);
        let checked = check_with(config, TODAY, || {
            count.set(count.get() + 1);
            catalogue()
        });
        (count.get(), checked)
    }

    #[test]
    fn a_file_with_nothing_to_check_reads_no_catalogue() {
        let (count, checked) = builds(&BacktestConfig::bundled());
        assert_eq!(count, 0);
        assert_eq!(checked.findings, vec![]);
        assert_eq!(checked.resolutions, 0);
    }

    #[test]
    fn an_override_an_exception_or_a_budget_peak_below_its_mean_reads_the_catalogue() {
        let high = Conditions {
            severity: strings(&["High"]),
            ..Conditions::default()
        };
        assert_eq!(builds(&config(vec![override_with("o", high)], vec![])).0, 1);
        assert_eq!(builds(&config(vec![], vec![exception("X", A, None)])).0, 1);
        let mut low_peak = BacktestConfig::bundled();
        low_peak.budget.daily_mean = Some(30.0);
        let (count, checked) = builds(&low_peak);
        assert_eq!(count, 1);
        assert_eq!(checked.findings.len(), 1);
        // A peak equal to the mean needs nothing.
        let mut equal = BacktestConfig::bundled();
        equal.budget.daily_mean = Some(25.0);
        assert_eq!(builds(&equal).0, 0);
        // Nor does a peak raised with the mean.
        let mut both = BacktestConfig::bundled();
        both.budget.daily_mean = Some(30.0);
        both.budget.daily_peak = Some(90);
        assert_eq!(builds(&both).0, 0);
    }
}
