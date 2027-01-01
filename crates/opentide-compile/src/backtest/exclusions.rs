//! What each exclusion removes (`specs/backtest.md`, Exclusions;
//! `opentide backtest --exclusions`): the rule measured without one entry,
//! compared with the rule as deployed.
//!
//! An entry that removed nothing is a candidate for removal, so it is said
//! only of two whole counts that agree day by day over data known to be there.
//! Everything short of that is [`Outcome::Unknown`], with the reason.
//!
//! Verus: out of scope (rule 3): a decision over a dozen flags, tested row by row; the one
//! subtraction is checked

use crate::Rule;
use crate::json::{Json, Object};

use super::budget_types::uint;
use super::result::{Measurement, Note};
use opentide_schema::configuration::exclusions::WorkspaceExclusions;
use opentide_schema::platforms::{Fidelity, PlatformKey};

string_enum! {
    /// What taking one exclusion out of the rule changed (`outcome`).
    pub enum Outcome {
        /// The rule raises more alerts without it.
        Removes => "removes",
        /// The rule raises the same alerts without it.
        RemovesNothing => "removes_nothing",
        /// The same alerts without it, and more without it and the others it
        /// names: each covers for the other.
        Overlaps => "overlaps",
        /// The two counts do not tell.
        Unknown => "unknown",
    }
}

/// One exclusion that applies to a rule on a tenant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// `name`.
    pub name: String,
    /// `rule`, or `workspace` for an entry of `exclusions.toml`.
    pub source: String,
    /// `owner`.
    pub owner: String,
    /// `expires`, when it has one.
    pub expires: Option<String>,
}

/// What one exclusion removed over the window (`exclusions[]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Effect {
    /// The exclusion.
    pub entry: Entry,
    /// What taking it out changed.
    pub outcome: Outcome,
    /// The alerts it removed; `None` when that is not known.
    pub alerts_removed: Option<u64>,
    /// `alerts_removed` is a lower bound: the count without it was cut short.
    pub at_least: bool,
    /// `alerts_removed` is an estimate: the counts are sampled or estimated.
    pub estimated: bool,
    /// The exclusions it overlaps with.
    pub overlaps_with: Vec<String>,
    /// Why the outcome is `unknown`: a sentence.
    pub cause: Option<String>,
}

impl Effect {
    /// `entry` with nothing known of what it removed, and why.
    pub fn unknown(entry: Entry, cause: String) -> Self {
        Self {
            entry,
            outcome: Outcome::Unknown,
            alerts_removed: None,
            at_least: false,
            estimated: false,
            overlaps_with: Vec::new(),
            cause: Some(cause),
        }
    }

    /// The effect of `entry`, from the rule measured `with` it and `without`
    /// it (or why it could not be).
    pub fn of(entry: Entry, with: &Measurement, without: Result<&Measurement, String>) -> Self {
        let mut effect = Self::unknown(entry, String::new());
        effect.cause = None;
        match without.and_then(|without| compare(with, without).map_err(str::to_owned)) {
            Ok(Difference::More {
                alerts,
                at_least,
                estimated,
            }) => {
                effect.outcome = Outcome::Removes;
                effect.alerts_removed = Some(alerts);
                effect.at_least = at_least;
                effect.estimated = estimated;
            }
            Ok(Difference::None) => {
                effect.outcome = Outcome::RemovesNothing;
                effect.alerts_removed = Some(0);
            }
            Err(cause) => effect.cause = Some(cause),
        }
        effect
    }

    /// `{"name", "source", "owner", "expires", "outcome", "alerts_removed",
    /// "at_least", "estimated"}`, then `overlaps_with` and `cause` when set.
    pub fn to_json(&self) -> Json {
        let text = |text: &String| Json::Str(text.clone());
        let mut object = Object::new();
        object.insert("name".into(), text(&self.entry.name));
        object.insert("source".into(), text(&self.entry.source));
        object.insert("owner".into(), text(&self.entry.owner));
        object.insert(
            "expires".into(),
            self.entry.expires.as_ref().map_or(Json::Null, text),
        );
        object.insert("outcome".into(), Json::Str(self.outcome.name().into()));
        object.insert(
            "alerts_removed".into(),
            self.alerts_removed.map_or(Json::Null, uint),
        );
        object.insert("at_least".into(), Json::Bool(self.at_least));
        object.insert("estimated".into(), Json::Bool(self.estimated));
        if !self.overlaps_with.is_empty() {
            object.insert(
                "overlaps_with".into(),
                Json::Array(self.overlaps_with.iter().map(text).collect()),
            );
        }
        if let Some(cause) = &self.cause {
            object.insert("cause".into(), text(cause));
        }
        Json::Object(object)
    }
}

/// The entries of `effects` that removed nothing one at a time, when there is
/// more than one: whether they also remove nothing together has to be measured
/// before each is called a candidate ([`settle_together`]).
pub fn to_settle(effects: &[Effect]) -> Vec<Entry> {
    let idle: Vec<Entry> = effects
        .iter()
        .filter(|effect| effect.outcome == Outcome::RemovesNothing)
        .map(|effect| effect.entry.clone())
        .collect();
    if idle.len() > 1 { idle } else { Vec::new() }
}

/// Settles the entries of [`to_settle`] with the rule measured `without` all
/// of them: they stay `removes_nothing` only when the count is still the same.
pub fn settle_together(
    effects: &mut [Effect],
    with: &Measurement,
    without: Result<&Measurement, String>,
) {
    let names: Vec<String> = to_settle(effects)
        .into_iter()
        .map(|entry| entry.name)
        .collect();
    let found = without.and_then(|without| compare(with, without).map_err(str::to_owned));
    for effect in effects
        .iter_mut()
        .filter(|effect| effect.outcome == Outcome::RemovesNothing)
    {
        match &found {
            Ok(Difference::None) => {}
            Ok(Difference::More { .. }) => {
                effect.outcome = Outcome::Overlaps;
                effect.overlaps_with = names
                    .iter()
                    .filter(|name| **name != effect.entry.name)
                    .cloned()
                    .collect();
            }
            Err(cause) => {
                effect.outcome = Outcome::Unknown;
                effect.alerts_removed = None;
                effect.cause = Some(format!(
                    "it removed nothing on its own, and without every such exclusion together: {cause}"
                ));
            }
        }
    }
}

/// How the count without an exclusion differs from the count with it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Difference {
    /// It is higher.
    More {
        alerts: u64,
        at_least: bool,
        estimated: bool,
    },
    /// It is the same, day by day.
    None,
}

/// Whether the counts of `measurement` are an estimate.
fn is_estimate(measurement: &Measurement) -> bool {
    measurement.interval.is_some()
        || measurement.fidelity == Some(Fidelity::Estimated)
        || measurement.notes.contains(&Note::Sampled)
}

/// The difference between the rule `with` an exclusion and `without` it, or
/// why the two counts do not tell.
fn compare(with: &Measurement, without: &Measurement) -> Result<Difference, &'static str> {
    if with.is_cut() {
        return Err("the count with it was cut short");
    }
    if without.is_no_bound() {
        return Err("the count without it was cut short, and is no bound for this trigger");
    }
    if (with.window, with.fidelity) != (without.window, without.fidelity) {
        return Err("the two counts were not measured the same way over the same days");
    }
    let at_least = without.is_cut();
    match without.alerts.checked_sub(with.alerts) {
        None if at_least => Err("the count without it was cut short"),
        None => Err("the rule raises more alerts with it than without it"),
        Some(0) if at_least => Err("the count without it was cut short"),
        Some(0) if with.daily != without.daily || with.phase_peak != without.phase_peak => {
            Err("the rule raises as many alerts without it, on other days")
        }
        Some(0) => match doubt(with, without) {
            Some(why) => Err(why),
            None => Ok(Difference::None),
        },
        Some(alerts) => Ok(Difference::More {
            alerts,
            at_least,
            estimated: is_estimate(with) || is_estimate(without),
        }),
    }
}

/// Why two equal counts do not show that an exclusion removed nothing: the
/// replay may not have read every event the rule would have.
fn doubt(with: &Measurement, without: &Measurement) -> Option<&'static str> {
    let noted = |note| with.notes.contains(&note) || without.notes.contains(&note);
    if with.interval.is_some() || without.interval.is_some() || noted(Note::Sampled) {
        return Some("only a sample of the runs was measured");
    }
    if noted(Note::TimeRelativeQuery) {
        return Some("the query reads the clock, so its past runs are not replayed exactly");
    }
    if noted(Note::RetentionLimit) {
        return Some("a run reads further back than the platform keeps its data");
    }
    if with.window.whole_days() < super::gate::MIN_DAYS {
        return Some("under 3 whole days were measured");
    }
    if with.alerts == 0 && with.source_events.unwrap_or(0) == 0 {
        return Some("no event of the rule's source is known to be in the window");
    }
    // Data known on the first day is data over the window; the retention is
    // then no longer needed to say so.
    if noted(Note::RetentionUnknown) && with.daily.as_slice().first().is_none_or(|day| *day == 0) {
        return Some("how far back the platform keeps its data could not be read");
    }
    None
}

/// `rule` with its own entries among `entries` turned off (`enabled: false`)
/// in its `platform` block, the rest as written.
pub fn turned_off(rule: &Rule, platform: &PlatformKey, entries: &[Entry]) -> Rule {
    let Some(Json::Array(written)) = rule
        .block(platform.as_str())
        .and_then(|block| block.get("exclusions"))
    else {
        return rule.clone();
    };
    let changed = written
        .iter()
        .map(|item| {
            let mut item = item.clone();
            let name = item.get("name").and_then(Json::as_str).map(str::to_owned);
            if let Json::Object(fields) = &mut item
                && has(entries, crate::exclusions::RULE_SOURCE, name.as_deref())
            {
                fields.insert("enabled".into(), Json::Bool(false));
            }
            item
        })
        .collect();
    crate::modifiers::with_key(rule, platform, "exclusions", Json::Array(changed))
}

/// `file` with its entries among `entries` turned off.
pub fn turned_off_in_file(file: &WorkspaceExclusions, entries: &[Entry]) -> WorkspaceExclusions {
    let mut file = file.clone();
    for entry in &mut file.entries {
        if has(
            entries,
            crate::exclusions::WORKSPACE_SOURCE,
            Some(&entry.name),
        ) {
            entry.enabled = false;
        }
    }
    file
}

fn has(entries: &[Entry], source: &str, name: Option<&str>) -> bool {
    entries
        .iter()
        .any(|entry| entry.source == source && Some(entry.name.as_str()) == name)
}

/// The entries that apply to `rule`, as the tenant is sent it, on `date`: the
/// rows of [`crate::exclusions::listed`] that are compiled into it.
pub fn applied(
    rule: &Rule,
    platform: opentide_schema::platforms::PlatformId,
    tenant: &str,
    date: jiff::civil::Date,
    file: &WorkspaceExclusions,
) -> Vec<Entry> {
    let text = |row: &Json, key: &str| row.get(key).and_then(Json::as_str).map(str::to_owned);
    crate::exclusions::listed(&rule.data, platform, Some(tenant), date, file)
        .iter()
        .filter(|row| {
            row.get("status").and_then(Json::as_str)
                == Some(crate::exclusions::Status::Applied.as_str())
        })
        .map(|row| Entry {
            name: text(row, "name").unwrap_or_default(),
            source: text(row, "source").unwrap_or_default(),
            owner: text(row, "owner").unwrap_or_default(),
            expires: text(row, "expires"),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::observation::Daily;
    use super::super::result::{LowerBound, Range, SampleInterval};
    use super::super::window::Window;
    use super::*;

    fn entry(name: &str) -> Entry {
        Entry {
            name: name.into(),
            source: "rule".into(),
            owner: "soc".into(),
            expires: None,
        }
    }

    /// A whole count of `daily` over as many days, replayed.
    fn measured(daily: &[u32]) -> Measurement {
        let days = u32::try_from(daily.len()).unwrap();
        let window = Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), days);
        Measurement {
            alerts: daily.iter().map(|day| u64::from(*day)).sum(),
            daily: Daily::new(daily.to_vec()),
            source_events: Some(100),
            fidelity: Some(Fidelity::Replayed),
            ..Measurement::empty(window)
        }
    }

    fn of(with: &Measurement, without: &Measurement) -> Effect {
        Effect::of(entry("a"), with, Ok(without))
    }

    #[test]
    fn the_alerts_removed_are_the_difference() {
        let found = of(&measured(&[1, 0, 2]), &measured(&[1, 4, 3]));
        assert_eq!(found.outcome, Outcome::Removes);
        assert_eq!(found.alerts_removed, Some(5));
        assert!(!found.at_least && !found.estimated);
        assert_eq!(found.cause, None);
    }

    #[test]
    fn equal_whole_counts_removed_nothing() {
        let same = measured(&[1, 0, 2]);
        let found = of(&same, &same);
        assert_eq!(
            (found.outcome, found.alerts_removed, found.cause),
            (Outcome::RemovesNothing, Some(0), None)
        );
        // No alert, over a source that had events.
        let quiet = measured(&[0, 0, 0]);
        assert_eq!(of(&quiet, &quiet).outcome, Outcome::RemovesNothing);
    }

    #[test]
    fn a_cut_count_without_it_is_at_least_and_never_nothing() {
        let with = measured(&[1, 0, 2]);
        let cut = |daily: &[u32]| Measurement {
            lower_bound: vec![LowerBound::Truncated],
            ..measured(daily)
        };
        let more = of(&with, &cut(&[1, 4, 2]));
        assert_eq!((more.alerts_removed, more.at_least), (Some(4), true));
        for daily in [[1, 0, 2], [1, 0, 0]] {
            let found = of(&with, &cut(&daily));
            assert_eq!(found.outcome, Outcome::Unknown);
            assert_eq!(
                found.cause.as_deref(),
                Some("the count without it was cut short")
            );
        }
        // Under a `<` trigger a cut read is no bound.
        let no_bound = Measurement {
            non_monotone: true,
            ..cut(&[1, 4, 2])
        };
        assert_eq!(of(&with, &no_bound).outcome, Outcome::Unknown);
        assert_eq!(
            of(&cut(&[1, 0, 2]), &measured(&[5, 5, 5])).outcome,
            Outcome::Unknown
        );
    }

    /// Everything that keeps two equal counts from showing that the exclusion
    /// removed nothing: each is unknown, with a reason and no number.
    #[test]
    fn equal_counts_with_a_doubt_are_unknown() {
        type Change = fn(&mut Measurement);
        let doubts: [(&str, Change); 8] = [
            ("sampled", |m| m.notes.push(Note::Sampled)),
            ("interval", |m| {
                let range = Range {
                    low: 0.0,
                    high: 1.0,
                };
                m.interval = Some(SampleInterval {
                    daily_mean: range,
                    daily_peak: range,
                });
            }),
            ("clock", |m| m.notes.push(Note::TimeRelativeQuery)),
            ("retention", |m| m.notes.push(Note::RetentionLimit)),
            ("retention unknown", |m| {
                m.notes.push(Note::RetentionUnknown);
            }),
            ("days", |m| *m = measured(&[0, 3])),
            ("no data", |m| {
                *m = Measurement {
                    source_events: Some(0),
                    ..measured(&[0, 0, 0])
                };
            }),
            ("data not counted", |m| {
                *m = Measurement {
                    source_events: None,
                    ..measured(&[0, 0, 0])
                };
            }),
        ];
        for (name, change) in doubts {
            let mut same = measured(&[0, 1, 2]);
            change(&mut same);
            let found = of(&same, &same);
            assert_eq!(found.outcome, Outcome::Unknown, "{name}");
            assert_eq!(found.alerts_removed, None, "{name}");
            assert!(found.cause.is_some(), "{name}");
        }
        // Alerts on the first day show that the data goes back that far.
        let mut seen = measured(&[1, 1, 2]);
        seen.notes.push(Note::RetentionUnknown);
        assert_eq!(of(&seen, &seen).outcome, Outcome::RemovesNothing);
    }

    #[test]
    fn counts_that_cannot_be_compared_are_unknown() {
        let with = measured(&[1, 0, 2]);
        assert_eq!(of(&with, &measured(&[0, 0, 2])).outcome, Outcome::Unknown);
        assert_eq!(of(&with, &measured(&[2, 0, 1])).outcome, Outcome::Unknown);
        assert_eq!(
            of(&with, &measured(&[1, 0, 2, 9])).outcome,
            Outcome::Unknown
        );
        let native = Measurement {
            fidelity: Some(Fidelity::Native),
            ..measured(&[9, 9, 9])
        };
        assert_eq!(of(&with, &native).outcome, Outcome::Unknown);
        let failed = Effect::of(entry("a"), &with, Err("credentials".into()));
        assert_eq!(
            (failed.outcome, failed.cause.as_deref()),
            (Outcome::Unknown, Some("credentials"))
        );
    }

    #[test]
    fn a_sampled_or_estimated_difference_is_an_estimate() {
        let mut sampled = measured(&[9, 9, 9]);
        sampled.notes.push(Note::Sampled);
        assert!(of(&measured(&[1, 1, 1]), &sampled).estimated);
        let estimated = |daily: &[u32]| Measurement {
            fidelity: Some(Fidelity::Estimated),
            ..measured(daily)
        };
        assert!(of(&estimated(&[1, 1, 1]), &estimated(&[2, 1, 1])).estimated);
    }

    #[test]
    fn idle_entries_are_settled_together() {
        let same = measured(&[1, 0, 2]);
        let effects = || {
            vec![
                Effect::of(entry("a"), &same, Ok(&same)),
                Effect::of(entry("b"), &same, Ok(&measured(&[2, 0, 2]))),
                Effect::of(entry("c"), &same, Ok(&same)),
            ]
        };
        assert_eq!(to_settle(&effects()), [entry("a"), entry("c")]);
        assert_eq!(to_settle(&effects()[..2]), []);

        let mut candidates = effects();
        settle_together(&mut candidates, &same, Ok(&same));
        assert_eq!(candidates, effects());

        let mut overlapping = effects();
        settle_together(&mut overlapping, &same, Ok(&measured(&[1, 7, 2])));
        assert_eq!(overlapping[0].outcome, Outcome::Overlaps);
        assert_eq!(overlapping[0].overlaps_with, ["c"]);
        assert_eq!(overlapping[1], effects()[1]);
        assert_eq!(overlapping[2].overlaps_with, ["a"]);

        let mut unknown = effects();
        settle_together(&mut unknown, &same, Err("credentials".into()));
        assert_eq!(
            (unknown[0].outcome, unknown[0].alerts_removed),
            (Outcome::Unknown, None)
        );
        assert!(unknown[0].cause.as_ref().unwrap().ends_with("credentials"));
    }

    #[test]
    fn an_effect_prints_its_optional_keys_only_when_set() {
        let same = measured(&[1, 0, 2]);
        assert_eq!(
            Effect::of(entry("a"), &same, Ok(&same))
                .to_json()
                .to_compact(),
            r#"{"name":"a","source":"rule","owner":"soc","expires":null,"outcome":"removes_nothing","alerts_removed":0,"at_least":false,"estimated":false}"#
        );
        assert_eq!(
            Effect::of(entry("a"), &same, Err("why".into()))
                .to_json()
                .to_compact(),
            r#"{"name":"a","source":"rule","owner":"soc","expires":null,"outcome":"unknown","alerts_removed":null,"at_least":false,"estimated":false,"cause":"why"}"#
        );
    }

    /// A sample on one side alone is a doubt, whichever side it is.
    #[test]
    fn a_sample_on_one_side_alone_is_a_doubt() {
        let whole = measured(&[1, 0, 2]);
        let range = Range {
            low: 0.0,
            high: 1.0,
        };
        let interval = Measurement {
            interval: Some(SampleInterval {
                daily_mean: range,
                daily_peak: range,
            }),
            ..measured(&[1, 0, 2])
        };
        let mut noted = measured(&[1, 0, 2]);
        noted.notes.push(Note::Sampled);
        for sampled in [&interval, &noted] {
            for (with, without) in [(sampled, &whole), (&whole, sampled)] {
                let found = of(with, without);
                assert_eq!(
                    found.cause.as_deref(),
                    Some("only a sample of the runs was measured")
                );
            }
        }
    }

    #[test]
    fn fewer_alerts_without_it_are_not_a_cut_read() {
        let found = of(&measured(&[1, 1, 1]), &measured(&[1, 0, 0]));
        assert_eq!(
            found.cause.as_deref(),
            Some("the rule raises more alerts with it than without it")
        );
    }

    /// An entry is turned off by its source and its name together.
    #[test]
    fn only_the_named_entries_of_exclusions_toml_are_turned_off() {
        let text = ["scanner", "backup"]
            .map(|name| {
                format!(
                    "[[exclusions]]\nname = \"{name}\"\nreason = \"r\"\nowner = \"soc\"\n\
                     expires = 2999-01-01\n[exclusions.conditions]\nflags = [\"x\"]\n\
                     [[exclusions.match.microsoft_defender]]\nfield = \"Image\"\nis = \"a\"\n"
                )
            })
            .concat();
        let file = opentide_schema::configuration::exclusions::read_layers([("e", &*text)]);
        assert_eq!(file.fault(), None);
        let enabled = |entries: &[Entry]| {
            turned_off_in_file(&file, entries)
                .entries
                .iter()
                .map(|one| (one.name.clone(), one.enabled))
                .collect::<Vec<_>>()
        };
        let workspace = |name: &str| Entry {
            source: "workspace".into(),
            ..entry(name)
        };
        assert_eq!(
            enabled(&[workspace("backup")]),
            [("scanner".to_owned(), true), ("backup".to_owned(), false)]
        );
        // A rule's own entry of the same name is another one.
        assert_eq!(
            enabled(&[entry("backup"), workspace("absent")]),
            [("scanner".to_owned(), true), ("backup".to_owned(), true)]
        );
    }

    #[test]
    fn the_applied_entries_are_those_compiled_into_the_rule() {
        let document = opentide_schema::node::load(
            "name: One\n\
             configurations:\n  sentinel:\n    exclusions:\n\
             \x20   - {name: live, reason: r, owner: soc, expires: 2999-01-01, match: [{field: Image, is: a1}]}\n\
             \x20   - {name: off, reason: r, owner: soc, enabled: false, match: [{field: Image, is: a2}]}\n\
             \x20   - {name: old, reason: r, owner: soc, expires: 2000-01-01, match: [{field: Image, is: a3}]}\n",
        )
        .unwrap();
        let rule = Rule::new(document.root_node().unwrap(), None);
        let found = applied(
            &rule,
            opentide_schema::platforms::PlatformId::Sentinel,
            "main",
            jiff::civil::date(2026, 12, 4),
            &WorkspaceExclusions::default(),
        );
        assert_eq!(
            found,
            [Entry {
                name: "live".into(),
                source: "rule".into(),
                owner: "soc".into(),
                expires: Some("2999-01-01".into()),
            }]
        );
    }
}
