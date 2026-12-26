//! Which budget applies (`specs/backtest.md`, Which budget applies): the
//! resolution of `[budget]`, `[[overrides]]` and `[[exceptions]]` for one rule
//! on one tenant, with each key's source.
//!
//! [`resolve`] is a pure function of its arguments: the configuration, the
//! rule's facts, and today's date, which is a parameter and never read from a
//! clock. The types it returns are in [`super::budget_types`].

use opentide_schema::configuration::backtest::{BacktestConfig, Budget, Conditions};
use opentide_schema::configuration::conditions;

use super::budget_types::{Key, ResolvedBudget, RuleFacts, Source};
use super::result::Note;

/// The budget of the rule `facts` describes, as `config` resolves it on
/// `today` (UTC): `[budget]`, then every matching override in file order, then
/// the rule's unexpired exception; `unmeasured` and `estimated_breach` that no
/// step set then follow `breach`, and `estimated_breach` is capped at it.
///
/// An exception that names the rule and the tenant but expires before `today`
/// does not apply and the result carries [`Note::ExceptionExpired`]; on its
/// `expires` day it still applies. When an exception that lists the tenant and
/// one for every tenant both cover the result, the one that lists the tenant
/// applies, and if it has expired the other does.
///
/// `without_exception` holds the budget the same rule would have with no
/// exception, when one applies.
pub fn resolve(
    config: &BacktestConfig,
    facts: &RuleFacts,
    today: jiff::civil::Date,
) -> ResolvedBudget {
    let mut budget = ResolvedBudget::bundled();
    // The bundled values are the starting point even for a configuration whose
    // `[budget]` does not set a key.
    apply(&mut budget, &config.budget, &Source::Budget);
    for at in matching_overrides(config, facts) {
        let entry = &config.overrides[at];
        apply(
            &mut budget,
            &entry.budget,
            &Source::Override(entry.name.clone()),
        );
    }
    let (exception, expired) = exception_for(config, facts, today);
    let Some(exception) = exception.map(|at| &config.exceptions[at]) else {
        finish(&mut budget);
        budget
            .notes
            .extend(expired.then_some(Note::ExceptionExpired));
        return budget;
    };
    let mut without = budget.clone();
    finish(&mut without);
    apply(
        &mut budget,
        &exception.budget,
        &Source::Exception(exception.name.clone()),
    );
    finish(&mut budget);
    budget.without_exception = Some(Box::new(without));
    budget
        .notes
        .extend(expired.then_some(Note::ExceptionExpired));
    budget
}

/// The result `facts` as the matcher reads an object: a rule with one block, on
/// one tenant.
// unproved(pending #5281)
fn object(facts: &RuleFacts) -> conditions::Object {
    let one = |value: &str| vec![conditions::text(value)];
    conditions::Object {
        blocks: vec![conditions::Block {
            platforms: one(facts.platform.as_str()),
            tenants: one(&facts.tenant),
            severity: one(&facts.severity),
            status: one(&facts.status),
            flags: facts
                .flags
                .iter()
                .map(|flag| conditions::text(flag))
                .collect(),
            uses: Vec::new(),
        }],
        ..conditions::Object::default()
    }
}

/// Whether `conditions` match the result `facts`: every key set must match,
/// and a key matches when any of its values does (`flags`: any one of them on
/// the block). The one matcher `lint.toml` reads too ([`conditions::applies`]).
pub fn matches(conditions: &Conditions, facts: &RuleFacts) -> bool {
    conditions::applies(&conditions.shared(), &object(facts), Some(0))
}

/// The positions in `config.overrides` of the entries whose conditions match
/// `facts`, in file order.
// unproved(pending #5281)
pub(crate) fn matching_overrides(config: &BacktestConfig, facts: &RuleFacts) -> Vec<usize> {
    let object = object(facts);
    config
        .overrides
        .iter()
        .enumerate()
        .filter(|(_, entry)| conditions::applies(&entry.conditions.shared(), &object, Some(0)))
        .map(|(at, _)| at)
        .collect()
}

/// The position in `config.exceptions` of the exception that applies to
/// `facts` on `today`, and whether an expired one covered the result. An
/// exception covers a result when it names its rule and lists its tenant (or
/// lists none).
pub(crate) fn exception_for(
    config: &BacktestConfig,
    facts: &RuleFacts,
    today: jiff::civil::Date,
) -> (Option<usize>, bool) {
    let mut expired = false;
    let mut live: Option<usize> = None;
    for (at, entry) in config.exceptions.iter().enumerate() {
        let covers = entry.rule == facts.uuid
            && entry
                .tenants
                .as_ref()
                .is_none_or(|tenants| tenants.contains(&facts.tenant));
        if !covers {
            continue;
        }
        if entry.expires < today {
            expired = true;
            continue;
        }
        // One that lists the tenant beats one for every tenant; of two alike
        // (an error `validate` reports) the first in the file applies.
        let better = live.is_none_or(|held| {
            config.exceptions[held].tenants.is_none() && entry.tenants.is_some()
        });
        if better {
            live = Some(at);
        }
    }
    (live, expired)
}

/// Sets each key `table` names, and records `source` for it.
fn apply(budget: &mut ResolvedBudget, table: &Budget, source: &Source) {
    if let Some(value) = table.daily_mean {
        budget.daily_mean = value;
        budget.from.insert(Key::DailyMean, source.clone());
    }
    if let Some(value) = table.daily_peak {
        budget.daily_peak = value;
        budget.from.insert(Key::DailyPeak, source.clone());
    }
    if let Some(value) = table.max_increase {
        budget.max_increase = Some(value);
        budget.from.insert(Key::MaxIncrease, source.clone());
    }
    if let Some(value) = table.breach {
        budget.breach = value;
        budget.from.insert(Key::Breach, source.clone());
    }
    if let Some(value) = table.unmeasured {
        budget.unmeasured = value;
        budget.from.insert(Key::Unmeasured, source.clone());
    }
    if let Some(value) = table.estimated_breach {
        budget.estimated_breach = value;
        budget.from.insert(Key::EstimatedBreach, source.clone());
    }
    if let Some(value) = table.grandfather {
        budget.grandfather = value;
        budget.from.insert(Key::Grandfather, source.clone());
    }
}

/// Step 4: `unmeasured` and `estimated_breach` that no step set follow the
/// resolved `breach`, and `estimated_breach` is lowered to it when above.
fn finish(budget: &mut ResolvedBudget) {
    if budget.from.get(&Key::Unmeasured) == Some(&Source::AsBreach) {
        budget.unmeasured = budget.breach;
    }
    if budget.from.get(&Key::EstimatedBreach) == Some(&Source::AsBreach) {
        budget.estimated_breach = budget.breach;
    }
    if budget.estimated_breach > budget.breach {
        budget.estimated_breach = budget.breach;
        budget.from.insert(Key::EstimatedBreach, Source::AsBreach);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use jiff::civil::{Date, date};
    use opentide_schema::configuration::backtest::{Budget, Exception, Level, Override};
    use opentide_schema::platforms::PlatformId;

    const RULE: &str = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40";
    const OTHER: &str = "5b8e1c70-3a64-4f0e-9d21-6c4a7e8b2f13";

    fn facts() -> RuleFacts {
        RuleFacts {
            severity: "High".into(),
            status: "PRODUCTION".into(),
            flags: vec!["noisy".into(), "new".into()],
            ..RuleFacts::new(RULE, PlatformId::Sentinel, "sentinel-prod")
        }
    }

    fn strings(values: &[&str]) -> Option<Vec<String>> {
        Some(values.iter().map(|value| (*value).to_owned()).collect())
    }

    fn overriding(name: &str, conditions: Conditions, mean: f64) -> Override {
        let mut entry = Override::new(name, conditions);
        entry.budget.daily_mean = Some(mean);
        entry
    }

    fn excepting(name: &str, rule: &str, tenants: Option<&[&str]>, expires: Date) -> Exception {
        let mut entry = Exception::new(name, rule, "why", "owner", expires);
        entry.tenants = tenants.and_then(strings);
        entry.budget.daily_mean = Some(60.0);
        entry.budget.daily_peak = Some(150);
        entry
    }

    fn config(overrides: Vec<Override>, exceptions: Vec<Exception>) -> BacktestConfig {
        BacktestConfig {
            overrides,
            exceptions,
            ..BacktestConfig::bundled()
        }
    }

    const TODAY: Date = date(2027, 1, 15);

    fn source(budget: &ResolvedBudget, key: Key) -> String {
        budget.from[&key].text()
    }

    // --- conditions: one one-sided input per key and per operator --------------------------

    fn matched(conditions: Conditions) -> bool {
        matches(&conditions, &facts())
    }

    #[test]
    fn a_condition_with_no_key_set_matches_nothing_in_particular_but_every_set_key_must_match() {
        assert!(matched(Conditions::default()));
    }

    #[test]
    fn platforms_match_when_any_listed_is_the_rules() {
        let on = |list: &[&str]| {
            matched(Conditions {
                platforms: strings(list),
                ..Conditions::default()
            })
        };
        assert!(on(&["splunk", "sentinel"]));
        assert!(!on(&["splunk", "elastic"]));
        assert!(!on(&[]));
    }

    #[test]
    fn tenants_match_when_any_listed_is_the_results() {
        let on = |list: &[&str]| {
            matched(Conditions {
                tenants: strings(list),
                ..Conditions::default()
            })
        };
        assert!(on(&["sentinel-dev", "sentinel-prod"]));
        assert!(!on(&["sentinel-dev"]));
    }

    #[test]
    fn severity_matches_in_exact_case_only() {
        let on = |list: &[&str]| {
            matched(Conditions {
                severity: strings(list),
                ..Conditions::default()
            })
        };
        assert!(on(&["Critical", "High"]));
        assert!(!on(&["high"]));
        assert!(!on(&["Low"]));
    }

    #[test]
    fn status_matches_the_blocks_own_status() {
        let on = |list: &[&str]| {
            matched(Conditions {
                status: strings(list),
                ..Conditions::default()
            })
        };
        assert!(on(&["DEVELOPMENT", "PRODUCTION"]));
        assert!(!on(&["DEVELOPMENT"]));
    }

    #[test]
    fn flags_match_when_the_block_has_any_one_of_them() {
        let on = |list: &[&str]| {
            matched(Conditions {
                flags: strings(list),
                ..Conditions::default()
            })
        };
        assert!(on(&["experimental", "new"]));
        assert!(!on(&["experimental"]));
        let mut bare = facts();
        bare.flags.clear();
        assert!(!matches(
            &Conditions {
                flags: strings(&["noisy"]),
                ..Conditions::default()
            },
            &bare
        ));
    }

    #[test]
    fn every_key_set_must_match_so_one_miss_in_either_position_fails_it() {
        let both = |platforms: &[&str], tenants: &[&str]| {
            matched(Conditions {
                platforms: strings(platforms),
                tenants: strings(tenants),
                ..Conditions::default()
            })
        };
        assert!(both(&["sentinel"], &["sentinel-prod"]));
        assert!(!both(&["sentinel"], &["sentinel-dev"]));
        assert!(!both(&["splunk"], &["sentinel-prod"]));
        assert!(!both(&["splunk"], &["sentinel-dev"]));
        let rest = |severity: &[&str], status: &[&str], flags: &[&str]| {
            matched(Conditions {
                severity: strings(severity),
                status: strings(status),
                flags: strings(flags),
                ..Conditions::default()
            })
        };
        assert!(rest(&["High"], &["PRODUCTION"], &["noisy"]));
        assert!(!rest(&["Low"], &["PRODUCTION"], &["noisy"]));
        assert!(!rest(&["High"], &["TESTING"], &["noisy"]));
        assert!(!rest(&["High"], &["PRODUCTION"], &["quiet"]));
    }

    // --- the steps --------------------------------------------------------------------------

    #[test]
    fn the_bundled_budget_alone_resolves_to_the_bundled_values() {
        let budget = resolve(&BacktestConfig::bundled(), &facts(), TODAY);
        assert_eq!(budget, ResolvedBudget::bundled());
    }

    #[test]
    fn a_budget_that_sets_every_key_names_itself_as_the_source_of_each() {
        let mut file = BacktestConfig::bundled();
        file.budget = Budget {
            daily_mean: Some(7.5),
            daily_peak: Some(31),
            max_increase: Some(1.5),
            breach: Some(Level::Error),
            unmeasured: Some(Level::Info),
            estimated_breach: Some(Level::Warning),
            grandfather: Some(false),
        };
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(
            (budget.daily_mean, budget.daily_peak, budget.max_increase),
            (7.5, 31, Some(1.5))
        );
        assert_eq!(
            (
                budget.breach,
                budget.unmeasured,
                budget.estimated_breach,
                budget.grandfather
            ),
            (Level::Error, Level::Info, Level::Warning, false)
        );
        for key in Key::ALL {
            assert_eq!(source(&budget, *key), "[budget]", "{key}");
        }
    }

    #[test]
    fn one_override_sets_only_the_keys_it_names() {
        let file = config(
            vec![overriding(
                "high",
                Conditions {
                    severity: strings(&["High"]),
                    ..Conditions::default()
                },
                2.0,
            )],
            vec![],
        );
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(budget.daily_mean, 2.0);
        assert_eq!(budget.daily_peak, 25);
        assert_eq!(source(&budget, Key::DailyMean), "override high");
        assert_eq!(source(&budget, Key::DailyPeak), "[budget]");
    }

    #[test]
    fn two_overrides_on_one_key_the_later_wins_and_on_two_keys_both_apply() {
        let high = Conditions {
            severity: strings(&["High"]),
            ..Conditions::default()
        };
        let mut second = overriding("second", high.clone(), 9.0);
        second.budget.max_increase = Some(3.0);
        let file = config(vec![overriding("first", high.clone(), 2.0), second], vec![]);
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(budget.daily_mean, 9.0);
        assert_eq!(source(&budget, Key::DailyMean), "override second");
        assert_eq!(budget.max_increase, Some(3.0));
        // Swapped, the other wins: file order is the only order.
        let mut swapped = file.clone();
        swapped.overrides.reverse();
        let budget = resolve(&swapped, &facts(), TODAY);
        assert_eq!(budget.daily_mean, 2.0);
        assert_eq!(source(&budget, Key::DailyMean), "override first");
    }

    #[test]
    fn an_override_that_does_not_match_changes_nothing() {
        let low = Conditions {
            severity: strings(&["Low"]),
            ..Conditions::default()
        };
        let file = config(vec![overriding("low", low, 1.0)], vec![]);
        assert_eq!(resolve(&file, &facts(), TODAY), ResolvedBudget::bundled());
    }

    #[test]
    fn an_override_that_sets_breach_alone_moves_the_keys_that_follow_it() {
        let mut entry = Override::new(
            "off",
            Conditions {
                severity: strings(&["High"]),
                ..Conditions::default()
            },
        );
        entry.budget.breach = Some(Level::Off);
        let budget = resolve(&config(vec![entry], vec![]), &facts(), TODAY);
        assert_eq!(
            (budget.breach, budget.unmeasured, budget.estimated_breach),
            (Level::Off, Level::Off, Level::Off)
        );
        assert_eq!(source(&budget, Key::Breach), "override off");
        assert_eq!(source(&budget, Key::Unmeasured), "as breach");
        assert_eq!(source(&budget, Key::EstimatedBreach), "as breach");
    }

    #[test]
    fn an_estimated_breach_above_breach_is_lowered_to_it_and_says_so() {
        let mut file = BacktestConfig::bundled();
        file.budget.breach = Some(Level::Info);
        file.budget.estimated_breach = Some(Level::Error);
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(budget.estimated_breach, Level::Info);
        assert_eq!(source(&budget, Key::EstimatedBreach), "as breach");
    }

    #[test]
    fn an_estimated_breach_at_or_below_breach_stays_and_keeps_its_source() {
        let mut file = BacktestConfig::bundled();
        file.budget.breach = Some(Level::Error);
        file.budget.estimated_breach = Some(Level::Error);
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(budget.estimated_breach, Level::Error);
        assert_eq!(source(&budget, Key::EstimatedBreach), "[budget]");
        file.budget.estimated_breach = Some(Level::Warning);
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(budget.estimated_breach, Level::Warning);
        assert_eq!(source(&budget, Key::EstimatedBreach), "[budget]");
    }

    #[test]
    fn unmeasured_set_by_an_override_does_not_follow_the_breach_the_exception_sets() {
        let mut entry = Override::new(
            "quiet",
            Conditions {
                severity: strings(&["High"]),
                ..Conditions::default()
            },
        );
        entry.budget.unmeasured = Some(Level::Info);
        let mut exception = excepting("DET-1", RULE, None, TODAY);
        exception.budget.breach = Some(Level::Error);
        let budget = resolve(&config(vec![entry], vec![exception]), &facts(), TODAY);
        assert_eq!(budget.breach, Level::Error);
        assert_eq!(budget.unmeasured, Level::Info);
        assert_eq!(source(&budget, Key::Unmeasured), "override quiet");
        assert_eq!(budget.estimated_breach, Level::Error);
        assert_eq!(source(&budget, Key::EstimatedBreach), "as breach");
    }

    // --- exceptions -------------------------------------------------------------------------

    #[test]
    fn an_exception_for_every_tenant_applies_to_each_and_keeps_the_budget_without_it() {
        let file = config(vec![], vec![excepting("DET-1", RULE, None, TODAY)]);
        for tenant in ["sentinel-prod", "sentinel-dev"] {
            let facts = RuleFacts {
                tenant: tenant.into(),
                ..facts()
            };
            let budget = resolve(&file, &facts, TODAY);
            assert_eq!(
                (budget.daily_mean, budget.daily_peak),
                (60.0, 150),
                "{tenant}"
            );
            assert_eq!(source(&budget, Key::DailyMean), "exception DET-1");
            assert_eq!(source(&budget, Key::DailyPeak), "exception DET-1");
            assert_eq!(source(&budget, Key::Breach), "[budget]");
            let without = budget.without_exception.unwrap();
            assert_eq!(*without, ResolvedBudget::bundled());
        }
    }

    #[test]
    fn an_exception_for_one_tenant_does_not_apply_on_another() {
        let file = config(
            vec![],
            vec![excepting("DET-1", RULE, Some(&["sentinel-dev"]), TODAY)],
        );
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(budget, ResolvedBudget::bundled());
        let dev = RuleFacts {
            tenant: "sentinel-dev".into(),
            ..facts()
        };
        assert_eq!(resolve(&file, &dev, TODAY).daily_mean, 60.0);
    }

    #[test]
    fn an_exception_for_another_rule_does_not_apply() {
        let file = config(vec![], vec![excepting("DET-1", OTHER, None, TODAY)]);
        assert_eq!(resolve(&file, &facts(), TODAY), ResolvedBudget::bundled());
    }

    #[test]
    fn an_exception_lands_after_the_overrides_and_beats_them() {
        let high = Conditions {
            severity: strings(&["High"]),
            ..Conditions::default()
        };
        let file = config(
            vec![overriding("high", high, 3.0)],
            vec![excepting("DET-1", RULE, None, TODAY)],
        );
        let budget = resolve(&file, &facts(), TODAY);
        assert_eq!(budget.daily_mean, 60.0);
        let without = budget.without_exception.unwrap();
        assert_eq!(without.daily_mean, 3.0);
        assert_eq!(without.from[&Key::DailyMean].text(), "override high");
        assert_eq!(without.without_exception, None);
    }

    #[test]
    fn the_day_before_expires_and_the_day_it_names_apply_and_the_day_after_does_not() {
        let file = config(
            vec![],
            vec![excepting("DET-1", RULE, None, date(2027, 1, 15))],
        );
        let on = |today: Date| resolve(&file, &facts(), today);
        let before = on(date(2027, 1, 14));
        assert_eq!((before.daily_mean, before.notes.clone()), (60.0, vec![]));
        let last = on(date(2027, 1, 15));
        assert_eq!((last.daily_mean, last.notes.clone()), (60.0, vec![]));
        let after = on(date(2027, 1, 16));
        assert_eq!(after.daily_mean, 5.0);
        assert_eq!(after.notes, vec![Note::ExceptionExpired]);
        assert_eq!(after.without_exception, None);
        assert_eq!(source(&after, Key::DailyMean), "[budget]");
    }

    #[test]
    fn an_expired_exception_for_another_tenant_leaves_no_note() {
        let file = config(
            vec![],
            vec![excepting(
                "DET-1",
                RULE,
                Some(&["sentinel-dev"]),
                date(2020, 1, 1),
            )],
        );
        assert_eq!(resolve(&file, &facts(), TODAY).notes, vec![]);
        let other = config(
            vec![],
            vec![excepting("DET-2", OTHER, None, date(2020, 1, 1))],
        );
        assert_eq!(resolve(&other, &facts(), TODAY).notes, vec![]);
    }

    #[test]
    fn two_expired_exceptions_leave_one_note() {
        let file = config(
            vec![],
            vec![
                excepting("A", RULE, None, date(2020, 1, 1)),
                excepting("B", RULE, Some(&["sentinel-prod"]), date(2020, 1, 1)),
            ],
        );
        assert_eq!(
            resolve(&file, &facts(), TODAY).notes,
            vec![Note::ExceptionExpired]
        );
    }

    #[test]
    fn an_exception_that_lists_the_tenant_beats_one_for_every_tenant_whichever_comes_first() {
        let all = excepting("ALL", RULE, None, TODAY);
        let mut one = excepting("ONE", RULE, Some(&["sentinel-prod"]), TODAY);
        one.budget.daily_mean = Some(80.0);
        for exceptions in [
            vec![all.clone(), one.clone()],
            vec![one.clone(), all.clone()],
        ] {
            let budget = resolve(&config(vec![], exceptions), &facts(), TODAY);
            assert_eq!(budget.daily_mean, 80.0);
            assert_eq!(source(&budget, Key::DailyMean), "exception ONE");
        }
    }

    #[test]
    fn an_expired_listing_exception_gives_way_to_the_live_one_and_the_result_still_notes_it() {
        let all = excepting("ALL", RULE, None, TODAY);
        let one = excepting("ONE", RULE, Some(&["sentinel-prod"]), date(2020, 1, 1));
        let budget = resolve(&config(vec![], vec![all, one]), &facts(), TODAY);
        assert_eq!(source(&budget, Key::DailyMean), "exception ALL");
        assert_eq!(budget.notes, vec![Note::ExceptionExpired]);
    }

    #[test]
    fn of_two_exceptions_alike_the_first_in_the_file_applies() {
        let mut second = excepting("SECOND", RULE, None, TODAY);
        second.budget.daily_mean = Some(90.0);
        let file = config(vec![], vec![excepting("FIRST", RULE, None, TODAY), second]);
        assert_eq!(
            source(&resolve(&file, &facts(), TODAY), Key::DailyMean),
            "exception FIRST"
        );
    }

    #[test]
    fn an_exception_that_turns_breach_off_still_resolves_every_key() {
        let mut exception = excepting("DET-1", RULE, None, TODAY);
        exception.budget.breach = Some(Level::Off);
        let budget = resolve(&config(vec![], vec![exception]), &facts(), TODAY);
        assert_eq!(budget.breach, Level::Off);
        assert_eq!((budget.daily_mean, budget.daily_peak), (60.0, 150));
        assert_eq!(budget.unmeasured, Level::Off);
        assert_eq!(budget.without_exception.unwrap().breach, Level::Warning);
    }
}
