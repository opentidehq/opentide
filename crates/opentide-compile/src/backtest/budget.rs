//! Which budget applies (`specs/backtest.md`, Which budget applies): the
//! resolution of `[budget]`, `[[overrides]]` and `[[exceptions]]` for one rule
//! on one tenant, with each key's source.
//!
//! [`resolve`] is issue 02's. The types it returns are in
//! [`super::budget_types`].

use opentide_schema::configuration::backtest::BacktestConfig;

use super::NotModelled;
use super::budget_types::{ResolvedBudget, RuleFacts};

/// The budget of the rule `facts` describes, as `config` resolves it on
/// `today` (UTC): `[budget]`, then every matching override in file order, then
/// the rule's unexpired exception. `today` is a parameter, never read from a
/// clock.
///
/// Not modelled yet: issue 02 fills it.
pub fn resolve(
    config: &BacktestConfig,
    facts: &RuleFacts,
    today: jiff::civil::Date,
) -> Result<ResolvedBudget, NotModelled> {
    let _ = (config, facts, today);
    Err(NotModelled::new("budget::resolve"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_schema::platforms::PlatformId;

    #[test]
    fn resolution_is_not_modelled_yet() {
        let facts = RuleFacts::new(
            "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40",
            PlatformId::Sentinel,
            "sentinel-prod",
        );
        assert_eq!(
            resolve(
                &BacktestConfig::bundled(),
                &facts,
                jiff::civil::date(2026, 12, 13)
            ),
            Err(NotModelled::new("budget::resolve"))
        );
    }
}
