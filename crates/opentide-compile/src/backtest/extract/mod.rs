//! A rule block's schedule and alert model, extracted offline and without a
//! tenant (`specs/backtest.md`, Schedules and runs; The alert model).
//!
//! One file per platform (`extract/<platform>.rs`), each with the same
//! `extract(block, tenant_setup)` that [`extract`] dispatches to: issues 04a to
//! 04c replace the body of their own files and touch no other. Harfanglab,
//! Sysdig and Bitdefender have no backtest, and answer
//! [`Unsupported::Platform`] for good. What no backtest replays on a platform
//! that has one (a rule's kind) is [`unsupported`]'s, checked before dispatch.

use std::time::Duration;

use opentide_schema::platforms::PlatformId;

use super::NotModelled;
use super::alert_model::AlertModel;
use super::schedule::Schedule;
use crate::Json;

mod bitdefender;
mod carbon_black;
mod crowdstrike;
mod datadog;
mod elastic;
mod exabeam;
mod google_secops;
mod graylog;
mod harfanglab;
mod microsoft_defender;
mod sentinel;
mod sentinel_one;
mod splunk;
mod sysdig;
pub mod unsupported;

/// What a block says about when its rule runs and what it raises.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Extracted {
    /// When the rule runs and what each run reads.
    pub schedule: Schedule,
    /// How one run's results become alerts.
    pub model: AlertModel,
    /// How long the platform keeps the data the rule reads, where the block
    /// states or implies it; `None` when it does not.
    pub retention: Option<Duration>,
    /// A sentence for `--plan` about where the rule's source is named in the
    /// block (the table, index or stream), where it can be said.
    pub source_note: Option<String>,
    /// Behaviours the model leaves off because no vendor source confirms them
    /// (`specs/backtest.md`, Platforms, **(unverified)**), one sentence each;
    /// `--plan` prints them. Empty when there are none.
    pub unverified: Vec<String>,
    /// The reason this rule's alerts are reported beside the budget, not
    /// counted (`specs/backtest.md`, What counts as an alert); `None` for a
    /// rule that counts. Per-alert exclusions stay in the simulator.
    pub not_counted: Option<String>,
    /// Query text in the rule's own language, appended to the replayed search
    /// by the planner (#3644). Splunk's `trigger.custom_condition` is the one
    /// user today; `None` for a rule that has none.
    pub append_search: Option<String>,
}

/// Why a block has no schedule and alert model to extract.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum Unsupported {
    /// The function that extracts it is not filled in yet.
    #[error(transparent)]
    NotModelled(#[from] NotModelled),
    /// The platform has no backtest (HarfangLab, Sysdig, Bitdefender), or the
    /// plugin platform has none: its rules are `unsupported`.
    #[error("{0} has no backtest")]
    Platform(PlatformId),
    /// A rule type with no backtest on a platform that has one (Splunk
    /// finding-based detections, Datadog `from: signals` and `third_party`):
    /// `unsupported`. The text says which.
    #[error("{0}")]
    Kind(String),
}

/// The schedule and alert model of `block`, a rule's `platform` block as
/// `modifiers::rule_for_tenant` returns it for a tenant, with that tenant's
/// `setup` (`tenant_setup`).
pub fn extract(
    platform: PlatformId,
    block: &Json,
    tenant_setup: &Json,
) -> Result<Extracted, Unsupported> {
    // What no backtest replays is decided in one place, before any platform's
    // file reads the block.
    if let Some(reason) = unsupported::kind(platform, block) {
        return Err(reason);
    }
    match platform {
        PlatformId::Bitdefender => bitdefender::extract(block, tenant_setup),
        PlatformId::CarbonBlackCloud => carbon_black::extract(block, tenant_setup),
        PlatformId::Crowdstrike => crowdstrike::extract(block, tenant_setup),
        PlatformId::Datadog => datadog::extract(block, tenant_setup),
        PlatformId::Elastic => elastic::extract(block, tenant_setup),
        PlatformId::Exabeam => exabeam::extract(block, tenant_setup),
        PlatformId::GoogleSecops => google_secops::extract(block, tenant_setup),
        PlatformId::Graylog => graylog::extract(block, tenant_setup),
        PlatformId::Harfanglab => harfanglab::extract(block, tenant_setup),
        PlatformId::MicrosoftDefender => microsoft_defender::extract(block, tenant_setup),
        PlatformId::Sentinel => sentinel::extract(block, tenant_setup),
        PlatformId::SentinelOne => sentinel_one::extract(block, tenant_setup),
        PlatformId::Splunk => splunk::extract(block, tenant_setup),
        PlatformId::Sysdig => sysdig::extract(block, tenant_setup),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each platform's file answers for itself: the four that 04b has not
    /// filled in say which function; the three that have no backtest are
    /// unsupported. (Sentinel, Defender, Splunk and Elastic are filled in by
    /// 04a, Datadog, SentinelOne and Carbon Black by 04c, and tested in their
    /// own files and `tests/backtest_extract_{a,c}.rs`.)
    #[test]
    fn each_platform_dispatches_to_its_own_file() {
        let not_modelled = [
            (PlatformId::Crowdstrike, "extract::crowdstrike"),
            (PlatformId::Graylog, "extract::graylog"),
            (PlatformId::Exabeam, "extract::exabeam"),
            (PlatformId::GoogleSecops, "extract::google_secops"),
        ];
        for (platform, what) in not_modelled {
            assert_eq!(
                extract(platform, &Json::Null, &Json::Null),
                Err(Unsupported::NotModelled(NotModelled::new(what))),
                "{platform}"
            );
        }
        for platform in [
            PlatformId::Harfanglab,
            PlatformId::Sysdig,
            PlatformId::Bitdefender,
        ] {
            assert_eq!(
                extract(platform, &Json::Null, &Json::Null),
                Err(Unsupported::Platform(platform)),
                "{platform}"
            );
        }
        // The three of 04c answer for their own block: an empty one is missing
        // what each needs, which is not "not modelled".
        for platform in [
            PlatformId::Datadog,
            PlatformId::SentinelOne,
            PlatformId::CarbonBlackCloud,
        ] {
            assert!(
                !matches!(
                    extract(platform, &Json::Null, &Json::Null),
                    Err(Unsupported::NotModelled(_))
                ),
                "{platform}"
            );
        }
        assert_eq!(not_modelled.len() + 3 + 3 + 4, PlatformId::ALL.len());
    }

    /// What `--plan` and the platforms table read is the registry: a platform
    /// has no backtest to extract exactly when its row says `Unsupported`.
    #[test]
    fn the_unsupported_platforms_are_the_registrys() {
        use opentide_schema::platforms::{BacktestSupport, PLATFORMS};
        for (id, row) in PlatformId::ALL.into_iter().zip(PLATFORMS) {
            let unsupported = matches!(
                extract(id, &Json::Null, &Json::Null),
                Err(Unsupported::Platform(_))
            );
            assert_eq!(
                unsupported,
                row.backtest == BacktestSupport::Unsupported,
                "{id}"
            );
        }
    }

    #[test]
    fn the_errors_say_what_is_missing() {
        assert_eq!(
            Unsupported::Platform(PlatformId::Sysdig).to_string(),
            "sysdig has no backtest"
        );
        assert_eq!(
            Unsupported::Kind("Splunk finding-based detections are out of scope".into())
                .to_string(),
            "Splunk finding-based detections are out of scope"
        );
        assert_eq!(
            Unsupported::from(NotModelled::new("extract::splunk")).to_string(),
            "extract::splunk is not modelled yet (backtest epic #3632)"
        );
    }
}
