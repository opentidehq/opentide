//! A rule block's schedule and alert model, extracted offline and without a
//! tenant (`specs/backtest.md`, Schedules and runs; The alert model).
//!
//! One file per platform (`extract/<platform>.rs`), each with the same
//! `extract(block, tenant_setup)` that [`extract`] dispatches to (Splunk's also
//! takes the rule's UUID): issues 04a to
//! 04c replace the body of their own files and touch no other. Harfanglab,
//! Sysdig and Bitdefender have no backtest, and answer
//! [`Unsupported::Platform`] for good. What no backtest replays on a platform
//! that has one (a rule's kind) is [`unsupported`]'s, checked before dispatch.

use std::time::Duration;

use opentide_schema::platforms::PlatformId;
use vstd::prelude::*;

use super::NotModelled;
use super::alert_model::AlertModel;
pub use super::level::Level;
use super::schedule::Clock;
use super::schedule::Schedule;
use crate::Json;
use opentide_lower::alert::{Alert, Schedule as Timing, Setting, Unit as Of, When};
use opentide_lower::form::Unknown;

mod bitdefender;
mod carbon_black;
mod crowdstrike;
mod datadog;
mod elastic;
pub use elastic::{DATA_VIEW_SCOPE_PREFIX, DEFAULT_MAX_ALERTS as ELASTIC_MAX_ALERTS};
mod exabeam;
mod google_secops;
mod graylog;
mod harfanglab;
mod microsoft_defender;
mod sentinel;
mod sentinel_one;
mod shown;
mod splunk;
mod sysdig;
pub mod meaning;
pub mod unsupported;

/// What a block says about when its rule runs and what it raises.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
    /// Where the block says the rule reads, exactly as deploy sends it, and
    /// empty when the block names none (the tenant's default applies, as in
    /// deploy): Elastic's `index` patterns, Graylog's `streams` aliases. The
    /// planner copies it to each request's `scope`. Every other platform names
    /// its sources in the query text, so its `scope` is empty and its
    /// backtester ignores a request's. Fill it only for a platform whose
    /// backtester counts a scope (`Backtester::counts_scope_source`, now Elastic
    /// and Graylog): the planner prefers a block's scope to the query's source
    /// for the data-presence count, and a backtester that reads none is not sent
    /// that count, so its presence would read unknown.
    pub scope: Vec<String>,
    /// Whether the rule reads the tenant's default sources: it names no
    /// `scope` and its platform falls back on the tenant's setting (a Graylog
    /// rule with no `streams` reads the tenant's default streams; an Elastic
    /// KQL, EQL or Lucene rule with no `index` reads the tenant's `index`
    /// list; an ES|QL rule names its sources in its `FROM`). Distinct from "no
    /// scope known": the data-presence count over that default is a real
    /// count, where a rule that does not read one has none. Set it only for a
    /// platform whose backtester counts the default
    /// (`Backtester::counts_scope_source`).
    pub reads_tenant_default: bool,
}

/// A block, read once: what its module says, and what a backtest replays.
#[verus_verify]
#[derive(Clone)]
pub struct Read {
    /// The rule's alert level.
    pub level: Level,
    /// The backtest's view of it, with what only a backtest asks for.
    pub extracted: Extracted,
}

/// That a vendor does not say how a suppression takes an alert without a value in
/// one of the fields it is grouped by.
fn no_key(platform: &str, vendor: &str) -> Unknown {
    Unknown::new(
        &format!("{platform}::suppression_missing_key"),
        &format!(
            "{vendor} does not say whether alerts without a value in a suppression's fields are \
             suppressed together."
        ),
    )
}

/// Why a block has no schedule and alert model to extract.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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

// Why a part is not filled in, opaque to the proofs: no platform's file that is
// proved gives one. Ghost only, erased from a normal build.
#[cfg(verus_keep_ghost)]
verus! {

/// [`NotModelled`].
#[verifier::external_type_specification]
#[verifier::external_body]
#[expect(dead_code, reason = "the proxy only names the type to the verifier")]
pub struct ExNotModelled(NotModelled);

} // verus!

/// A schedule with nothing but when it runs and how far back a run reads.
/// `opentide_lower`'s constructor is not one that a proof can call.
#[verus_spec(r =>
    ensures
        r.when == when,
        r.lookback == lookback,
        r.delay is None,
        r.snap is None,
        r.edges is None,
        r.reruns@.len() == 0,
        r.begins is None,
        r.ends is None,
)]
fn plain_schedule(when: When, lookback: Option<Setting<Duration>>) -> Timing {
    Timing {
        when,
        lookback,
        delay: None,
        snap: None,
        edges: None,
        reruns: Vec::new(),
        begins: None,
        ends: None,
    }
}

/// An alert level with nothing but its schedule and what one alert is of, as
/// [`plain_schedule`].
#[verus_spec(r =>
    ensures
        r.schedule == schedule,
        r.unit == unit,
        r.active@.len() == 0,
        r.trigger is None,
        r.cap is None,
        r.dedup is None,
        r.consumes is None,
        r.suppression is None,
        r.guardrails@.len() == 0,
        r.payload@.len() == 0,
)]
fn plain_alert(schedule: Timing, unit: Of) -> Alert {
    Alert {
        schedule,
        active: Vec::new(),
        unit,
        trigger: None,
        cap: None,
        dedup: None,
        consumes: None,
        suppression: None,
        guardrails: Vec::new(),
        payload: Vec::new(),
    }
}

/// The longest span, in seconds, a block's duration may name: the longest
/// Graylog accepts (`MAX_DURATION_SECONDS`, whose milliseconds fit an `i64`),
/// which is far past any vendor's own maximum. Past it deploy refuses the rule,
/// and a run time less than it could not be subtracted from a timestamp.
pub(super) const MAX_SPAN_SECONDS: u128 =
    opentide_schema::objects::platform::graylog::MAX_DURATION_SECONDS;

/// `seconds` as a span, or `None` past [`MAX_SPAN_SECONDS`].
pub(super) fn bounded(seconds: u128) -> Option<Duration> {
    if seconds > MAX_SPAN_SECONDS {
        return None;
    }
    u64::try_from(seconds).ok().map(Duration::from_secs)
}

/// The schedule and alert model of a rule: [`read`] without its alert level.
///
/// # Errors
///
/// [`Unsupported`], as [`read`] says.
pub fn extract(
    platform: PlatformId,
    rule_uuid: &str,
    block: &Json,
    tenant_setup: &Json,
) -> Result<Extracted, Unsupported> {
    read(platform, rule_uuid, block, tenant_setup).map(|read| read.extracted)
}

/// The alert level of `block`, with its schedule and alert model: the `platform`
/// block of the rule `rule_uuid` as `modifiers::rule_for_tenant` returns it for a tenant, with
/// that tenant's `setup` (`tenant_setup`). The UUID is the deployed rule's:
/// Splunk's deploy draws a frequency's minute and hour from it.
pub fn read(
    platform: PlatformId,
    rule_uuid: &str,
    block: &Json,
    tenant_setup: &Json,
) -> Result<Read, Unsupported> {
    // What no backtest replays is decided in one place, before any platform's
    // file reads the block.
    if let Some(reason) = unsupported::kind(platform, block) {
        return Err(reason);
    }
    match platform {
        PlatformId::Bitdefender => bitdefender::read(block, tenant_setup),
        PlatformId::CarbonBlackCloud => carbon_black::read(block, tenant_setup),
        PlatformId::Crowdstrike => crowdstrike::read(block, tenant_setup),
        PlatformId::Datadog => datadog::read(block, tenant_setup),
        PlatformId::Elastic => elastic::read(block, tenant_setup),
        PlatformId::Exabeam => exabeam::read(block, tenant_setup),
        PlatformId::GoogleSecops => google_secops::read(block, tenant_setup),
        PlatformId::Graylog => graylog::read(block, tenant_setup),
        PlatformId::Harfanglab => harfanglab::read(block, tenant_setup),
        PlatformId::MicrosoftDefender => microsoft_defender::read(block, tenant_setup),
        PlatformId::Sentinel => sentinel::read(block, tenant_setup),
        PlatformId::SentinelOne => sentinel_one::read(block, tenant_setup),
        PlatformId::Splunk => splunk::read(rule_uuid, block, tenant_setup),
        PlatformId::Sysdig => sysdig::read(block, tenant_setup),
    }
}

/// The alert level of `block`, as [`read`] takes one: of a rule with no backtest
/// too, where the MIR has its query.
///
/// # Errors
///
/// [`Unsupported`]: as [`read`] says, and [`Unsupported::Kind`] for a rule in
/// YARA, whose query reads a file and no events (RFC 0045 leaves it out).
#[verus_spec(r =>
    ensures
        r matches Ok(level) ==> meaning::says(platform, *block, level),
        r is Err ==> meaning::refused(platform, *block),
)]
pub fn level(
    platform: PlatformId,
    rule_uuid: &str,
    block: &Json,
    tenant_setup: &Json,
) -> Result<Level, Unsupported> {
    let mut level = match platform {
        PlatformId::Bitdefender => return Err(outside()),
        PlatformId::Harfanglab => return harfanglab::level(block),
        PlatformId::Sysdig => sysdig::level(),
        _ => {
            // As in `read`: what no backtest replays is decided before a
            // platform's file reads the block.
            if let Some(reason) = unsupported::kind(platform, block) {
                return Err(reason);
            }
            match platform {
                PlatformId::Sentinel => sentinel::level(block, tenant_setup)?,
                PlatformId::CarbonBlackCloud => carbon_black::level(),
                _ => not_proved_yet(platform, rule_uuid, block, tenant_setup)?,
            }
        }
    };
    level.alert.payload = shown::payload(platform, block, &level.alert.unit);
    Ok(level)
}

/// The alert level of a platform that is not proved yet, as [`read`] gives it.
// proved next, #5252
#[verus_verify(external_body)]
fn not_proved_yet(
    platform: PlatformId,
    rule_uuid: &str,
    block: &Json,
    tenant_setup: &Json,
) -> Result<Level, Unsupported> {
    read(platform, rule_uuid, block, tenant_setup).map(|read| read.level)
}

/// Why a YARA rule has no alert level.
#[verus_verify]
fn outside() -> Unsupported {
    Unsupported::Kind("a YARA rule reads a file and not events, so it has no module".to_owned())
}

/// A rule that an agent holds each event to, and that raises an alert for each it
/// matches.
#[verus_spec(level =>
    ensures
        meaning::each_event(level),
        level.alert.dedup is None,
        level.missing@.len() == 0,
)]
fn on_the_agent() -> Level {
    Level::new(
        plain_alert(plain_schedule(When::Stream, None), Of::Event),
        Clock::Event,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each platform's file answers for itself: the three that have no backtest
    /// are unsupported; the other eleven are filled in, so an empty block is
    /// missing what each needs, which is not "not modelled". (Tested in their
    /// own files and `tests/backtest_extract_{a,b,c}.rs`.)
    #[test]
    fn each_platform_dispatches_to_its_own_file() {
        let without = [
            PlatformId::Harfanglab,
            PlatformId::Sysdig,
            PlatformId::Bitdefender,
        ];
        for platform in without {
            assert_eq!(
                extract(platform, "", &Json::Null, &Json::Null),
                Err(Unsupported::Platform(platform)),
                "{platform}"
            );
        }
        let mut filled = 0;
        for platform in PlatformId::ALL {
            if without.contains(&platform) {
                continue;
            }
            assert!(
                !matches!(
                    extract(platform, "", &Json::Null, &Json::Null),
                    Err(Unsupported::NotModelled(_))
                ),
                "{platform}"
            );
            filled += 1;
        }
        assert_eq!(filled + without.len(), PlatformId::ALL.len());
        assert_eq!(filled, 11);
    }

    /// What `--plan` and the platforms table read is the registry: a platform
    /// has no backtest to extract exactly when its row says `Unsupported`.
    #[test]
    fn the_unsupported_platforms_are_the_registrys() {
        use opentide_schema::platforms::{BacktestSupport, PLATFORMS};
        for (id, row) in PlatformId::ALL.into_iter().zip(PLATFORMS) {
            let unsupported = matches!(
                extract(id, "", &Json::Null, &Json::Null),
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
