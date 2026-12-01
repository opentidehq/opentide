//! A Microsoft Defender block's `schedule` against the Defender XDR data its
//! query reads (#1890).
//!
//! Microsoft's custom detection docs
//! (<https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules>,
//! "Rule frequency" and "Lookback", read 2026-11-30) say a rule runs every 24
//! hours, 12 hours, 3 hours or hour, or continuously (NRT); that a custom
//! frequency "is available if the rule is based only on data that is
//! ingested to Microsoft Sentinel"; and that "if your custom detections
//! include Defender XDR data, a fixed lookback period is applied depending on
//! the rule frequency": 30 days for 24 hours, 48 hours for 12, 12 hours for
//! three, four hours for hourly ([`FREQUENCIES`]). Only a rule on Microsoft
//! Sentinel data sets its own lookback.
//!
//! A query that reads a Defender XDR table includes Defender XDR data: the
//! tables are the ones the parsed query reads ([`opentide_kql::shape`]), so
//! a `let DeviceEvents = ...` alias, a column named `DeviceInfo` and a word in
//! a comment or a string are not tables. `IdentityInfo` is left out of
//! [`DEFENDER_XDR_TABLES`]' reading: Microsoft Sentinel has a table of that
//! name too, so a query that reads it may be on Sentinel data only. Then
//! `microsoft_defender_xdr_schedule` (a warning) is reported on
//! `schedule.frequency` when it is none of those, and on `schedule.lookback`
//! when it is not the one Defender applies. A query that names no such table
//! may be on Sentinel data only, whose frequency and lookback are free, so
//! nothing is judged. Whether Graph refuses or ignores a lookback or a
//! frequency Defender does not take is not documented, so it is a warning,
//! which `opentide lint` and the editor report.
//!
//! `1D` is read as 24 hours, which it is; whether Graph takes `P1D` as it
//! takes `PT24H` is for the tenant test.

use opentide_core::node::Node;
use opentide_core::{Diagnostic, codes};
use opentide_schema::objects::platform::microsoft_defender::Duration;
use opentide_schema::objects::platform::microsoft_defender::required_columns::DEFENDER_XDR_TABLES;

use crate::tide::InjectedQuery;

/// The frequencies Defender runs a rule on Defender XDR data at, in hours,
/// each with the lookback it applies, in hours.
pub(crate) const FREQUENCIES: [(u64, u64); 4] = [(1, 4), (3, 12), (12, 48), (24, 30 * 24)];

/// Whether the query `text` reads a Defender XDR table, as its parse says.
/// An unparseable query reads none.
fn reads_defender_xdr(text: &str) -> bool {
    opentide_kql::shape::shape(text).is_some_and(|shape| {
        shape.tables.iter().any(|(table, _)| {
            table != "IdentityInfo" && DEFENDER_XDR_TABLES.iter().any(|(xdr, _)| xdr == table)
        })
    })
}

/// The block's `schedule.<field>` as written.
fn written<'n>(block: &'n Node, field: &str) -> Option<&'n str> {
    block
        .get("schedule")
        .and_then(|schedule| schedule.get(field))
        .and_then(|value| value.value.as_str())
}

/// The `microsoft_defender_xdr_schedule` findings of the Defender block
/// `block` whose query is `query`, in the file `source`; none when the query
/// names no Defender XDR table.
pub(crate) fn schedule_findings(
    source: &str,
    block: &Node,
    query: &InjectedQuery,
) -> Vec<Diagnostic> {
    if !reads_defender_xdr(&query.inner) {
        return Vec::new();
    }
    let Some((text, frequency)) = written(block, "frequency")
        .and_then(|text| Duration::parse(text).map(|duration| (text, duration)))
    else {
        return Vec::new();
    };
    let at = |field: &str| {
        let path = ["configurations", "microsoft_defender", "schedule", field];
        (
            crate::tide::elastic::path_range(source, &path),
            path.map(str::to_owned).to_vec(),
        )
    };
    let hours = frequency.hours().unwrap_or(u64::MAX);
    let fixed = FREQUENCIES.iter().find(|(every, _)| *every == hours);
    if frequency != Duration::NearRealTime && fixed.is_none() {
        let (range, path) = at("frequency");
        return vec![
            Diagnostic::warning(
                codes::MICROSOFT_DEFENDER_XDR_SCHEDULE,
                format!(
                    "frequency {text} is not one Defender runs a rule on Defender XDR data at: \
                     NRT, 1H, 3H, 12H or 24H (a custom frequency is for rules on Microsoft \
                     Sentinel data only)"
                ),
                range,
            )
            .with_field_path(path),
        ];
    }
    let Some((_, applied)) = fixed else {
        return Vec::new();
    };
    let Some((text, lookback)) = written(block, "lookback")
        .and_then(|text| Duration::parse(text).map(|duration| (text, duration)))
    else {
        return Vec::new();
    };
    if lookback.hours() == Some(*applied) {
        return Vec::new();
    }
    let (range, path) = at("lookback");
    vec![
        Diagnostic::warning(
            codes::MICROSOFT_DEFENDER_XDR_SCHEDULE,
            format!(
                "lookback {text} is not the {applied}H Defender applies to a rule that runs \
                 every {hours}H on Defender XDR data: only a rule on Microsoft Sentinel data \
                 sets its own lookback, so leave it out or write {applied}H"
            ),
            range,
        )
        .with_field_path(path),
    ]
}

#[cfg(test)]
mod tests {
    use crate::tide::analyze_queries;

    /// The `microsoft_defender_xdr_schedule` findings of a Defender rule
    /// with `schedule` (lines under `schedule:`) and `query`, as
    /// `(field, line text)`.
    fn found(schedule: &str, query: &str) -> Vec<(String, String)> {
        let source = format!(
            "name: R\nconfigurations:\n  microsoft_defender:\n    status: STAGING\n    \
             schedule:\n{schedule}    query: {query}\n"
        );
        analyze_queries(&source, &[])
            .into_iter()
            .flat_map(|q| q.diagnostics)
            .filter(|d| d.code == "microsoft_defender_xdr_schedule")
            .map(|d| {
                let line = source.lines().nth(d.range.start.line as usize).unwrap();
                (
                    d.field_path.unwrap().last().unwrap().clone(),
                    line.trim().to_owned(),
                )
            })
            .collect()
    }

    const XDR: &str = "DeviceProcessEvents | take 1";

    #[test]
    fn the_documented_frequencies_and_lookbacks_earn_nothing() {
        for (frequency, lookback) in [
            ("1H", "4H"),
            ("3H", "12H"),
            ("12H", "48H"),
            ("24H", "720H"),
            ("1D", "720H"),
        ] {
            let schedule = format!("      frequency: {frequency}\n      lookback: {lookback}\n");
            assert_eq!(found(&schedule, XDR), [], "{frequency} {lookback}");
        }
        // No lookback: Defender applies its own. NRT sets none.
        assert_eq!(found("      frequency: 12H\n", XDR), []);
        assert_eq!(found("      frequency: NRT\n", XDR), []);
    }

    #[test]
    fn a_rule_that_may_run_on_sentinel_data_only_is_not_judged() {
        // The query names no Defender XDR table.
        let schedule = "      frequency: 6H\n      lookback: 7D\n";
        assert_eq!(found(schedule, "SigninLogs | take 1"), []);
        assert_eq!(found(schedule, "let x = 1; print x"), []);
    }

    #[test]
    fn a_word_that_is_not_a_table_the_query_reads_is_not_one() {
        let schedule = "      frequency: 6H\n      lookback: 7D\n";
        // A `let` alias of an XDR table's name over a Sentinel table.
        assert_eq!(
            found(
                schedule,
                "'let DeviceEvents = SigninLogs; DeviceEvents | take 1'"
            ),
            []
        );
        // Columns named like XDR tables, and the Observation* columns.
        assert_eq!(
            found(
                schedule,
                "'SigninLogs | where DeviceInfo == \"x\" or ObservationTime > ago(1d) | project ObservationCount'"
            ),
            []
        );
        // A comment and a string.
        assert_eq!(
            found(
                schedule,
                "'SigninLogs | where Note == \"DeviceEvents\" // DeviceInfo'"
            ),
            []
        );
        // A table Sentinel has as well as Defender.
        assert_eq!(found(schedule, "IdentityInfo | take 1"), []);
        // A frequency or lookback the schema refuses is its finding.
        assert_eq!(found("      frequency: 1h\n", XDR), []);
        assert_eq!(
            found("      frequency: 1H\n      lookback: soon\n", XDR),
            []
        );
    }

    #[test]
    fn a_frequency_defender_does_not_run_xdr_data_at_is_reported_once() {
        let schedule = "      frequency: 6H\n      lookback: 7D\n";
        assert_eq!(
            found(schedule, XDR),
            [("frequency".to_owned(), "frequency: 6H".to_owned())]
        );
        assert_eq!(
            found("      frequency: 2D\n", XDR),
            [("frequency".to_owned(), "frequency: 2D".to_owned())]
        );
        // One Defender XDR table among others includes Defender XDR data.
        assert_eq!(
            found(
                "      frequency: 5H\n",
                "SigninLogs | join (DeviceInfo) on DeviceId"
            ),
            [("frequency".to_owned(), "frequency: 5H".to_owned())]
        );
    }

    #[test]
    fn a_lookback_that_is_not_the_fixed_one_is_reported() {
        assert_eq!(
            found("      frequency: 1H\n      lookback: 6H\n", XDR),
            [("lookback".to_owned(), "lookback: 6H".to_owned())]
        );
        assert_eq!(
            found("      frequency: 24H\n      lookback: 30D\n", XDR),
            []
        );
        assert_eq!(
            found("      frequency: 24H\n      lookback: 7D\n", XDR),
            [("lookback".to_owned(), "lookback: 7D".to_owned())]
        );
    }
}
