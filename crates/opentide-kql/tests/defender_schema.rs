//! The generated advanced hunting schema (`data/catalogs/kql/defender/schema.toml`,
//! `scripts/engine/sync_defender_schema.py`) gives every Defender table columns, so that a
//! misspelt column is reported on the 21 tables neither the curated file nor the Azure Monitor
//! reference lists.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::{Severity, codes};
use opentide_kql::{Catalog, Dialect, analyze};

/// The tables `data/catalogs/kql/defender/tables.toml` lists.
fn defender_tables() -> Vec<String> {
    let text = include_str!("../../../data/catalogs/kql/defender/tables.toml");
    let file: toml::Table = toml::from_str(text).unwrap();
    file["tables"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["name"].as_str().unwrap().to_string())
        .collect()
}

/// The tables no curated column and no Azure Monitor reference column covered before the
/// generated schema.
const FORMERLY_BARE: &[&str] = &[
    "AADSignInEventsBeta",
    "AADSpnSignInEventsBeta",
    "EntraIdSignInEvents",
    "EntraIdSpnSignInEvents",
    "GraphAPIAuditEvents",
    "DeviceTvmSoftwareEvidenceBeta",
    "DeviceTvmInfoGathering",
    "DeviceTvmInfoGatheringKB",
    "DeviceTvmHardwareFirmware",
    "DeviceTvmBrowserExtensions",
    "DeviceTvmBrowserExtensionsKB",
    "DeviceTvmCertificateInfo",
    "DeviceBaselineComplianceAssessment",
    "DeviceBaselineComplianceAssessmentKB",
    "DeviceBaselineComplianceProfiles",
    "ExposureGraphNodes",
    "ExposureGraphEdges",
    "CloudPolicyEnforcementEvents",
    "DataSecurityEvents",
    "DataSecurityBehaviors",
    "AIAgentsInfo",
];

fn unknown_columns(source: &str) -> Vec<(String, Option<String>)> {
    analyze(source, Dialect::Defender)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error && d.code == codes::KQL_UNKNOWN_COLUMN)
        .map(|d| (d.message, d.suggestion))
        .collect()
}

#[test]
fn every_defender_table_has_columns_and_is_documented() {
    let catalog = Catalog::cached(Dialect::Defender);
    let tables = defender_tables();
    assert_eq!(tables.len(), 65);
    for table in &tables {
        let row = catalog.table(table).unwrap_or_else(|| panic!("{table}"));
        // Advanced hunting's time column is added to every table; a table has more than it.
        let columns: Vec<_> = catalog
            .columns_for_table(table)
            .into_iter()
            .filter(|c| &*c.table == table.as_str())
            .collect();
        assert!(columns.len() > 1, "{table} has {} column(s)", columns.len());
        assert!(row.documented, "{table} is not documented");
        assert!(
            columns.iter().any(|c| c.type_name.is_some()),
            "{table} has no typed column"
        );
    }
    for table in FORMERLY_BARE {
        assert!(tables.iter().any(|t| t == table), "{table}");
    }
}

#[test]
fn a_misspelt_column_of_entra_id_sign_in_events_is_reported() {
    let found = unknown_columns("EntraIdSignInEvents | where AccountUpm == 'a@b.c'");
    assert_eq!(
        found,
        vec![(
            "'AccountUpm' is not a column of EntraIdSignInEvents".into(),
            Some("AccountUpn".into())
        )]
    );
    assert!(unknown_columns("EntraIdSignInEvents | where AccountUpn == 'a@b.c'").is_empty());
}

#[test]
fn a_misspelt_column_of_exposure_graph_nodes_is_reported() {
    let found = unknown_columns("ExposureGraphNodes | where NodeLabl == 'device'");
    assert_eq!(
        found,
        vec![(
            "'NodeLabl' is not a column of ExposureGraphNodes".into(),
            Some("NodeLabel".into())
        )]
    );
    assert!(
        unknown_columns("ExposureGraphNodes | where NodeLabel == 'device' | project NodeName")
            .is_empty()
    );
    // The edges table too, by one of its generated columns.
    let found = unknown_columns("ExposureGraphEdges | where SourceNodeIdd == 'x'");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1.as_deref(), Some("SourceNodeId"));
}

#[test]
fn only_a_near_miss_is_reported_on_a_generated_table() {
    // A column the page does not list may exist: the table stays open to them.
    assert!(unknown_columns("ExposureGraphNodes | where SomethingNew == 1").is_empty());
    // Advanced hunting's time column is on every table, listed or not.
    assert!(unknown_columns("ExposureGraphNodes | where Timestamp > ago(1d)").is_empty());
}

#[test]
fn a_generated_column_has_its_type_checked() {
    let found: Vec<_> = analyze(
        "EntraIdSignInEvents | where IsGuestUser contains 'x'",
        Dialect::Defender,
    )
    .diagnostics
    .into_iter()
    .filter(|d| d.code == codes::KQL_TYPE_MISMATCH)
    .collect();
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(
        analyze(
            "EntraIdSignInEvents | where AccountUpn contains 'x'",
            Dialect::Defender
        )
        .diagnostics
        .iter()
        .all(|d| d.code != codes::KQL_TYPE_MISMATCH)
    );
}

#[test]
fn a_column_without_a_page_type_is_known_but_unchecked() {
    // `DataSecurityEvents.AadDeviceId` is a guid on its page (a type the engine does not take
    // from the pages), `IrmActionCategory` an `enum` the page names without a Kusto type: both
    // known by name, their types unchecked.
    let catalog = Catalog::cached(Dialect::Defender);
    let column = |name: &str| {
        catalog
            .columns_for_table("DataSecurityEvents")
            .into_iter()
            .find(|c| &*c.name == name)
            .unwrap_or_else(|| panic!("{name}"))
    };
    assert!(column("AadDeviceId").type_name.is_none());
    assert_eq!(column("IrmActionCategory").type_name, None);
    assert!(unknown_columns("DataSecurityEvents | where IrmActionCategory == 'x'").is_empty());
}

#[test]
fn curated_and_reference_rows_win_over_the_generated_ones() {
    let catalog = Catalog::cached(Dialect::Defender);
    let column = |table: &str, name: &str| {
        let found: Vec<_> = catalog
            .columns_for_table(table)
            .into_iter()
            .filter(|c| &*c.table == table && &*c.name == name)
            .collect();
        assert_eq!(
            found.len(),
            1,
            "{table}.{name}: one row, not {}",
            found.len()
        );
        found[0]
    };
    // The page types the JSON column `string`; the curated and the reference row say `dynamic`.
    let additional = column("DeviceProcessEvents", "AdditionalFields");
    assert_eq!(additional.type_name.as_deref(), Some("dynamic"));
    assert!(additional.docs.is_some());
    // The curated description survives.
    assert!(column("DeviceProcessEvents", "DeviceId").docs.is_some());
}

#[test]
fn the_sentinel_dialect_keeps_the_open_world_for_tables_it_has_no_reference_of() {
    // The Sentinel workspace has the advanced hunting tables the connector streams and the
    // reference lists; the generated schema is the Defender dialect's.
    let catalog = Catalog::cached(Dialect::Sentinel);
    assert!(
        catalog
            .table("EntraIdSignInEvents")
            .is_none_or(|t| !t.documented)
    );
    assert!(
        analyze(
            "EntraIdSignInEvents | where AccountUpm == 'x'",
            Dialect::Sentinel
        )
        .diagnostics
        .iter()
        .all(|d| d.code != codes::KQL_UNKNOWN_COLUMN)
    );
}

fn type_mismatches(source: &str) -> usize {
    analyze(source, Dialect::Defender)
        .diagnostics
        .iter()
        .filter(|d| d.code == codes::KQL_TYPE_MISMATCH)
        .count()
}

#[test]
fn only_the_page_types_that_never_disagreed_are_checked() {
    // `datetime` and `bool` agree with the service wherever both type a column: kept.
    let catalog = Catalog::cached(Dialect::Defender);
    let column = |table: &str, name: &str| {
        catalog
            .columns_for_table(table)
            .into_iter()
            .find(|c| &*c.table == table && &*c.name == name)
            .unwrap_or_else(|| panic!("{table}.{name}"))
            .type_name
            .clone()
    };
    assert_eq!(
        column("EntraIdSignInEvents", "LastPasswordChangeTimestamp").as_deref(),
        Some("datetime")
    );
    assert_eq!(
        type_mismatches("EntraIdSignInEvents | where LastPasswordChangeTimestamp has 'x'"),
        1
    );
    // The pages' `string`, `int`, `long` and `dynamic` are wrong for 29 of the columns
    // the service also types (a JSON column `string`, a port `int`): not checked, so a valid
    // query is never an error by them.
    for (table, name) in [
        ("ExposureGraphNodes", "NodeLabel"),
        ("ExposureGraphNodes", "NodeProperties"),
        ("EntraIdSignInEvents", "ErrorCode"),
    ] {
        assert_eq!(column(table, name), None, "{table}.{name}");
    }
    assert_eq!(
        type_mismatches("ExposureGraphNodes | where NodeLabel > 5"),
        0
    );
    assert_eq!(
        type_mismatches("EntraIdSignInEvents | where ErrorCode has '500'"),
        0
    );
}

#[test]
fn a_page_spelling_in_another_case_does_not_add_a_column() {
    // The page spells `LogonID` what the service (the Azure Monitor reference) calls `LogonId`:
    // one column, the service's.
    let catalog = Catalog::cached(Dialect::Defender);
    let names: Vec<_> = catalog
        .columns_for_table("DeviceProcessEvents")
        .into_iter()
        .filter(|c| &*c.table == "DeviceProcessEvents" && c.name.eq_ignore_ascii_case("LogonId"))
        .map(|c| c.name.to_string())
        .collect();
    assert_eq!(names, ["LogonId"]);
    // And against the curated file: `CampaignInfo.CampaignSubtype` beside `CampaignSubType`.
    let names: Vec<_> = catalog
        .columns_for_table("CampaignInfo")
        .into_iter()
        .filter(|c| &*c.table == "CampaignInfo" && c.name.eq_ignore_ascii_case("CampaignSubType"))
        .map(|c| c.name.to_string())
        .collect();
    assert_eq!(names.len(), 1, "{names:?}");
}

#[test]
fn a_case_only_difference_from_a_generated_only_column_is_not_reported() {
    // The pages spell about 0.85% of the names in another case than the service: a query in
    // the service's case must not be an error on a column only the generated schema lists (#4136).
    for column in ["accountupn", "AccountUPN", "ACCOUNTUPN"] {
        let source = format!("EntraIdSignInEvents | where {column} == 'a@b.c'");
        assert!(unknown_columns(&source).is_empty(), "{column}");
    }
    assert!(
        unknown_columns("ExposureGraphNodes | where nodelabel == 'device' | project NODENAME")
            .is_empty()
    );
    // After an operator that keeps the column unchanged too.
    assert!(
        unknown_columns(
            "EntraIdSignInEvents | where AccountUpn == 'a' | summarize count() by accountupn"
        )
        .is_empty()
    );
}

#[test]
fn a_case_only_difference_from_a_curated_or_reference_column_is_still_reported() {
    // `FileName` is the curated file's, `LogonId` the reference's: both exact.
    for (table, written, column) in [
        ("DeviceProcessEvents", "Filename", "FileName"),
        ("DeviceProcessEvents", "logonid", "LogonId"),
    ] {
        let found = unknown_columns(&format!("{table} | where {written} == 'x'"));
        assert_eq!(found.len(), 1, "{written}: {found:?}");
        assert_eq!(found[0].1.as_deref(), Some(column), "{written}");
        assert!(found[0].0.contains("case-sensitive"), "{}", found[0].0);
    }
}

#[test]
fn a_real_typo_of_a_generated_only_column_is_still_reported() {
    let found = unknown_columns("EntraIdSignInEvents | where AccountUpm == 'a@b.c'");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1.as_deref(), Some("AccountUpn"));
    // A typo in another case too: the case is not what makes it a near miss.
    let found = unknown_columns("EntraIdSignInEvents | where accountupm == 'a@b.c'");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1.as_deref(), Some("AccountUpn"));
}

#[test]
fn a_renamed_generated_column_is_the_querys_own_and_its_case_is_checked() {
    let found = unknown_columns(
        "EntraIdSignInEvents | project-rename Upn = AccountUpn | where upn == 'a@b.c'",
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].1.as_deref(), Some("Upn"));
}
