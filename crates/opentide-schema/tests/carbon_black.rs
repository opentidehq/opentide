//! The Carbon Black Cloud block (`platform::carbon_black_cloud::1.0`, 1.4):
//! the removed `report` key and where each rule's report lands, which
//! `carbon_black_report_collision` compares (#3619).
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test]: a fixture that cannot be read fails the test"
)]

use opentide_schema::FromNode;
use opentide_schema::from_node::Context;
use opentide_schema::node;
use opentide_schema::objects::platform::carbon_black::{
    CarbonBlackConfig, Collision, ConfiguredTenant, REMOVED_REPORT_KEY, ReportTarget, Reports,
    collision_message, configured_tenants, is_removed_report, report_target,
};
use opentide_schema::objects::platform::is_superseded;
use opentide_schema::tree::NodeRef;

fn yaml(text: &str) -> NodeRef {
    node::load(text).unwrap().root_ref().unwrap()
}

fn path(parts: &[&str]) -> Vec<String> {
    parts.iter().map(|part| (*part).to_owned()).collect()
}

/// The model refuses `report` as an unknown key, and that error is the one
/// `validate` leaves to `carbon_black_report_removed`: only at
/// `configurations.carbon_black_cloud.report`.
#[test]
fn the_report_key_is_refused_and_superseded_by_its_own_code() {
    let block = yaml("status: STAGING\nquery: process_name:cmd.exe\nreport: Shared\n");
    let mut cx = Context::new();
    let value = CarbonBlackConfig::from_node(block.node(), &mut cx);
    let errors = cx.into_errors();
    assert!(value.is_none() || !errors.is_empty());
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].field_path(), path(&["report"]));
    assert_eq!(REMOVED_REPORT_KEY, "report");
    let at = path(&["configurations", "carbon_black_cloud", "report"]);
    assert!(is_removed_report(&at));
    assert!(is_superseded(&at));
    for other in [
        path(&["configurations", "sentinel", "report"]),
        path(&["configurations", "carbon_black_cloud", "watchlist"]),
        path(&["configurations", "carbon_black_cloud", "report", "x"]),
        path(&["carbon_black_cloud", "report"]),
        path(&["metadata", "carbon_black_cloud", "report"]),
    ] {
        assert!(!is_removed_report(&other), "{other:?}");
        assert!(!is_superseded(&other), "{other:?}");
    }
    // The legacy vendor ids are still superseded too.
    assert!(is_superseded(&path(&[
        "configurations",
        "sentinel",
        "rule_id"
    ])));
}

/// A rule's report: the trimmed name, the block's watchlist and tenants;
/// none without a block, a query or a name.
#[test]
fn a_rules_report_is_its_trimmed_name_in_its_watchlist() {
    let rule = yaml(
        "name: '  Règle é😀  '\nconfigurations:\n  carbon_black_cloud:\n    status: DISABLED\n    \
         query: q\n    watchlist: W\n    tenants: [a, 7, b]\n    flags: [x]\n",
    );
    assert_eq!(
        report_target(rule.node()),
        Some(ReportTarget {
            title: "Règle é😀".into(),
            watchlist: Some("W".into()),
            tenants: vec!["a".into(), "b".into()],
            status: "DISABLED".into(),
            flags: vec!["x".into()],
        })
    );
    let bare =
        yaml("name: n\nconfigurations:\n  carbon_black_cloud:\n    query: q\n    watchlist: ''\n");
    assert_eq!(
        report_target(bare.node()),
        Some(ReportTarget {
            title: "n".into(),
            watchlist: None,
            tenants: Vec::new(),
            status: String::new(),
            flags: Vec::new(),
        })
    );
    for none in [
        "name: n\n",
        "name: n\nconfigurations:\n  sentinel:\n    query: q\n",
        "name: n\nconfigurations:\n  carbon_black_cloud: [q]\n",
        "name: n\nconfigurations:\n  carbon_black_cloud:\n    status: STAGING\n",
        "name: n\nconfigurations:\n  carbon_black_cloud:\n    query: ''\n",
        "name: n\nconfigurations:\n  carbon_black_cloud:\n    query: [q]\n",
        "name: '   '\nconfigurations:\n  carbon_black_cloud:\n    query: q\n",
        "configurations:\n  carbon_black_cloud:\n    query: q\n",
    ] {
        assert_eq!(report_target(yaml(none).node()), None, "{none}");
    }
}

/// The tenants of `platforms/carbon_black_cloud.toml`, as the resolved
/// configuration holds them.
#[test]
fn the_configured_tenants_are_named_manual_or_not_with_their_watchlist() {
    let platforms = yaml(
        "carbon_black_cloud:\n  tenants:\n    - name: a\n      setup: {watchlist: W}\n    - name: b\n      \
         manual: true\n    - setup: {watchlist: X}\n    - name: c\n      manual: 'yes'\n      setup: {watchlist: ''}\n",
    );
    assert_eq!(
        configured_tenants(Some(platforms.node())),
        [
            ConfiguredTenant {
                name: "a".into(),
                manual: false,
                watchlist: Some("W".into()),
            },
            ConfiguredTenant {
                name: "b".into(),
                manual: true,
                watchlist: None,
            },
            ConfiguredTenant {
                name: "c".into(),
                manual: false,
                watchlist: None,
            },
        ]
    );
    assert!(configured_tenants(None).is_empty());
    assert!(configured_tenants(Some(yaml("sentinel: {}").node())).is_empty());
    assert!(configured_tenants(Some(yaml("carbon_black_cloud: {tenants: x}").node())).is_empty());
}

fn tenant(name: &str, manual: bool, watchlist: Option<&str>) -> ConfiguredTenant {
    ConfiguredTenant {
        name: name.into(),
        manual,
        watchlist: watchlist.map(str::to_owned),
    }
}

fn target(watchlist: Option<&str>, tenants: &[&str]) -> ReportTarget {
    ReportTarget {
        title: "T".into(),
        watchlist: watchlist.map(str::to_owned),
        tenants: tenants.iter().map(|tenant| (*tenant).to_owned()).collect(),
        status: "STAGING".into(),
        flags: vec!["f".into()],
    }
}

/// Where a report lands: each tenant the block reaches, in the block's
/// watchlist, else the tenant's; with no tenant configured, the block's.
#[test]
fn a_report_lands_on_each_tenant_it_reaches_in_its_watchlist() {
    let tenants = [
        tenant("a", false, Some("A")),
        tenant("m", true, Some("M")),
        tenant("n", false, None),
    ];
    assert_eq!(
        target(None, &[]).landings(&tenants, &[]),
        [(Some("a"), Some("A".to_owned()))]
    );
    assert_eq!(
        target(Some("W"), &[]).landings(&tenants, &[]),
        [
            (Some("a"), Some("W".to_owned())),
            (Some("n"), Some("W".to_owned()))
        ]
    );
    assert_eq!(
        target(None, &["m", "n", "z"]).landings(&tenants, &[]),
        [(Some("m"), Some("M".to_owned()))]
    );
    assert_eq!(target(None, &[]).landings(&[], &[]), [(None, None)]);
    assert_eq!(
        target(Some("W"), &["a"]).landings(&[], &[]),
        [(None, Some("W".to_owned()))]
    );
}

/// A modifier sets the block's watchlist per tenant: the report lands where
/// the block the tenant receives says, only where the modifier's conditions
/// hold (status, tenant, flags).
#[test]
fn a_modifier_moves_a_report_into_another_watchlist() {
    use opentide_core::json::Json;
    use opentide_schema::configuration::modifiers::{Scope, read};
    use opentide_schema::platforms::PlatformId;
    let modifiers = |text: &str| {
        let (modifiers, findings) = read(
            &Json::parse(text).unwrap(),
            Scope {
                platform: Some(PlatformId::CarbonBlackCloud),
                statuses: None,
                tenants: None,
            },
        );
        assert!(findings.is_empty(), "{findings:?}");
        modifiers
    };
    let tenants = [tenant("a", false, Some("A")), tenant("b", false, Some("B"))];
    let set = modifiers(
        r#"[{"conditions": {"tenants": ["b"]}, "set": {"watchlist": "Moved"}},
            {"conditions": {"status": ["PRODUCTION"]}, "set": {"watchlist": "Never"}},
            {"conditions": {"tenants": ["a"], "flags": ["f"]}, "prefix": {"watchlist": "p-"}}]"#,
    );
    // A prefix on a watchlist the block does not name writes the prefix, as
    // the deploy's block has it.
    assert_eq!(
        target(None, &[]).landings(&tenants, &set),
        [
            (Some("a"), Some("p-".to_owned())),
            (Some("b"), Some("Moved".to_owned()))
        ]
    );
    assert_eq!(
        target(Some("W"), &[]).landings(&tenants, &set),
        [
            (Some("a"), Some("p-W".to_owned())),
            (Some("b"), Some("Moved".to_owned()))
        ]
    );
    let unset = modifiers(r#"[{"conditions": {"default": true}, "unset": {"watchlist": true}}]"#);
    assert_eq!(
        target(Some("W"), &[]).landings(&tenants, &unset),
        [
            (Some("a"), Some("A".to_owned())),
            (Some("b"), Some("B".to_owned()))
        ]
    );
    // A watchlist set empty names none: the report lands in the tenant's.
    let emptied = modifiers(r#"[{"conditions": {"tenants": ["b"]}, "set": {"watchlist": ""}}]"#);
    assert_eq!(
        target(Some("W"), &[]).landings(&tenants, &emptied),
        [
            (Some("a"), Some("W".to_owned())),
            (Some("b"), Some("B".to_owned()))
        ]
    );
    // Two rules of one name, one in W, one in the tenant's: apart, until a
    // modifier moves the first into the tenant's watchlist on `b`.
    let rule = |extra: &str| {
        yaml(&format!(
            "name: T\nconfigurations:\n  carbon_black_cloud:\n    status: STAGING\n    query: q\n{extra}"
        ))
    };
    let (moved, stays) = (rule("    watchlist: W\n"), rule(""));
    let reports = Reports::new([("m", moved.node()), ("s", stays.node())]);
    let target_m = report_target(moved.node()).unwrap();
    assert!(reports.collisions("m", &target_m, &tenants, &[]).is_empty());
    let to_b = modifiers(r#"[{"conditions": {"tenants": ["b"]}, "set": {"watchlist": "B"}}]"#);
    assert_eq!(
        reports.collisions("m", &target_m, &tenants, &to_b),
        [Collision {
            other: "s".into(),
            tenant: Some("b".into()),
            watchlist: Some("B".into()),
        }]
    );
}

/// Two rules collide when their reports land in one place; each is told of
/// the others, sorted, once each.
#[test]
fn rules_of_one_title_collide_only_where_their_reports_land_together() {
    let rule = |name: &str, extra: &str| {
        yaml(&format!(
            "name: {name}\nconfigurations:\n  carbon_black_cloud:\n    query: q\n{extra}"
        ))
    };
    let ra = rule("T", "");
    let rb = rule(" T ", "    watchlist: A\n");
    let rc = rule("T", "    watchlist: Other\n");
    let rd = rule("U", "");
    let re = rule("T", "    tenants: [m]\n");
    let reports = Reports::new([
        ("a", ra.node()),
        ("d", rd.node()),
        ("c", rc.node()),
        ("b", rb.node()),
        ("e", re.node()),
    ]);
    let tenants = [tenant("t1", false, Some("A")), tenant("m", true, Some("A"))];
    let others = |uuid: &str, node: &NodeRef, tenants: &[ConfiguredTenant]| -> Vec<String> {
        reports
            .collisions(uuid, &report_target(node.node()).unwrap(), tenants, &[])
            .into_iter()
            .map(|collision| collision.other)
            .collect()
    };
    // `ra` lands in A on t1 (the tenant's), as `rb` does (the block's); `rc` in
    // Other; `re` on m alone; `rd` has another title.
    assert_eq!(others("a", &ra, &tenants), ["b"]);
    assert_eq!(others("b", &rb, &tenants), ["a"]);
    assert!(others("c", &rc, &tenants).is_empty());
    assert!(others("d", &rd, &tenants).is_empty());
    assert!(others("e", &re, &tenants).is_empty());
    // No tenant configured: the block's watchlist alone, the tenant's
    // (whichever) when it names none.
    assert_eq!(others("a", &ra, &[]), ["e"]);
    assert_eq!(others("e", &re, &[]), ["a"]);
    assert!(others("b", &rb, &[]).is_empty());
    let found = reports.collisions("a", &report_target(ra.node()).unwrap(), &tenants, &[]);
    assert_eq!(
        found,
        [Collision {
            other: "b".into(),
            tenant: Some("t1".into()),
            watchlist: Some("A".into()),
        }]
    );
    // A rule is never its own collision, and a UUID twice counts once.
    let twice = Reports::new([("a", ra.node()), ("x", ra.node()), ("x", rb.node())]);
    let target_a = report_target(ra.node()).unwrap();
    assert_eq!(
        twice
            .collisions("a", &target_a, &tenants, &[])
            .iter()
            .map(|collision| collision.other.as_str())
            .collect::<Vec<_>>(),
        ["x"]
    );
}

/// What `carbon_black_report_collision` says: the other rules, the title,
/// the watchlist and the tenant when they are known.
#[test]
fn a_collision_names_the_other_rules_and_where() {
    let at = |tenant: Option<&str>, watchlist: Option<&str>, other: &str| Collision {
        other: other.into(),
        tenant: tenant.map(str::to_owned),
        watchlist: watchlist.map(str::to_owned),
    };
    let (message, suggestion) = collision_message(
        "Règle é😀",
        &[
            at(Some("prod"), Some("opentide"), "u-1"),
            at(None, None, "u-2"),
        ],
    );
    assert_eq!(
        message,
        "Carbon Black Cloud rule(s) u-1, u-2 also deploy to the report \"Règle é😀\" in the \
         watchlist \"opentide\" of the tenant \"prod\": each rule is its own report, titled with \
         its name"
    );
    assert_eq!(
        suggestion,
        "Rename one of the rules, or move it to another watchlist"
    );
    let (message, _) = collision_message("T", &[at(None, None, "u-3")]);
    assert_eq!(
        message,
        "Carbon Black Cloud rule(s) u-3 also deploy to the report \"T\" in the tenant's \
         watchlist: each rule is its own report, titled with its name"
    );
}
