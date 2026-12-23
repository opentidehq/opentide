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
    CarbonBlackConfig, Collision, ConfiguredTenant, Organization, REMOVED_REPORT_KEY, ReportTarget,
    Reports, SharedWatchlist, TENANT_WATCHLIST_SHARED, collision_message, configured_tenants,
    console_key, is_removed_report, organizations, report_target, shared_watchlist_message,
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

/// Two console URLs compare by their scheme and host in any case, without
/// their trailing `/`s; the path, the query and the fragment as written.
#[test]
fn a_console_url_is_compared_without_the_case_of_its_host_or_a_trailing_slash() {
    for (written, key) in [
        (
            "HTTPS://Defense.ConferDeploy.NET",
            "https://defense.conferdeploy.net",
        ),
        ("https://host.example//", "https://host.example"),
        (
            "https://Host.example/Api/V1/",
            "https://host.example/Api/V1",
        ),
        ("https://Host.example?Org=A", "https://host.example?Org=A"),
        ("https://Host.example#Top", "https://host.example#Top"),
        ("Host.example/", "Host.example"),
        ("$CBC_URL", "$CBC_URL"),
        // A secret's newline or white space, which the HTTP client ignores.
        ("https://host.example\n", "https://host.example"),
        (" https://host.example/ \r\n", "https://host.example"),
        ("\thttps://host.example", "https://host.example"),
        // The scheme's default port, and only that one.
        ("https://host.example:443", "https://host.example"),
        ("https://host.example:443/api/", "https://host.example/api"),
        ("http://host.example:80", "http://host.example"),
        ("http://host.example:443", "http://host.example:443"),
        ("https://host.example:8443", "https://host.example:8443"),
        ("https://host.example:", "https://host.example"),
        // The host's trailing dot, and an empty userinfo.
        ("https://host.example.", "https://host.example"),
        ("https://host.example.:443/", "https://host.example"),
        ("https://@host.example", "https://host.example"),
        ("https://user@host.example:443", "https://user@host.example"),
        // An IPv6 literal's colons are not a port's.
        ("https://[::1]:443", "https://[::1]"),
        ("https://[::1]", "https://[::1]"),
        ("https://[::1]:8443", "https://[::1]:8443"),
    ] {
        assert_eq!(console_key(written), key, "{written}");
    }
}

fn organization(url: &str, org_key: &str) -> Organization {
    Organization {
        url: url.to_owned(),
        org_key: org_key.to_owned(),
    }
}

/// One organization is one console and one `org_key`.
#[test]
fn an_organization_is_its_console_and_its_org_key() {
    let mine = organization("https://host.example/api", "K1");
    assert!(mine.same(&organization("HTTPS://HOST.example/api/", "K1")));
    assert!(!mine.same(&organization("https://host.example/api", "K2")));
    assert!(!mine.same(&organization("https://host.example/api", "k1")));
    assert!(!mine.same(&organization("https://host.example/API", "K1")));
    assert!(!mine.same(&organization("https://other.example/api", "K1")));
    assert!(!mine.same(&organization("http://host.example/api", "K1")));
    // A secret's trailing newline, in either field, is one organization.
    assert!(mine.same(&organization("https://host.example:443/api\n", "K1\n")));
    assert!(mine.same(&organization(" https://host.example./api", " K1 ")));
}

/// A tenant's organization is read from its `setup`, as written; one without
/// a name, a `url` or an `org_key` as text has none.
#[test]
fn a_tenant_with_a_url_and_an_org_key_has_an_organization() {
    let platforms = yaml(
        "carbon_black_cloud:\n  tenants:\n    - name: a\n      setup: {url: $CBC_URL, org_key: K}\n    \
         - name: b\n      setup: {url: 'https://h'}\n    - name: c\n      setup: {org_key: K}\n    \
         - setup: {url: 'https://h', org_key: K}\n    - name: d\n    \
         - name: e\n      setup: {url: 'https://h', org_key: 7}\n",
    );
    let found = organizations(Some(platforms.node()));
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found["a"], organization("$CBC_URL", "K"));
    assert!(organizations(None).is_empty());
    assert!(organizations(Some(yaml("carbon_black_cloud: {tenants: x}").node())).is_empty());
}

/// A variable reference is one text in either form: `${NAME}` reads as
/// `$NAME`, as the run resolves both; other text is as written.
#[test]
fn a_variable_reference_reads_alike_in_either_form() {
    let platforms = yaml(
        "carbon_black_cloud:\n  tenants:\n    - name: a\n      setup: {url: '${CBC_URL}', org_key: \
         '${CBC_ORG}'}\n    - name: b\n      setup: {url: $CBC_URL, org_key: $CBC_ORG}\n    \
         - name: c\n      setup: {url: 'x${CBC_URL}', org_key: '${CBC_ORG'}\n",
    );
    let found = organizations(Some(platforms.node()));
    assert_eq!(found["a"], organization("$CBC_URL", "$CBC_ORG"));
    assert!(found["a"].same(&found["b"]));
    assert_eq!(found["c"], organization("x${CBC_URL}", "${CBC_ORG"));
}

fn shared(tenant: &str, other: &str, watchlist: &str) -> SharedWatchlist {
    SharedWatchlist {
        tenant: tenant.into(),
        other: other.into(),
        watchlist: watchlist.into(),
    }
}

/// A block is refused on each two tenants of one organization it reaches and
/// resolves to one watchlist on.
#[test]
fn two_tenants_of_one_organization_may_not_share_a_watchlist() {
    let prod = tenant("prod", false, Some("W"));
    let stage = tenant("stage", false, Some("W"));
    let pair = [prod.clone(), stage.clone()];
    let one = |_: &str, _: &str| true;
    assert_eq!(
        target(None, &[]).shared_watchlists(&pair, &[], one),
        [shared("prod", "stage", "W")]
    );
    // The block's watchlist is both tenants', whatever theirs are.
    let apart = [
        tenant("prod", false, Some("A")),
        tenant("stage", false, Some("B")),
    ];
    assert!(
        target(None, &[])
            .shared_watchlists(&apart, &[], one)
            .is_empty()
    );
    assert_eq!(
        target(Some("Block"), &[]).shared_watchlists(&apart, &[], one),
        [shared("prod", "stage", "Block")]
    );
    // Another organization is another report.
    assert!(
        target(None, &[])
            .shared_watchlists(&pair, &[], |_, _| false)
            .is_empty()
    );
    // A manual tenant the block does not list is not reached; listed, it is.
    let manual = [prod.clone(), tenant("stage", true, Some("W"))];
    assert!(
        target(None, &[])
            .shared_watchlists(&manual, &[], one)
            .is_empty()
    );
    assert_eq!(
        target(None, &["prod", "stage"]).shared_watchlists(&manual, &[], one),
        [shared("prod", "stage", "W")]
    );
    // A block limited to one of them.
    assert!(
        target(None, &["stage"])
            .shared_watchlists(&pair, &[], one)
            .is_empty()
    );
    // No watchlist anywhere, or no tenant: no report to share.
    let none = [tenant("a", false, None), tenant("b", false, None)];
    assert!(
        target(None, &[])
            .shared_watchlists(&none, &[], one)
            .is_empty()
    );
    assert!(
        target(Some("W"), &[])
            .shared_watchlists(&[], &[], one)
            .is_empty()
    );
    // Three tenants: every pair, in the configuration's order.
    let three = [prod, stage, tenant("test", false, Some("W"))];
    assert_eq!(
        target(None, &[]).shared_watchlists(&three, &[], one),
        [
            shared("prod", "stage", "W"),
            shared("prod", "test", "W"),
            shared("stage", "test", "W")
        ]
    );
    // Only the pairs of one organization.
    assert_eq!(
        target(None, &[]).shared_watchlists(&three, &[], |a, b| a != "stage" && b != "stage"),
        [shared("prod", "test", "W")]
    );
}

/// A modifier that sets the watchlist on one tenant moves its report away, or
/// onto the other's.
#[test]
fn a_modifier_decides_whether_two_tenants_share_a_watchlist() {
    use opentide_core::json::Json;
    use opentide_schema::configuration::modifiers::{Scope, read};
    use opentide_schema::platforms::PlatformId;
    let set = |watchlist: &str| {
        let text = format!(
            r#"[{{"conditions": {{"tenants": ["stage"]}}, "set": {{"watchlist": "{watchlist}"}}}}]"#
        );
        let (modifiers, findings) = read(
            &Json::parse(&text).unwrap(),
            Scope {
                platform: Some(PlatformId::CarbonBlackCloud),
                statuses: None,
                tenants: None,
            },
        );
        assert!(findings.is_empty(), "{findings:?}");
        modifiers
    };
    let pair = [
        tenant("prod", false, Some("W")),
        tenant("stage", false, Some("W")),
    ];
    let one = |_: &str, _: &str| true;
    assert!(
        target(None, &[])
            .shared_watchlists(&pair, &set("Staging"), one)
            .is_empty()
    );
    assert_eq!(
        target(None, &[]).shared_watchlists(&pair, &set("W"), one),
        [shared("prod", "stage", "W")]
    );
}

/// What `carbon_black_tenant_watchlist_shared` says: the watchlist and both
/// tenants.
#[test]
fn a_shared_watchlist_names_both_tenants_and_the_watchlist() {
    assert_eq!(
        TENANT_WATCHLIST_SHARED,
        "carbon_black_tenant_watchlist_shared"
    );
    let pair = shared("prod é", "stage", "Règle 😀");
    assert!(pair.names("prod é"));
    assert!(pair.names("stage"));
    assert!(!pair.names("test"));
    let (message, suggestion) = shared_watchlist_message(&pair);
    assert_eq!(
        message,
        "the Carbon Black Cloud block deploys to the watchlist \"Règle 😀\" on the tenants \
         \"prod é\" and \"stage\", which are one organization (the same console url and \
         org_key): both would write one report, so a pull-request run on one would overwrite \
         the other's report, and retiring its copy would delete it"
    );
    assert_eq!(
        suggestion,
        "Give one of the tenants its own watchlist (its setup.watchlist, or a modifier that sets \
         the block's watchlist there), or limit the block's tenants to one of them"
    );
}
