use opentide_workspace::OsFs;
use opentide_workspace::state::shard::ExternalId;
use opentide_workspace::state::sysdig::{Recorded, Replaced};

use super::*;

const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
const GUID: &str = "11111111-1111-4111-8111-111111111111";
const OTHER_GUID: &str = "22222222-2222-4222-8222-222222222222";

/// A configuration whose *platform* has the tenants *tenants*: a name, its
/// strategies (none when empty) and its setup, as TOML.
fn config(platform: &str, tenants: &[(&str, &str, &str)]) -> Config {
    use std::fmt::Write as _;
    let mut text = format!("[platforms.{platform}.platform]\nenabled = true\n");
    for (name, strategies, setup) in tenants {
        write!(
            text,
            "\n[[platforms.{platform}.tenants]]\nname = \"{name}\"\n"
        )
        .unwrap();
        if !strategies.is_empty() {
            writeln!(text, "strategies = [{strategies}]").unwrap();
        }
        writeln!(text, "[platforms.{platform}.tenants.setup]\n{setup}").unwrap();
    }
    let node = opentide_schema::configuration::toml::parse(&text).unwrap();
    Config::from_tree(&Json::from_node(node.node())).unwrap()
}

/// The run's variables: `PROD_*` are set, the others are not, but for a
/// blank one.
fn env(name: &str) -> Option<String> {
    match name {
        "PROD_URL" => Some("https://one.example".to_owned()),
        "PROD_TOKEN" => Some("secret-one".to_owned()),
        "BLANK" => Some("  ".to_owned()),
        _ => None,
    }
}

/// What the `PREVIEW`-only tenant of *setups*' first is to a `RELEASE` tenant
/// of the second: `Some(true)` one backend, `Some(false)` maybe, `None` two.
fn between(platform: &str, setups: (&str, &str), holds: Holds) -> Option<bool> {
    let config = config(
        platform,
        &[
            ("staging", "\"PREVIEW\"", setups.0),
            ("production", "\"RELEASE\"", setups.1),
        ],
    );
    let peers = release_peers(&config, platform, "staging", holds, &env);
    assert!(peers.len() <= 1);
    peers.first().map(|peer| {
        assert_eq!(peer.tenant, "production");
        peer.certain
    })
}

/// Each platform's key: the setups that are one backend, those that are not,
/// and those the setup does not tell apart.
#[test]
#[expect(clippy::too_many_lines, reason = "one row per case of the table")]
fn each_platform_tells_its_backends_apart_by_its_key() {
    let sentinel = |subscription: &str, group: &str, workspace: &str| {
        format!(
            "azure_subscription_id = \"{subscription}\"\nresource_group = \"{group}\"\n\
             workspace_name = \"{workspace}\""
        )
    };
    let two = |a: (&str, &str), b: (&str, &str)| format!("{} = {}\n{} = {}", a.0, a.1, b.0, b.1);
    let url = |url: &str| format!("url = \"{url}\"");
    let one = "\"https://one.example\"";
    let rows: Vec<(&str, String, String, Option<bool>)> = vec![
        (
            "sentinel",
            sentinel("s", "g", "w"),
            sentinel("S", "G", "W"),
            Some(true),
        ),
        (
            "sentinel",
            sentinel("s", "g", "w"),
            sentinel("s", "g", "x"),
            None,
        ),
        (
            "sentinel",
            sentinel("s", "g", "w"),
            sentinel("s", "h", "w"),
            None,
        ),
        (
            "sentinel",
            sentinel("s", "g", "w"),
            sentinel("t", "g", "w"),
            None,
        ),
        (
            "sentinel",
            sentinel("s", "g", "w"),
            sentinel("$UNSET", "g", "w"),
            Some(false),
        ),
        (
            "microsoft_defender",
            format!("tenant_id = \"{GUID}\""),
            format!("tenant_id = \"{GUID}\""),
            Some(true),
        ),
        (
            "microsoft_defender",
            format!("tenant_id = \"{GUID}\""),
            format!("tenant_id = \"{OTHER_GUID}\""),
            None,
        ),
        (
            "microsoft_defender",
            format!("tenant_id = \"{GUID}\""),
            "tenant_id = \"corp.example\"".into(),
            Some(false),
        ),
        (
            "splunk",
            url("splunk.example"),
            url("https://SPLUNK.example/"),
            Some(true),
        ),
        (
            "splunk",
            url("splunk.example"),
            two(("url", "\"splunk.example\""), ("port", "8089")),
            Some(true),
        ),
        (
            "splunk",
            url("splunk.example"),
            two(("url", "\"splunk.example\""), ("port", "\"8090\"")),
            None,
        ),
        (
            "splunk",
            url("splunk.example"),
            two(("url", "\"splunk.example\""), ("app", "\"search\"")),
            Some(true),
        ),
        (
            "splunk",
            url("splunk.example"),
            two(("url", "\"splunk.example\""), ("app", "\"other\"")),
            None,
        ),
        ("splunk", url("splunk.example"), url("other.example"), None),
        (
            "sentinel_one",
            two(("url", one), ("account_id", "\"1\"")),
            two(("url", one), ("account_id", "1")),
            Some(true),
        ),
        (
            "sentinel_one",
            two(("url", one), ("account_id", "\"1\"")),
            two(("url", one), ("account_id", "\"2\"")),
            None,
        ),
        (
            "sentinel_one",
            two(("url", one), ("account_id", "\"1\"")),
            format!(
                "{}\nsite_id = 0",
                two(("url", one), ("account_id", "\"1\""))
            ),
            Some(true),
        ),
        (
            "sentinel_one",
            two(("url", one), ("account_id", "\"1\"")),
            format!(
                "{}\nsite_id = \"9\"",
                two(("url", one), ("account_id", "\"1\""))
            ),
            None,
        ),
        (
            "sentinel_one",
            format!(
                "{}\nsite_id = \"8\"",
                two(("url", one), ("account_id", "\"1\""))
            ),
            format!(
                "{}\nsite_id = \"9\"",
                two(("url", one), ("account_id", "\"1\""))
            ),
            None,
        ),
        (
            "crowdstrike",
            "customer_id = \"ABCDEF0123-4A\"".into(),
            "customer_id = \"abcdef0123\"".into(),
            Some(true),
        ),
        (
            "crowdstrike",
            "customer_id = \"ABCDEF0123-4A\"".into(),
            "customer_id = \"abcdef0124-4A\"".into(),
            None,
        ),
        (
            "harfanglab",
            url("https://one.example"),
            url("https://one.example:443/"),
            Some(true),
        ),
        (
            "harfanglab",
            url("https://one.example"),
            url("https://two.example"),
            None,
        ),
        (
            "graylog",
            url("https://one.example"),
            url("$PROD_URL"),
            Some(true),
        ),
        (
            "graylog",
            url("https://two.example"),
            url("${PROD_URL}"),
            None,
        ),
        (
            "graylog",
            url("https://one.example"),
            url("$UNSET"),
            Some(false),
        ),
        (
            "graylog",
            url("https://one.example"),
            url("$BLANK"),
            Some(false),
        ),
        ("graylog", url("$UNSET"), url("$UNSET"), Some(true)),
        ("graylog", url("$UNSET"), url("$OTHER"), Some(false)),
        ("graylog", url("https://one.example"), url(""), Some(false)),
        (
            "carbon_black_cloud",
            two(("url", one), ("org_key", "\"K\"")),
            two(("url", one), ("org_key", "\"K\"")),
            Some(true),
        ),
        (
            "carbon_black_cloud",
            two(("url", one), ("org_key", "\"K\"")),
            two(("url", one), ("org_key", "\"L\"")),
            None,
        ),
        (
            "elastic",
            url("https://one.example"),
            two(("url", one), ("space", "\"default\"")),
            Some(true),
        ),
        (
            "elastic",
            url("https://one.example"),
            two(("url", one), ("space", "\"soc\"")),
            None,
        ),
        (
            "sysdig",
            two(("url", one), ("api_token", "\"secret-one\"")),
            two(("url", one), ("api_token", "\"$PROD_TOKEN\"")),
            Some(true),
        ),
        (
            "sysdig",
            two(("url", one), ("api_token", "\"secret-two\"")),
            two(("url", one), ("api_token", "\"$PROD_TOKEN\"")),
            Some(false),
        ),
        (
            "sysdig",
            two(("url", one), ("api_token", "\"a\"")),
            two(("url", "\"https://two.example\""), ("api_token", "\"a\"")),
            None,
        ),
        (
            "bitdefender",
            two(("url", one), ("api_key", "\"a\"")),
            two(("url", one), ("api_key", "\"a\"")),
            Some(true),
        ),
        (
            "bitdefender",
            two(("url", one), ("api_key", "\"a\"")),
            two(("url", one), ("api_key", "\"b\"")),
            Some(false),
        ),
        (
            "exabeam",
            two(("region", "\"us-west\""), ("client_id", "\"c\"")),
            two(
                ("api_url", "\"https://api.us-west.exabeam.cloud/\""),
                ("client_id", "\"c\""),
            ),
            Some(true),
        ),
        (
            "exabeam",
            two(("region", "\"us-west\""), ("client_id", "\"c\"")),
            two(("region", "\"eu\""), ("client_id", "\"c\"")),
            None,
        ),
        (
            "exabeam",
            two(("region", "\"us-west\""), ("client_id", "\"c\"")),
            two(("region", "\"us-west\""), ("client_id", "\"d\"")),
            Some(false),
        ),
        (
            "exabeam",
            two(("region", "\"us-west\""), ("client_id", "\"c\"")),
            two(
                ("api_url", "\"https://proxy.example\""),
                ("client_id", "\"c\""),
            ),
            Some(false),
        ),
        (
            "exabeam",
            two(("api_url", "\"https://a.example\""), ("client_id", "\"c\"")),
            two(("api_url", "\"https://b.example\""), ("client_id", "\"c\"")),
            None,
        ),
        (
            "exabeam",
            "client_id = \"c\"".into(),
            "client_id = \"c\"".into(),
            Some(false),
        ),
        (
            "google_secops",
            "instance = \"i\"".into(),
            "instance = \"i\"".into(),
            Some(true),
        ),
        (
            "google_secops",
            "instance = \"i\"".into(),
            "instance = \"j\"".into(),
            None,
        ),
        (
            "datadog",
            two(("site", "\"datadoghq.eu\""), ("api_key", "\"k\"")),
            two(("site", "\"datadoghq.eu\""), ("api_key", "\"k\"")),
            Some(true),
        ),
        (
            "datadog",
            two(("site", "\"datadoghq.eu\""), ("api_key", "\"k\"")),
            two(("site", "\"datadoghq.com\""), ("api_key", "\"k\"")),
            None,
        ),
        (
            "datadog",
            two(("site", "\"datadoghq.eu\""), ("api_key", "\"k\"")),
            two(("site", "\"datadoghq.eu\""), ("api_key", "\"l\"")),
            Some(false),
        ),
        (
            "datadog",
            two(("site", "\"$UNSET\""), ("api_key", "\"k\"")),
            two(("site", "\"$UNSET\""), ("api_key", "\"k\"")),
            Some(true),
        ),
        (
            "datadog",
            two(("site", "\"$UNSET\""), ("api_key", "\"k\"")),
            two(("site", "\"datadoghq.eu\""), ("api_key", "\"k\"")),
            Some(false),
        ),
        // Two unset variables may hold two values, and one variable read as a
        // site and as an address names two APIs.
        (
            "datadog",
            two(("site", "\"$UNSET\""), ("api_key", "\"k\"")),
            two(("site", "\"$OTHER\""), ("api_key", "\"k\"")),
            Some(false),
        ),
        (
            "datadog",
            two(("site", "\"$UNSET\""), ("api_key", "\"k\"")),
            two(("api_url", "\"$UNSET\""), ("api_key", "\"k\"")),
            Some(false),
        ),
        (
            "exabeam",
            two(("api_url", "\"$UNSET\""), ("client_id", "\"c\"")),
            two(("api_url", "\"$UNSET\""), ("client_id", "\"c\"")),
            Some(true),
        ),
    ];
    let mut covered = std::collections::BTreeSet::new();
    for (platform, a, b, expected) in &rows {
        covered.insert(*platform);
        for setups in [(a.as_str(), b.as_str()), (b.as_str(), a.as_str())] {
            let found = between(platform, setups, Holds::Rules);
            assert_eq!(found, *expected, "{platform}: {setups:?}");
        }
    }
    for id in PlatformId::ALL {
        assert!(covered.contains(id.as_str()), "{} has no row", id.as_str());
    }
}

/// A macro's identity names its app, so tenants of one Splunk instance hold
/// the same macros whatever app each deploys its rules to.
#[test]
fn a_macros_backend_is_the_instance() {
    let setups = (
        "url = \"one.example\"",
        "url = \"one.example\"\napp = \"other\"",
    );
    assert_eq!(between("splunk", setups, Holds::Rules), None);
    assert_eq!(between("splunk", setups, Holds::Named), Some(true));
}

/// Only another tenant that accepts `RELEASE` is a peer, one that names no
/// strategy included; those that certainly are come first; a plugin's tenants
/// and one the configuration lacks have none.
#[test]
fn the_peers_are_the_other_release_tenants_the_certain_first() {
    let one = "url = \"https://one.example\"";
    let all = config(
        "graylog",
        &[
            ("staging", "\"PREVIEW\"", one),
            ("unknown", "\"RELEASE\"", "url = \"$UNSET\""),
            ("preview", "\"PREVIEW\"", one),
            ("both", "\"PREVIEW\", \"RELEASE\"", one),
            ("silent", "", one),
            ("apart", "\"RELEASE\"", "url = \"https://two.example\""),
        ],
    );
    let names = |tenant: &str| -> Vec<(String, bool)> {
        release_peers(&all, "graylog", tenant, Holds::Rules, &env)
            .into_iter()
            .map(|peer| (peer.tenant, peer.certain))
            .collect()
    };
    let peer = |name: &str, certain| (name.to_owned(), certain);
    let expected = [
        peer("both", true),
        peer("silent", true),
        peer("unknown", false),
    ];
    assert_eq!(names("staging"), expected);
    assert_eq!(names(" staging "), expected);
    assert_eq!(
        names("both"),
        [peer("silent", true), peer("unknown", false)]
    );
    assert_eq!(names("missing"), []);
    // Whatever strategies they accept, for a delete.
    let every: Vec<(String, bool)> = backend_peers(&all, "graylog", "both", &env)
        .into_iter()
        .map(|peer| (peer.tenant, peer.certain))
        .collect();
    let expected = [
        peer("staging", true),
        peer("preview", true),
        peer("silent", true),
        peer("unknown", false),
    ];
    assert_eq!(every, expected);
    let plugin = config(
        "acme",
        &[("a", "\"PREVIEW\"", one), ("b", "\"RELEASE\"", one)],
    );
    assert_eq!(release_peers(&plugin, "acme", "a", Holds::Rules, &env), []);
}

/// The message names both tenants, says when the run cannot tell, and never a
/// value of either setup.
#[test]
fn a_peer_is_described_by_name() {
    let peer = |certain| Peer {
        tenant: "production".into(),
        certain,
    };
    assert_eq!(
        peer(true).describe("staging"),
        "tenant \"staging\" reaches the same backend as tenant \"production\", which accepts \
         RELEASE"
    );
    assert_eq!(
        peer(false).describe("staging"),
        "tenant \"staging\" may reach the same backend as tenant \"production\", which accepts \
         RELEASE: this run cannot tell the two apart by their setup"
    );
}

fn peers() -> Vec<Peer> {
    ["other", "production"]
        .map(|tenant| Peer {
            tenant: tenant.into(),
            certain: true,
        })
        .into()
}

fn shard() -> Shard {
    let dir = tempfile::tempdir().unwrap();
    Shard::load(&OsFs, dir.path(), UUID).unwrap()
}

/// A record that binds the rule on `staging` to *id*, *replaces* pending.
fn record(platform: &str, id: &str, replaces: Option<&str>) -> DeploymentRecord {
    let dir = tempfile::tempdir().unwrap();
    let mut record = DeploymentRecord::load(&OsFs, dir.path(), UUID).unwrap();
    let id = id.to_owned();
    record
        .platforms
        .entry(platform.to_owned())
        .or_default()
        .insert("staging".to_owned(), id.clone());
    if platform == sysdig::PLATFORM {
        let recorded =
            Recorded::new("new", []).replacing(replaces.map(|old| Replaced::new(old, "old")));
        record
            .sysdig
            .insert("staging".to_owned(), sysdig::object(&id, &recorded));
    }
    record
}

/// The rule reached is the one production's shard binds when the record binds
/// that id, or nothing; another id is another copy, and the tenant's own
/// binding is its own.
#[test]
fn a_binding_on_the_backend_is_the_rules_when_it_is_the_one_reached() {
    const S1: &str = "sentinel_one";
    let mut held = shard();
    held.set(S1, "production", &ExternalId::Int(7)).unwrap();
    let found = |shard: &Shard, record: Option<&DeploymentRecord>| {
        binding_of(shard, record, S1, "staging", peers()).map(|(peer, id)| (peer.tenant, id))
    };
    let production = Some(("production".to_owned(), "7".to_owned()));
    assert_eq!(found(&held, None), production);
    assert_eq!(found(&held, Some(&record(S1, "7", None))), production);
    assert_eq!(found(&held, Some(&record(S1, "8", None))), None);
    assert_eq!(found(&shard(), None), None);
    let reached = as_reached(held.clone(), None, S1, " staging ", peers());
    assert_eq!(reached.get(S1, "staging"), Some("7"));
    assert_eq!(reached.get(S1, "production"), Some("7"));
    let apart = as_reached(
        held.clone(),
        Some(&record(S1, "8", None)),
        S1,
        "staging",
        peers(),
    );
    assert_eq!(apart, held);
    held.set(S1, "staging", &ExternalId::Int(9)).unwrap();
    assert_eq!(found(&held, None), None);
}

/// Sysdig: the rule a record's binding replaces, and the one the shard's
/// binding still replaces, are production's too.
#[test]
fn a_sysdig_replacement_reaches_productions_rule() {
    let mut held = shard();
    let recorded = Recorded::new("old", []).replacing(Some(Replaced::new("41", "older")));
    held.set_sysdig("production", &sysdig::SysdigBinding::new("42", recorded))
        .unwrap();
    let found = |id: &str, replaces: Option<&str>| {
        let record = record(sysdig::PLATFORM, id, replaces);
        binding_of(&held, Some(&record), sysdig::PLATFORM, "staging", peers()).map(|found| found.1)
    };
    let production = Some("42".to_owned());
    assert_eq!(found("42", None), production);
    assert_eq!(found("50", Some("42")), production);
    assert_eq!(found("41", None), production);
    assert_eq!(found("50", Some("41")), production);
    assert_eq!(found("50", Some("40")), None);
    assert_eq!(found("50", None), None);
    let reached = as_reached(held.clone(), None, sysdig::PLATFORM, "staging", peers());
    assert_eq!(
        reached.sysdig_binding("staging"),
        held.sysdig_binding("production")
    );
}

/// The staging tenants of a production tenant: those that do not accept
/// `RELEASE` and certainly are of its backend, in the configuration's order.
#[test]
fn the_staging_peers_are_the_certain_preview_tenants_of_a_release_tenant() {
    let one = "url = \"https://one.example\"\ntoken = \"$PROD_TOKEN\"\napp = \"a\"";
    let two = "url = \"https://two.example\"\ntoken = \"$PROD_TOKEN\"\napp = \"a\"";
    let unset = "url = \"$UNSET_URL\"\ntoken = \"$PROD_TOKEN\"\napp = \"a\"";
    let config = config(
        "splunk",
        &[
            ("last", "\"PREVIEW\"", one),
            ("production", "\"RELEASE\"", one),
            ("second", "\"RELEASE\"", one),
            ("apart", "\"PREVIEW\"", two),
            ("unknown", "\"PREVIEW\"", unset),
            ("first", "\"PREVIEW\"", one),
        ],
    );
    let peers = |tenant: &str| staging_peers(&config, "splunk", tenant, Holds::Named, &env);
    assert_eq!(peers("production"), ["last", "first"]);
    assert_eq!(peers("second"), ["last", "first"]);
    assert!(peers("last").is_empty());
    assert!(peers("apart").is_empty());
}

/// Another workspace's tenants are compared by their setups alone: a name they
/// share says nothing, and an unset variable leaves it open even when both
/// name it, since each workspace's job may set it to its own.
#[test]
fn another_workspaces_tenants_are_compared_by_their_setup() {
    let url = |url: &str| format!("url = \"{url}\"");
    let own = config("graylog", &[("lab", "", &url("https://one.example"))]);
    let found = |own: &Config, other: &Config, tenant: &str| -> Vec<(String, bool, Vec<String>)> {
        peers_of(own, "graylog", tenant, other, Holds::Rules, &env)
            .into_iter()
            .map(|it| (it.peer.tenant, it.peer.certain, it.unset))
            .collect()
    };
    let other = config(
        "graylog",
        &[
            ("lab", "", &url("https://two.example")),
            ("open", "", &url("$NOT_SET")),
            ("same", "\"PREVIEW\"", &url("$PROD_URL")),
        ],
    );
    let none = Vec::<String>::new();
    assert_eq!(
        found(&own, &other, "lab"),
        [
            ("same".to_owned(), true, none.clone()),
            ("open".to_owned(), false, vec!["NOT_SET".to_owned()]),
        ]
    );
    // One name in both, and unset in both: still open, and named once.
    let unset = config("graylog", &[("lab", "", &url("$NOT_SET"))]);
    assert_eq!(
        found(&unset, &unset, "lab"),
        [("lab".to_owned(), false, vec!["NOT_SET".to_owned()])]
    );
    assert_eq!(found(&own, &own, " lab "), [("lab".to_owned(), true, none)]);
    assert_eq!(found(&own, &other, "absent"), []);
    // A plugin's platform names no key: any tenant of the other may be it.
    let plugin = config("acme", &[("lab", "", &url("https://one.example"))]);
    let peers = peers_of(&plugin, "acme", "lab", &plugin, Holds::Rules, &env);
    assert_eq!(peers.len(), 1);
    assert!(!peers[0].peer.certain && peers[0].unset.is_empty());
}

/// Each part of a key reads the settings it compares, so an unset variable in
/// any of them is named.
#[test]
fn every_part_of_a_key_names_its_unset_variables() {
    for (platform, setting) in [
        ("exabeam", "region"),
        ("exabeam", "api_url"),
        ("datadog", "site"),
        ("datadog", "api_url"),
        ("sentinel_one", "site_id"),
        ("crowdstrike", "customer_id"),
        ("microsoft_defender", "tenant_id"),
        ("bitdefender", "api_key"),
    ] {
        let setup = format!("{setting} = \"$NOT_SET\"");
        let one = config(platform, &[("lab", "", &setup)]);
        let peers = peers_of(&one, platform, "lab", &one, Holds::Rules, &env);
        let unset: Vec<&[String]> = peers.iter().map(|it| it.unset.as_slice()).collect();
        assert_eq!(unset, [["NOT_SET".to_owned()]], "{platform} {setting}");
    }
}
