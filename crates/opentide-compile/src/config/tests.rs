use super::*;

fn tree(text: &str) -> Json {
    let node = opentide_schema::configuration::toml::parse(text).unwrap();
    Json::from_node(node.node())
}

fn load(text: &str) -> Result<Config, ConfigError> {
    Config::from_tree(&tree(text))
}

fn refused(text: &str) -> (String, String) {
    let error = load(text).expect_err(text);
    (error.file, error.key)
}

const DEPLOYMENT: &str = r#"
[deployment.deployment]
max_changed_rules = 7

[deployment.promotion]
enabled = true
promotion_target = "PRODUCTION"

[platforms.splunk.platform]
enabled = true
name = "Splunk ES"

[[platforms.splunk.tenants]]
name = "lab"
description = "the lab"
strategies = ["PREVIEW", "RELEASE"]
manual = true

[platforms.splunk.tenants.setup]
url = "https://splunk.example:8089"
anything_else = { nested = [1, 2] }

[[platforms.splunk.modifiers]]
name = "tag"
conditions = { default = true }
set = { advanced = { "alert.severity" = "5" } }

[platforms.elastic.platform]
enabled = false
"#;

#[test]
fn a_configuration_is_read_once_into_its_typed_parts() {
    let config = load(DEPLOYMENT).unwrap();
    assert_eq!(config.deployment.max_changed_rules, Some(7));
    assert!(config.deployment.promotion.enabled);
    assert_eq!(config.deployment.promotion.target, Json::str("PRODUCTION"));
    assert!(config.platform_enabled("splunk"));
    assert!(!config.platform_enabled("elastic"));
    assert!(!config.platform_enabled("sentinel"));
    assert_eq!(config.platform_name("splunk"), Some("Splunk ES"));
    assert_eq!(config.platform_name("elastic"), None);
    let [tenant] = config.tenants("splunk") else {
        panic!("one tenant");
    };
    assert_eq!(tenant.name, "lab");
    assert_eq!(tenant.description, "the lab");
    assert_eq!(
        tenant.strategies,
        Strategies::List(vec!["PREVIEW".into(), "RELEASE".into()])
    );
    assert!(tenant.manual);
    // `setup` stays open: a key the model does not name is kept as it is.
    assert_eq!(
        tenant.setup_value("url").and_then(Json::as_str),
        Some("https://splunk.example:8089")
    );
    assert!(tenant.setup_value("anything_else").is_some());
    assert_eq!(config.modifiers("splunk").as_slice().len(), 1);
    assert!(config.modifiers("elastic").is_empty());
    assert!(config.tenants("elastic").is_empty());
}

#[test]
fn an_empty_configuration_is_the_default() {
    assert_eq!(Config::from_tree(&Json::Null).unwrap(), Config::default());
    assert_eq!(load("").unwrap(), Config::default());
}

#[test]
fn a_strategy_is_preview_or_release_and_a_list_has_one() {
    let head =
        "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nname = \"a\"\n";
    for (line, key) in [
        ("strategies = 5", "tenants.0.strategies"),
        ("strategies = true", "tenants.0.strategies"),
        ("strategies = { a = 1 }", "tenants.0.strategies"),
        ("strategies = []", "tenants.0.strategies"),
        ("strategies = \"STAGING\"", "tenants.0.strategies"),
        (
            "strategies = [\"PREVIEW\", \"STAGING\"]",
            "tenants.0.strategies.1",
        ),
    ] {
        let (file, found) = refused(&format!("{head}{line}\n"));
        assert_eq!(
            (file.as_str(), found.as_str()),
            ("platforms/splunk.toml", key),
            "{line}"
        );
    }
    let ok = load(&format!(
        "{head}strategies = [\" preview \", \"Release\"]\n"
    ))
    .unwrap();
    assert_eq!(ok.tenants("splunk").len(), 1);
}

/// `--strategy` takes `PREVIEW, RELEASE` in one string; a tenant's
/// `strategies` always has, and an empty one names none.
#[test]
fn a_strategy_string_may_hold_several_separated_by_commas() {
    let head =
        "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nname = \"a\"\n";
    for line in [
        "strategies = \"PREVIEW, RELEASE\"",
        "strategies = [\"preview, Release\"]",
        "strategies = \"\"",
        "strategies = \"PREVIEW,\"",
    ] {
        load(&format!("{head}{line}\n")).unwrap_or_else(|error| panic!("{line}: {error}"));
    }
    let (_, key) = refused(&format!("{head}strategies = \"PREVIEW, STAGING\"\n"));
    assert_eq!(key, "tenants.0.strategies");
}

#[test]
fn one_strategy_as_a_string_is_kept_as_written() {
    let config = load(
        "[platforms.splunk.platform]\nenabled = true\n\
         [[platforms.splunk.tenants]]\nname = \"a\"\nstrategies = \"PREVIEW\"\n",
    )
    .unwrap();
    assert_eq!(
        config.tenants("splunk")[0].strategies,
        Strategies::One("PREVIEW".into())
    );
}

#[test]
fn a_key_of_the_wrong_type_is_refused_with_its_file_and_key() {
    for (text, file, key) in [
        (
            "[deployment.deployment]\nmax_changed_rules = -1\n",
            "deployment.toml",
            "deployment.max_changed_rules",
        ),
        (
            "[deployment.deployment]\nmax_changed_rules = \"many\"\n",
            "deployment.toml",
            "deployment.max_changed_rules",
        ),
        (
            "[deployment.promotion]\nenabled = \"yes\"\n",
            "deployment.toml",
            "promotion.enabled",
        ),
        (
            "[platforms.splunk.platform]\nenabled = \"true\"\n",
            "platforms/splunk.toml",
            "platform.enabled",
        ),
        (
            "[platforms.splunk.platform]\nenabled = true\n[platforms.splunk]\ntenants = \"lab\"\n",
            "platforms/splunk.toml",
            "tenants",
        ),
        (
            "[platforms.splunk.platform]\nenabled = true\n[platforms.splunk]\ntenants = [1]\n",
            "platforms/splunk.toml",
            "tenants.0",
        ),
        (
            "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nname = \"a\"\n[[platforms.splunk.tenants]]\nname = 4\n",
            "platforms/splunk.toml",
            "tenants.1.name",
        ),
        (
            "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nmanual = \"no\"\nname = \"a\"\n",
            "platforms/splunk.toml",
            "tenants.0.manual",
        ),
        (
            "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nname = \"a\"\nsetup = \"x\"\n",
            "platforms/splunk.toml",
            "tenants.0.setup",
        ),
        (
            "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nname = \"a\"\nstrategies = [1]\n",
            "platforms/splunk.toml",
            "tenants.0.strategies",
        ),
        (
            "[platforms.splunk.platform]\nenabled = true\n[platforms.splunk]\nmodifiers = [1]\n",
            "platforms/splunk.toml",
            "modifiers.0",
        ),
        ("[platforms]\nsplunk = 1\n", "platforms/splunk.toml", ""),
        ("deployment = 1\n", "deployment.toml", ""),
    ] {
        assert_eq!(refused(text), (file.to_owned(), key.to_owned()), "{text}");
    }
}

/// A platform file's `[[modifiers]]` are read and checked when the
/// configuration loads: an enabled platform with a modifier that cannot
/// apply, or one in the old `modifications` syntax, does not load, under the
/// modifier's own code; a disabled one is left out.
#[test]
fn a_modifier_that_cannot_apply_stops_the_load() {
    let enabled = "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nname = \"core\"\n";
    let cases = [
        (
            "[[platforms.splunk.modifiers]]\nconditions = { default = true }\nmodifications = { query = \"prefix::x\" }\n",
            "modifier_legacy_syntax",
            "modifiers.0.modifications",
        ),
        (
            "[[platforms.splunk.modifiers]]\nconditions = { tenants = [\"es\"] }\nset = { query = \"x\" }\n",
            "modifier_invalid",
            "modifiers.0.conditions.tenants.0",
        ),
        (
            "[[platforms.splunk.modifiers]]\nconditions = { default = true }\nprefix = { scheduling = \"x\" }\n",
            "modifier_invalid",
            "modifiers.0.prefix.scheduling",
        ),
    ];
    for (modifier, code, key) in cases {
        let error = load(&format!("{enabled}{modifier}")).unwrap_err();
        assert_eq!(
            (error.code(), error.key.as_str()),
            (code, key),
            "{modifier}"
        );
        assert_eq!(error.file, "platforms/splunk.toml");
        let disabled = load(&format!(
            "[platforms.splunk.platform]\nenabled = false\n{modifier}"
        ))
        .unwrap();
        assert!(disabled.platform("splunk").is_none());
    }
    let error = load("[[deployment.statuses]]\nname = \"STAGING\"\nstrategy = \"PREVIEW\"\n[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.modifiers]]\nconditions = { status = [\"STAGNG\"] }\nset = { query = \"x\" }\n")
        .unwrap_err();
    assert_eq!(error.key, "modifiers.0.conditions.status.0");
}

#[test]
fn a_tenant_in_a_file_has_a_name() {
    let (file, key) = refused(
        "[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nsetup = {}\n",
    );
    assert_eq!(
        (file.as_str(), key.as_str()),
        ("platforms/splunk.toml", "tenants.0.name")
    );
    // Built outside a file, a tenant may leave it out.
    let tenant = Tenant::from_json(&tree("setup = { a = 1 }\n")).unwrap();
    assert_eq!(tenant.name, "");
    assert!(tenant.setup_value("a").is_some());
}

#[test]
fn the_message_names_the_file_the_key_and_the_fault() {
    let error = load("[platforms.splunk.platform]\nenabled = true\n[[platforms.splunk.tenants]]\nname = \"a\"\nmanual = \"no\"\n").unwrap_err();
    let text = error.to_string();
    assert!(
        text.starts_with("platforms/splunk.toml: tenants.0.manual: invalid type: string"),
        "{text}"
    );
}

#[test]
fn a_setup_value_that_is_null_is_not_set() {
    let tenant = Tenant {
        setup: Json::object([("a", Json::Null), ("b", Json::str("x"))]),
        ..Tenant::default()
    };
    assert!(tenant.setup_value("a").is_none());
    assert!(tenant.setup_value("c").is_none());
    assert_eq!(tenant.setup_value("b"), Some(&Json::str("x")));
}

#[test]
fn a_tenants_backtest_table_is_kept_as_written_beside_its_setup() {
    let config = load(
        r#"
[platforms.datadog.platform]
enabled = true

[[platforms.datadog.tenants]]
name = "eu"
[platforms.datadog.tenants.setup]
api_key = "$DD_KEY"
[platforms.datadog.tenants.backtest]
app_key = "$RO_APP"
native_jobs = true

[[platforms.datadog.tenants]]
name = "us"
[platforms.datadog.tenants.setup]
api_key = "$DD_KEY"
"#,
    )
    .unwrap();
    let tenants = config.tenants("datadog");
    assert_eq!(
        tenants[0].backtest,
        Json::object([
            ("app_key", Json::str("$RO_APP")),
            ("native_jobs", Json::Bool(true))
        ])
    );
    assert_eq!(
        tenants[0].setup,
        Json::object([("api_key", Json::str("$DD_KEY"))])
    );
    // A tenant with no table has none: null, as a tenant with no setup.
    assert_eq!(tenants[1].backtest, Json::Null);
}

#[test]
fn a_backtest_table_that_is_not_a_table_is_refused_at_its_key() {
    let (file, key) = refused(
        r#"
[platforms.datadog.platform]
enabled = true

[[platforms.datadog.tenants]]
name = "eu"
backtest = "native"
"#,
    );
    assert_eq!(file, "platforms/datadog.toml");
    assert!(key.ends_with("backtest"), "{key}");
}

#[test]
fn a_platform_that_is_off_does_not_stop_the_load() {
    let config = load(
        "[platforms.splunk]\ntenants = \"lab\"\n\
         [platforms.elastic.platform]\nenabled = true\n",
    )
    .unwrap();
    // The faulty file of a platform that is not enabled is left out.
    assert!(config.platform("splunk").is_none());
    assert!(config.platform_enabled("elastic"));
    // Its own `enabled` of the wrong type is a fault, whatever it meant.
    let (file, key) = refused("[platforms.splunk.platform]\nenabled = \"yes\"\n");
    assert_eq!(
        (file.as_str(), key.as_str()),
        ("platforms/splunk.toml", "platform.enabled")
    );
}

#[test]
fn a_tenant_name_that_is_padded_or_taken_stops_the_configuration() {
    let load = |tenants: &str, enabled: bool| {
        load(&format!(
            "[platforms.splunk.platform]\nenabled = {enabled}\n{tenants}"
        ))
    };
    let table = |name: &str| format!("[[platforms.splunk.tenants]]\nname = \"{name}\"\n");
    let error = load(&(table("lab") + &table("lab")), true).unwrap_err();
    assert_eq!(
        (error.code(), error.to_string()),
        (
            "tenant_duplicate_name",
            "platforms/splunk.toml: tenants.1.name: two [[tenants]] are named \"lab\": give \
             each tenant its own name"
                .to_owned()
        )
    );
    let error = load(&table("lab "), true).unwrap_err();
    assert_eq!(error.code(), "tenant_name_padded");
    assert!(load(&(table("lab") + &table("Lab")), true).is_ok());
    // As any fault of a platform that is not enabled: the run goes on
    // without it, and `opentide validate` reports it.
    let config = load(&(table("lab") + &table("lab")), false).unwrap();
    assert!(config.tenants("splunk").is_empty());
}
