//! A configuration folder from the models: the files of
//! `.opentide/configurations/`, written as TOML.
//!
//! [`configuration`] draws `deployment.toml` (statuses with their
//! strategies, promotion, responders), `sharing.toml` (MISP connectors)
//! and a file for each of up to four platforms: tenants (with
//! `strategies`, `manual`, a `setup` of environment references like `$NAME`
//! and `${NAME}`, an Elastic stack's `url`, `space` and `version`) and
//! modifiers. About 80% of the folders are valid; in the rest one field of
//! one file is wrong ([`fault`]).

use opentide_core::json::Json;
use opentide_schema::configuration::resolve::Folder;

use super::fault::{self, Fault};
use super::{Draw, render};
use crate::choose;

/// One file of the folder.
#[derive(Debug, Clone)]
pub struct File {
    /// Its path under `configurations/` (`deployment.toml`,
    /// `platforms/splunk.toml`).
    pub path: String,
    /// The tree, after the fault when this is the broken file.
    pub value: Json,
    /// The TOML text.
    pub text: String,
}

/// A generated folder.
#[derive(Debug, Clone, Default)]
pub struct Config {
    /// The files, in the order they were drawn.
    pub files: Vec<File>,
    /// The broken file and field; `None` for a valid folder.
    pub fault: Option<(String, Fault)>,
}

impl Config {
    /// The folder as the resolver reads it, with `platforms` there whether
    /// or not a file is (the resolver tells an empty folder from none).
    pub fn folder(&self, path: &str) -> Folder {
        Folder {
            path: path.to_owned(),
            files: self
                .files
                .iter()
                .map(|file| (file.path.clone(), file.text.clone()))
                .collect(),
            folders: vec!["platforms".to_owned()],
        }
    }

    /// The text of the file at `path`.
    pub fn text(&self, path: &str) -> Option<&str> {
        self.files
            .iter()
            .find(|file| file.path == path)
            .map(|file| file.text.as_str())
    }
}

/// The rate of faults: one folder in `FAULT_ONE_IN` has a field wrong.
pub const FAULT_ONE_IN: u8 = 5;

const STRATEGIES: &[&str] = &["INERT", "PREVIEW", "RELEASE", "DISABLEMENT", "DELETION"];

const STATUS_NAMES: &[&str] = &[
    "DESIGN",
    "DEVELOPMENT",
    "STAGING",
    "ACCEPTANCE",
    "PRODUCTION",
    "DISABLED",
    "REMOVED",
];

fn s(text: &str) -> Json {
    Json::str(text)
}

fn list(items: &[&str]) -> Json {
    Json::Array(items.iter().map(|item| Json::str(*item)).collect())
}

/// A credential: an environment reference, in either spelling.
fn secret(draw: &mut Draw<'_, '_>, name: &str) -> Json {
    if draw.flip() {
        Json::Str(format!("${name}"))
    } else {
        Json::Str(format!("${{{name}}}"))
    }
}

fn ssl(draw: &mut Draw<'_, '_>) -> Json {
    if draw.chance(1, 5) {
        Json::str("$SSL_CA_BUNDLE")
    } else {
        Json::Bool(draw.chance(4, 5))
    }
}

/// The `setup` table of a tenant of `platform`.
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each of the 14 platforms' setup tables"
)]
fn setup(draw: &mut Draw<'_, '_>, platform: &str) -> Json {
    let mut entries: Vec<(&str, Json)> = Vec::new();
    match platform {
        "sentinel" => {
            entries.push(("resource_group", Json::Str(draw.slug())));
            entries.push(("workspace_name", Json::Str(draw.slug())));
            entries.push(("workspace_id", secret(draw, "AZURE_WORKSPACE_ID")));
            entries.push(("azure_tenant_id", secret(draw, "AZURE_TENANT_ID")));
            entries.push((
                "azure_subscription_id",
                secret(draw, "AZURE_SUBSCRIPTION_ID"),
            ));
            entries.push(("azure_client_id", secret(draw, "AZURE_CLIENT_ID")));
            if draw.chance(1, 3) {
                entries.push(("auth", s("oidc")));
                entries.push((
                    "azure_oidc_request_url",
                    secret(draw, "ACTIONS_ID_TOKEN_REQUEST_URL"),
                ));
                entries.push((
                    "azure_oidc_request_token",
                    secret(draw, "ACTIONS_ID_TOKEN_REQUEST_TOKEN"),
                ));
            } else {
                entries.push(("azure_client_secret", secret(draw, "AZURE_CLIENT_SECRET")));
            }
        }
        "microsoft_defender" => {
            entries.push(("tenant_id", secret(draw, "MDE_TENANT_ID")));
            entries.push(("client_id", secret(draw, "MDE_CLIENT_ID")));
            if draw.chance(1, 3) {
                entries.push(("auth", s("oidc")));
                entries.push((
                    "oidc_request_url",
                    secret(draw, "ACTIONS_ID_TOKEN_REQUEST_URL"),
                ));
                entries.push((
                    "oidc_request_token",
                    secret(draw, "ACTIONS_ID_TOKEN_REQUEST_TOKEN"),
                ));
            } else {
                entries.push(("client_secret", secret(draw, "MDE_CLIENT_SECRET")));
            }
        }
        "splunk" => {
            entries.push(("url", secret(draw, "SPLUNK_URL")));
            entries.push(("port", Json::Int(8089)));
            entries.push(("token", secret(draw, "SPLUNK_TOKEN")));
            entries.push(("app", s("search")));
            if draw.flip() {
                entries.push(("enterprise_security", Json::Bool(draw.flip())));
            }
            if draw.chance(1, 3) {
                entries.push(("actions_enabled", list(&["notable"])));
            }
        }
        "sentinel_one" => {
            entries.push(("url", Json::Str(draw.url())));
            entries.push(("account_id", Json::Int(draw.range(1, 999_999))));
            entries.push(("api_token", secret(draw, "SENTINEL_ONE_API_TOKEN")));
        }
        "crowdstrike" => {
            entries.push(("api", s("api.crowdstrike.com")));
            entries.push(("customer_id", Json::Str(draw.uuid())));
            entries.push(("client_id", secret(draw, "CROWDSTRIKE_CLIENT_ID")));
            entries.push(("client_secret", secret(draw, "CROWDSTRIKE_CLIENT_SECRET")));
        }
        "harfanglab" => {
            entries.push(("url", Json::Str(draw.url())));
            entries.push(("api_token", secret(draw, "HARFANGLAB_API_TOKEN")));
            // #4207: a source of one kind, or of each. A valid configuration resolves without a
            // finding, so it sets neither nothing (`missing_field`) nor the deprecated
            // `source_id` (`harfanglab_source_id_deprecated`, a warning): the schema's and the
            // compiler's tests hold those.
            let keys: &[&str] = choose!(*draw;
                3 => &["sigma_source_id"],
                2 => &["yara_source_id"],
                else 3 => &["sigma_source_id", "yara_source_id"],
            );
            for key in keys {
                entries.push((*key, Json::Str(draw.slug())));
            }
        }
        "carbon_black_cloud" => {
            entries.push(("url", secret(draw, "CBC_URL")));
            entries.push(("org_key", secret(draw, "CBC_ORG_KEY")));
            entries.push(("token", secret(draw, "CBC_TOKEN")));
            entries.push(("watchlist", s("opentide")));
        }
        "elastic" => {
            // A stack: Kibana, Elasticsearch, a space, the version it runs.
            entries.push(("url", Json::Str(draw.url())));
            entries.push(("elasticsearch_url", Json::Str(draw.url())));
            entries.push(("api_key", secret(draw, "ELASTIC_API_KEY")));
            if draw.flip() {
                entries.push(("space", Json::Str(draw.word().to_owned())));
            }
            if draw.flip() {
                entries.push(("index", list(&["logs-*", "winlogbeat-*"])));
            }
            if draw.chance(1, 3) {
                entries.push(("tags", list(&["soc-prod"])));
            }
            if draw.flip() {
                entries.push(("suppression", Json::Bool(draw.flip())));
            }
            if draw.chance(1, 2) {
                entries.push((
                    "version",
                    Json::Str(format!("{}.{}", draw.range(7, 9), draw.range(0, 17))),
                ));
            }
        }
        "sysdig" => {
            entries.push(("url", Json::Str(draw.url())));
            entries.push(("api_token", secret(draw, "SYSDIG_SECURE_API_TOKEN")));
            if draw.flip() {
                // sysdig-1.1: a flat list of `{ id, name }`.
                let policy = Json::object([
                    ("id", Json::Int(7)),
                    ("name", s("opentide managed detections")),
                ]);
                entries.push(("policies", Json::Array(vec![policy])));
            }
            if draw.flip() {
                entries.push(("tags", list(&["opentide"])));
            }
        }
        "bitdefender" => {
            entries.push(("url", Json::Str(draw.url())));
            entries.push(("api_key", secret(draw, "GRAVITYZONE_API_KEY")));
            entries.push(("key_type", s("personal")));
            entries.push(("automatic_actions", Json::Bool(draw.flip())));
        }
        "graylog" => {
            entries.push(("url", Json::Str(draw.url())));
            entries.push(("token", secret(draw, "GRAYLOG_TOKEN")));
            entries.push(("allow_leading_wildcard", Json::Bool(draw.flip())));
            if draw.flip() {
                entries.push(("streams", list(&["sysmon"])));
            }
        }
        "exabeam" => {
            entries.push(("region", s("eu")));
            entries.push(("client_id", secret(draw, "EXABEAM_CLIENT_ID")));
            entries.push(("client_secret", secret(draw, "EXABEAM_CLIENT_SECRET")));
            entries.push(("test_mode", Json::Bool(draw.flip())));
        }
        "google_secops" => {
            entries.push(("project", Json::Str(draw.slug())));
            entries.push(("location", s("eu")));
            entries.push(("instance", Json::Str(draw.uuid())));
            entries.push(("credentials", secret(draw, "GOOGLE_SECOPS_CREDENTIALS")));
            if draw.flip() {
                entries.push(("deletion", s("archive")));
            }
        }
        "datadog" => {
            entries.push(("site", s("datadoghq.eu")));
            entries.push(("api_key", secret(draw, "DD_API_KEY")));
            entries.push(("app_key", secret(draw, "DD_APP_KEY")));
        }
        _ => {}
    }
    // `site` and `region` name a service, not an endpoint: no `ssl` there.
    if !matches!(platform, "datadog" | "exabeam" | "google_secops") && draw.flip() {
        entries.insert(0, ("ssl", ssl(draw)));
    }
    Json::object(entries)
}

/// A tenant of `platform`.
fn tenant(draw: &mut Draw<'_, '_>, platform: &str) -> Json {
    let mut tenant = Json::object([("name", Json::Str(draw.slug()))]);
    if let Json::Object(map) = &mut tenant {
        if draw.flip() {
            map.insert("description".to_owned(), Json::Str(draw.text()));
        }
        if draw.flip() {
            let strategies = choose!(*draw;
                1 => list(&["PREVIEW"]),
                1 => list(&["RELEASE"]),
                else 1 => list(&["PREVIEW", "RELEASE"]),
            );
            map.insert("strategies".to_owned(), strategies);
        }
        if draw.chance(1, 4) {
            map.insert("manual".to_owned(), Json::Bool(true));
        }
        map.insert("setup".to_owned(), setup(draw, platform));
    }
    tenant
}

/// The one edit a modifier of `platform` makes: an operation table, the
/// field and its value. The field is optional in the platform's block model,
/// or text, so the edit is one the model accepts (`unset` of an optional
/// field; Crowdstrike's blocks have none, so it prefixes the `query`).
fn edit(platform: &str) -> (&'static str, &'static str, Json) {
    let field = match platform {
        "sentinel" => "template",
        "microsoft_defender" => "alert",
        "splunk" => "trigger",
        "sentinel_one" => "response",
        "crowdstrike" => return ("prefix", "query", s("Staging ")),
        "elastic" => "query",
        "graylog" => "priority",
        "exabeam" => "delay",
        "google_secops" => "setup",
        "datadog" => "message",
        // harfanglab, carbon_black_cloud, sysdig, bitdefender
        _ => "tags",
    };
    ("unset", field, Json::Bool(true))
}

/// A modifier of `platform`: conditions, and one edit. A status condition
/// names the statuses every drawn `deployment.toml` has: a status the
/// workspace does not define is `modifier_invalid`.
fn modifier(draw: &mut Draw<'_, '_>, platform: &str) -> Json {
    let conditions = choose!(*draw;
        1 => Json::object([("default", Json::Bool(true))]),
        1 => Json::object([("status", list(&["PRODUCTION"]))]),
        else 1 => Json::object([
            ("status", list(&["DEVELOPMENT", "PRODUCTION"])),
            ("flags", list(&["noisy"])),
        ]),
    );
    let (operation, field, value) = edit(platform);
    let mut modifier = Json::object([
        ("conditions", conditions),
        (operation, Json::object([(field, value)])),
    ]);
    if let Json::Object(map) = &mut modifier {
        if draw.flip() {
            map.insert("name".to_owned(), Json::Str(draw.name()));
        }
        if draw.flip() {
            map.insert("description".to_owned(), Json::Str(draw.text()));
        }
    }
    modifier
}

fn platform_file(draw: &mut Draw<'_, '_>, platform: &str) -> Json {
    let mut identity = Json::object([("enabled", Json::Bool(draw.chance(3, 4)))]);
    if let Json::Object(map) = &mut identity {
        if draw.flip() {
            map.insert("name".to_owned(), Json::Str(draw.name()));
        }
        if draw.flip() {
            map.insert("description".to_owned(), Json::Str(draw.text()));
        }
    }
    let mut file = Json::object([("platform", identity)]);
    if let Json::Object(map) = &mut file {
        if draw.chance(1, 2) {
            let count = 1 + draw.below(2);
            let modifiers = (0..count).map(|_| modifier(draw, platform)).collect();
            map.insert("modifiers".to_owned(), Json::Array(modifiers));
        }
        if draw.chance(2, 3) {
            // Two tenants are two stacks, accounts or workspaces.
            let count = 1 + draw.below(2);
            let mut tenants: Vec<Json> = Vec::new();
            for _ in 0..count {
                let mut one = tenant(draw, platform);
                // Names are unique within a file.
                if let Json::Object(fields) = &mut one {
                    let name = format!("{}-{}", draw.slug(), tenants.len());
                    fields.insert("name".to_owned(), Json::Str(name));
                }
                tenants.push(one);
            }
            map.insert("tenants".to_owned(), Json::Array(tenants));
        }
    }
    file
}

/// A file of `platform` that is on, with one tenant.
pub(super) fn enabled_platform(draw: &mut Draw<'_, '_>, platform: &str) -> Json {
    let tenant = tenant(draw, platform);
    Json::object([
        ("platform", Json::object([("enabled", Json::Bool(true))])),
        ("tenants", Json::Array(vec![tenant])),
    ])
}

fn deployment(draw: &mut Draw<'_, '_>) -> Json {
    // A status for every strategy, then more: promotion needs a RELEASE one.
    let mut statuses: Vec<Json> = vec![
        Json::object([
            ("name", s("DEVELOPMENT")),
            ("description", Json::Str(draw.text())),
            ("strategy", s("PREVIEW")),
        ]),
        Json::object([
            ("name", s("PRODUCTION")),
            ("description", Json::Str(draw.text())),
            ("strategy", s("RELEASE")),
        ]),
    ];
    for name in STATUS_NAMES {
        if matches!(*name, "DEVELOPMENT" | "PRODUCTION") || !draw.chance(1, 2) {
            continue;
        }
        statuses.push(Json::object([
            ("name", s(name)),
            ("description", Json::Str(draw.text())),
            ("strategy", s(draw.pick(STRATEGIES))),
        ]));
    }
    let responders = draw.count(3);
    let teams: Vec<String> = (0..responders)
        .map(|index| format!("{}-{index}", draw.word()))
        .collect();
    let mut deployment = Json::object::<String>([]);
    if let Json::Object(map) = &mut deployment {
        // A root key goes above every table (the file's own warning).
        if let Some(first) = teams.first()
            && draw.flip()
        {
            map.insert("default_responders".to_owned(), Json::Str(first.clone()));
        }
        map.insert("statuses".to_owned(), Json::Array(statuses));
        if draw.flip() {
            map.insert(
                "promotion".to_owned(),
                Json::object([
                    ("enabled", Json::Bool(draw.flip())),
                    ("promotion_target", s("PRODUCTION")),
                ]),
            );
        }
        if draw.flip() {
            map.insert(
                "deployment".to_owned(),
                Json::object([("max_changed_rules", Json::Int(draw.range(0, 500)))]),
            );
        }
        if !teams.is_empty() {
            map.insert(
                "responders".to_owned(),
                Json::Array(
                    teams
                        .iter()
                        .map(|team| {
                            Json::object([
                                ("name", Json::Str(team.clone())),
                                ("description", Json::Str(draw.text())),
                            ])
                        })
                        .collect(),
                ),
            );
        }
    }
    deployment
}

fn sharing(draw: &mut Draw<'_, '_>) -> Json {
    let count = 1 + draw.below(2);
    let connectors = (0..count)
        .map(|index| {
            let mut connector = Json::object([
                ("name", Json::Str(format!("misp-{}-{index}", draw.word()))),
                ("url", Json::Str(draw.url())),
                ("api_key", Json::Str(format!("${{MISP_KEY_{index}}}"))),
                (
                    "max_tlp",
                    s(draw.pick(&["clear", "green", "amber", "amber+strict", "red"])),
                ),
            ]);
            if let Json::Object(map) = &mut connector {
                if draw.flip() {
                    map.insert("enabled".to_owned(), Json::Bool(draw.flip()));
                }
                if draw.flip() {
                    map.insert("object_types".to_owned(), list(&["rule", "threat"]));
                }
                if draw.flip() {
                    map.insert("rule_statuses".to_owned(), list(&["PRODUCTION"]));
                }
                if draw.chance(1, 3) {
                    map.insert("organisation_uuid".to_owned(), Json::Str(draw.uuid()));
                }
                if draw.flip() {
                    map.insert("publish".to_owned(), Json::Bool(draw.flip()));
                }
                if draw.flip() {
                    map.insert("verify_ssl".to_owned(), Json::Bool(draw.flip()));
                }
            }
            connector
        })
        .collect();
    Json::object([("misp", Json::Array(connectors))])
}

/// A `lint.toml`'s tree: the sections `parse_lint_config` reads. Not part of
/// a [`configuration`] folder (the folder check warns that the file has no
/// model); the lint settings are read from it apart.
pub fn lint(draw: &mut Draw<'_, '_>) -> Json {
    let mut lint = Json::object::<String>([]);
    if let Json::Object(map) = &mut lint {
        if draw.flip() {
            map.insert(
                "filenames".to_owned(),
                Json::object([
                    ("enabled", Json::Bool(draw.flip())),
                    ("style", s(draw.pick(&["slug", "uuid"]))),
                ]),
            );
        }
        if draw.flip() {
            map.insert(
                "metadata".to_owned(),
                Json::object([
                    ("enabled", Json::Bool(draw.flip())),
                    ("required", list(&["author", "organisation"])),
                ]),
            );
        }
        if draw.flip() {
            map.insert(
                "recommended".to_owned(),
                Json::object([("enabled", Json::Bool(draw.flip()))]),
            );
        }
        if draw.flip() {
            map.insert(
                "placeholders".to_owned(),
                Json::object([("enabled", Json::Bool(draw.flip()))]),
            );
        }
    }
    lint
}

pub(super) fn render_file(path: &str, value: Json) -> File {
    let text = render::toml(&value);
    File {
        path: path.to_owned(),
        value,
        text,
    }
}

/// A configuration folder: valid, or with one field of one file wrong.
pub fn configuration(draw: &mut Draw<'_, '_>) -> Config {
    let faulty = draw.chance(1, FAULT_ONE_IN);
    build(draw, faulty)
}

/// A valid configuration folder.
pub fn configuration_without_fault(draw: &mut Draw<'_, '_>) -> Config {
    build(draw, false)
}

fn build(draw: &mut Draw<'_, '_>, faulty: bool) -> Config {
    let mut values: Vec<(String, Json)> = Vec::new();
    if draw.chance(2, 3) {
        values.push(("deployment.toml".to_owned(), deployment(draw)));
    }
    if draw.chance(1, 3) {
        values.push(("sharing.toml".to_owned(), sharing(draw)));
    }
    let platforms: Vec<&str> = opentide_schema::platforms::PLATFORMS
        .iter()
        .map(|platform| platform.id)
        .collect();
    for _ in 0..draw.below(5) {
        let platform = draw.pick(&platforms);
        let path = format!("platforms/{platform}.toml");
        if values.iter().any(|(existing, _)| *existing == path) {
            continue;
        }
        let file = platform_file(draw, platform);
        values.push((path, file));
    }
    let mut fault = None;
    if faulty && !values.is_empty() {
        let index = draw.below(values.len());
        if let Some((path, value)) = values.get_mut(index)
            && let Some(broken) = fault::inject(draw, value)
        {
            fault = Some((path.clone(), broken));
        }
    }
    Config {
        files: values
            .into_iter()
            .map(|(path, value)| render_file(&path, value))
            .collect(),
        fault,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use arbitrary::Unstructured;

    use super::*;

    fn seeded(seed: u32) -> Vec<u8> {
        let mut x = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..256)
            .map(|_| {
                x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                x.to_be_bytes()[0]
            })
            .collect()
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("config.rs"),
            0x827a_62c4_1e6c_9e7b,
            |written| {
                for seed in 0..3_000 {
                    let data = seeded(seed);
                    written.add(&configuration(&mut Draw::new(&mut Unstructured::new(
                        &data,
                    ))));
                }
            },
        );
    }

    /// `f` over 300 seeds, then over no bytes and over all ones.
    fn over_seeds<T>(mut f: impl FnMut(&mut Draw<'_, '_>) -> T) -> Vec<T> {
        let mut all: Vec<T> = (0..300)
            .map(|seed| {
                let data = seeded(seed);
                let mut u = Unstructured::new(&data);
                f(&mut Draw::new(&mut u))
            })
            .collect();
        for data in [&[][..], &[0xff; 256][..]] {
            let mut u = Unstructured::new(data);
            all.push(f(&mut Draw::new(&mut u)));
        }
        all
    }

    fn keys(value: &Json) -> Vec<String> {
        value
            .as_object()
            .map(|map| map.iter().map(|(key, _)| key.clone()).collect())
            .unwrap_or_default()
    }

    fn sizes(values: impl IntoIterator<Item = usize>) -> BTreeSet<usize> {
        values.into_iter().collect()
    }

    fn array_len(value: &Json, key: &str) -> usize {
        value.get(key).and_then(Json::as_array).map_or(0, Vec::len)
    }

    #[test]
    fn a_config_finds_its_text_and_makes_a_folder_of_its_files() {
        let config = Config {
            files: vec![
                File {
                    path: "deployment.toml".to_owned(),
                    value: Json::Null,
                    text: "one".to_owned(),
                },
                File {
                    path: "platforms/splunk.toml".to_owned(),
                    value: Json::Null,
                    text: "two".to_owned(),
                },
            ],
            fault: None,
        };
        assert_eq!(config.text("deployment.toml"), Some("one"));
        assert_eq!(config.text("platforms/splunk.toml"), Some("two"));
        assert_eq!(config.text("sharing.toml"), None);
        let folder = config.folder("/x/configurations");
        assert_eq!(folder.path, "/x/configurations");
        assert_eq!(
            folder
                .files
                .iter()
                .map(|(p, t)| (p.as_str(), t.as_str()))
                .collect::<Vec<_>>(),
            [("deployment.toml", "one"), ("platforms/splunk.toml", "two")]
        );
        assert_eq!(folder.folders, ["platforms"]);
    }

    #[test]
    fn only_the_platforms_with_an_endpoint_get_an_ssl_setting() {
        for platform in opentide_schema::platforms::PLATFORMS {
            let seen: Vec<bool> = over_seeds(|d| setup(d, platform.id).get("ssl").is_some());
            if matches!(platform.id, "datadog" | "exabeam" | "google_secops") {
                assert!(seen.iter().all(|ssl| !ssl), "{}", platform.id);
            } else {
                assert!(seen.contains(&true), "{}", platform.id);
                assert!(seen.contains(&false), "{}", platform.id);
            }
        }
    }

    #[test]
    fn a_tenant_names_one_or_both_strategies() {
        let mut seen: BTreeSet<Vec<String>> = BTreeSet::new();
        for tenant in over_seeds(|d| tenant(d, "splunk")) {
            if let Some(list) = tenant.get("strategies").and_then(Json::as_array) {
                seen.insert(
                    list.iter()
                        .filter_map(|s| s.as_str().map(str::to_owned))
                        .collect(),
                );
            }
        }
        let want: BTreeSet<Vec<String>> = [
            vec!["PREVIEW".to_owned()],
            vec!["RELEASE".to_owned()],
            vec!["PREVIEW".to_owned(), "RELEASE".to_owned()],
        ]
        .into();
        assert_eq!(seen, want);
    }

    #[test]
    fn a_modifier_of_every_platform_is_one_its_model_accepts() {
        use opentide_schema::configuration::modifiers::{Scope, read};
        for platform in opentide_schema::platforms::PLATFORMS {
            for modifier in over_seeds(|d| modifier(d, platform.id)) {
                let (read, findings) = read(
                    &Json::Array(vec![modifier]),
                    Scope {
                        platform: opentide_schema::platforms::PlatformId::parse(platform.id),
                        ..Scope::default()
                    },
                );
                assert!(findings.is_empty(), "{}: {findings:?}", platform.id);
                assert_eq!(read.len(), 1);
            }
        }
    }

    #[test]
    fn a_modifier_has_one_of_three_conditions() {
        let mut seen: BTreeSet<Vec<String>> = BTreeSet::new();
        for modifier in over_seeds(|d| modifier(d, "splunk")) {
            let conditions = modifier.get("conditions").expect("conditions");
            seen.insert(keys(conditions));
        }
        let want: BTreeSet<Vec<String>> = [
            vec!["default".to_owned()],
            vec!["status".to_owned()],
            vec!["status".to_owned(), "flags".to_owned()],
        ]
        .into();
        assert_eq!(seen, want);
        for status in over_seeds(|d| modifier(d, "splunk"))
            .iter()
            .filter_map(|m| m.get("conditions")?.get("status")?.as_array())
        {
            assert!(status.len() <= 2);
        }
    }

    #[test]
    fn a_platform_file_holds_its_identity_and_one_or_two_modifiers_and_tenants() {
        let files = over_seeds(|d| platform_file(d, "elastic"));
        for file in &files {
            let identity = file.get("platform").expect("platform");
            assert!(identity.get("enabled").and_then(Json::as_bool).is_some());
            for key in ["modifiers", "tenants"] {
                if let Some(list) = file.get(key) {
                    assert!((1..=2).contains(&list.as_array().expect("list").len()));
                }
            }
        }
        for key in ["modifiers", "tenants"] {
            assert_eq!(
                sizes(
                    files
                        .iter()
                        .filter(|f| f.get(key).is_some())
                        .map(|f| array_len(f, key))
                ),
                [1, 2].into(),
                "{key}"
            );
        }
        // Tenant names are unique within a file.
        for file in &files {
            let names: Vec<&str> = file
                .get("tenants")
                .and_then(Json::as_array)
                .into_iter()
                .flatten()
                .filter_map(|t| t.get("name")?.as_str())
                .collect();
            assert_eq!(names.iter().collect::<BTreeSet<_>>().len(), names.len());
        }
    }

    #[test]
    fn a_deployment_always_has_development_and_production_and_the_others_by_chance() {
        let all = over_seeds(deployment);
        let names = |value: &Json| -> Vec<String> {
            value
                .get("statuses")
                .and_then(Json::as_array)
                .expect("statuses")
                .iter()
                .filter_map(|s| Some(s.get("name")?.as_str()?.to_owned()))
                .collect()
        };
        for value in &all {
            let names = names(value);
            assert_eq!(&names[..2], ["DEVELOPMENT", "PRODUCTION"]);
            assert_eq!(names.iter().collect::<BTreeSet<_>>().len(), names.len());
        }
        // No bytes: no chance comes up. All ones: every one does.
        let none = deployment(&mut Draw::new(&mut Unstructured::new(&[])));
        assert_eq!(names(&none), ["DEVELOPMENT", "PRODUCTION"]);
        let every = deployment(&mut Draw::new(&mut Unstructured::new(&[0xff; 256])));
        let mut want: Vec<&str> = vec!["DEVELOPMENT", "PRODUCTION"];
        want.extend(
            STATUS_NAMES
                .iter()
                .filter(|n| !matches!(**n, "DEVELOPMENT" | "PRODUCTION")),
        );
        assert_eq!(names(&every), want);
        let seen: BTreeSet<String> = all.iter().flat_map(names).collect();
        assert_eq!(seen, STATUS_NAMES.iter().map(|n| (*n).to_owned()).collect());
    }

    #[test]
    fn responders_are_written_exactly_when_there_are_teams() {
        let none = deployment(&mut Draw::new(&mut Unstructured::new(&[])));
        assert!(none.get("responders").is_none());
        let every = deployment(&mut Draw::new(&mut Unstructured::new(&[0xff; 256])));
        assert_eq!(array_len(&every, "responders"), 3);
        assert!(every.get("default_responders").is_some());
        for value in over_seeds(deployment) {
            let teams = array_len(&value, "responders");
            assert_eq!(value.get("responders").is_some(), teams > 0);
            assert!(teams <= 3);
            if value.get("default_responders").is_some() {
                assert!(teams > 0);
            }
        }
    }

    #[test]
    fn sharing_has_one_or_two_misp_connectors() {
        let all = over_seeds(sharing);
        assert_eq!(
            sizes(all.iter().map(|s| array_len(s, "misp"))),
            [1, 2].into()
        );
        let empty = sharing(&mut Draw::new(&mut Unstructured::new(&[])));
        assert_eq!(array_len(&empty, "misp"), 1);
        let names: Vec<&str> = all
            .iter()
            .flat_map(|s| s.get("misp").and_then(Json::as_array).into_iter().flatten())
            .filter_map(|c| c.get("name")?.as_str())
            .collect();
        assert!(names.iter().all(|n| n.starts_with("misp-")));
    }

    #[test]
    fn lint_is_a_table_with_each_section_now_and_then() {
        let all = over_seeds(lint);
        assert!(all.iter().all(|l| l.as_object().is_some()));
        let seen: BTreeSet<String> = all.iter().flat_map(keys).collect();
        let want: BTreeSet<String> = ["filenames", "metadata", "recommended", "placeholders"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        assert_eq!(seen, want);
        let every = lint(&mut Draw::new(&mut Unstructured::new(&[0xff; 64])));
        assert_eq!(keys(&every).len(), 4);
        assert!(keys(&lint(&mut Draw::new(&mut Unstructured::new(&[])))).is_empty());
    }

    #[test]
    fn a_valid_folder_has_files_and_no_fault_and_one_file_for_each_platform() {
        let all = over_seeds(configuration_without_fault);
        assert!(all.iter().all(|config| config.fault.is_none()));
        assert!(all.iter().any(|config| !config.files.is_empty()));
        assert!(all.iter().any(|config| config.files.len() > 1));
        let mut platforms_in_one = 0;
        for config in &all {
            let paths: Vec<&str> = config.files.iter().map(|f| f.path.as_str()).collect();
            assert_eq!(
                paths.iter().collect::<BTreeSet<_>>().len(),
                paths.len(),
                "{paths:?}"
            );
            for file in &config.files {
                assert_eq!(file.text, render::toml(&file.value));
            }
            platforms_in_one =
                platforms_in_one.max(paths.iter().filter(|p| p.starts_with("platforms/")).count());
        }
        assert!(platforms_in_one >= 2, "{platforms_in_one}");
    }

    #[test]
    fn some_folders_have_a_fault() {
        let all = over_seeds(configuration);
        assert!(all.iter().any(|config| config.fault.is_some()));
        assert!(all.iter().any(|config| config.fault.is_none()));
    }
}
