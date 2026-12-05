//! A configuration folder from the models: the files of
//! `.opentide/configurations/`, written as TOML.
//!
//! [`configuration`] draws `deployment.toml` (statuses with their
//! strategies, promotion, responders), `sharing.toml` (MISP connectors)
//! and a file for each of up to four platforms: tenants (with
//! `strategies`, `manual`, a `setup` of environment references like `$NAME`
//! and `${NAME}`, an Elastic stack's `url`, `space` and `version`) and
//! modifiers. About 80% of the folders are valid; in the rest one field of
//! one file is wrong ([`fault`](super::fault)).

use opentide_core::json::Json;
use opentide_schema::configuration::resolve::Folder;

use super::fault::{self, Fault};
use super::{Draw, render};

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
            entries.push(("source_id", Json::Str(draw.slug())));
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
                entries.push(("policies", list(&["opentide managed detections"])));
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
            let strategies: &[&str] = match draw.below(3) {
                0 => &["PREVIEW"],
                1 => &["RELEASE"],
                _ => &["PREVIEW", "RELEASE"],
            };
            map.insert("strategies".to_owned(), list(strategies));
        }
        if draw.chance(1, 4) {
            map.insert("manual".to_owned(), Json::Bool(true));
        }
        map.insert("setup".to_owned(), setup(draw, platform));
    }
    tenant
}

/// A modifier: conditions, and the keys it sets.
fn modifier(draw: &mut Draw<'_, '_>) -> Json {
    let conditions = match draw.below(3) {
        0 => Json::object([("default", Json::Bool(true))]),
        1 => Json::object([("status", list(&["STAGING"]))]),
        _ => Json::object([
            ("status", list(&["DEVELOPMENT", "STAGING"])),
            ("flags", list(&["noisy"])),
        ]),
    };
    let mut modifier = Json::object([
        ("conditions", conditions),
        (
            "modifications",
            Json::object([("severity", s("low")), ("title", s("prefix::Staging "))]),
        ),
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
            let modifiers = (0..count).map(|_| modifier(draw)).collect();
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

fn render_file(path: &str, value: Json) -> File {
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
