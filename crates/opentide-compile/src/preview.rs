//! A dry run's payload entries: what each rule would send, or why it would
//! fail.

use opentide_schema::objects::platform::{
    BitdefenderConfig, CarbonBlackConfig, CrowdstrikeConfig, DatadogConfig, ElasticConfig,
    ExabeamConfig, GoogleSecopsConfig, GraylogConfig, HarfangLabConfig, MicrosoftDefenderConfig,
    Rapid7Config, SentinelConfig, SentinelOneConfig, SplunkConfig, SysdigConfig,
};
use opentide_schema::platforms::{Platform, PlatformId, PlatformKey};
use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::compiler::{
    self, Bitdefender, CarbonBlack, Compiler, Datadog, Elastic, Exabeam, GoogleSecops, Graylog,
    GraylogTarget, Sentinel, Sysdig, TenantView,
};
use crate::config::Tenant;
use crate::json::{Json, Object};
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::{Context, bitdefender, datadog, deploy, exabeam, graylog, plan, splunk};

/// The tenant a preview compiles for: exclusions scoped to a tenant name are
/// left out, so the payload is the one any tenant without a tenant-specific
/// exclusion receives.
pub const PREVIEW_TENANT: &str = "corpus-tenant";

/// The [`deployers`] as a pattern on [`PlatformId`]: the platforms whose
/// deploy sends writes compiled from the tenant ([`tenant_writes`]). A test
/// holds it to the registry's flags.
macro_rules! deployer {
    () => {
        PlatformId::MicrosoftDefender
            | PlatformId::Splunk
            | PlatformId::SentinelOne
            | PlatformId::Crowdstrike
            | PlatformId::Harfanglab
            | PlatformId::CarbonBlackCloud
    };
}

/// The platforms whose request body opentide builds from the rule alone,
/// with no tenant, that this crate compiles: those
/// [`compile_offline`] compiles.
pub fn offline() -> Vec<PlatformId> {
    PlatformId::ALL
        .into_iter()
        .filter(|platform| Platform::of(*platform).compiles_offline)
        .collect()
}

/// The request body a deploy would send for `rule` on `platform` with no
/// tenant (`compile_offline`). `None` for one of the [`deployers`], whose
/// body needs the tenant.
pub fn compile_offline(
    cx: &Context<'_>,
    platform: PlatformId,
    rule: &Rule,
) -> Option<Result<Json, CompileError>> {
    Platform::of(platform)
        .compiles_offline
        .then(|| compiler::request(cx, platform, rule, None))
}

/// The `POST /api/events/definitions` request a deploy would send for
/// `rule` on `tenant` (none: aliases left out), built for
/// [`graylog::PREVIEW_VERSION`]: a preview asks no server.
pub(crate) fn graylog_request(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    Graylog::compile(cx, rule, preview_target(tenant))
        .map(|compiled| graylog::create_request(&compiled))
}

/// What a Graylog preview compiles for: [`graylog::PREVIEW_VERSION`], since
/// a preview asks no server, and `tenant` (none: aliases left out).
fn preview_target(tenant: Option<&Tenant>) -> GraylogTarget<'_> {
    GraylogTarget {
        version: graylog::PREVIEW_VERSION,
        tenant,
    }
}

/// The `alertRules` body a Sentinel deploy sends for `rule` to the tenant
/// named `tenant`.
pub(crate) fn sentinel_body(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
) -> Result<Json, CompileError> {
    Sentinel::compile(cx, rule, tenant).map(|compiled| Sentinel::body(&compiled))
}

/// The `createCustomRule` request a deploy sends for `rule` on `tenant`;
/// with none, without the tenant's targets, tags and `companyId`.
pub(crate) fn bitdefender_request(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: Option<&Tenant>,
) -> Result<Json, CompileError> {
    let compiled = Bitdefender::compile(cx, rule, tenant)?;
    Ok(bitdefender::request_body(
        bitdefender::CREATE,
        Bitdefender::body(&compiled),
    ))
}

/// The platforms whose deployer builds the body from the tenant (and, for
/// Defender, SentinelOne and CrowdStrike, the deployment state): those
/// [`compile_tenant`] builds writes for.
pub fn deployers() -> Vec<PlatformId> {
    PlatformId::ALL
        .into_iter()
        .filter(|platform| {
            let spec = Platform::of(*platform);
            spec.deploys && !spec.compiles_offline
        })
        .collect()
}

/// What a deployer's body depends on besides the rule and the tenant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Inputs {
    /// The id the deployment state records for the rule on the tenant.
    pub known: Option<String>,
    /// Splunk's schedule minute and hour; `None` in a dry run, which shows
    /// `<send-time:minute>` and `<send-time:hour>` where a deploy draws or
    /// reads them as it sends.
    pub clock: Option<splunk::Clock>,
    /// Carbon Black's report timestamp (UNIX seconds); `None` in a dry run,
    /// which shows `<send-time:timestamp>`.
    pub timestamp: Option<i64>,
}

impl Inputs {
    /// What a dry run knows of a deploy to one tenant: the id the deployment
    /// state records, and nothing a deploy learns only as it sends.
    pub fn dry_run(known: Option<String>) -> Self {
        Self {
            known,
            clock: None,
            timestamp: None,
        }
    }
}

/// What a deploy sends for `rule` on `platform` to the tenant named
/// `tenant`: the body (Sentinel, Elastic, Sysdig) or the writes, in order
/// (the deployers), the platform's `[[modifiers]]` for that tenant applied
/// (`sent_to`).
///
/// # Errors
///
/// The rule does not compile for the tenant, or a modifier cannot apply to
/// it.
pub fn compile_tenant(
    cx: &Context<'_>,
    platform: PlatformId,
    rule: &Rule,
    tenant: &str,
    inputs: &Inputs,
) -> Result<Json, CompileError> {
    let sent = sent_to(cx, platform, rule, tenant)?;
    let known = deploy::tenant(cx, &platform.into(), tenant);
    let view = TenantView {
        name: tenant,
        table: known,
        inputs,
    };
    compiler::request(cx, platform, &sent, Some(view))
}

/// The writes a deploy sends for `rule` on one of the [`deployers`] to the
/// tenant named `tenant`, whose table is `config`, in order:
/// `[{"method", "url", "body"}]`. `[]` when there is nothing to send.
fn tenant_writes(
    cx: &Context<'_>,
    platform: PlatformId,
    rule: &Rule,
    tenant: &str,
    config: &Tenant,
    inputs: &Inputs,
) -> Result<Json, CompileError> {
    match platform {
        deployer!() => {
            let view = TenantView {
                name: tenant,
                table: Some(config),
                inputs,
            };
            compiler::request(cx, platform, rule, Some(view))
        }
        // Not a deployer: a request, never writes (callers never send one).
        PlatformId::Sentinel
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Graylog
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Datadog
        | PlatformId::Rapid7 => Ok(deploy::writes_json(&[])),
    }
}

/// The `setup` keys of `platform` a deploy's requests carry, which a dry run
/// that reaches no tenant shows as `<tenant:KEY>` (a SentinelOne tenant
/// names its site; one that names its account instead gets `accountIds`).
fn tenant_keys(platform: PlatformId) -> &'static [&'static str] {
    match platform {
        PlatformId::SentinelOne => &["url", "site_id"],
        PlatformId::Crowdstrike => &["api", "customer_id"],
        PlatformId::Harfanglab => &["url", "sigma_source_id", "yara_source_id"],
        PlatformId::Splunk => &["url", "port", "app"],
        PlatformId::CarbonBlackCloud => &["url", "org_key", "watchlist"],
        // Defender's requests carry no `setup` value; the others are not
        // deployers.
        PlatformId::MicrosoftDefender
        | PlatformId::Sentinel
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Graylog
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Datadog
        | PlatformId::Rapid7 => &[],
    }
}

/// The tenant a dry run that reaches no tenant of `platform` compiles for:
/// named [`PREVIEW_TENANT`], its `setup` holding each value the requests
/// carry as its placeholder ([`tenant_keys`]) and nothing else.
fn unreached_tenant(platform: PlatformId) -> Tenant {
    let mut setup = Object::new();
    for key in tenant_keys(platform) {
        setup.insert((*key).to_owned(), deploy::tenant_value(key).into());
    }
    Tenant {
        name: PREVIEW_TENANT.to_owned(),
        setup: Json::Object(setup),
        ..Tenant::default()
    }
}

/// Whether `value` holds the placeholder of `key` anywhere.
fn shows(value: &Json, placeholder: &str) -> bool {
    match value {
        Json::Str(text) => text.contains(placeholder),
        Json::Array(items) => items.iter().any(|item| shows(item, placeholder)),
        Json::Object(members) => members.values().any(|member| shows(member, placeholder)),
        _ => false,
    }
}

/// The preview of `rule` on one of the [`deployers`] (#1712): the writes a
/// deploy sends to each tenant the run sends it to, in order, each
/// `{"method", "url", "body"}`, compiled for every such tenant as a deploy
/// compiles them, so one that cannot take the rule fails the dry run and is
/// named. `api_request` holds the first tenant's, and `bodies` each
/// tenant's. `known` gives the id the deployment state records for the rule on
/// a tenant. What a deploy learns only as it sends is a `<send-time:NAME>`
/// placeholder. A `setup` value that names a variable (`$NAME`) is shown as
/// `<tenant:KEY>` and named under `unresolved`: a dry run resolves none
/// (#1719). With no tenant, the writes are compiled for a tenant whose
/// `setup` sets nothing, the values a tenant gives shown as `<tenant:KEY>`
/// and named under `unresolved`.
fn requests_preview(
    cx: &Context<'_>,
    platform: PlatformId,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let reached: Vec<(&str, &Tenant)> = tenants
        .iter()
        .filter_map(|name| {
            deploy::tenant(cx, &platform.into(), name).map(|table| (name.as_str(), table))
        })
        .collect();
    let mut entry = Object::new();
    entry.insert("uuid".into(), rule.uuid.clone().into());
    entry.insert("name".into(), rule.name.clone().into());
    if reached.is_empty() {
        let tenant = unreached_tenant(platform);
        let writes = match tenant_writes(
            cx,
            platform,
            rule,
            PREVIEW_TENANT,
            &tenant,
            &Inputs::dry_run(None),
        ) {
            Ok(writes) => writes,
            Err(error) => return failure(rule, &error),
        };
        let shown = shown_keys(&writes, tenant_keys(platform).iter().copied());
        entry.insert("api_request".into(), writes);
        let mut unresolved = Object::new();
        unresolved.insert(
            "reason".into(),
            format!(
                "this run deploys the rule to no {platform} tenant: the requests are compiled \
                 for a tenant whose setup sets nothing, with no exclusion or modifier scoped to \
                 a tenant, and a value a tenant's setup gives is shown as <tenant:KEY>"
            )
            .into(),
        );
        if !shown.is_empty() {
            unresolved.insert("setup".into(), Json::Array(shown));
        }
        entry.insert("unresolved".into(), Json::Object(unresolved));
        return Json::Object(entry);
    }
    let mut bodies: Vec<(String, Json)> = Vec::new();
    // The `setup` keys the writes show as a placeholder, over every tenant,
    // and the tenants that name variables.
    let mut shown: Vec<Json> = Vec::new();
    let mut naming: Vec<&str> = Vec::new();
    for (name, table) in reached {
        let inputs = Inputs::dry_run(known(name));
        let (placeholders, variables) = with_placeholders(table);
        let sent = match sent_to(cx, platform, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        let compiled =
            tenant_writes(cx, platform, &sent, name, &placeholders, &inputs).or_else(|error| {
                // A setting the deploy reads as it is in the table (Splunk's
                // `enterprise_security`) refuses a variable: the deploy's own
                // error says so.
                if variables.is_empty() {
                    Err(error)
                } else {
                    tenant_writes(cx, platform, &sent, name, table, &inputs).and(Err(error))
                }
            });
        match compiled {
            Ok(writes) => {
                let keys = shown_keys(&writes, variables.iter().map(String::as_str));
                if !keys.is_empty() {
                    naming.push(name);
                    for key in keys {
                        if !shown.contains(&key) {
                            shown.push(key);
                        }
                    }
                }
                bodies.push((name.to_owned(), writes));
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    if bodies.is_empty() {
        return dump_entry(platform.as_str(), rule);
    }
    entry.insert("api_request".into(), first_body(&bodies));
    insert_tenants(&mut entry, bodies);
    if !shown.is_empty() {
        entry.insert(
            "unresolved".into(),
            unresolved_setup(platform, &naming, shown),
        );
    }
    Json::Object(entry)
}

/// The entry's `unresolved` for the `setup` keys `shown`, which the tenants
/// `naming` write as a variable: a dry run resolves none, and shows each value
/// as `<tenant:KEY>`.
fn unresolved_setup(platform: PlatformId, naming: &[&str], shown: Vec<Json>) -> Json {
    let tenants = match naming {
        [name] => format!("tenant '{name}' names variables in its setup"),
        names => format!(
            "tenants {} name variables in their setup",
            names
                .iter()
                .map(|name| format!("'{name}'"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    };
    let mut unresolved = Object::new();
    unresolved.insert(
        "reason".into(),
        format!(
            "the {platform} {tenants}, which a dry run does not resolve: each value is shown \
             as <tenant:KEY>"
        )
        .into(),
    );
    unresolved.insert("setup".into(), Json::Array(shown));
    Json::Object(unresolved)
}

/// `table`, a tenant's, as a dry run compiles for it, and the `setup` keys
/// it changed: each `setup` string that names a variable (`$NAME`,
/// `${NAME}`) is the placeholder `<tenant:KEY>`. A dry run resolves no
/// variable, set or not: it needs no credential, and prints no secret.
fn with_placeholders(table: &Tenant) -> (Tenant, Vec<String>) {
    let mut shown = table.clone();
    let mut keys = Vec::new();
    if let Some(setup) = shown.setup.as_object_mut() {
        for (key, value) in setup.iter_mut() {
            // A placeholder's NAME is lowercase letters, digits and `_`
            // (docs/cli/json-output.md), as every setup key is.
            let named = !key.is_empty()
                && key
                    .bytes()
                    .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_');
            if named && value.as_str().and_then(plan::env_reference).is_some() {
                *value = deploy::tenant_value(key).into();
                keys.push(key.clone());
            }
        }
    }
    (shown, keys)
}

/// The `keys` whose `<tenant:KEY>` placeholder `writes` show, in order.
fn shown_keys<'k>(writes: &Json, keys: impl Iterator<Item = &'k str>) -> Vec<Json> {
    keys.filter(|key| shows(writes, &deploy::tenant_value(key)))
        .map(|key| Json::Str(key.to_owned()))
        .collect()
}

/// The request a deploy sends for `rule` on the GravityZone `tenant`, under
/// the action its status and the recorded id `known` make (`[]` when there
/// is nothing to do).
pub(crate) fn bitdefender_tenant(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
    known: Option<&str>,
) -> Result<Json, CompileError> {
    let status = bitdefender::block_of(rule)?.status;
    match deploy::action(cx, bitdefender::DISPLAY, &status, known)? {
        Some(action) => bitdefender::request(cx, rule, tenant, &action),
        None => Ok(Json::Array(Vec::new())),
    }
}

/// The block read by its model and serialised, fields in declaration order.
/// The model is handed the status as the compiles read it
/// ([`crate::typed::with_status_text`]): `status: 1` dumps as `status: "1"` does,
/// so Elastic's deploy body, whose checks read this dump, does not depend on
/// the status being quoted (#3149).
fn model_dump<T: DeserializeOwned + Serialize>(block: &Json) -> Option<Json> {
    let block = crate::typed::with_status_text(block);
    let model: T = serde_json::from_str(&block.to_compact()).ok()?;
    Json::from_serialize(&model).ok()
}

/// The block of `platform` read by its model: opentide-schema's model,
/// serialised by serde. An unset optional field is left out, never written
/// `null`, and a mapping keeps its model's order
/// (`tests/golden/payloads/APPROVED.toml`).
/// A block the model refuses is as written. Elastic's checks read it whole.
pub fn config_dump(platform: PlatformId, block: &Json) -> Json {
    model_config_dump(platform, block).unwrap_or_else(|| block.clone())
}

/// The block of `platform` as the dry run shows it when it builds no body
/// (an Elastic rule that does not compile, a platform plugin's):
/// [`config_dump`] without `enabled` and `name` when the block does not
/// write them. Their model defaults (`enabled: false`, `name: ""`) are not
/// what the block says, and no deployer reads them (#1662, D12); every other
/// default stays, since a deploy sends it.
pub fn block_preview(platform: &str, block: &Json) -> Json {
    // A plugin's platform: no model here, the block as written.
    let Some(platform) = PlatformId::parse(platform) else {
        return block.clone();
    };
    let Some(Json::Object(mut dumped)) = model_config_dump(platform, block) else {
        return config_dump(platform, block);
    };
    for key in ["enabled", "name"] {
        if block.get(key).is_none() {
            dumped.shift_remove(key);
        }
    }
    Json::Object(dumped)
}

/// The block read by `platform`'s model, or `None` when the model refuses
/// it or there is none.
fn model_config_dump(platform: PlatformId, block: &Json) -> Option<Json> {
    match platform {
        PlatformId::Sentinel => model_dump::<SentinelConfig>(block),
        PlatformId::MicrosoftDefender => model_dump::<MicrosoftDefenderConfig>(block),
        PlatformId::Splunk => model_dump::<SplunkConfig>(block),
        PlatformId::SentinelOne => model_dump::<SentinelOneConfig>(block),
        PlatformId::Crowdstrike => model_dump::<CrowdstrikeConfig>(block),
        PlatformId::Harfanglab => model_dump::<HarfangLabConfig>(block),
        PlatformId::CarbonBlackCloud => model_dump::<CarbonBlackConfig>(block),
        PlatformId::Elastic => model_dump::<ElasticConfig>(block),
        PlatformId::Sysdig => model_dump::<SysdigConfig>(block),
        PlatformId::Bitdefender => model_dump::<BitdefenderConfig>(block),
        PlatformId::Exabeam => model_dump::<ExabeamConfig>(block),
        PlatformId::GoogleSecops => model_dump::<GoogleSecopsConfig>(block),
        PlatformId::Graylog => model_dump::<GraylogConfig>(block),
        PlatformId::Datadog => model_dump::<DatadogConfig>(block),
        PlatformId::Rapid7 => model_dump::<Rapid7Config>(block),
    }
}

/// The entry of a rule shown as its block's dump.
fn dump_entry(platform: &str, rule: &Rule) -> Json {
    let mut entry = Object::new();
    entry.insert("uuid".into(), rule.uuid.clone().into());
    entry.insert("name".into(), rule.name.clone().into());
    entry.insert(
        "api_request".into(),
        rule.block(platform).map_or_else(
            || Json::Object(Object::new()),
            |block| block_preview(platform, block),
        ),
    );
    Json::Object(entry)
}

/// The entry of a rule that compiled.
fn compiled(rule: &Rule, body: Json) -> Json {
    let mut entry = Object::new();
    entry.insert("uuid".into(), rule.uuid.clone().into());
    entry.insert("name".into(), rule.name.clone().into());
    entry.insert("api_request".into(), body);
    Json::Object(entry)
}

/// The entry of a rule that would fail to deploy.
pub fn failure(rule: &Rule, error: &CompileError) -> Json {
    let mut entry = Object::new();
    entry.insert("uuid".into(), rule.uuid.clone().into());
    entry.insert("name".into(), rule.name.clone().into());
    entry.insert("status".into(), "failed".into());
    entry.insert("code".into(), error.code.as_str().into());
    entry.insert("error".into(), error.reason.clone().into());
    entry.insert(
        "help".into(),
        error.hint.clone().map_or(Json::Null, Json::Str),
    );
    entry.insert(
        "file".into(),
        rule.file.clone().map_or(Json::Null, Json::Str),
    );
    entry.insert("api_request".into(), Json::Null);
    Json::Object(entry)
}

/// The preview of `rule` on `platform` for a run that sends it to the
/// tenants named `tenants`: every platform compiles it for each tenant, as the
/// deploy sends it there, and shows `bodies`, what each tenant receives. The
/// entry's `api_request` is the first tenant's body, and its `tenant` names
/// it. Each tenant's compile takes the rule as the deploy sends it there, the
/// tenant's `[[modifiers]]` applied (`sent_to`). With no tenant, every
/// platform is [`preview`]'s.
pub fn preview_on(
    cx: &Context<'_>,
    platform: &PlatformKey,
    rule: &Rule,
    tenants: &[String],
) -> Json {
    preview_planned(cx, platform, rule, tenants, &|_| None)
}

/// [`preview_on`], where `known` gives the id the deployment state records
/// for the rule on a tenant: the platforms that keep one update or delete the
/// rule it names, and a rule to disable or delete that has none is sent
/// nothing.
pub fn preview_planned(
    cx: &Context<'_>,
    platform: &PlatformKey,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let Some(platform_id) = platform.builtin() else {
        return preview(cx, platform, rule);
    };
    match platform_id {
        PlatformId::Bitdefender => bitdefender_preview(cx, rule, tenants, known),
        PlatformId::Graylog => graylog_preview(cx, rule, tenants, known),
        PlatformId::Exabeam => exabeam_preview(cx, rule, tenants, known),
        PlatformId::Datadog => datadog_preview(cx, rule, tenants, known),
        PlatformId::Elastic => elastic_preview(cx, rule, tenants, known),
        deployer!() => requests_preview(cx, platform_id, rule, tenants, known),
        PlatformId::Sentinel => sentinel_preview(cx, rule, tenants, known),
        PlatformId::Sysdig => sysdig_preview(cx, rule, tenants, known),
        PlatformId::GoogleSecops => google_secops_preview(cx, rule, tenants, known),
        // Not deployed yet: shown as with no tenant.
        PlatformId::Rapid7 => preview(cx, platform, rule),
    }
}

/// The body a deploy hands the Carbon Black Cloud deployer for `rule` on the
/// tenant named `tenant` ([`crate::carbon_black::deploy_body`]: `uuid`, `name`,
/// `description`, `query`, `tags`, `severity`, `watchlist`, `report`), compiled
/// as the deploy compiles it: the tenant's `[[modifiers]]` applied, a setup
/// value that names a variable shown as `<tenant:KEY>`. `opentide drift` reads
/// the rule back with it, because the dry run's own entry shows the writes,
/// which name neither the watchlist nor, for a rule to retire, anything at
/// all. `None` when the platform has no such tenant, the rule does not
/// compile there, or it compiles to no report (a block with no query).
pub fn carbon_black_body(cx: &Context<'_>, rule: &Rule, tenant: &str) -> Option<Json> {
    let table = deploy::tenant(cx, &PlatformId::CarbonBlackCloud.into(), tenant)?;
    let (shown, _) = with_placeholders(table);
    let sent = sent_to(cx, PlatformId::CarbonBlackCloud, rule, tenant).ok()?;
    let compiled = CarbonBlack::compile(cx, &sent, &shown).ok()?;
    match CarbonBlack::body(&compiled) {
        Json::Null => None,
        body => Some(body),
    }
}

/// The body a deploy sends the Graylog tenant named `tenant` for `rule` when its
/// server runs `version` ([`graylog::create_body`]): compiled as the deploy
/// compiles it for the version it read from the tenant, with the tenant's
/// `[[modifiers]]` applied and its table's stream and notification ids
/// resolved. A dry run asks no server and compiles for
/// [`graylog::PREVIEW_VERSION`], which differs from a 6.3 tenant's body in the
/// fields that come with later releases (`tags`, `tactics_techniques`,
/// `event_summary_template`), the priority Informational and the field the
/// ATT&CK ids go to. `opentide drift` compares the held definition with this
/// body. `None` when the platform has no such tenant, the rule does not
/// compile there, or it compiles to no body (a rule to delete).
pub fn graylog_body(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
    version: graylog::Version,
) -> Option<Json> {
    let table = deploy::tenant(cx, &PlatformId::Graylog.into(), tenant)?;
    let sent = sent_to(cx, PlatformId::Graylog, rule, tenant).ok()?;
    let target = GraylogTarget {
        version,
        tenant: Some(table),
    };
    Graylog::compile(cx, &sent, target)
        .ok()
        .map(|compiled| Graylog::body(&compiled))
}

/// The body a deploy sends the Datadog tenant named `tenant` for `rule`, the
/// rules its `from: signals` queries name written as `ids`, the ids the
/// tenant's deployment state records ([`datadog::recorded_ids`]). A dry run
/// shows each as `<rule:UUID>`, which no rule the tenant holds has in its
/// query, so `opentide drift` and a deploy's verification compare the held
/// rule with this body (#4722). A named rule with no recorded id keeps its
/// placeholder ([`datadog::References::Recorded`]). `None` when the platform
/// has no such tenant or the rule does not compile there.
pub fn datadog_body(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
    ids: &datadog::RuleIds,
) -> Option<Json> {
    let table = deploy::tenant(cx, &PlatformId::Datadog.into(), tenant)?;
    let sent = sent_to(cx, PlatformId::Datadog, rule, tenant).ok()?;
    let references = datadog::References::Recorded(ids);
    datadog::compile_deployment_with(cx, &sent, Some(table), references)
        .ok()
        .map(|compiled| compiled.body)
}

/// `rule` as a deploy sends it to the `platform` tenant named `tenant`: the
/// platform's `[[modifiers]]` for that tenant applied
/// ([`crate::modifiers::rule_for_tenant`]), as the deploy's batches hold it.
/// Every entry a dry run compiles for a tenant compiles this rule.
///
/// # Errors
///
/// A modifier that cannot apply to this rule
/// ([`crate::modifiers::rule_for_tenant`]).
fn sent_to<'r>(
    cx: &Context<'_>,
    platform: PlatformId,
    rule: &'r Rule,
    tenant: &str,
) -> Result<std::borrow::Cow<'r, Rule>, CompileError> {
    let key = PlatformKey::from(platform);
    crate::modifiers::rule_for_tenant(
        crate::modifiers::of_platform(cx.config, &key),
        &key,
        rule,
        tenant,
    )
}

/// A compile failure on the tenant named `tenant`: its reason names it, as a
/// deploy's failure on that tenant does.
fn on_tenant(mut error: CompileError, tenant: &str) -> CompileError {
    // Some compilers name the tenant themselves (`tenant "name": …`).
    if !error.reason.contains(&format!("tenant \"{tenant}\"")) {
        error.reason = format!("{} (tenant '{tenant}')", error.reason);
    }
    error
}

/// Whether a deploy sends a tenant no body for `rule` (as it is sent there),
/// and compiles nothing for it: a rule to delete (a `DELETE` has no body), or
/// one to disable on a platform that records its ids when `known`, the id the
/// deployment state records for it on that tenant, is none
/// (`external_id_missing`: nothing is sent).
fn no_body(cx: &Context<'_>, platform: PlatformId, rule: &Rule, known: Option<&str>) -> bool {
    match strategy_of(cx, platform, rule) {
        Some(StatusStrategy::Deletion) => true,
        Some(StatusStrategy::Disablement) => {
            Platform::of(platform).external_id.is_stored()
                && !crate::plan::keeps_no_id(platform.as_str(), rule.block(platform.as_str()))
                && known.is_none()
        }
        _ => false,
    }
}

/// The strategy of the status `rule`'s block for `platform` has.
fn strategy_of(cx: &Context<'_>, platform: PlatformId, rule: &Rule) -> Option<StatusStrategy> {
    let status = rule
        .block(platform.as_str())
        .and_then(crate::deploy::status)
        .unwrap_or_default();
    cx.statuses.strategy(&status).ok()
}

/// What `platform`'s deploy sends a tenant for `rule` (as it is sent there),
/// given `body`, the request the rule compiles to, and `known`, the id the
/// deployment state records for it on that tenant: `null` when it sends no
/// body ([`no_body`]). Datadog's disable turns the rule off and nothing else,
/// the `version` read from the tenant as it sends. Every other body is the
/// compiled one, which follows the status where the platform's body does
/// (`enabled`, `isEnabled`): a Graylog disable is an update with
/// `schedule=false` and a Sysdig one also takes the rule out of its policies,
/// which the body does not show.
fn sent_body(
    cx: &Context<'_>,
    platform: PlatformId,
    rule: &Rule,
    known: Option<&str>,
    body: Json,
) -> Json {
    if no_body(cx, platform, rule, known) {
        return Json::Null;
    }
    match (strategy_of(cx, platform, rule), known) {
        (Some(StatusStrategy::Disablement), Some(id)) if platform == PlatformId::Datadog => {
            datadog::disable_request(id, deploy::tenant_read("version").into())
        }
        _ => body,
    }
}

/// `fields`' `tenant`, the first the run sends the rule to, and its `bodies`:
/// the body each tenant receives, by name, in the run's order.
fn insert_tenants(fields: &mut Object, bodies: Vec<(String, Json)>) {
    let Some((first, _)) = bodies.first() else {
        return;
    };
    fields.insert("tenant".into(), first.clone().into());
    fields.insert("bodies".into(), Json::Object(bodies.into_iter().collect()));
}

/// The body `bodies` holds for its first tenant: the entry's `api_request`.
fn first_body(bodies: &[(String, Json)]) -> Json {
    bodies.first().map_or(Json::Null, |(_, body)| body.clone())
}

/// The entry of `rule` shown for the tenants it reaches: `api_request` is the
/// first's body, `tenant` names it and `bodies` has each tenant's.
fn tenant_entry(rule: &Rule, bodies: Vec<(String, Json)>) -> Object {
    let mut entry = Object::new();
    entry.insert("uuid".into(), rule.uuid.clone().into());
    entry.insert("name".into(), rule.name.clone().into());
    entry.insert("api_request".into(), first_body(&bodies));
    insert_tenants(&mut entry, bodies);
    entry
}

/// The `rules.create` body a Google SecOps deploy would send, with what the
/// deploy reads beside it, compiled as the deploy compiles it
/// ([`GoogleSecops`]) for each tenant the run sends the rule to, with that
/// tenant's modifiers, so a tenant whose modifiers break the rule fails the
/// dry run, naming that tenant. With no tenant, it is [`preview`]'s.
fn google_secops_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let reached: Vec<&str> = tenants
        .iter()
        .map(String::as_str)
        .filter(|name| deploy::tenant(cx, &PlatformId::GoogleSecops.into(), name).is_some())
        .collect();
    if reached.is_empty() {
        return preview(cx, &PlatformId::GoogleSecops.into(), rule);
    }
    let mut bodies = Vec::new();
    for name in reached {
        let sent = match sent_to(cx, PlatformId::GoogleSecops, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::GoogleSecops, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match GoogleSecops::compile(cx, &sent, name) {
            Ok(payload) => {
                let id = known(name);
                let body = GoogleSecops::body(&payload);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::GoogleSecops, &sent, id.as_deref(), body),
                ));
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    Json::Object(tenant_entry(rule, bodies))
}

/// The `alertRules` body a Sentinel deploy would send (#2081): compiled, as
/// the deploy compiles it ([`Sentinel`]), for each tenant the run sends the
/// rule to, with the exclusions scoped to it, so a tenant whose exclusions
/// break the rule fails the dry run, naming it. With no tenant, it is
/// compiled for [`PREVIEW_TENANT`]: no exclusion scoped to a tenant applies.
fn sentinel_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let reached: Vec<&str> = tenants
        .iter()
        .map(String::as_str)
        .filter(|name| deploy::tenant(cx, &PlatformId::Sentinel.into(), name).is_some())
        .collect();
    if reached.is_empty() {
        return sentinel_entry(cx, rule, PREVIEW_TENANT);
    }
    let mut bodies = Vec::new();
    let mut warnings = Vec::new();
    for name in reached {
        let sent = match sent_to(cx, PlatformId::Sentinel, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::Sentinel, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match Sentinel::compile(cx, &sent, name) {
            Ok(compiled) => {
                let id = known(name);
                let body = Sentinel::body(&compiled);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::Sentinel, &sent, id.as_deref(), body),
                ));
                // What the rule earns does not depend on the tenant: the
                // first's are the entry's.
                if warnings.is_empty() {
                    warnings = compiled.1;
                }
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    let mut entry = tenant_entry(rule, bodies);
    insert_warnings(&mut entry, warnings);
    Json::Object(entry)
}

/// `entry`'s `warnings`: the message of each, when there are any.
fn insert_warnings(entry: &mut Object, warnings: Vec<(&'static str, String)>) {
    if !warnings.is_empty() {
        entry.insert(
            "warnings".into(),
            Json::Array(
                warnings
                    .into_iter()
                    .map(|(_, message)| Json::Str(message))
                    .collect(),
            ),
        );
    }
}

/// The entry of `rule` compiled for no tenant, but the Sentinel one named
/// [`PREVIEW_TENANT`], with the warnings it earned; or its failure.
fn sentinel_entry(cx: &Context<'_>, rule: &Rule, tenant: &str) -> Json {
    match Sentinel::compile(cx, rule, tenant) {
        Ok(sent) => {
            let (body, warnings) = (Sentinel::body(&sent), sent.1);
            let mut entry = compiled(rule, body);
            if let Json::Object(fields) = &mut entry {
                insert_warnings(fields, warnings);
            }
            entry
        }
        Err(error) => failure(rule, &error),
    }
}

/// The `createCustomRule` request the deploy would send: compiled for each
/// tenant the run sends the rule to, as a deploy would, so a tenant that
/// cannot resolve the block's targets fails the dry run, naming that tenant.
/// With no tenant, it leaves targets, tenant tags and `companyId` out, and
/// `unresolved` names the block's target aliases, never presented as
/// GravityZone ids.
fn bitdefender_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let configured: Vec<&Tenant> = tenants
        .iter()
        .filter_map(|name| deploy::tenant(cx, &PlatformId::Bitdefender.into(), name))
        .collect();
    if configured.is_empty() {
        return match bitdefender_request(cx, rule, None) {
            Ok(body) => {
                let mut entry = Object::new();
                entry.insert("uuid".into(), rule.uuid.clone().into());
                entry.insert("name".into(), rule.name.clone().into());
                entry.insert("api_request".into(), body);
                let mut unresolved = Object::new();
                unresolved.insert(
                    "reason".into(),
                    "this run deploys the rule to no bitdefender tenant: targets, tenant tags \
                     and companyId are resolved against a tenant at deploy"
                        .into(),
                );
                unresolved.insert(
                    "targets".into(),
                    bitdefender::unresolved_targets(rule)
                        .ok()
                        .flatten()
                        .unwrap_or(Json::Null),
                );
                entry.insert("unresolved".into(), Json::Object(unresolved));
                Json::Object(entry)
            }
            Err(error) => failure(rule, &error),
        };
    }
    let mut bodies = Vec::new();
    for table in configured {
        let name = deploy::tenant_name(table);
        let sent = match sent_to(cx, PlatformId::Bitdefender, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::Bitdefender, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match bitdefender_request(cx, &sent, Some(table)) {
            Ok(body) => {
                let id = known(name);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::Bitdefender, &sent, id.as_deref(), body),
                ));
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    Json::Object(tenant_entry(rule, bodies))
}

/// The `POST /correlation-rules/v2/rules` request an Exabeam deploy would
/// send, compiled for each tenant the run sends the rule to: the body depends
/// on the tenant through its `test_mode`. With no tenant `testMode` is the
/// block's, else `false`. A dry run makes no call, so the name check a create
/// starts with is not made.
fn exabeam_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let reached: Vec<(&str, &Tenant)> = tenants
        .iter()
        .filter_map(|name| {
            deploy::tenant(cx, &PlatformId::Exabeam.into(), name)
                .map(|table| (name.as_str(), table))
        })
        .collect();
    if reached.is_empty() {
        return match Exabeam::compile(cx, rule, None) {
            Ok(compiled) => self::compiled(rule, exabeam::create_request(&compiled)),
            Err(error) => failure(rule, &error),
        };
    }
    let mut bodies = Vec::new();
    for (name, table) in reached {
        let sent = match sent_to(cx, PlatformId::Exabeam, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::Exabeam, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match Exabeam::compile(cx, &sent, Some(table)) {
            Ok(compiled) => {
                let id = known(name);
                let body = exabeam::create_request(&compiled);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::Exabeam, &sent, id.as_deref(), body),
                ));
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    Json::Object(tenant_entry(rule, bodies))
}

/// The body a Sysdig deploy would send: compiled, as the deploy compiles it
/// ([`Sysdig`]), for each tenant the run sends the rule to, so the tenant's
/// tags are in it. With no tenant, the tenant's tags are left out. The
/// block's own policies, which a deploy takes before the tenant's, are shown
/// beside the body (they are not in it), only when the block names them.
fn sysdig_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let reached: Vec<(&str, &Tenant)> = tenants
        .iter()
        .filter_map(|name| {
            deploy::tenant(cx, &PlatformId::Sysdig.into(), name).map(|table| (name.as_str(), table))
        })
        .collect();
    if reached.is_empty() {
        return match Sysdig::compile(cx, rule, None) {
            Ok(sent) => {
                let mut entry = compiled(rule, Sysdig::body(&sent));
                if let Json::Object(fields) = &mut entry {
                    insert_policies(fields, sent.policies);
                }
                entry
            }
            Err(error) => failure(rule, &error),
        };
    }
    let mut bodies = Vec::new();
    let mut policies = None;
    for (name, table) in reached {
        let sent = match sent_to(cx, PlatformId::Sysdig, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::Sysdig, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match Sysdig::compile(cx, &sent, Some(table)) {
            Ok(compiled) => {
                let id = known(name);
                let body = Sysdig::body(&compiled);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::Sysdig, &sent, id.as_deref(), body),
                ));
                // The block's own: the same on each tenant.
                if policies.is_none() {
                    policies = compiled.policies;
                }
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    let mut entry = Object::new();
    entry.insert("uuid".into(), rule.uuid.clone().into());
    entry.insert("name".into(), rule.name.clone().into());
    entry.insert("api_request".into(), first_body(&bodies));
    insert_policies(&mut entry, policies);
    insert_tenants(&mut entry, bodies);
    Json::Object(entry)
}

/// `entry`'s `policies`, the Sysdig policy ids the block names, when it names
/// any (sysdig-1.1).
fn insert_policies(entry: &mut Object, policies: Option<Vec<i64>>) {
    if let Some(policies) = policies {
        entry.insert(
            "policies".into(),
            Json::Array(policies.into_iter().map(Json::Int).collect()),
        );
    }
}

/// The request a Datadog deploy would send (RFC rfc-datadog-cloud-siem §7.2):
/// compiled for each tenant the run sends the rule to, so a tenant that lacks
/// a notification alias the block names fails the dry run, naming it. A rule
/// to disable is sent as `{isEnabled: false, version}` alone (§8.2), the
/// `version` read from the tenant as it sends. With no tenant, an alias is
/// shown as `<tenant:notifications.ALIAS>` and the tenant's tags are left
/// out, as they are from a rule to disable, which a deploy compiles without
/// the tenant ([`Datadog`]). A dry run makes no call: the validation every
/// write starts with, and the comparison that leaves an unchanged rule alone,
/// are not made.
fn datadog_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let reached: Vec<(&str, &Tenant)> = tenants
        .iter()
        .filter_map(|name| {
            deploy::tenant(cx, &PlatformId::Datadog.into(), name)
                .map(|table| (name.as_str(), table))
        })
        .collect();
    if reached.is_empty() {
        return match Datadog::compile(cx, rule, None) {
            Ok(compiled) => self::compiled(rule, datadog::create_request(&compiled)),
            Err(error) => failure(rule, &error),
        };
    }
    let mut bodies = Vec::new();
    for (name, table) in reached {
        let sent = match sent_to(cx, PlatformId::Datadog, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::Datadog, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match Datadog::compile(cx, &sent, Some(table)) {
            Ok(compiled) => {
                let id = known(name);
                let body = datadog::create_request(&compiled);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::Datadog, &sent, id.as_deref(), body),
                ));
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    Json::Object(tenant_entry(rule, bodies))
}

/// The preview of `rule` on `platform`, the
/// entry the dry run's `payloads` lists. Every platform but Elastic reports
/// a rule it cannot compile as a failure; Elastic shows its deploy body
/// ([`crate::elastic::deploy_body`]) or falls back to the block's dump, and the
/// [`deployers`] show the writes a deploy sends (`requests_preview`). It
/// compiles for no tenant: [`preview_on`] compiles for the run's.
pub fn preview(cx: &Context<'_>, platform: &PlatformKey, rule: &Rule) -> Json {
    // A plugin's platform: the block's dump.
    let Some(platform_id) = platform.builtin() else {
        return dump_entry(platform.as_str(), rule);
    };
    let none = |_: &str| None;
    match platform_id {
        PlatformId::Graylog => graylog_preview(cx, rule, &[], &none),
        // A compile failure's error is the compiler's own, which names its
        // platform: Sentinel's names Sentinel, Sysdig's names Sysdig
        // (tests/golden/payloads/APPROVED.toml).
        PlatformId::Sentinel => sentinel_entry(cx, rule, PREVIEW_TENANT),
        PlatformId::Sysdig => sysdig_preview(cx, rule, &[], &none),
        PlatformId::Exabeam => exabeam_preview(cx, rule, &[], &none),
        PlatformId::Datadog => datadog_preview(cx, rule, &[], &none),
        // The `rules.create` body with what the deploy reads beside it,
        // compiled as the deploy compiles it (`compiler::GoogleSecops`), or the failure, named for Google SecOps.
        PlatformId::GoogleSecops => match GoogleSecops::compile(cx, rule, PREVIEW_TENANT) {
            Ok(payload) => compiled(rule, GoogleSecops::body(&payload)),
            Err(error) => failure(rule, &error),
        },
        PlatformId::Elastic => elastic_preview(cx, rule, &[], &none),
        deployer!() => requests_preview(cx, platform_id, rule, &[], &none),
        // Shown as the block's dump with no tenant, as before #1948 made
        // this match exhaustive; `preview_on` compiles it for the run's
        // tenants (`bitdefender_preview`).
        PlatformId::Bitdefender => dump_entry(platform.as_str(), rule),
        PlatformId::Rapid7 => match crate::compiler::Rapid7::request(cx, rule, None) {
            Ok(request) => compiled(rule, request),
            Err(error) => failure(rule, &error),
        },
    }
}

/// The deploy body an Elastic deploy would send, compiled for each tenant the
/// run sends the rule to as `opentide deploy` compiles it ([`Elastic`]): the
/// platform's `[[modifiers]]` for that tenant applied, the tenant's `tags`,
/// `index` and `suppression` in it. With no tenant, the rule is compiled
/// without one. A rule that does not compile, on any tenant, is shown as its
/// block's dump.
fn elastic_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let reached: Vec<(&str, &Tenant)> = tenants
        .iter()
        .filter_map(|name| {
            deploy::tenant(cx, &PlatformId::Elastic.into(), name)
                .map(|table| (name.as_str(), table))
        })
        .collect();
    if reached.is_empty() {
        return match Elastic::compile(cx, rule, None) {
            Ok(sent) => compiled(rule, Elastic::body(&sent)),
            Err(_) => dump_entry("elastic", rule),
        };
    }
    let mut bodies = Vec::new();
    for (name, table) in reached {
        // The rule as the deploy sends it to that tenant: its modifiers
        // applied.
        let sent = match sent_to(cx, PlatformId::Elastic, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::Elastic, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match Elastic::compile(cx, &sent, Some(table)) {
            Ok(compiled) => {
                let id = known(name);
                let body = Elastic::body(&compiled);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::Elastic, &sent, id.as_deref(), body),
                ));
            }
            Err(_) => return dump_entry("elastic", &sent),
        }
    }
    Json::Object(tenant_entry(rule, bodies))
}

/// Graylog's preview: the create request for
/// [`graylog::PREVIEW_VERSION`], compiled for every tenant the run sends the
/// rule to, so one whose tables miss an alias fails the dry run and is
/// named. With no tenant, stream and notification ids are left out and
/// `unresolved` lists the aliases.
fn graylog_preview(
    cx: &Context<'_>,
    rule: &Rule,
    tenants: &[String],
    known: &dyn Fn(&str) -> Option<String>,
) -> Json {
    let found: Vec<&Tenant> = tenants
        .iter()
        .filter_map(|name| deploy::tenant(cx, &PlatformId::Graylog.into(), name))
        .collect();
    let version = graylog::PREVIEW_VERSION;
    let server_version = format!("{}.{}", version.0, version.1);
    if found.is_empty() {
        let first = match Graylog::compile(cx, rule, preview_target(None)) {
            Ok(first) => first,
            Err(error) => return failure(rule, &error),
        };
        let mut entry = Object::new();
        entry.insert("uuid".into(), rule.uuid.clone().into());
        entry.insert("name".into(), rule.name.clone().into());
        entry.insert("api_request".into(), graylog::create_request(&first));
        entry.insert("server_version".into(), server_version.into());
        if !first.unresolved.is_empty() {
            let mut unresolved = Object::new();
            unresolved.insert(
                "reason".into(),
                "this run deploys the rule to no graylog tenant: stream and notification \
                 aliases are resolved against a tenant at deploy"
                    .into(),
            );
            for (field, aliases) in &first.unresolved {
                unresolved.insert(
                    (*field).to_owned(),
                    Json::Array(aliases.iter().cloned().map(Json::Str).collect()),
                );
            }
            entry.insert("unresolved".into(), Json::Object(unresolved));
        }
        return Json::Object(entry);
    }
    let mut bodies = Vec::new();
    for table in found {
        let name = deploy::tenant_name(table);
        let sent = match sent_to(cx, PlatformId::Graylog, rule, name) {
            Ok(sent) => sent,
            Err(error) => return failure(rule, &on_tenant(error, name)),
        };
        if no_body(cx, PlatformId::Graylog, &sent, known(name).as_deref()) {
            bodies.push((name.to_owned(), Json::Null));
            continue;
        }
        match Graylog::compile(cx, &sent, preview_target(Some(table))) {
            Ok(definition) => {
                let id = known(name);
                let body = graylog::create_request(&definition);
                bodies.push((
                    name.to_owned(),
                    sent_body(cx, PlatformId::Graylog, &sent, id.as_deref(), body),
                ));
            }
            Err(error) => return failure(rule, &on_tenant(error, name)),
        }
    }
    let mut entry = Object::new();
    entry.insert("uuid".into(), rule.uuid.clone().into());
    entry.insert("name".into(), rule.name.clone().into());
    entry.insert("api_request".into(), first_body(&bodies));
    entry.insert("server_version".into(), server_version.into());
    insert_tenants(&mut entry, bodies);
    Json::Object(entry)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `deployer!()` pattern the exhaustive matches route on names the
    /// registry's deployers exactly, and every other built-in platform
    /// compiles offline: a new row or a changed flag fails here.
    #[test]
    fn the_deployer_pattern_is_the_registrys() {
        let (deployers, offline) = (deployers(), offline());
        for platform in PlatformId::ALL {
            let id = platform.as_str();
            assert_eq!(
                matches!(platform, deployer!()),
                deployers.contains(&platform),
                "{id}"
            );
            assert_eq!(
                !matches!(platform, deployer!()),
                offline.contains(&platform),
                "{id}"
            );
        }
    }

    /// The tenant a run that reaches none compiles for is named for the
    /// preview and holds a placeholder for each key the requests read.
    #[test]
    fn the_unreached_tenant_is_the_preview_tenant_with_placeholders() {
        let tenant = unreached_tenant(PlatformId::Splunk);
        assert_eq!(tenant.name, PREVIEW_TENANT);
        assert_eq!(
            tenant.setup.to_compact(),
            r#"{"url":"<tenant:url>","port":"<tenant:port>","app":"<tenant:app>"}"#
        );
    }

    /// Only a deployer that reads the tenant's `setup` has keys, and each key
    /// is named once: Defender's requests carry no `setup` value, the one
    /// deployer without.
    #[test]
    fn tenant_keys_belong_to_the_deployers_that_read_the_setup() {
        for platform in PlatformId::ALL {
            let keys = tenant_keys(platform);
            let reads_setup =
                matches!(platform, deployer!()) && platform != PlatformId::MicrosoftDefender;
            assert_eq!(!keys.is_empty(), reads_setup, "{platform}");
            let mut seen = std::collections::BTreeSet::new();
            assert!(keys.iter().all(|key| seen.insert(*key)), "{platform}");
        }
        assert_eq!(tenant_keys(PlatformId::SentinelOne), ["url", "site_id"]);
    }

    #[test]
    fn a_block_dumps_in_its_models_order_with_its_defaults() {
        let block: Json = serde_json::from_str(
            r#"{"query":"q","status":"STAGING","condition":{"type":"Single Event","single_event":{"query":"q"}},"response":{"network_quarantine":true,"treat_as_threat":false}}"#,
        )
        .unwrap();
        // `query` is not a SentinelOne field: the block is shown as written.
        assert_eq!(config_dump(PlatformId::SentinelOne, &block), block);
        let Json::Object(mut valid) = block else {
            unreachable!()
        };
        valid.shift_remove("query");
        assert_eq!(
            config_dump(PlatformId::SentinelOne, &Json::Object(valid)).to_compact(),
            r#"{"enabled":false,"name":"","status":"STAGING","condition":{"type":"Single Event","single_event":{"query":"q"}},"response":{"treat_as_threat":false,"network_quarantine":true}}"#
        );
    }

    /// A Splunk block's unset fields are left out of its dump, where opentide
    /// 0.23.0 printed them `null`; a `null` the block writes in `advanced`
    /// is kept, since a deploy sends it to Splunk as the empty value.
    #[test]
    fn a_splunk_dump_leaves_unset_fields_out_and_keeps_an_advanced_null() {
        let block: Json = serde_json::from_str(
            r#"{"status":"STAGING","query":"index=main","advanced":{"action.x.param.tags":null,"action.x.param.title":"t"}}"#,
        )
        .unwrap();
        assert_eq!(
            config_dump(PlatformId::Splunk, &block).to_compact(),
            r#"{"enabled":false,"name":"","status":"STAGING","query":"index=main","advanced":{"action.x.param.tags":null,"action.x.param.title":"t"}}"#
        );
    }

    /// The dry run's preview of a block is its dump without `enabled` and
    /// `name` when the block does not write them (#1662, D12); every other
    /// default, which a deploy sends, stays.
    #[test]
    fn a_block_preview_leaves_out_enabled_and_name_the_block_does_not_set() {
        let block: Json = serde_json::from_str(
            r#"{"status":"STAGING","query":"index=main","advanced":{"action.x.param.tags":null}}"#,
        )
        .unwrap();
        assert_eq!(
            block_preview("splunk", &block).to_compact(),
            r#"{"status":"STAGING","query":"index=main","advanced":{"action.x.param.tags":null}}"#
        );
        let named: Json =
            serde_json::from_str(r#"{"enabled":false,"name":"N","status":"STAGING","query":"q"}"#)
                .unwrap();
        assert_eq!(
            block_preview("splunk", &named).to_compact(),
            r#"{"enabled":false,"name":"N","status":"STAGING","query":"q"}"#
        );
        // The model's other defaults stay: SentinelOne's response order and
        // members are the dump's.
        let sentinel_one: Json = serde_json::from_str(
            r#"{"status":"STAGING","condition":{"type":"Single Event","single_event":{"query":"q"}},"response":{"network_quarantine":true,"treat_as_threat":false}}"#,
        )
        .unwrap();
        assert_eq!(
            block_preview("sentinel_one", &sentinel_one).to_compact(),
            r#"{"status":"STAGING","condition":{"type":"Single Event","single_event":{"query":"q"}},"response":{"treat_as_threat":false,"network_quarantine":true}}"#
        );
        // A block the model refuses is shown as written.
        let refused: Json = serde_json::from_str(r#"{"query":"q","status":"S"}"#).unwrap();
        assert_eq!(block_preview("sentinel_one", &refused), refused);
        // A plugin's platform has no model here: its block as written,
        // `enabled` and `name` included.
        let plugin: Json =
            serde_json::from_str(r#"{"enabled":true,"name":"é😀","status":"STAGING"}"#).unwrap();
        assert_eq!(block_preview("acme_siem", &plugin), plugin);
    }
}
