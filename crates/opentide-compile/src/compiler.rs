//! One compile entry point per platform (#1952): the function both the dry
//! run ([`crate::preview`]) and the deploy (`opentide deploy`'s
//! `deploy_send`) call to compile a rule for a tenant, so what a dry run
//! shows is what a deploy sends.
//!
//! A platform's [`Compiler`] reads the rule and what its body depends on
//! besides the rule ([`Compiler::Target`]: the tenant, as far as the
//! platform reads it) and returns the compiled rule ([`Compiler::Compiled`]:
//! the body and what a caller reads beside it, such as warnings). A caller
//! never assembles a platform's compile from its parts: it calls
//! [`Compiler::compile`] and takes the body a deploy sends from
//! [`Compiler::body`].
//!
//! Every platform implements it; the issue's checklist lists what is left.

use opentide_schema::platforms::PlatformId;

use crate::config::Tenant;
use crate::json::Json;
use crate::rule::{CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::{
    Context, bitdefender, carbon_black, crowdstrike, datadog, deploy, elastic, exabeam,
    google_secops, graylog, harfanglab, microsoft_defender, preview, rapid7, sentinel,
    sentinel_one, splunk, sysdig,
};

/// The compile of one platform's rules, shared by the dry run and the deploy.
pub trait Compiler {
    /// The platform this compiles for.
    const PLATFORM: PlatformId;

    /// What the body depends on besides the rule: the tenant, as far as the
    /// platform reads it.
    type Target<'t>;

    /// The compiled rule: the body and what a caller reads beside it.
    type Compiled;

    /// Compiles `rule` for `target`.
    ///
    /// # Errors
    ///
    /// A [`CompileError`] when the platform cannot take the rule; a dry run
    /// shows it as the rule's failure and a deploy fails the rule with it.
    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        target: Self::Target<'_>,
    ) -> Result<Self::Compiled, CompileError>;

    /// The body a deploy sends to create the rule, which the dry run shows.
    fn body(compiled: &Self::Compiled) -> Json;

    /// What the dry run shows of the rule's request: the compile of
    /// [`Compiler::compile`] for `tenant`, or, with none, as far as the rule
    /// alone goes (a platform whose body needs the tenant, a deployer, is then
    /// compiled for an empty one: [`request`] asks only the platforms that
    /// [`compile_offline`](crate::preview::compile_offline) serves).
    ///
    /// # Errors
    ///
    /// The platform cannot take the rule ([`Compiler::compile`]'s).
    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError>;
}

/// The tenant a dry run's request is compiled for.
#[derive(Debug, Clone, Copy)]
pub struct TenantView<'t> {
    /// The tenant's name.
    pub name: &'t str,
    /// Its table in the configuration, `None` when it names none.
    pub table: Option<&'t Tenant>,
    /// What the deployers' bodies depend on besides the rule and the tenant.
    pub inputs: &'t preview::Inputs,
}

/// Microsoft Sentinel: the `alertRules` body for one tenant, whose name
/// selects the exclusions scoped to it, with the warnings it earned.
#[derive(Debug, Clone, Copy)]
pub struct Sentinel;

impl Compiler for Sentinel {
    const PLATFORM: PlatformId = PlatformId::Sentinel;

    /// The tenant's name.
    type Target<'t> = &'t str;

    type Compiled = sentinel::Compiled;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: &str,
    ) -> Result<sentinel::Compiled, CompileError> {
        sentinel::compile_with_warnings(cx, rule, tenant)
    }

    fn body(compiled: &sentinel::Compiled) -> Json {
        compiled.0.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let tenant = tenant.map_or(preview::PREVIEW_TENANT, |tenant| tenant.name);
        preview::sentinel_body(cx, rule, tenant)
    }
}

/// What a Graylog definition depends on besides the rule.
#[derive(Debug, Clone, Copy)]
pub struct GraylogTarget<'t> {
    /// The server's version: what it reads the definition as (a dry run asks
    /// no server, and compiles for [`graylog::PREVIEW_VERSION`]).
    pub version: graylog::Version,
    /// The tenant's table: its name, and the `setup` whose `stream_ids` and
    /// `notification_ids` resolve the block's aliases. `None` in a dry run
    /// that reaches no tenant: the aliases are left out and listed in
    /// [`graylog::CompiledDefinition::unresolved`].
    pub tenant: Option<&'t Tenant>,
}

/// Graylog: the event definition for one server version and tenant.
#[derive(Debug, Clone, Copy)]
pub struct Graylog;

impl Compiler for Graylog {
    const PLATFORM: PlatformId = PlatformId::Graylog;

    type Target<'t> = GraylogTarget<'t>;

    type Compiled = graylog::CompiledDefinition;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        target: GraylogTarget<'_>,
    ) -> Result<graylog::CompiledDefinition, CompileError> {
        let setup = target.tenant.and_then(graylog::tenant_setup);
        let name = target.tenant.map(deploy::tenant_name);
        graylog::compile_definition(cx, rule, target.version, setup, name)
    }

    fn body(compiled: &graylog::CompiledDefinition) -> Json {
        graylog::create_body(compiled)
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        preview::graylog_request(cx, rule, tenant.and_then(|tenant| tenant.table))
    }
}

/// Exabeam: the correlation rule for one tenant, whose `test_mode` the body
/// reads, under its block's status.
#[derive(Debug, Clone, Copy)]
pub struct Exabeam;

impl Compiler for Exabeam {
    const PLATFORM: PlatformId = PlatformId::Exabeam;

    /// The tenant's table. `None` in a dry run that reaches no tenant:
    /// `testMode` is then the block's, else `false`.
    type Target<'t> = Option<&'t Tenant>;

    type Compiled = exabeam::ExabeamRule;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<&Tenant>,
    ) -> Result<exabeam::ExabeamRule, CompileError> {
        exabeam::compile_deployment(cx, rule, tenant)
    }

    fn body(compiled: &exabeam::ExabeamRule) -> Json {
        compiled.body.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        Self::compile(cx, rule, tenant.and_then(|tenant| tenant.table))
            .map(|compiled| exabeam::create_request(&compiled))
    }
}

/// Datadog: the detection rule for one tenant, whose `notifications` resolve
/// the cases' aliases and whose tags it carries, under its block's status.
#[derive(Debug, Clone, Copy)]
pub struct Datadog;

impl Compiler for Datadog {
    const PLATFORM: PlatformId = PlatformId::Datadog;

    /// The tenant's table. `None` in a dry run that reaches no tenant: an
    /// alias is shown as `<tenant:notifications.ALIAS>` and the tenant's tags
    /// are left out.
    type Target<'t> = Option<&'t Tenant>;

    type Compiled = datadog::DatadogRule;

    /// A rule to disable is compiled without the tenant (RFC
    /// rfc-datadog-cloud-siem §8.2): a deploy sends `isEnabled: false`
    /// alone, so an alias the tenant lacks cannot keep the rule enabled.
    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<&Tenant>,
    ) -> Result<datadog::DatadogRule, CompileError> {
        let strategy = datadog::strategy(cx, rule)?;
        let tenant = tenant.filter(|_| strategy != StatusStrategy::Disablement);
        datadog::compile_rule(cx, rule, strategy, tenant)
    }

    fn body(compiled: &datadog::DatadogRule) -> Json {
        compiled.body.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        Self::compile(cx, rule, tenant.and_then(|tenant| tenant.table))
            .map(|compiled| datadog::create_request(&compiled))
    }
}

/// Rapid7 SIEM: the body does not depend on the tenant; the request's address
/// does. A dry run alone asks: opentide does not deploy to Rapid7 yet.
#[derive(Debug, Clone, Copy)]
pub struct Rapid7;

impl Compiler for Rapid7 {
    const PLATFORM: PlatformId = PlatformId::Rapid7;

    type Target<'t> = ();

    type Compiled = rapid7::Rapid7Rule;

    fn compile(cx: &Context<'_>, rule: &Rule, (): ()) -> Result<rapid7::Rapid7Rule, CompileError> {
        rapid7::compile(cx, rule)
    }

    fn body(compiled: &rapid7::Rapid7Rule) -> Json {
        compiled.body.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let setup = tenant
            .and_then(|tenant| tenant.table)
            .map(|table| &table.setup);
        Self::compile(cx, rule, ()).map(|compiled| rapid7::Access::of(setup).create(&compiled))
    }
}

/// Google SecOps: what a deploy of the rule reads for one tenant, whose
/// exclusions its `events` hold: the `rules.create` text, and beside it the rule's name, the sections the
/// text was assembled from, the run state its status deploys and the
/// block's run frequency ([`google_secops::compile_deployment`]). The
/// tenant's scope is added as the rule is sent.
#[derive(Debug, Clone, Copy)]
pub struct GoogleSecops;

impl Compiler for GoogleSecops {
    const PLATFORM: PlatformId = PlatformId::GoogleSecops;

    /// The tenant's name.
    type Target<'t> = &'t str;

    type Compiled = Json;

    fn compile(cx: &Context<'_>, rule: &Rule, tenant: &str) -> Result<Json, CompileError> {
        google_secops::compile_deployment(cx, rule, tenant)
    }

    fn body(compiled: &Json) -> Json {
        compiled.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        match tenant {
            // The `rules.create` body, with what the deploy reads beside it
            // (the run state).
            Some(tenant) => {
                Self::compile(cx, rule, tenant.name).map(|compiled| Self::body(&compiled))
            }
            None => google_secops::compile_offline(cx, rule, preview::PREVIEW_TENANT),
        }
    }
}

/// Sysdig: the Falco rule body for one tenant, whose tags it carries, under
/// its block's status, and beside it the runtime policies the block names.
#[derive(Debug, Clone, Copy)]
pub struct Sysdig;

impl Compiler for Sysdig {
    const PLATFORM: PlatformId = PlatformId::Sysdig;

    /// The tenant's table. `None` in a dry run that reaches no tenant: the
    /// tenant's tags are left out.
    type Target<'t> = Option<&'t Tenant>;

    type Compiled = sysdig::SysdigRule;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<&Tenant>,
    ) -> Result<sysdig::SysdigRule, CompileError> {
        sysdig::compile_deployment(cx, rule, tenant)
    }

    fn body(compiled: &sysdig::SysdigRule) -> Json {
        compiled.body.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        Self::compile(cx, rule, tenant.and_then(|tenant| tenant.table))
            .map(|compiled| Self::body(&compiled))
    }
}

/// Bitdefender GravityZone: the rule for one tenant, whose `setup` resolves
/// the block's targets and gives the tenant's tags, `companyId` and whether
/// it takes automatic actions, under its block's status. Its body is the
/// `createCustomRule` params.
#[derive(Debug, Clone, Copy)]
pub struct Bitdefender;

impl Compiler for Bitdefender {
    const PLATFORM: PlatformId = PlatformId::Bitdefender;

    /// The tenant's table. `None` in a dry run that reaches no tenant: the
    /// targets, the tenant's tags and `companyId` are left out
    /// ([`bitdefender::unresolved_targets`] names the targets' aliases).
    type Target<'t> = Option<&'t Tenant>;

    type Compiled = bitdefender::GravityZoneRule;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<&Tenant>,
    ) -> Result<bitdefender::GravityZoneRule, CompileError> {
        let strategy = bitdefender::strategy(cx, rule)?;
        bitdefender::compile_rule(cx, rule, strategy, tenant)
    }

    fn body(compiled: &bitdefender::GravityZoneRule) -> Json {
        bitdefender::create_params(compiled)
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        match tenant {
            None => preview::bitdefender_request(cx, rule, None),
            Some(tenant) => preview::bitdefender_tenant(
                cx,
                rule,
                tenant.table.unwrap_or(&empty_table()),
                tenant.inputs.known.as_deref(),
            ),
        }
    }
}

/// Elastic Security: the Kibana rule for one tenant, whose `setup` gives its
/// `index`, `tags` and whether it sends alert suppression
/// ([`elastic::Setup`]), with the rule's block beside it for the
/// Elasticsearch checks. Its body is the deploy body
/// ([`elastic::deploy_body`]).
///
/// The rule is the one the deploy sends to that tenant: the platform's
/// `[[modifiers]]` for it already applied
/// ([`crate::modifiers::rule_for_tenant`]), as the deploy's batches hold it
/// and as the dry run applies them before it compiles.
#[derive(Debug, Clone, Copy)]
pub struct Elastic;

impl Compiler for Elastic {
    const PLATFORM: PlatformId = PlatformId::Elastic;

    /// The tenant's table. `None` in a dry run that reaches no tenant (and
    /// `validate`'s compile check): no `index` or `tags` of its own, and
    /// suppression on ([`elastic::Setup::none`]).
    type Target<'t> = Option<&'t Tenant>;

    type Compiled = elastic::ElasticRule;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<&Tenant>,
    ) -> Result<elastic::ElasticRule, CompileError> {
        let setup = tenant.map_or_else(elastic::Setup::none, elastic::Setup::from_tenant);
        Ok(elastic::ElasticRule {
            payload: elastic::compile(cx, rule, &setup)?,
            block: rule
                .block(Self::PLATFORM.as_str())
                .filter(|block| block.is_filled())
                .map(|block| preview::config_dump(Self::PLATFORM, block)),
        })
    }

    fn body(compiled: &elastic::ElasticRule) -> Json {
        elastic::deploy_body(compiled)
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        Self::compile(cx, rule, tenant.and_then(|tenant| tenant.table))
            .map(|compiled| compiled.payload)
    }
}

/// Microsoft Defender: the custom detection rule's update body for one
/// tenant, whose name selects the exclusions scoped to it, with the warnings
/// it earned. The dry run shows it in the `PATCH` write
/// ([`microsoft_defender::compile`]); create adds the rule's `id`.
#[derive(Debug, Clone, Copy)]
pub struct MicrosoftDefender;

impl Compiler for MicrosoftDefender {
    const PLATFORM: PlatformId = PlatformId::MicrosoftDefender;

    /// The tenant's name.
    type Target<'t> = &'t str;

    type Compiled = microsoft_defender::Compiled;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: &str,
    ) -> Result<microsoft_defender::Compiled, CompileError> {
        microsoft_defender::body_with_warnings(cx, rule, tenant)
    }

    fn body(compiled: &microsoft_defender::Compiled) -> Json {
        compiled.0.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let name = tenant.map_or(preview::PREVIEW_TENANT, |tenant| tenant.name);
        microsoft_defender::compile(cx, rule, name).map(|writes| deploy::writes_json(&writes))
    }
}

/// What a Splunk saved search depends on besides the rule.
#[derive(Debug, Clone, Copy)]
pub struct SplunkTarget<'t> {
    /// The tenant's table: its `setup` (the app, the actions it allows,
    /// whether it runs Enterprise Security) and the name its modifiers match.
    pub tenant: &'t Tenant,
    /// The minute and hour a frequency schedule runs at. `None` in a dry
    /// run: a schedule read at send time is written with placeholders
    /// ([`splunk::compile`]).
    pub clock: Option<splunk::Clock>,
}

/// Splunk: the saved search's writes for one tenant (the create, its
/// settings, then the late settings), which the dry run shows; none for a
/// DELETION status. Its body is the settings the deploy sends
/// ([`splunk::settings_body`]): every update after the create, merged.
#[derive(Debug, Clone, Copy)]
pub struct Splunk;

impl Compiler for Splunk {
    const PLATFORM: PlatformId = PlatformId::Splunk;

    type Target<'t> = SplunkTarget<'t>;

    type Compiled = splunk::Compiled;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        target: SplunkTarget<'_>,
    ) -> Result<splunk::Compiled, CompileError> {
        splunk::compile(cx, rule, target.tenant, target.clock)
    }

    fn body(compiled: &splunk::Compiled) -> Json {
        splunk::settings_body(compiled)
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let (config, clock) = deployer_inputs(tenant);
        Self::compile(
            cx,
            rule,
            SplunkTarget {
                tenant: &config,
                clock,
            },
        )
        .map(|writes| deploy::writes_json(&writes))
    }
}

/// SentinelOne: the detection rule's body (`data` and `filter`) for one
/// tenant, whose `setup` gives its scope (`site_id` or `account_id`), with
/// `null` values left out. The dry run shows it in the create or update
/// write ([`sentinel_one::compile`]).
#[derive(Debug, Clone, Copy)]
pub struct SentinelOne;

impl Compiler for SentinelOne {
    const PLATFORM: PlatformId = PlatformId::SentinelOne;

    /// The tenant's table, its variables resolved in a deploy.
    type Target<'t> = &'t Tenant;

    type Compiled = Json;

    fn compile(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Json, CompileError> {
        sentinel_one::body(cx, rule, tenant)
    }

    fn body(compiled: &Json) -> Json {
        compiled.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let (config, _) = deployer_inputs(tenant);
        let id = tenant.and_then(|tenant| tenant.inputs.known.as_deref());
        sentinel_one::compile(cx, rule, &config, id).map(|writes| deploy::writes_json(&writes))
    }
}

/// CrowdStrike Falcon: the correlation rule's body for one tenant, whose
/// `setup` gives its `customer_id`, with `null` values left out. The dry run
/// shows it in the create write, and with the recorded `id` in the update
/// ([`crowdstrike::compile`]).
#[derive(Debug, Clone, Copy)]
pub struct Crowdstrike;

impl Compiler for Crowdstrike {
    const PLATFORM: PlatformId = PlatformId::Crowdstrike;

    /// The tenant's table, its variables resolved in a deploy.
    type Target<'t> = &'t Tenant;

    type Compiled = Json;

    fn compile(cx: &Context<'_>, rule: &Rule, tenant: &Tenant) -> Result<Json, CompileError> {
        crowdstrike::body(cx, rule, tenant)
    }

    fn body(compiled: &Json) -> Json {
        compiled.clone()
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let (config, _) = deployer_inputs(tenant);
        let id = tenant.and_then(|tenant| tenant.inputs.known.as_deref());
        crowdstrike::compile(cx, rule, &config, id).map(|writes| deploy::writes_json(&writes))
    }
}

/// HarfangLab: the Sigma rule's or YARA file's write for one tenant, whose
/// `setup` gives its `url`, by the block's own kind, or a delete for a
/// DELETION status ([`harfanglab::compile`]), which the dry run shows. Its
/// body is the deploy request's: the kind and the compiled rule
/// ([`harfanglab::deploy_body`]).
#[derive(Debug, Clone, Copy)]
pub struct Harfanglab;

impl Compiler for Harfanglab {
    const PLATFORM: PlatformId = PlatformId::Harfanglab;

    /// The tenant's table, its variables resolved in a deploy.
    type Target<'t> = &'t Tenant;

    type Compiled = harfanglab::Compiled;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: &Tenant,
    ) -> Result<harfanglab::Compiled, CompileError> {
        Ok(harfanglab::Compiled {
            kind: harfanglab::Kind::of(rule),
            writes: harfanglab::compile(cx, rule, tenant)?,
        })
    }

    fn body(compiled: &harfanglab::Compiled) -> Json {
        harfanglab::deploy_body(compiled)
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let id = tenant.and_then(|tenant| tenant.inputs.known.as_deref());
        let (config, _) = deployer_inputs(tenant);
        Self::compile(cx, rule, &config).map(|mut compiled| {
            if compiled.kind == Some(harfanglab::Kind::Yara) {
                harfanglab::addressed(&mut compiled.writes, &rule.uuid, id);
            }
            deploy::writes_json(&compiled.writes)
        })
    }
}

/// Carbon Black Cloud: the watchlist report a deploy hands the Deployer for
/// one tenant, whose `setup` gives the watchlist a block names none of
/// ([`carbon_black::report`]); `None` for a block with no query. The dry run
/// shows the writes of a deploy to an org that holds no report of its title
/// ([`carbon_black::compile`]). Its body is the report's fields
/// ([`carbon_black::deploy_body`]).
#[derive(Debug, Clone, Copy)]
pub struct CarbonBlack;

impl Compiler for CarbonBlack {
    const PLATFORM: PlatformId = PlatformId::CarbonBlackCloud;

    /// The tenant's table, its variables resolved in a deploy.
    type Target<'t> = &'t Tenant;

    type Compiled = carbon_black::Compiled;

    fn compile(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: &Tenant,
    ) -> Result<carbon_black::Compiled, CompileError> {
        carbon_black::report(cx, rule, tenant)
    }

    fn body(compiled: &carbon_black::Compiled) -> Json {
        carbon_black::deploy_body(compiled)
    }

    fn request(
        cx: &Context<'_>,
        rule: &Rule,
        tenant: Option<TenantView<'_>>,
    ) -> Result<Json, CompileError> {
        let (config, _) = deployer_inputs(tenant);
        let timestamp = tenant.and_then(|tenant| tenant.inputs.timestamp);
        carbon_black::compile(cx, rule, &config, timestamp)
            .map(|writes| deploy::writes_json(&writes))
    }
}

/// A tenant that sets nothing.
fn empty_table() -> Tenant {
    Tenant::default()
}

/// A deployer's tenant table (an empty one when the tenant names none) and
/// Splunk's clock.
fn deployer_inputs(tenant: Option<TenantView<'_>>) -> (Tenant, Option<splunk::Clock>) {
    let config = tenant
        .and_then(|tenant| tenant.table)
        .cloned()
        .unwrap_or_else(empty_table);
    (config, tenant.and_then(|tenant| tenant.inputs.clock))
}

/// The request a dry run shows for `rule` on `platform`: the one registry of
/// the platforms' [`Compiler::request`], exhaustive on [`PlatformId`], that
/// [`preview::compile_offline`] and [`preview::compile_tenant`] ask.
pub fn request(
    cx: &Context<'_>,
    platform: PlatformId,
    rule: &Rule,
    tenant: Option<TenantView<'_>>,
) -> Result<Json, CompileError> {
    match platform {
        PlatformId::Sentinel => Sentinel::request(cx, rule, tenant),
        PlatformId::MicrosoftDefender => MicrosoftDefender::request(cx, rule, tenant),
        PlatformId::Splunk => Splunk::request(cx, rule, tenant),
        PlatformId::SentinelOne => SentinelOne::request(cx, rule, tenant),
        PlatformId::Crowdstrike => Crowdstrike::request(cx, rule, tenant),
        PlatformId::Harfanglab => Harfanglab::request(cx, rule, tenant),
        PlatformId::CarbonBlackCloud => CarbonBlack::request(cx, rule, tenant),
        PlatformId::Elastic => Elastic::request(cx, rule, tenant),
        PlatformId::Sysdig => Sysdig::request(cx, rule, tenant),
        PlatformId::Bitdefender => Bitdefender::request(cx, rule, tenant),
        PlatformId::Graylog => Graylog::request(cx, rule, tenant),
        PlatformId::Exabeam => Exabeam::request(cx, rule, tenant),
        PlatformId::GoogleSecops => GoogleSecops::request(cx, rule, tenant),
        PlatformId::Datadog => Datadog::request(cx, rule, tenant),
        PlatformId::Rapid7 => Rapid7::request(cx, rule, tenant),
    }
}
