//! What `opentide deploy` sends for a rule (#1954): the request each platform's
//! deployer receives, built from the rule, its planned action and the tenant,
//! and what building it raised, as data for the caller to log. The command line
//! drives the run, logs, and prints; the requests are the connectors'.
//!
//! The builders are pure: they compile and encode, and send nothing.

use opentide_compile::Json;
use opentide_compile::compiler::{
    Bitdefender, CarbonBlack, Compiler, Crowdstrike, Datadog, Elastic, Exabeam, GoogleSecops,
    Graylog, GraylogTarget, Harfanglab, MicrosoftDefender, Sentinel, SentinelOne, Splunk,
    SplunkTarget, Sysdig,
};
use opentide_compile::graylog::Version;
use opentide_compile::rule::CompileError;
use opentide_compile::state_plan::Planned;
use opentide_compile::strategy::StatusStrategy;
use opentide_schema::platforms::PlatformId;

use crate::ConnectorError;
use crate::Tenant;
use crate::connector::{DeployRequest, Operation};

/// The operation a planned action sends, and the remote id it names: an
/// update of a rule whose strategy disables it is a disable.
#[must_use]
pub fn operation_of(action: &Planned, strategy: StatusStrategy) -> (Operation, Option<&str>) {
    match action {
        Planned::Create => (Operation::Create, None),
        Planned::Update(id) if strategy == StatusStrategy::Disablement => {
            (Operation::Disable, Some(id.as_str()))
        }
        Planned::Update(id) => (Operation::Update, Some(id.as_str())),
        Planned::Delete(id) => (Operation::Delete, Some(id.as_str())),
    }
}

/// A warning building a request raised: the event it is logged as and what
/// to say.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct BuildWarning {
    /// The event's code.
    pub code: String,
    /// What happened.
    pub message: String,
}

/// A request built, with the warnings it raised, in order.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct Built {
    /// What the platform's deployer receives.
    pub request: DeployRequest,
    /// What building it raised without failing.
    pub warnings: Vec<BuildWarning>,
}

/// Why a request could not be built: the rule fails, nothing is sent.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum BuildError {
    /// The rule does not compile for the tenant (an alias the tenant does not
    /// define, a field the version cannot take): its code, its reason with the
    /// hint the dry run shows.
    #[error("{0}")]
    Compile(CompileError),
    /// The compiled body cannot be encoded.
    #[error("the compiled definition is not JSON: {0}")]
    Encode(String),
    /// A `$NAME` of the tenant's setup the compile reads is unset.
    #[error("{0}")]
    Unset(ConnectorError),
    /// The rule cannot be sent, in words (a HarfangLab rule that is neither
    /// sigma nor yara).
    #[error("{0}")]
    Refused(String),
}

/// The request a Graylog rule sends to a tenant on *version*: a delete names
/// the recorded id alone (no compile); anything else is the definition
/// compiled for the tenant (*table*, its `setup`, whose `stream_ids` and
/// `notification_ids` resolve the block's aliases) and its version, with the
/// version's own warnings (a field it cannot take, a priority it collapses).
/// *stored* is the id the rule has there, if it has one.
///
/// # Errors
///
/// [`BuildError`]: the rule does not compile, or the compiled body cannot be
/// encoded.
pub fn graylog_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    version: Version,
    action: &Planned,
    operation: Operation,
    stored: Option<&str>,
) -> Result<Built, BuildError> {
    if let Planned::Delete(id) = action {
        return Ok(Built {
            request: DeployRequest::delete(id.clone()),
            warnings: Vec::new(),
        });
    }
    let target = GraylogTarget {
        version,
        tenant: Some(table),
    };
    let compiled = Graylog::compile(compile, rule, target).map_err(BuildError::Compile)?;
    let warnings = compiled
        .warnings
        .iter()
        .map(|(code, message)| BuildWarning {
            code: (*code).to_owned(),
            message: message.clone(),
        })
        .collect();
    let body = serde_json::to_vec(&Graylog::body(&compiled))
        .map_err(|error| BuildError::Encode(error.to_string()))?;
    Ok(Built {
        request: DeployRequest::new(stored.unwrap_or(&rule.uuid), operation, body),
        warnings,
    })
}

/// What a platform plugin's `Deployer` receives as the body (UC-4.5b): the
/// rule's document with the tenant's modifiers applied, its block for the
/// platform, and, for an update, a disable or a delete, the id deployment
/// state holds. `opentide.plugins` hands the plugin `remote_id` as the
/// request's own field.
#[must_use]
pub fn plugin_body(rule: &opentide_compile::Rule, platform: &str, stored: Option<&str>) -> Json {
    let mut body = opentide_compile::json::Object::new();
    body.insert("rule".into(), rule.data.clone());
    body.insert(
        "configuration".into(),
        rule.block(platform).cloned().unwrap_or(Json::Null),
    );
    if let Some(id) = stored {
        body.insert("remote_id".into(), Json::Str(id.to_owned()));
    }
    Json::Object(body)
}

/// The request a platform plugin's rule sends: its [`plugin_body`], as the
/// compact JSON the plugin reads, under the rule's UUID.
#[must_use]
pub fn plugin_request(
    rule: &opentide_compile::Rule,
    platform: &str,
    operation: Operation,
    stored: Option<&str>,
) -> DeployRequest {
    DeployRequest::new(
        rule.uuid.clone(),
        operation,
        plugin_body(rule, platform, stored)
            .to_compact()
            .into_bytes(),
    )
}

/// The request a CrowdStrike rule sends, from the compiled *body* the dry run
/// shows: a delete names the stored id; an update is the one-rule list that
/// holds the body and the id; a create is the body under the rule's UUID.
#[must_use]
pub fn crowdstrike_request(
    rule: &opentide_compile::Rule,
    action: &Planned,
    body: &Json,
) -> DeployRequest {
    match action {
        Planned::Delete(id) => DeployRequest::delete(id.clone()),
        Planned::Update(id) => {
            let mut list = body.clone();
            if let Json::Object(object) = &mut list {
                object.insert("id".into(), id.clone().into());
            }
            let bytes = serde_json::to_vec(&Json::Array(vec![list])).unwrap_or_default();
            DeployRequest::new(id.clone(), Operation::Update, bytes)
        }
        Planned::Create => DeployRequest::new(
            rule.uuid.clone(),
            Operation::Create,
            serde_json::to_vec(body).unwrap_or_default(),
        ),
    }
}

/// The tenant's table with each `setup` string that names a variable
/// (`$NAME`, `${NAME}`) replaced by what the variable holds, for the compile
/// crates, which are I/O-free and read the raw table: without this a
/// CrowdStrike `customer_id` or a SentinelOne `site_id` written as `$NAME`
/// went into the body as the text `$NAME` (#1721).
///
/// The values come from the connection's [`Tenant`], resolved the way the
/// connectors resolve them. A reference whose variable is unset is the
/// [`ConnectorError::MissingCredential`] that names the variable (never a
/// value, never the literal); the caller fails the rule with it. The copy
/// holds secrets: it goes to the compile and nowhere else, and everything
/// the compile writes into a body is redacted from the log like the rest of
/// the tenant's values.
pub fn resolved_table(table: &Json, tenant: &Tenant) -> Result<Json, ConnectorError> {
    let mut resolved = table.clone();
    let Some(setup) = resolved.get_mut("setup").and_then(Json::as_object_mut) else {
        return Ok(resolved);
    };
    let keys: Vec<String> = setup
        .iter()
        .filter(|(_, value)| matches!(value, Json::Str(text) if text.starts_with('$')))
        .map(|(key, _)| key.clone())
        .collect();
    for key in keys {
        // `ssl` is read by the connection, not here: it holds no entry.
        if tenant.setup.contains_key(&key) {
            let value = tenant.secret(&key)?.expose().to_owned();
            setup.insert(key, Json::Str(value));
        }
    }
    Ok(resolved)
}

fn warnings_of<'a, C: AsRef<str> + 'a>(
    warnings: impl IntoIterator<Item = &'a (C, String)>,
) -> Vec<BuildWarning> {
    warnings
        .into_iter()
        .map(|(code, message)| BuildWarning {
            code: code.as_ref().to_owned(),
            message: message.clone(),
        })
        .collect()
}

/// The request a Sentinel rule sends: the analytic rule compiled for the
/// tenant, with its warnings, or its deletion.
///
/// # Errors
///
/// The rule does not compile.
pub fn sentinel_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    tenant: &str,
    deletion: bool,
) -> Result<Built, BuildError> {
    if deletion {
        return Ok(Built {
            request: DeployRequest::delete(rule.uuid.clone()),
            warnings: Vec::new(),
        });
    }
    // The dry run's compile ([`Compiler`]), so it shows this body.
    let compiled = Sentinel::compile(compile, rule, tenant).map_err(BuildError::Compile)?;
    let body = Sentinel::body(&compiled);
    Ok(Built {
        warnings: warnings_of(&compiled.1),
        request: DeployRequest::new(
            rule.uuid.clone(),
            Operation::Update,
            body.to_compact().into_bytes(),
        ),
    })
}

/// The request a Microsoft Defender rule sends (microsoft-defender-1.0,
/// Deploy): addressed by its Defender rule id, `opentide-` and its lowercase
/// canonical uuid (#1886), with the compiled update body; a DELETION carries
/// none. The warnings are the objective's techniques left out of the alert's
/// tactics.
///
/// # Errors
///
/// The rule does not compile.
pub fn microsoft_defender_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    tenant: &str,
    strategy: StatusStrategy,
) -> Result<Built, BuildError> {
    let id = opentide_compile::microsoft_defender::rule_id(rule);
    if strategy == StatusStrategy::Deletion {
        return Ok(Built {
            request: DeployRequest::delete(id),
            warnings: Vec::new(),
        });
    }
    // The body the dry run shows in its `PATCH` write.
    let compiled =
        MicrosoftDefender::compile(compile, rule, tenant).map_err(BuildError::Compile)?;
    let body = MicrosoftDefender::body(&compiled);
    let operation = if strategy == StatusStrategy::Disablement {
        Operation::Disable
    } else {
        Operation::Update
    };
    Ok(Built {
        warnings: warnings_of(&compiled.1),
        request: DeployRequest::new(id, operation, body.to_compact().into_bytes()),
    })
}

/// The request a Splunk rule sends: its saved search's settings under its
/// name (` - Rule` for a correlation search), or its deletion, which names
/// the rule too so the connector deletes the saved searches an earlier name
/// of it left (#1657). A schedule drawn at random takes its minute and hour
/// from the rule's UUID and *now*'s date: the same on every deploy, so a rule
/// redeployed as it is stays unchanged on the tenant (#1711).
///
/// # Errors
///
/// The rule does not compile, or the tenant's table cannot say whether it
/// runs Enterprise Security.
pub fn splunk_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    platform: &str,
    table: &Json,
    now: jiff::Timestamp,
    deletion: bool,
) -> Result<Built, BuildError> {
    let clock = opentide_compile::splunk::Clock::for_rule(&rule.uuid, now);
    // The writes the dry run shows; the settings sent are their updates.
    let compiled = Splunk::compile(
        compile,
        rule,
        SplunkTarget {
            tenant: table,
            clock: Some(clock),
        },
    )
    .map_err(BuildError::Compile)?;
    let mut name = rule.name.trim().to_owned();
    let correlation = match rule
        .block(platform)
        .and_then(|block| block.get("correlation_search"))
    {
        Some(Json::Bool(set)) => *set,
        _ => opentide_compile::splunk::enterprise_security(table).map_err(BuildError::Compile)?,
    };
    if correlation {
        name.push_str(" - Rule");
    }
    let (operation, body) = if deletion {
        let mut named = opentide_compile::json::Object::new();
        named.insert(
            "description".into(),
            opentide_compile::splunk::retired_description(rule).into(),
        );
        (
            Operation::Delete,
            Json::Object(named).to_compact().into_bytes(),
        )
    } else {
        (
            Operation::Update,
            Splunk::body(&compiled).to_compact().into_bytes(),
        )
    };
    Ok(Built {
        request: DeployRequest::new(name, operation, body),
        warnings: Vec::new(),
    })
}

/// The request a Carbon Black Cloud rule sends: its report, retired when it
/// is not deployed, at *now*; `None` when the rule compiles to no report.
///
/// # Errors
///
/// A variable of the tenant's setup is unset, or the rule does not compile.
pub fn carbon_black_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    tenant: &Tenant,
    now: jiff::Timestamp,
) -> Result<Option<Built>, BuildError> {
    let table = resolved_table(table, tenant).map_err(BuildError::Unset)?;
    let compiled = CarbonBlack::compile(compile, rule, &table).map_err(BuildError::Compile)?;
    let Some(report) = &compiled else {
        return Ok(None);
    };
    // The report's fields, as the Deployer reads them; a rule that is not
    // deployed retires its IOC.
    let operation = if report.deployment {
        Operation::Update
    } else {
        Operation::Delete
    };
    Ok(Some(Built {
        request: DeployRequest::new(
            rule.uuid.clone(),
            operation,
            CarbonBlack::body(&compiled).to_compact().into_bytes(),
        )
        .at(now),
        warnings: Vec::new(),
    }))
}

/// The request a HarfangLab rule sends: its own kind and the rule compiled for
/// it; a delete names the kind.
///
/// # Errors
///
/// The rule is neither sigma nor yara, a variable of the tenant's setup is
/// unset, it does not compile, or it compiles to no request.
pub fn harfanglab_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    tenant: &Tenant,
    deletion: bool,
) -> Result<Built, BuildError> {
    // The block's own kind picks the endpoint (platform-harfanglab 1.6).
    if opentide_compile::harfanglab::Kind::of(rule).is_none() {
        return Err(BuildError::Refused(format!(
            "HarfangLab rule {} is neither a sigma nor a yara rule",
            rule.uuid
        )));
    }
    let table = resolved_table(table, tenant).map_err(BuildError::Unset)?;
    // The write the dry run shows; the request sends its body.
    let compiled = Harfanglab::compile(compile, rule, &table).map_err(BuildError::Compile)?;
    if compiled.writes.is_empty() {
        return Err(BuildError::Refused(format!(
            "HarfangLab compiled no request for rule {}",
            rule.uuid
        )));
    }
    let body = Harfanglab::body(&compiled);
    Ok(Built {
        request: DeployRequest::new(
            rule.uuid.clone(),
            if deletion {
                Operation::Delete
            } else {
                Operation::Update
            },
            serde_json::to_vec(&body).unwrap_or_default(),
        ),
        warnings: Vec::new(),
    })
}

/// The event an Elastic deploy logs for a rule whose `suppression` the
/// tenant's licence omits: see [`elastic_suppression_omitted`].
pub const SUPPRESSION_OMITTED: &str = "suppression_omitted_basic_license";

/// The code of the [`BuildWarning`] an Elastic request carries when one of
/// the rule's techniques is outside the enterprise matrix.
pub const NON_ENTERPRISE_TECHNIQUE: &str = "non_enterprise_technique";

/// Whether an Elastic rule's `suppression` is left out by the tenant: the
/// tenant sets `suppression: false` (a Basic licence), the rule is not a
/// deletion and its block carries a suppression. The caller warns, once per
/// rule, before it builds the request (the warning stands when the build
/// fails).
#[must_use]
pub fn elastic_suppression_omitted(
    raw: &Json,
    strategy: StatusStrategy,
    suppression_off: bool,
) -> bool {
    if strategy == StatusStrategy::Deletion || !suppression_off {
        return false;
    }
    opentide_compile::preview::config_dump(PlatformId::Elastic, raw)
        .get("suppression")
        .is_some_and(|value| !value.is_null())
}

/// Whether the tenant sets Elastic's `suppression` off (a value of `false`).
#[must_use]
pub fn elastic_suppression_off(table: &Json) -> bool {
    matches!(
        opentide_compile::deploy::setup(table, "suppression"),
        Some(Json::Bool(false))
    )
}

/// The request an Elastic rule sends, compiled for its tenant as the dry run
/// compiles it (a deletion compiles nothing): the rule's UUID, an update or a
/// disable and the body. A technique outside the enterprise matrix is the
/// warning [`NON_ENTERPRISE_TECHNIQUE`].
///
/// # Errors
///
/// The rule does not compile (the failure names the rule), or the compiled
/// rule cannot be encoded.
pub fn elastic_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    strategy: StatusStrategy,
    table: &Json,
) -> Result<Built, BuildError> {
    if strategy == StatusStrategy::Deletion {
        return Ok(Built {
            request: DeployRequest::delete(rule.uuid.clone()),
            warnings: Vec::new(),
        });
    }
    let compiled = Elastic::compile(compile, rule, Some(table)).map_err(BuildError::Compile)?;
    let warnings = if opentide_compile::elastic::rule_techniques(compile, rule)
        .iter()
        .any(|id| {
            compile
                .attack
                .name(id)
                .is_some_and(opentide_compile::attack::non_enterprise)
        }) {
        vec![BuildWarning {
            code: NON_ENTERPRISE_TECHNIQUE.to_owned(),
            message: "a technique outside the enterprise matrix".to_owned(),
        }]
    } else {
        Vec::new()
    };
    // The body the dry run shows for it.
    let body = serde_json::to_vec(&Elastic::body(&compiled))
        .map_err(|error| BuildError::Refused(format!("the compiled rule is not JSON: {error}")))?;
    let operation = if strategy == StatusStrategy::Disablement {
        Operation::Disable
    } else {
        Operation::Update
    };
    Ok(Built {
        request: DeployRequest::new(rule.uuid.clone(), operation, body),
        warnings,
    })
}

/// Whether the tenant runs automatic actions ([`bitdefender_request`] marks a
/// rule whose actions it cannot take); a value that is not a boolean reads as
/// they do, and fails each rule's compile naming the key.
#[must_use]
pub fn bitdefender_automatic(table: &Json) -> bool {
    opentide_compile::bitdefender::automatic_actions_on(table).unwrap_or(true)
}

/// The request a Bitdefender rule sends: a delete names the recorded id
/// alone; anything else sends the compiled rule's `params`, the body the dry
/// run shows, and says when the tenant runs no *automatic* actions while the
/// rule has some.
///
/// # Errors
///
/// The rule does not compile.
pub fn bitdefender_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    action: &Planned,
    strategy: StatusStrategy,
    automatic: bool,
) -> Result<DeployRequest, BuildError> {
    if let Planned::Delete(id) = action {
        // A delete sends the recorded id alone.
        return Ok(DeployRequest::delete(id.clone()));
    }
    let (operation, stored) = operation_of(action, strategy);
    let actions_unsupported = !automatic
        && rule
            .block(PlatformId::Bitdefender.as_str())
            .and_then(|block| block.get("actions"))
            .is_some_and(|actions| !actions.is_null());
    let compiled = Bitdefender::compile(compile, rule, Some(table)).map_err(BuildError::Compile)?;
    let mut body = opentide_compile::json::Object::new();
    body.insert("params".into(), Bitdefender::body(&compiled));
    if actions_unsupported {
        body.insert("actions_unsupported".into(), Json::Bool(true));
    }
    Ok(DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&Json::Object(body)).unwrap_or_default(),
    ))
}

/// The request a Sysdig rule sends: its compiled body, and the runtime
/// policies it joins (the block's own, else the tenant's `policies`).
///
/// # Errors
///
/// The rule does not compile.
pub fn sysdig_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    action: &Planned,
    strategy: StatusStrategy,
) -> Result<DeployRequest, BuildError> {
    // The dry run's compile, so it shows this body and the block's policies.
    let compiled = Sysdig::compile(compile, rule, Some(table)).map_err(BuildError::Compile)?;
    let body = Sysdig::body(&compiled);
    let policies = compiled.policies.unwrap_or_else(|| {
        match opentide_compile::deploy::setup(table, "policies") {
            Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
            _ => Vec::new(),
        }
    });
    let (operation, stored) = operation_of(action, strategy);
    Ok(DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&body).unwrap_or_default(),
    )
    .with_policies(Some(policies)))
}

/// The request a Datadog rule sends: a delete names the stored id and
/// carries no body (JSON `null`); anything else is the rule compiled for the
/// tenant as the dry run compiles it.
///
/// # Errors
///
/// The rule does not compile.
pub fn datadog_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    action: &Planned,
    strategy: StatusStrategy,
) -> Result<DeployRequest, BuildError> {
    let body = if matches!(action, Planned::Delete(_)) {
        Json::Null
    } else {
        // A disable is compiled without the tenant there (RFC §8.2).
        Datadog::body(&Datadog::compile(compile, rule, Some(table)).map_err(BuildError::Compile)?)
    };
    let (operation, stored) = operation_of(action, strategy);
    Ok(DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&body).unwrap_or_default(),
    ))
}

/// The request an Exabeam rule sends: a delete names the stored id and
/// carries no body (JSON `null`); anything else is the rule compiled for the
/// tenant as the dry run compiles it.
///
/// # Errors
///
/// The rule does not compile.
pub fn exabeam_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    action: &Planned,
    strategy: StatusStrategy,
) -> Result<DeployRequest, BuildError> {
    let body = if matches!(action, Planned::Delete(_)) {
        // A delete sends no body.
        Json::Null
    } else {
        Exabeam::body(&Exabeam::compile(compile, rule, Some(table)).map_err(BuildError::Compile)?)
    };
    let (operation, stored) = operation_of(action, strategy);
    Ok(DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&body).unwrap_or_default(),
    ))
}

/// The request a Google SecOps rule sends: the plan's payload (the rule's
/// text, and the run state, run frequency and sections the deploy reads
/// beside it), the dry run's compile, under the stored id.
///
/// # Errors
///
/// [`BuildError::Compile`] when the rule does not compile, [`BuildError::Encode`]
/// when its payload cannot be encoded.
pub fn google_secops_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    action: &Planned,
    strategy: StatusStrategy,
) -> Result<DeployRequest, BuildError> {
    let compiled = GoogleSecops::compile(compile, rule, ()).map_err(BuildError::Compile)?;
    let (operation, stored) = operation_of(action, strategy);
    let body = serde_json::to_vec(&GoogleSecops::body(&compiled))
        .map_err(|error| BuildError::Encode(error.to_string()))?;
    Ok(DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        body,
    ))
}

/// The request a SentinelOne rule sends: the rule compiled for the tenant
/// (its setup's `$NAME` values resolved), under the stored id for an update
/// or a delete and under the rule's UUID for a create. A delete compiles
/// too, so a rule that cannot compile fails whatever its plan.
///
/// # Errors
///
/// A variable of the tenant's setup is unset, or the rule does not compile.
pub fn sentinel_one_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    tenant: &Tenant,
    action: &Planned,
) -> Result<DeployRequest, BuildError> {
    let table = resolved_table(table, tenant).map_err(BuildError::Unset)?;
    let compiled = SentinelOne::compile(compile, rule, &table).map_err(BuildError::Compile)?;
    let body = SentinelOne::body(&compiled).to_compact().into_bytes();
    Ok(match action {
        Planned::Delete(id) => DeployRequest::delete(id.clone()),
        Planned::Update(id) => DeployRequest::new(id.clone(), Operation::Update, body),
        Planned::Create => DeployRequest::new(rule.uuid.clone(), Operation::Create, body),
    })
}

/// The body a CrowdStrike rule compiles to for the tenant (its setup's
/// `$NAME` values resolved), the one [`crowdstrike_request`] sends.
///
/// # Errors
///
/// A variable of the tenant's setup is unset, or the rule does not compile.
pub fn crowdstrike_body(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &Json,
    tenant: &Tenant,
) -> Result<Json, BuildError> {
    let table = resolved_table(table, tenant).map_err(BuildError::Unset)?;
    let compiled = Crowdstrike::compile(compile, rule, &table).map_err(BuildError::Compile)?;
    Ok(Crowdstrike::body(&compiled))
}

#[cfg(test)]
mod tests {
    use super::*;

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn rule() -> opentide_compile::Rule {
        let text = format!(
            "name: Rule\nmetadata:\n  uuid: {UUID}\nconfigurations:\n  crowdstrike:\n    query: q\n"
        );
        let document = opentide_schema::node::load(&text).unwrap();
        opentide_compile::Rule::new(document.root().unwrap(), None)
    }

    #[test]
    fn an_update_of_a_rule_whose_strategy_disables_it_is_a_disable() {
        let update = Planned::Update("7".into());
        assert_eq!(
            operation_of(&update, StatusStrategy::Release),
            (Operation::Update, Some("7"))
        );
        assert_eq!(
            operation_of(&update, StatusStrategy::Disablement),
            (Operation::Disable, Some("7"))
        );
        assert_eq!(
            operation_of(&Planned::Create, StatusStrategy::Release),
            (Operation::Create, None)
        );
        assert_eq!(
            operation_of(&Planned::Delete("7".into()), StatusStrategy::Deletion),
            (Operation::Delete, Some("7"))
        );
    }

    #[test]
    fn a_plugin_is_sent_the_rule_its_block_and_the_stored_id() {
        let rule = rule();
        let body = plugin_body(&rule, "crowdstrike", Some("abc"));
        assert_eq!(
            body.get("configuration")
                .and_then(|block| block.get("query"))
                .and_then(Json::as_str),
            Some("q")
        );
        assert_eq!(body.get("remote_id").and_then(Json::as_str), Some("abc"));
        assert!(body.get("rule").is_some());
        // No id, no `remote_id`; a platform the rule has no block for is null.
        let fresh = plugin_body(&rule, "other", None);
        assert!(fresh.get("remote_id").is_none());
        assert_eq!(fresh.get("configuration"), Some(&Json::Null));
        let request = plugin_request(&rule, "crowdstrike", Operation::Create, None);
        assert_eq!(request.rule_id, UUID);
        assert_eq!(
            request.body,
            plugin_body(&rule, "crowdstrike", None)
                .to_compact()
                .into_bytes()
        );
    }

    #[test]
    fn a_crowdstrike_update_is_a_one_rule_list_that_holds_the_id() {
        let rule = rule();
        let body = Json::object([("name", "n".into())]);
        let update = crowdstrike_request(&rule, &Planned::Update("id1".into()), &body);
        assert_eq!(update.operation, Operation::Update);
        assert_eq!(update.rule_id, "id1");
        assert_eq!(update.body, br#"[{"name":"n","id":"id1"}]"#);
        let create = crowdstrike_request(&rule, &Planned::Create, &body);
        assert_eq!(
            (create.operation, create.rule_id.as_str()),
            (Operation::Create, UUID)
        );
        assert_eq!(create.body, br#"{"name":"n"}"#);
        let delete = crowdstrike_request(&rule, &Planned::Delete("id1".into()), &body);
        assert_eq!(
            (delete.operation, delete.rule_id.as_str()),
            (Operation::Delete, "id1")
        );
        assert!(delete.body.is_empty());
    }

    #[test]
    fn elastic_omits_suppression_only_where_the_tenant_turns_it_off() {
        let block = Json::object([("suppression", Json::object([("group_by", "host".into())]))]);
        let plain = Json::object([("name", "r".into())]);
        let off = Json::object([("setup", Json::object([("suppression", Json::Bool(false))]))]);
        assert!(elastic_suppression_off(&off));
        assert!(!elastic_suppression_off(&plain));
        assert!(elastic_suppression_omitted(
            &block,
            StatusStrategy::Release,
            true
        ));
        // A tenant that keeps suppression, a rule without one and a deletion
        // omit nothing.
        assert!(!elastic_suppression_omitted(
            &block,
            StatusStrategy::Release,
            false
        ));
        assert!(!elastic_suppression_omitted(
            &plain,
            StatusStrategy::Release,
            true
        ));
        assert!(!elastic_suppression_omitted(
            &block,
            StatusStrategy::Deletion,
            true
        ));
    }

    #[test]
    fn bitdefender_reads_automatic_actions_as_on_unless_the_tenant_says_off() {
        assert!(bitdefender_automatic(&Json::object([("name", "t".into())])));
        let off = Json::object([(
            "setup",
            Json::object([("automatic_actions", Json::Bool(false))]),
        )]);
        assert!(!bitdefender_automatic(&off));
    }
}
