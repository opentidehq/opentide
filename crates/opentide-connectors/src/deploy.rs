//! What `opentide deploy` sends for a rule (#1954): the request each platform's
//! deployer receives, built from the rule, its planned action and the tenant,
//! and what building it raised, as data for the caller to log. The command line
//! drives the run, logs, and prints; the requests are the connectors'.
//!
//! The builders are pure: they compile and encode, and send nothing.

pub mod adopt;
pub(crate) mod body;
pub mod driver;
pub(crate) mod kept;
pub(crate) mod listed;
pub mod listing;
pub(crate) mod members;
pub(crate) mod ours;
pub mod outcome;
pub(crate) mod steps;
mod window;

use opentide_compile::Json;
use opentide_compile::compiler::{
    self, CarbonBlack, Compiler, Graylog, GraylogTarget, Harfanglab, MicrosoftDefender, Sentinel,
    Splunk, SplunkTarget,
};
use opentide_compile::graylog::Version;
use opentide_compile::rule::CompileError;
use opentide_compile::state_plan::Planned;
use opentide_compile::strategy::StatusStrategy;

use crate::ConnectorError;
use crate::Tenant;
use crate::connector::{DeployRequest, Operation};

/// The operation a planned action sends, and the remote id it names: an
/// update of a rule whose strategy disables it is a disable. An adoption
/// ([`Planned::Adopt`]) names no id: it sends what the strategy does to a
/// rule found by its marker, a create where none is found.
#[must_use]
pub fn operation_of(action: &Planned, strategy: StatusStrategy) -> (Operation, Option<&str>) {
    match action {
        Planned::Create => (Operation::Create, None),
        Planned::Adopt => (
            match strategy {
                StatusStrategy::Deletion => Operation::Delete,
                StatusStrategy::Disablement => Operation::Disable,
                _ => Operation::Create,
            },
            None,
        ),
        Planned::Update(id) if strategy == StatusStrategy::Disablement => {
            (Operation::Disable, Some(id.as_str()))
        }
        Planned::Update(id) => (Operation::Update, Some(id.as_str())),
        Planned::Delete(id) => (Operation::Delete, Some(id.as_str())),
    }
}

/// Whether *action* deletes the rule: a planned delete, or an adoption
/// ([`Planned::Adopt`]) under a deletion strategy. Such a request sends no
/// compiled body.
#[must_use]
pub fn deletes(action: &Planned, strategy: StatusStrategy) -> bool {
    match action {
        Planned::Delete(_) => true,
        Planned::Adopt => strategy == StatusStrategy::Deletion,
        Planned::Create | Planned::Update(_) => false,
    }
}

/// *request* as *action* sends it: an adoption ([`Planned::Adopt`]) is
/// addressed to the rule's UUID, applies *operation* to what the lookup finds
/// ([`operation_of`]), and is looked up by marker first
/// ([`DeployRequest::adopting`]); any other action's request is returned as
/// it is.
#[must_use]
pub fn for_action(
    request: DeployRequest,
    rule: &opentide_compile::Rule,
    action: &Planned,
    operation: Operation,
) -> DeployRequest {
    if *action != Planned::Adopt {
        return request;
    }
    let mut request = request;
    request.rule_id.clone_from(&rule.uuid);
    request.operation = operation;
    request.adopting()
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
    table: &opentide_compile::config::Tenant,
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
    if *action == Planned::Adopt && operation == Operation::Delete {
        return Ok(Built {
            request: for_action(DeployRequest::delete(""), rule, action, operation),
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
        request: for_action(
            DeployRequest::new(stored.unwrap_or(&rule.uuid), operation, body),
            rule,
            action,
            operation,
        ),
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
/// shows: a delete names the stored id; an update, or a disable, is the one-rule list that
/// holds the body and the id; a create is the body under the rule's UUID. An
/// adoption is the body under the rule's UUID, its operation the
/// *strategy*'s ([`for_action`]): the connector builds the update from it
/// once it finds the rule's id.
#[must_use]
pub fn crowdstrike_request(
    rule: &opentide_compile::Rule,
    action: &Planned,
    strategy: StatusStrategy,
    body: &Json,
) -> DeployRequest {
    match action {
        Planned::Adopt => {
            let (operation, _) = operation_of(action, strategy);
            let bytes = if operation == Operation::Delete {
                Vec::new()
            } else {
                serde_json::to_vec(body).unwrap_or_default()
            };
            for_action(
                DeployRequest::new(rule.uuid.clone(), operation, bytes),
                rule,
                action,
                operation,
            )
        }
        Planned::Delete(id) => DeployRequest::delete(id.clone()),
        Planned::Update(id) => {
            let list = opentide_compile::crowdstrike::update_rule(body, id);
            let bytes = serde_json::to_vec(&Json::Array(vec![list])).unwrap_or_default();
            let (operation, _) = operation_of(action, strategy);
            DeployRequest::new(id.clone(), operation, bytes)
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
pub fn resolved_table(
    table: &opentide_compile::config::Tenant,
    tenant: &Tenant,
) -> Result<opentide_compile::config::Tenant, ConnectorError> {
    let mut resolved = table.clone();
    let Some(setup) = resolved.setup.as_object_mut() else {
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
    // What the create it may fall back to sends: no reset values (#1891).
    let create = opentide_compile::microsoft_defender::create_shape(compile, rule, tenant)
        .map_err(BuildError::Compile)?;
    Ok(Built {
        warnings: warnings_of(&compiled.1),
        request: DeployRequest::new(id, operation, body.to_compact().into_bytes())
            .with_create_body(create.to_compact().into_bytes()),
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
    table: &opentide_compile::config::Tenant,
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
    let correlation = opentide_compile::splunk::correlation_search(rule.block(platform), table)
        .map_err(BuildError::Compile)?;
    let name = opentide_compile::splunk::saved_search_name(&rule.name, correlation);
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
    let mut request = DeployRequest::new(name, operation, body);
    if !deletion {
        // The body without the clock: a `current` schedule's minute is the
        // send's, so the unchanged check reads it as a placeholder (#3606).
        let dry = Splunk::compile(
            compile,
            rule,
            SplunkTarget {
                tenant: table,
                clock: None,
            },
        )
        .map_err(BuildError::Compile)?;
        request = request.with_dry_body(Splunk::body(&dry).to_compact().into_bytes());
    }
    Ok(Built {
        request,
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
    table: &opentide_compile::config::Tenant,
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
    table: &opentide_compile::config::Tenant,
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

/// The request a Bitdefender rule sends: a delete names the recorded id
/// alone; anything else sends the compiled rule's `params`, the body the dry
/// run shows, and says when the tenant runs no automatic actions
/// (*automatic*) while the rule has some.
///
/// # Errors
///
/// The rule does not compile.
pub fn bitdefender_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &opentide_compile::config::Tenant,
    action: &Planned,
    strategy: StatusStrategy,
    automatic: bool,
) -> Result<DeployRequest, CompileError> {
    const PLATFORM: &str = "bitdefender";
    let (operation, stored) = operation_of(action, strategy);
    if deletes(action, strategy) {
        // A delete sends the recorded id alone (an adoption's, the rule's
        // UUID).
        let request = DeployRequest::delete(stored.unwrap_or_default());
        return Ok(for_action(request, rule, action, operation));
    }
    let actions_unsupported = !automatic
        && rule
            .block(PLATFORM)
            .and_then(|block| block.get("actions"))
            .is_some_and(|actions| !actions.is_null());
    let compiled = compiler::Bitdefender::compile(compile, rule, Some(table))?;
    let mut body = opentide_compile::json::Object::new();
    body.insert("params".into(), compiler::Bitdefender::body(&compiled));
    if actions_unsupported {
        body.insert("actions_unsupported".into(), Json::Bool(true));
    }
    let request = DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&Json::Object(body)).unwrap_or_default(),
    );
    Ok(for_action(request, rule, action, operation))
}

/// The request a Sysdig rule sends: the compiled rule the dry run shows, on
/// the policy ids its block names, as decimal text, the one form the
/// connector reads as ids. A block that names none sends none: the connector
/// takes the tenant's for the rule's policy type (sysdig-1.1, Policy
/// resolution) and warns when one's label is not the tenant's name for it
/// (`sysdig_policy_renamed`); the compile has already refused a rule that
/// would join none (`sysdig_policy_required`).
///
/// # Errors
///
/// The rule does not compile.
pub fn sysdig_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &opentide_compile::config::Tenant,
    action: &Planned,
    strategy: StatusStrategy,
) -> Result<DeployRequest, CompileError> {
    let compiled = compiler::Sysdig::compile(compile, rule, Some(table))?;
    let body = compiler::Sysdig::body(&compiled);
    let policies = compiled
        .policies
        .map(|ids| ids.into_iter().map(crate::sysdig::policy_id_text).collect());
    let (operation, stored) = operation_of(action, strategy);
    let request = DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&body).unwrap_or_default(),
    )
    .with_policies(policies);
    Ok(for_action(request, rule, action, operation))
}

/// The request a Datadog rule sends: the compiled rule the dry run shows
/// (a disable is compiled without the tenant there, RFC §8.2), the rules its
/// `from: signals` queries name read as `references` says; a delete sends no
/// body.
///
/// # Errors
///
/// The rule does not compile, or a rule it names has no id under
/// `references` (`datadog_rule_reference`).
pub fn datadog_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &opentide_compile::config::Tenant,
    action: &Planned,
    strategy: StatusStrategy,
    references: opentide_compile::datadog::References<'_>,
) -> Result<DeployRequest, CompileError> {
    let body = if deletes(action, strategy) {
        Json::Null
    } else if strategy == StatusStrategy::Disablement {
        // A disable sends `isEnabled: false` alone: nothing it names is read.
        let compiled = compiler::Datadog::compile(compile, rule, Some(table))?;
        compiler::Datadog::body(&compiled)
    } else {
        opentide_compile::datadog::compile_rule_with(
            compile,
            rule,
            strategy,
            Some(table),
            references,
        )?
        .body
    };
    let (operation, stored) = operation_of(action, strategy);
    let request = DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&body).unwrap_or_default(),
    );
    Ok(for_action(request, rule, action, operation))
}

/// The request an Exabeam rule sends: the compiled rule the dry run shows; a
/// delete sends no body.
///
/// # Errors
///
/// The rule does not compile.
pub fn exabeam_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &opentide_compile::config::Tenant,
    action: &Planned,
    strategy: StatusStrategy,
) -> Result<DeployRequest, CompileError> {
    let body = if deletes(action, strategy) {
        Json::Null
    } else {
        let compiled = compiler::Exabeam::compile(compile, rule, Some(table))?;
        compiler::Exabeam::body(&compiled)
    };
    let (operation, stored) = operation_of(action, strategy);
    let request = DeployRequest::new(
        stored.unwrap_or_default(),
        operation,
        serde_json::to_vec(&body).unwrap_or_default(),
    );
    Ok(for_action(request, rule, action, operation))
}

/// An Elastic request built, and whether the rule's techniques include one
/// outside the enterprise matrix (the caller warns of it).
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct ElasticBuilt {
    /// What the platform's deployer receives.
    pub request: DeployRequest,
    /// A technique of the rule is outside the enterprise ATT&CK matrix.
    pub non_enterprise: bool,
}

/// Whether an Elastic rule's block sets `suppression`, which a tenant whose
/// licence omits it drops (the caller warns of it).
#[must_use]
pub fn elastic_suppression(raw: &Json) -> bool {
    opentide_compile::preview::config_dump(opentide_schema::platforms::PlatformId::Elastic, raw)
        .get("suppression")
        .is_some_and(|value| !value.is_null())
}

/// The request an Elastic rule sends, compiled for its tenant as the dry run
/// compiles it (a deletion compiles nothing).
///
/// # Errors
///
/// The rule does not compile ([`BuildError::Compile`]), or the compiled body
/// cannot be encoded ([`BuildError::Refused`], in words).
pub fn elastic_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    table: &opentide_compile::config::Tenant,
    strategy: StatusStrategy,
) -> Result<ElasticBuilt, BuildError> {
    if strategy == StatusStrategy::Deletion {
        return Ok(ElasticBuilt {
            request: DeployRequest::delete(rule.uuid.clone()),
            non_enterprise: false,
        });
    }
    let compiled =
        compiler::Elastic::compile(compile, rule, Some(table)).map_err(BuildError::Compile)?;
    let non_enterprise = opentide_compile::elastic::rule_techniques(compile, rule)
        .iter()
        .any(|id| {
            compile
                .attack
                .name(id)
                .is_some_and(opentide_compile::attack::non_enterprise)
        });
    // The body the dry run shows for it.
    let body = compiler::Elastic::body(&compiled);
    let operation = if strategy == StatusStrategy::Disablement {
        Operation::Disable
    } else {
        Operation::Update
    };
    let body = serde_json::to_vec(&body)
        .map_err(|error| BuildError::Refused(format!("the compiled rule is not JSON: {error}")))?;
    Ok(ElasticBuilt {
        request: DeployRequest::new(rule.uuid.clone(), operation, body),
        non_enterprise,
    })
}

/// The request a Google SecOps rule sends: the plan's payload (the text, and
/// the run state, run frequency and sections beside it), compiled as the dry
/// run compiles it, under the id deployment state holds.
///
/// # Errors
///
/// The rule does not compile ([`BuildError::Compile`]), or the payload cannot
/// be encoded ([`BuildError::Encode`]).
pub fn google_secops_request(
    compile: &opentide_compile::Context<'_>,
    rule: &opentide_compile::Rule,
    tenant: &str,
    action: &Planned,
    strategy: StatusStrategy,
) -> Result<DeployRequest, BuildError> {
    let compiled =
        compiler::GoogleSecops::compile(compile, rule, tenant).map_err(BuildError::Compile)?;
    let payload = compiler::GoogleSecops::body(&compiled);
    let (operation, stored) = operation_of(action, strategy);
    let body =
        serde_json::to_vec(&payload).map_err(|error| BuildError::Encode(error.to_string()))?;
    let request = DeployRequest::new(stored.unwrap_or_default(), operation, body);
    Ok(for_action(request, rule, action, operation))
}

/// The request a SentinelOne rule sends, from the compiled *body*: the stored
/// id addresses an update, a disable or a delete. An adoption is the body under the
/// rule's UUID, its operation the *strategy*'s ([`for_action`]).
#[must_use]
pub fn sentinel_one_request(
    rule: &opentide_compile::Rule,
    action: &Planned,
    strategy: StatusStrategy,
    body: &Json,
) -> DeployRequest {
    let compiled = || body.to_compact().into_bytes();
    match action {
        Planned::Adopt => {
            let (operation, _) = operation_of(action, strategy);
            let bytes = if operation == Operation::Delete {
                Vec::new()
            } else {
                compiled()
            };
            for_action(
                DeployRequest::new(rule.uuid.clone(), operation, bytes),
                rule,
                action,
                operation,
            )
        }
        Planned::Delete(id) => DeployRequest::delete(id.clone()),
        Planned::Update(id) => {
            let (operation, _) = operation_of(action, strategy);
            DeployRequest::new(id.clone(), operation, compiled())
        }
        Planned::Create => DeployRequest::new(rule.uuid.clone(), Operation::Create, compiled()),
    }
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
        opentide_compile::Rule::new(document.root_node().unwrap(), None)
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
        let update = crowdstrike_request(
            &rule,
            &Planned::Update("id1".into()),
            StatusStrategy::Release,
            &body,
        );
        assert_eq!(update.operation, Operation::Update);
        assert_eq!(update.rule_id, "id1");
        // Unset tactic and technique are sent empty, to clear the tenant's.
        assert_eq!(
            update.body,
            br#"[{"name":"n","tactic":"","technique":"","id":"id1"}]"#
        );
        // Ones the rule sets are sent as written.
        let set = Json::object([("tactic", "TA0002".into()), ("technique", "T1059".into())]);
        let update = crowdstrike_request(
            &rule,
            &Planned::Update("id1".into()),
            StatusStrategy::Release,
            &set,
        );
        assert_eq!(
            update.body,
            br#"[{"tactic":"TA0002","technique":"T1059","id":"id1"}]"#
        );
        let create = crowdstrike_request(&rule, &Planned::Create, StatusStrategy::Release, &body);
        assert_eq!(
            (create.operation, create.rule_id.as_str()),
            (Operation::Create, UUID)
        );
        assert_eq!(create.body, br#"{"name":"n"}"#);
        let delete = crowdstrike_request(
            &rule,
            &Planned::Delete("id1".into()),
            StatusStrategy::Release,
            &body,
        );
        assert_eq!(
            (delete.operation, delete.rule_id.as_str()),
            (Operation::Delete, "id1")
        );
        assert!(delete.body.is_empty());
    }

    const STRATEGIES: [(StatusStrategy, Operation); 4] = [
        (StatusStrategy::Preview, Operation::Create),
        (StatusStrategy::Release, Operation::Create),
        (StatusStrategy::Disablement, Operation::Disable),
        (StatusStrategy::Deletion, Operation::Delete),
    ];

    #[test]
    fn an_adoption_sends_what_its_strategy_does_and_names_no_id() {
        for (strategy, operation) in STRATEGIES {
            assert_eq!(
                operation_of(&Planned::Adopt, strategy),
                (operation, None),
                "{strategy:?}"
            );
            assert_eq!(
                deletes(&Planned::Adopt, strategy),
                strategy == StatusStrategy::Deletion
            );
            // A planned delete deletes whatever the strategy; a create or an
            // update never does.
            assert!(deletes(&Planned::Delete("7".into()), strategy));
            assert!(!deletes(&Planned::Create, strategy));
            assert!(!deletes(&Planned::Update("7".into()), strategy));
        }
    }

    #[test]
    fn only_an_adoption_is_addressed_to_the_uuid_and_looked_up() {
        let rule = rule();
        let sent = || DeployRequest::new("id1", Operation::Update, b"{}".to_vec());
        assert!(!sent().adopt);
        for action in [
            Planned::Create,
            Planned::Update("id1".into()),
            Planned::Delete("id1".into()),
        ] {
            assert_eq!(
                for_action(sent(), &rule, &action, Operation::Delete),
                sent(),
                "{action:?}"
            );
        }
        let adopted = for_action(sent(), &rule, &Planned::Adopt, Operation::Disable);
        assert!(adopted.adopt);
        assert_eq!(
            (adopted.rule_id.as_str(), adopted.operation),
            (UUID, Operation::Disable)
        );
        assert_eq!(adopted.body, b"{}");
    }

    #[test]
    fn a_crowdstrike_or_sentinel_one_adoption_sends_the_create_body_under_the_uuid() {
        let rule = rule();
        let body = Json::object([("name", "n".into())]);
        for (strategy, operation) in STRATEGIES {
            let expected: &[u8] = if operation == Operation::Delete {
                b""
            } else {
                br#"{"name":"n"}"#
            };
            for request in [
                crowdstrike_request(&rule, &Planned::Adopt, strategy, &body),
                sentinel_one_request(&rule, &Planned::Adopt, strategy, &body),
            ] {
                assert!(request.adopt, "{strategy:?}");
                assert_eq!(
                    (request.rule_id.as_str(), request.operation),
                    (UUID, operation),
                    "{strategy:?}"
                );
                assert_eq!(request.body, expected, "{strategy:?}");
            }
        }
        // Neither looks up a rule it has an id for, or one it creates.
        for action in [Planned::Create, Planned::Update("7".into())] {
            assert!(!crowdstrike_request(&rule, &action, StatusStrategy::Release, &body).adopt);
            assert!(!sentinel_one_request(&rule, &action, StatusStrategy::Release, &body).adopt);
        }
    }

    /// #4695: sent as an update, a disable of a rule gone from the tenant
    /// would create it again (row 3b).
    #[test]
    fn a_crowdstrike_or_sentinel_one_disable_by_id_is_a_disable() {
        let (rule, body) = (rule(), Json::object([("name", "n".into())]));
        let update = Planned::Update("7".into());
        for (strategy, operation) in [
            (StatusStrategy::Disablement, Operation::Disable),
            (StatusStrategy::Release, Operation::Update),
            (StatusStrategy::Preview, Operation::Update),
        ] {
            for request in [
                crowdstrike_request(&rule, &update, strategy, &body),
                sentinel_one_request(&rule, &update, strategy, &body),
            ] {
                assert_eq!(request.operation, operation);
                assert_eq!(request.rule_id, "7");
                assert!(!request.body.is_empty());
            }
        }
    }

    /// [`derived_address`](opentide_compile::derived::derived_address) is what
    /// each request builder sends, for the compile corpus's rules (Defender's
    /// is its connector fixture: the corpus holds none).
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one table of cases, and the builder each platform's request comes from"
    )]
    fn the_derived_address_is_what_each_request_names() {
        use std::path::PathBuf;
        use std::sync::Arc;

        use opentide_compile::config::Tenant as Table;
        use opentide_compile::derived::derived_address;
        use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

        let repository = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/");
        let corpus = "golden/payloads/corpus/objects/rules/";
        let cases = [
            ("sentinel", format!("{corpus}sentinel-full.yaml"), ""),
            (
                "microsoft_defender",
                "fixtures/microsoft_defender/microsoft-defender-minimal.yaml".to_owned(),
                "",
            ),
            ("splunk", format!("{corpus}splunk-full.yaml"), ""),
            (
                "splunk",
                format!("{corpus}splunk-full.yaml"),
                r#""enterprise_security": true"#,
            ),
            (
                "harfanglab",
                format!("{corpus}harfanglab-sigma.yaml"),
                r#""source_id": "s""#,
            ),
            (
                "harfanglab",
                format!("{corpus}harfanglab-yara.yaml"),
                r#""source_id": "s""#,
            ),
            (
                "carbon_black_cloud",
                format!("{corpus}carbon-black-full.yaml"),
                r#""watchlist": "w""#,
            ),
            ("elastic", format!("{corpus}elastic-full.yaml"), ""),
        ];
        for (platform, file, setup) in cases {
            let text = std::fs::read_to_string(format!("{repository}{file}")).unwrap();
            let fs = Arc::new(MemoryFs::new());
            fs.create_dir("/ws/.opentide/configurations/platforms");
            fs.create_dir("/ws/objects/rules");
            fs.write("/ws/objects/rules/r.yaml", text);
            let roots = RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            };
            let workspace = Workspace::open(fs as Arc<dyn FileSystem>, Options { roots }).unwrap();
            let owned = opentide_compile::Owned::new(
                &opentide_schema::vocab::Vocabularies::bundled(),
                &workspace.configuration().resolved,
            )
            .unwrap();
            let index = workspace.index().clone();
            let cx = owned.context(&index);
            let document = opentide_schema::node::load(
                &std::fs::read_to_string(format!("{repository}{file}")).unwrap(),
            )
            .unwrap();
            let rule = opentide_compile::Rule::new(document.root_node().unwrap(), None);
            let json = format!(r#"{{"name": "staging", "setup": {{{setup}}}}}"#);
            let table = Table::from_json(&serde_json::from_str(&json).unwrap()).unwrap();
            let connection = || {
                Tenant::from_setup(
                    platform,
                    "staging",
                    table.setup.as_object().unwrap(),
                    &crate::Environment::from_pairs([("UNUSED", "")]),
                    crate::credentials::Mode::Required,
                    &crate::harfanglab::http_defaults(),
                )
                .unwrap()
            };
            let now = jiff::Timestamp::UNIX_EPOCH;
            let release = StatusStrategy::Release;
            let delete = StatusStrategy::Deletion;
            let sent: Vec<DeployRequest> = match platform {
                "sentinel" => [false, true]
                    .map(|deletion| {
                        sentinel_request(&cx, &rule, "staging", deletion)
                            .unwrap()
                            .request
                    })
                    .into(),
                "microsoft_defender" => [release, delete]
                    .map(|strategy| {
                        microsoft_defender_request(&cx, &rule, "staging", strategy)
                            .unwrap()
                            .request
                    })
                    .into(),
                "splunk" => [false, true]
                    .map(|deletion| {
                        splunk_request(&cx, &rule, platform, &table, now, deletion)
                            .unwrap()
                            .request
                    })
                    .into(),
                "harfanglab" => [false, true]
                    .map(|deletion| {
                        harfanglab_request(&cx, &rule, &table, &connection(), deletion)
                            .unwrap()
                            .request
                    })
                    .into(),
                "carbon_black_cloud" => {
                    let built = carbon_black_request(&cx, &rule, &table, &connection(), now)
                        .unwrap()
                        .unwrap();
                    // The IOC id is the body's `uuid`, the report's.
                    let body: serde_json::Value =
                        serde_json::from_slice(&built.request.body).unwrap();
                    assert_eq!(body["uuid"].as_str(), Some(built.request.rule_id.as_str()));
                    vec![built.request]
                }
                _ => [release, delete]
                    .map(|strategy| {
                        elastic_request(&cx, &rule, &table, strategy)
                            .unwrap()
                            .request
                    })
                    .into(),
            };
            let address = derived_address(platform, &rule, &table);
            // A HarfangLab YARA file is addressed by the id HarfangLab gives
            // it, kept in state: it has no derived address.
            if platform == "harfanglab"
                && opentide_compile::harfanglab::Kind::of(&rule)
                    == Some(opentide_compile::harfanglab::Kind::Yara)
            {
                assert_eq!(address, None, "{file}");
                continue;
            }
            for request in sent {
                assert_eq!(
                    address.as_deref(),
                    Some(request.rule_id.as_str()),
                    "{platform} {file} {setup}"
                );
            }
        }
    }
}
