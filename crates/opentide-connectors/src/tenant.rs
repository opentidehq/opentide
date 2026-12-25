//! A tenant: its name, its HTTP settings and its credentials, read from its
//! `setup` table (`configurations/platforms/<platform>.toml`).
//!
//! The setup is the configuration's own value, an [`Object`] in file order,
//! never a `toml::Table`: TOML has no null and no integer past `i64`, so a
//! round trip through it lost both (#1967).
//!
//! Each tenant is read on its own, so two tenants of one platform with
//! different `ssl` settings get different clients (#742: the first tenant's
//! settings used to apply to all).

use std::collections::BTreeMap;

use opentide_compile::config::Config;
use opentide_core::json::{Json, Object};
use opentide_schema::platforms::PlatformId;

use crate::credentials::{self, Credential, CredentialSource, Mode, Origin};
use crate::error::ConnectorError;
use crate::http::HttpSettings;
use crate::{Environment, Secret};

/// The words a tenant's `ssl` takes, as `SSL_TRUE_WORDS` and
/// `SSL_FALSE_WORDS` in the configuration models.
pub const SSL_TRUE_WORDS: [&str; 4] = ["true", "yes", "on", "1"];
/// See [`SSL_TRUE_WORDS`].
pub const SSL_FALSE_WORDS: [&str; 4] = ["false", "no", "off", "0"];

/// Which tenant a message or an event is about.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TenantLabel {
    /// The platform's identifier (`sentinel`, `elastic`).
    pub platform: String,
    /// The tenant's name.
    pub tenant: String,
}

impl TenantLabel {
    /// The label of *tenant* on *platform*.
    pub fn new(platform: impl Into<String>, tenant: impl Into<String>) -> Self {
        Self {
            platform: platform.into(),
            tenant: tenant.into(),
        }
    }
}

/// One tenant, ready for a client.
#[derive(Clone, Debug)]
pub struct Tenant {
    /// Its platform and name.
    pub label: TenantLabel,
    /// Its HTTP settings.
    pub http: HttpSettings,
    /// Its setup values, resolved; secrets print as `***`.
    pub setup: BTreeMap<String, Credential>,
    /// The variables read the 0.21.0 way, to warn about once.
    pub legacy_variables: Vec<String>,
    /// The setup's lists of strings (Elastic's `index`), as written: they
    /// name no credential. A table of arrays of `{ id, name }` (Sysdig's
    /// `policies`) is here per entry, as `policies.<entry>`: its ids as
    /// text.
    pub lists: BTreeMap<String, Vec<String>>,
    /// The setup's tables of strings (Graylog's `stream_ids`), as written,
    /// in file order: they name no credential. A table of arrays of `{ id,
    /// name }` is here per entry, as `policies.<entry>`: each id's label.
    pub tables: BTreeMap<String, Vec<(String, String)>>,
}

impl Tenant {
    /// The tenant *name* of *platform* from its `setup` table.
    ///
    /// A `null` value is unset: the key is read as if it were not written.
    /// `ssl` is read as a boolean, a boolean word, or a `$NAME` whose value is one; an unset
    /// `$NAME` is refused before anything is sent. Every other string value
    /// is resolved as a credential in *mode*. *defaults* are the platform's
    /// timeout and retries: no tenant key sets them.
    pub fn from_setup(
        platform: &str,
        name: &str,
        setup: &Object,
        env: &Environment,
        mode: Mode,
        defaults: &HttpSettings,
    ) -> Result<Self, ConnectorError> {
        let label = TenantLabel::new(platform, name);
        let setup_error = |message: String| ConnectorError::Setup {
            platform: platform.to_owned(),
            tenant: name.to_owned(),
            message,
        };
        // A setup key a platform removed (HarfangLab's `type`,
        // platform-harfanglab 1.6) fails the tenant before anything is
        // resolved, with the message `validate` reports at the key.
        if platform == PlatformId::Harfanglab.as_str()
            && let Some((key, message)) =
                opentide_schema::configuration::models::REMOVED_HARFANGLAB_KEYS
                    .iter()
                    .find(|(key, _)| setup.get(*key).is_some_and(|value| !value.is_null()))
        {
            return Err(setup_error(format!("{key}: {message}")));
        }
        let mut http = defaults.clone();
        if let Some(value) = setup.get("ssl").filter(|value| !value.is_null()) {
            http.tls.verify =
                ssl(value, env, mode).map_err(|error| setup_error(error.to_string()))?;
        }
        let mut values = BTreeMap::new();
        let mut legacy_variables = Vec::new();
        let mut lists = BTreeMap::new();
        let mut tables = BTreeMap::new();
        for (key, value) in setup {
            if key == "ssl" {
                continue;
            }
            let text = match value {
                Json::Null => continue,
                Json::Array(items) if items.iter().any(|item| item.as_object().is_some()) => {
                    // An array of `{ id, name, .. }` tables (Sysdig's
                    // `[[tenants.setup.policies]]`): the ids as text under
                    // the key in `lists`, and each id's `name` under the same
                    // key in `tables`.
                    let ids = items
                        .iter()
                        .filter_map(|item| item.get("id").map(Json::to_text))
                        .collect();
                    let labels = items
                        .iter()
                        .filter_map(|item| {
                            let name = item.get("name")?.as_str()?;
                            Some((item.get("id")?.to_text(), name.to_owned()))
                        })
                        .collect();
                    lists.insert(key.clone(), ids);
                    tables.insert(key.clone(), labels);
                    continue;
                }
                Json::Array(items) => {
                    let texts: Vec<String> = items
                        .iter()
                        .filter_map(|item| item.as_str().map(str::to_owned))
                        .collect();
                    lists.insert(key.clone(), texts);
                    continue;
                }
                Json::Object(entries) => {
                    let texts: Vec<(String, String)> = entries
                        .iter()
                        .filter_map(|(name, item)| {
                            item.as_str().map(|text| (name.clone(), text.to_owned()))
                        })
                        .collect();
                    tables.insert(key.clone(), texts);
                    continue;
                }
                Json::Str(text) => text.clone(),
                Json::Bool(_) | Json::Int(_) | Json::UInt(_) | Json::Float(_) => scalar_text(value),
            };
            let resolved = credentials::resolve(
                &text,
                env,
                mode,
                Origin {
                    platform,
                    tenant: name,
                    key,
                },
            )?;
            if let Some(variable) = resolved.legacy_variable {
                legacy_variables.push(variable);
            }
            values.insert(key.clone(), resolved.credential);
        }
        Ok(Self {
            label,
            http,
            setup: values,
            legacy_variables,
            lists,
            tables,
        })
    }

    /// A setup value's secret, or the error a command that sends reports
    /// when it is missing or a placeholder.
    pub fn secret(&self, key: &str) -> Result<&Secret, ConnectorError> {
        match self.setup.get(key) {
            Some(Credential::Value(secret)) => Ok(secret),
            Some(Credential::Placeholder { variable }) => Err(ConnectorError::MissingCredential {
                platform: self.label.platform.clone(),
                tenant: self.label.tenant.clone(),
                key: key.to_owned(),
                variable: variable.clone(),
            }),
            None => Err(ConnectorError::Setup {
                platform: self.label.platform.clone(),
                tenant: self.label.tenant.clone(),
                message: format!("{key} is missing"),
            }),
        }
    }

    /// A setup value's secret when the setup names *key*, `None` when it does
    /// not: a key a tenant may leave out. A `$NAME` placeholder is the same
    /// error as [`Tenant::secret`]'s, since a key that is named must be set.
    pub fn optional_secret(&self, key: &str) -> Result<Option<&Secret>, ConnectorError> {
        if self.setup.contains_key(key) {
            self.secret(key).map(Some)
        } else {
            Ok(None)
        }
    }

    /// The setup's list *key* (`index`), empty when it has none.
    pub fn list(&self, key: &str) -> &[String] {
        self.lists.get(key).map_or(&[], Vec::as_slice)
    }

    /// The setup's *key* as a list of strings, for a setting the platform's
    /// schema allows as a string or a list (Graylog's `streams`): a string is a
    /// list of one, as compile reads it (`setup_list`), and the key left out is
    /// empty. [`Tenant::list`] reads a list only, so a string is no list at all
    /// there: use this for a setting the schema allows as one string, and
    /// [`Tenant::list`] for one that is a list alone (Elastic's `index`).
    pub fn strings(&self, key: &str) -> Vec<String> {
        if let Some(list) = self.lists.get(key) {
            return list.clone();
        }
        self.setup
            .get(key)
            .and_then(Credential::secret)
            .map(|one| vec![one.expose().to_owned()])
            .unwrap_or_default()
    }

    /// The setup's table *key* (`stream_ids`), empty when it has none.
    pub fn table(&self, key: &str) -> &[(String, String)] {
        self.tables.get(key).map_or(&[], Vec::as_slice)
    }

    /// Every resolved secret of this tenant, for a redactor.
    pub fn secrets(&self) -> impl Iterator<Item = &Secret> {
        self.setup.values().filter_map(Credential::secret)
    }
}

/// A native backtest plan that writes, as the platform's backtester names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NativeWrite {
    /// Elastic's rule preview: a write into the preview index.
    Preview,
    /// Datadog's historical job: a job object on the tenant.
    Job,
}

/// What a connection's credential lets a native plan do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Native {
    /// The native plan may run.
    Allowed,
    /// The tenant did not ask for it (Datadog without `native_jobs`): the
    /// plan is the ordinary one, not a fallback.
    NotRequested,
    /// The native plan needs more than read and the credential is read-only:
    /// replay or estimate instead, and the result's fidelity says so.
    FallBack,
}

/// What `[tenants.backtest]` of a tenant makes of a backtest: which
/// credential it holds and whether the tenant allows a historical job.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Backtest {
    /// The credential the connection holds.
    pub source: CredentialSource,
    /// `native_jobs` (Datadog only); `false` when the table does not set it.
    pub native_jobs: bool,
}

impl Backtest {
    /// A tenant with no `[tenants.backtest]`: its `setup` credentials and no
    /// historical job.
    pub const SETUP: Self = Self {
        source: CredentialSource::Setup,
        native_jobs: false,
    };

    /// Whether *write*'s native plan may run with this connection, as the
    /// executor and the planner ask (specification `backtest` 1.9, "Safety and
    /// cost"). A `[tenants.backtest]` credential is not assumed to be
    /// read-only: Elastic's preview is tried with whichever credential the
    /// backtest holds, and a tenant that refuses it for privilege (`403`) is
    /// replayed instead (`ConnectorError::Forbidden`). A Datadog job creates an
    /// object, so it needs `native_jobs`, and a credential that may write.
    pub fn native(&self, write: NativeWrite) -> Native {
        match (write, self.source) {
            (NativeWrite::Preview, _) => Native::Allowed,
            (NativeWrite::Job, _) if !self.native_jobs => Native::NotRequested,
            (NativeWrite::Job, CredentialSource::Setup) => Native::Allowed,
            (NativeWrite::Job, CredentialSource::ReadOnly) => Native::FallBack,
        }
    }
}

/// The keys of a credential that name who signs in, not the secret that does:
/// a table that sets only these holds no credential of its own.
const IDENTITY_KEYS: [&str; 4] = [
    "azure_tenant_id",
    "azure_client_id",
    "tenant_id",
    "client_id",
];

/// The `setup` keys of *platform* that hold a secret, from the registry of the
/// credential keys a backtest may replace (the platform's models), less the
/// keys that name who signs in, a mode or an audience: what a report, a log or
/// a cache must never hold, whatever the key is called. Empty for a platform
/// with no model.
#[must_use]
pub fn secret_keys(platform: &str) -> Vec<&'static str> {
    PlatformId::parse(platform)
        .map_or_else(
            Vec::new,
            opentide_schema::configuration::models::backtest_credential_keys,
        )
        .into_iter()
        .filter(|key| {
            !IDENTITY_KEYS.contains(key) && *key != "auth" && !key.ends_with("oidc_audience")
        })
        .collect()
}

/// *setup* with the credential of a tenant's `[tenants.backtest]` table in its
/// place, and the settings the table makes. Only a credential the table
/// supplies replaces the `setup`'s; every other `setup` key (URLs, workspace
/// ids, region) stays.
///
/// - A table that sets a secret (anything but `IDENTITY_KEYS`) holds the
///   connection's credential: the result is [`CredentialSource::ReadOnly`].
///   A table that sets only an identity key is an error, never `ReadOnly`.
/// - On Sentinel and Microsoft Defender the table supplies the **whole**
///   credential for its `auth` mode (the table's, else the `setup`'s): the
///   `setup`'s secret, token and audience are dropped, never merged in, so a
///   deploy secret is not used for a backtest. An incomplete credential is an
///   error naming the missing key.
/// - On CrowdStrike and Exabeam a table sets `client_id` and `client_secret`
///   together, on Datadog `api_key` and `app_key` together: a half would pair
///   the table's key with the deploy's. Elsewhere the one secret is replaced.
///
/// A `null` value is unset, as in a `setup`. A credential must be a `$NAME`
/// placeholder: a literal secret is refused, and the message names the key,
/// never the value.
///
/// # Errors
///
/// [`ConnectorError::Setup`] for a key that is not one of *platform*'s
/// credential keys, a credential that is not a `$NAME` placeholder, an
/// incomplete or contradictory credential, a `native_jobs` that is not a
/// boolean, and `native_jobs` on any platform but Datadog.
pub fn backtest_setup(
    platform: &str,
    name: &str,
    setup: &Object,
    table: &Object,
) -> Result<(Object, Backtest), ConnectorError> {
    let setup_error = |message: String| ConnectorError::Setup {
        platform: platform.to_owned(),
        tenant: name.to_owned(),
        message: format!("[tenants.backtest] {message}"),
    };
    let id = PlatformId::parse(platform);
    let keys = id.map_or_else(
        Vec::new,
        opentide_schema::configuration::models::backtest_credential_keys,
    );
    let mut settings = Backtest::SETUP;
    let mut supplied: Vec<(&String, &Json)> = Vec::new();
    for (key, value) in table {
        if value.is_null() {
            continue;
        }
        if key == opentide_schema::configuration::models::NATIVE_JOBS_KEY {
            if id != Some(PlatformId::Datadog) {
                return Err(setup_error(format!(
                    "native_jobs is Datadog-only: {platform} has no historical job"
                )));
            }
            let Json::Bool(enabled) = value else {
                return Err(setup_error("native_jobs is true or false".to_owned()));
            };
            settings.native_jobs = *enabled;
            continue;
        }
        if !keys.contains(&key.as_str()) {
            return Err(setup_error(format!(
                "{key} is not a credential of {platform}: only its credential keys are replaced"
            )));
        }
        // `auth` and the audience name a mode and a service, not a secret.
        let plain = key == "auth" || key.ends_with("oidc_audience");
        let is_placeholder = value
            .as_str()
            .is_some_and(|text| opentide_workspace::info::env_reference(text).is_some());
        if !plain && !is_placeholder {
            return Err(setup_error(format!("{key} must be a $NAME placeholder")));
        }
        if plain && value.as_str().is_none_or(str::is_empty) {
            return Err(setup_error(format!("{key} must be text")));
        }
        supplied.push((key, value));
    }
    let mut merged = setup.clone();
    if supplied.is_empty() {
        return Ok((merged, settings));
    }
    if supplied
        .iter()
        .all(|(key, _)| IDENTITY_KEYS.contains(&key.as_str()))
    {
        let named: Vec<&str> = supplied.iter().map(|(key, _)| key.as_str()).collect();
        return Err(setup_error(format!(
            "sets {} and no secret: a backtest credential supplies the secret that signs in",
            named.join(", ")
        )));
    }
    let has = |key: &str| supplied.iter().any(|(held, _)| held == &key);
    let missing = |key: &str| {
        setup_error(format!(
            "{key} is missing: the table supplies the whole credential"
        ))
    };
    match id {
        Some(entra @ (PlatformId::Sentinel | PlatformId::MicrosoftDefender)) => {
            let prefix = if entra == PlatformId::Sentinel {
                "azure_"
            } else {
                ""
            };
            entra_credential(prefix, setup, table, &mut merged, &has, &setup_error)?;
        }
        Some(other) => {
            for key in required_together(other) {
                if !has(key) {
                    return Err(missing(key));
                }
            }
        }
        None => {}
    }
    for (key, value) in supplied {
        merged.insert(key.clone(), value.clone());
    }
    settings.source = CredentialSource::ReadOnly;
    Ok((merged, settings))
}

/// The credential keys a table sets together, on a platform whose credential
/// is more than one key: a table that sets one names all. Sentinel and
/// Microsoft Defender are [`entra_credential`]'s; every other platform has a
/// single secret.
fn required_together(platform: PlatformId) -> &'static [&'static str] {
    match platform {
        PlatformId::Crowdstrike | PlatformId::Exabeam => &["client_id", "client_secret"],
        PlatformId::Datadog => &["api_key", "app_key"],
        PlatformId::Rapid7
        | PlatformId::Sentinel
        | PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::CarbonBlackCloud
        | PlatformId::SentinelOne
        | PlatformId::Harfanglab
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::GoogleSecops
        | PlatformId::Graylog => &[],
    }
}

/// [`backtest_setup`]'s credential of Sentinel (`prefix` `azure_`) and Microsoft
/// Defender: the table's whole credential for its `auth` mode replaces the
/// `setup`'s in *merged*, whose own secret, token and audience are dropped.
/// *has* says whether the table sets a key; *fail* makes the error.
fn entra_credential(
    prefix: &str,
    setup: &Object,
    table: &Object,
    merged: &mut Object,
    has: &dyn Fn(&str) -> bool,
    fail: &dyn Fn(String) -> ConnectorError,
) -> Result<(), ConnectorError> {
    let setup_error = fail;
    let missing = |key: &str| {
        fail(format!(
            "{key} is missing: the table supplies the whole credential"
        ))
    };
    let k = |suffix: &str| format!("{prefix}{suffix}");
    let text =
        |object: &Object, key: &str| object.get(key).and_then(Json::as_str).map(str::to_owned);
    let auth = text(table, "auth")
        .or_else(|| text(setup, "auth"))
        .unwrap_or_else(|| "client_secret".to_owned());
    let (secret, token, file, url, request, audience) = (
        k("client_secret"),
        k("federated_token"),
        k("federated_token_file"),
        k("oidc_request_url"),
        k("oidc_request_token"),
        k("oidc_audience"),
    );
    // The `setup`'s secret, token and audience are never used for a backtest.
    for dropped in [&secret, &token, &file, &url, &request, &audience] {
        merged.shift_remove(dropped);
    }
    let client = k("client_id");
    if !has(&client) {
        return Err(missing(&client));
    }
    match auth.as_str() {
        "client_secret" => {
            if !has(&secret) {
                return Err(missing(&secret));
            }
            if let Some(extra) = [&token, &file, &url, &request, &audience]
                .into_iter()
                .find(|key| has(key))
            {
                return Err(setup_error(format!(
                    "{extra} is for auth = \"oidc\", not \"client_secret\""
                )));
            }
        }
        "oidc" => {
            if has(&secret) {
                return Err(setup_error(format!(
                    "{secret} is for auth = \"client_secret\", not \"oidc\""
                )));
            }
            let pair = has(&url) || has(&request);
            match [has(&token), has(&file), pair]
                .iter()
                .filter(|held| **held)
                .count()
            {
                0 => {
                    return Err(setup_error(format!(
                        "auth = \"oidc\" needs one of {token}, {file}, or {url} with {request}"
                    )));
                }
                1 => {}
                _ => {
                    return Err(setup_error(format!(
                        "auth = \"oidc\" takes exactly one of {token}, {file}, or {url} with {request}"
                    )));
                }
            }
            if pair {
                for half in [&url, &request] {
                    if !has(half) {
                        return Err(missing(half));
                    }
                }
            }
        }
        other => {
            return Err(setup_error(format!(
                "auth is client_secret or oidc, not {other}"
            )));
        }
    }
    Ok(())
}

/// The environment variables a connection's `$NAME` values name that are
/// unset, sorted, each once: what a report tells a person to set. *setup* is
/// the merged setup ([`backtest_setup`]).
pub fn unset_variables(setup: &Object, env: &Environment) -> Vec<String> {
    let mut unset: Vec<String> = setup
        .values()
        .filter_map(Json::as_str)
        .filter_map(opentide_workspace::info::env_reference)
        .filter(|variable| env.get(variable).is_none())
        .map(str::to_owned)
        .collect();
    unset.sort();
    unset.dedup();
    unset
}

/// The tenants *config* (a workspace's resolved configuration) lists for
/// *platform*, in file order: each one's `name` and its `setup` table as
/// written, ready for [`Tenant::from_setup`].
pub fn configured(config: &Config, platform: &str) -> Vec<(String, Object)> {
    config
        .tenants(platform)
        .iter()
        .map(|tenant| {
            let setup = tenant.setup.as_object().cloned().unwrap_or_default();
            (tenant.name.clone(), setup)
        })
        .collect()
}

/// A scalar setup value as the text a credential holds: an integer's
/// digits, whatever its size, a boolean as `true` or `false`, and a float
/// as TOML writes it (`1.0`, `0.5`, `inf`, `nan`), as the credentials read
/// from a TOML table always were.
fn scalar_text(value: &Json) -> String {
    match value {
        Json::Int(number) => number.to_string(),
        Json::UInt(number) => number.to_string(),
        Json::Float(number) => float_text(*number),
        Json::Bool(flag) => flag.to_string(),
        other => other.to_compact(),
    }
}

/// *number* as `toml` 0.8 writes a float: any NaN as `nan`.
fn float_text(number: f64) -> String {
    if number.is_nan() {
        return "nan".to_owned();
    }
    if number.is_finite() && number.fract() == 0.0 {
        format!("{number:.1}")
    } else {
        number.to_string()
    }
}

/// Why a tenant's `ssl` is not a verify flag; its text is the tenant's setup
/// failure.
#[derive(Debug, thiserror::Error)]
enum SslError {
    /// The variable the setting names holds neither word.
    #[error("ssl must be true or false, got {found:?} from {variable}")]
    Variable {
        /// What the variable holds.
        found: String,
        /// Its name.
        variable: String,
    },
    /// The variable the setting names is not set, and the run sends.
    #[error("ssl is unset ({reference}). Set that environment variable to true or false.")]
    Unset {
        /// The setting as written (`$NAME`).
        reference: String,
    },
    /// A text that is neither word.
    #[error("ssl must be true or false, got {0:?}")]
    Word(String),
    /// Neither a boolean nor a text.
    #[error("ssl must be true or false, got {0}")]
    Other(String),
}

/// A tenant's `ssl` as the verify flag.
fn ssl(value: &Json, env: &Environment, mode: Mode) -> Result<bool, SslError> {
    let word = |text: &str| {
        let lowered = text.trim().to_lowercase();
        if SSL_TRUE_WORDS.contains(&lowered.as_str()) {
            Some(true)
        } else if SSL_FALSE_WORDS.contains(&lowered.as_str()) {
            Some(false)
        } else {
            None
        }
    };
    match value {
        Json::Bool(flag) => Ok(*flag),
        Json::Str(text) => {
            if let Some(variable) = opentide_workspace::info::env_reference(text) {
                return match env.get(variable) {
                    Some(found) => word(found).ok_or_else(|| SslError::Variable {
                        found: found.to_owned(),
                        variable: variable.to_owned(),
                    }),
                    // A run that sends nothing keeps verifying.
                    None if mode == Mode::Counting => Ok(true),
                    None => Err(SslError::Unset {
                        reference: text.clone(),
                    }),
                };
            }
            word(text).ok_or_else(|| SslError::Word(text.clone()))
        }
        other => Err(SslError::Other(scalar_text(other))),
    }
}

/// Microsoft Graph, which Microsoft Defender's tenants are reached through.
pub(crate) const GRAPH_HOST: &str = "https://graph.microsoft.com";
/// CrowdStrike's API in its default cloud (US-1).
const CROWDSTRIKE_HOST: &str = "https://api.crowdstrike.com";
/// The Log Analytics API, which Microsoft Sentinel's queries run on.
const LOG_ANALYTICS_HOST: &str = "https://api.loganalytics.io";

/// The address a transport failure is reported at for a tenant of *platform*
/// configured without a URL, or `None` for a platform
/// whose tenants name their own.
pub const fn default_host(platform: PlatformId) -> Option<&'static str> {
    match platform {
        PlatformId::MicrosoftDefender => Some(GRAPH_HOST),
        PlatformId::Crowdstrike => Some(CROWDSTRIKE_HOST),
        PlatformId::Sentinel => Some(LOG_ANALYTICS_HOST),
        PlatformId::Splunk
        | PlatformId::SentinelOne
        | PlatformId::Harfanglab
        | PlatformId::CarbonBlackCloud
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Graylog
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Datadog
        | PlatformId::Rapid7 => None,
    }
}

#[cfg(test)]
mod tests {
    /// The secret keys are the platform's credential keys less who signs in,
    /// the mode and the audience.
    #[test]
    fn the_secret_keys_are_the_credential_keys_that_are_not_identity() {
        assert_eq!(super::secret_keys("google_secops"), vec!["credentials"]);
        assert_eq!(super::secret_keys("datadog"), vec!["api_key", "app_key"]);
        let sentinel = super::secret_keys("sentinel");
        assert!(sentinel.contains(&"azure_client_secret"), "{sentinel:?}");
        for plain in [
            "azure_client_id",
            "azure_tenant_id",
            "auth",
            "azure_oidc_audience",
        ] {
            assert!(!sentinel.contains(&plain), "{plain}");
        }
        assert!(super::secret_keys("nope").is_empty());
    }

    use super::*;

    #[test]
    fn a_removed_harfanglab_setup_key_fails_a_harfanglab_tenant_only() {
        let setup: Object = serde_json::from_str(r#"{"type": "sigma"}"#).unwrap();
        let tenant = |platform| {
            Tenant::from_setup(
                platform,
                "soc",
                &setup,
                &Environment::default(),
                Mode::Counting,
                &HttpSettings::default(),
            )
            .map(|_| ())
            .map_err(|error| error.to_string())
        };
        let error = tenant("harfanglab").unwrap_err();
        assert!(error.contains("`type` is removed"), "{error}");
        assert_eq!(tenant("sentinel"), Ok(()));
    }

    #[test]
    fn the_cloud_platforms_have_a_default_host() {
        assert_eq!(
            default_host(PlatformId::MicrosoftDefender),
            Some("https://graph.microsoft.com")
        );
        assert_eq!(
            default_host(PlatformId::Crowdstrike),
            Some("https://api.crowdstrike.com")
        );
        assert_eq!(
            default_host(PlatformId::Sentinel),
            Some("https://api.loganalytics.io")
        );
        assert_eq!(default_host(PlatformId::Elastic), None);
    }

    /// An array of `{ id, name, description }` tables (Sysdig's `policies`)
    /// is kept as its ids as text in `lists` and each named id in `tables`;
    /// an array of strings stays one list, a table of strings one table.
    #[test]
    fn an_array_of_id_tables_is_kept_as_ids_and_names() {
        let setup: Object = toml::from_str(
            "url = \"https://s\"\npolicies = [{ id = 7, name = \"runtime\", description = \"d\" }, \
             { id = 9 }]\ntags = [\"a\"]\nstream_ids = { a = \"1\" }\n",
        )
        .unwrap();
        let tenant = Tenant::from_setup(
            "sysdig",
            "lab",
            &setup,
            &Environment::from_pairs([("UNUSED", "")]),
            Mode::Counting,
            &HttpSettings::default(),
        )
        .unwrap();
        assert_eq!(tenant.list("policies"), ["7", "9"]);
        assert_eq!(
            tenant.table("policies"),
            [("7".to_owned(), "runtime".to_owned())]
        );
        assert_eq!(tenant.list("tags"), ["a"]);
        assert_eq!(
            tenant.table("stream_ids"),
            [("a".to_owned(), "1".to_owned())]
        );
    }

    /// A setting the schema allows as a string or a list (Graylog's `streams`)
    /// is a list of one when it is a string, and `list` reads a list alone
    /// (#3782): the key left out, an empty list, and a `$NAME` that resolves
    /// are each what they say.
    #[test]
    fn a_string_setting_is_a_list_of_one_for_strings_and_none_for_list() {
        let tenant = |text: &str| {
            let setup: Object = toml::from_str(text).unwrap();
            Tenant::from_setup(
                "graylog",
                "lab",
                &setup,
                &Environment::from_pairs([("STREAM", "from-env")]),
                Mode::Required,
                &HttpSettings::default(),
            )
            .unwrap()
        };
        let one = tenant("url = \"https://g\"\nstreams = \"sysmon\"\n");
        assert_eq!(one.strings("streams"), ["sysmon"]);
        assert!(one.list("streams").is_empty());
        let many = tenant("url = \"https://g\"\nstreams = [\"a\", \"b\"]\n");
        assert_eq!(many.strings("streams"), ["a", "b"]);
        assert_eq!(many.list("streams"), ["a", "b"]);
        let none = tenant("url = \"https://g\"\n");
        assert!(none.strings("streams").is_empty());
        let empty = tenant("url = \"https://g\"\nstreams = []\n");
        assert!(empty.strings("streams").is_empty());
        assert_eq!(
            tenant("url = \"https://g\"\nstreams = \"$STREAM\"\n").strings("streams"),
            ["from-env"]
        );
    }

    /// Each way a tenant's `ssl` is refused says what it always said: the
    /// text is the tenant's setup failure.
    #[test]
    fn a_refused_ssl_reads_as_it_always_did() {
        let env = Environment::from_pairs([("MOCK_SSL", "maybe")]);
        let refused = |value: Json, mode| ssl(&value, &env, mode).unwrap_err().to_string();
        assert_eq!(
            refused("$MOCK_SSL".into(), Mode::Required),
            "ssl must be true or false, got \"maybe\" from MOCK_SSL"
        );
        assert_eq!(
            refused("$NOT_SET".into(), Mode::Required),
            "ssl is unset ($NOT_SET). Set that environment variable to true or false."
        );
        assert_eq!(
            refused("nope".into(), Mode::Required),
            "ssl must be true or false, got \"nope\""
        );
        assert_eq!(
            refused(Json::Int(2), Mode::Required),
            "ssl must be true or false, got 2"
        );
        // A run that sends nothing keeps verifying.
        assert!(ssl(&"$NOT_SET".into(), &env, Mode::Counting).unwrap());
    }

    /// A setup's numbers and booleans reach a credential as the text the
    /// `toml::Table` the setup used to go through wrote, for every value
    /// TOML holds: only an integer past `i64` and a null change (#1967).
    #[test]
    fn a_scalar_setup_value_is_written_as_toml_wrote_it() {
        for number in [
            0.0,
            -0.0,
            0.5,
            1.0,
            -2.0,
            1e20,
            1.5e-7,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            -f64::NAN,
        ] {
            assert_eq!(
                scalar_text(&Json::Float(number)),
                toml::Value::Float(number).to_string(),
                "{number:?}"
            );
        }
        for number in [0, -1, 8089, i64::MIN, i64::MAX] {
            assert_eq!(
                scalar_text(&Json::Int(number)),
                toml::Value::Integer(number).to_string()
            );
        }
        for flag in [true, false] {
            assert_eq!(
                scalar_text(&Json::Bool(flag)),
                toml::Value::Boolean(flag).to_string()
            );
        }
        assert_eq!(scalar_text(&Json::UInt(u64::MAX)), "18446744073709551615");
    }
}
