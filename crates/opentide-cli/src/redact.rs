//! Credentials and tenant identifiers out of everything the CLI writes about
//! itself: crash logs, the crash report, log lines (plan §3 invariant 9).
//!
//! What is redacted is opentide's own rule set: secret-named environment
//! variables and configuration keys, proxy
//! and URL passwords, `Authorization` values, `Bearer` and `Basic`
//! credentials, well-known token shapes, `key=value` pairs whose key names a
//! secret, and the names, hosts and ids of the tenants and sharing
//! destinations of `.opentide/configurations/`. The patterns run on the
//! `regex` crate, which has no look-around; the two rules that need it (a
//! whole-word identifier, a pair's value) check the neighbouring characters
//! instead.

use crate::env::Env;
use opentide_core::mask::{mask_identifiers, mask_secrets};
use regex::Regex;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// What a redacted value becomes.
pub const REDACTED: &str = "***";

/// The characters the redactor's patterns write between the pieces of text
/// they keep: [`REDACTED`]'s, and the quotes around a quoted value.
const WRITTEN: [char; 3] = ['*', '"', '\''];

const SECRET_WORDS: &[&str] = &[
    "token",
    "secret",
    "passw",
    "authorization",
    "credential",
    "cookie",
    "apikey",
];
const SECRET_SUFFIXES: &[&str] = &["key", "keys"];
const SECRET_PARTS: &[&str] = &["pass", "auth"];
const IDENTIFYING_WORDS: &[&str] = &[
    "tenant",
    "url",
    "host",
    "domain",
    "workspace",
    "subscription",
    "endpoint",
    "group",
    "resource",
];
const IDENTIFYING_PARTS: &[&str] = &[
    "id",
    "org",
    "organization",
    "account",
    "server",
    "instance",
    "project",
    "client",
    "site",
    "app",
];
const BOOLEAN_LITERALS: &[&str] = &["true", "false", "yes", "no", "on", "off", "none", "null"];
const MIN_SECRET_LENGTH: usize = 6;
const MIN_IDENTIFIER_LENGTH: usize = 3;
const MIN_NUMERIC_LENGTH: usize = 6;
const BUILTIN_SPLUNK_APPS: &[&str] = &["search", "launcher", "splunkenterprisesecuritysuite"];
const BUILTIN_SPLUNK_APP_PREFIXES: &[&str] = &["sa-", "da-", "ta-", "splunk_"];

struct Patterns {
    url_credentials: Regex,
    auth_field: Regex,
    auth_scheme: Regex,
    token_shapes: Regex,
    assignment_key: Regex,
    assignment_value: Regex,
    env_reference: Regex,
}

#[expect(
    clippy::expect_used,
    reason = "the patterns are literals, checked by every test that redacts"
)]
fn patterns() -> &'static Patterns {
    static PATTERNS: OnceLock<Patterns> = OnceLock::new();
    PATTERNS.get_or_init(|| Patterns {
        url_credentials: Regex::new(r"(?P<scheme>\b[A-Za-z][A-Za-z0-9+.-]*://)[^\s/?#@]+@")
            .expect("pattern"),
        auth_field: Regex::new(
            r#"(?i)(?P<key>\b(?:proxy-)?authorization)(?P<sep>["']?\s*[:=]\s*)(?P<value>"[^"\n]*"|'[^'\n]*'|[^\n"']*)"#,
        )
        .expect("pattern"),
        auth_scheme: Regex::new(
            r"(?i)\b(?P<scheme>bearer\s+)[A-Za-z0-9\-._~+/]+=*|\b(?P<basic>basic\s+)[A-Za-z0-9+/]{8,}={0,2}",
        )
        .expect("pattern"),
        token_shapes: Regex::new(concat!(
            r"\bgh[pousr]_[A-Za-z0-9]{20,}",
            r"|\bgithub_pat_[A-Za-z0-9_]{20,}",
            r"|\bglpat-[A-Za-z0-9_-]{20,}",
            r"|\bxox[abprs]-[A-Za-z0-9-]{10,}",
            r"|\bAKIA[0-9A-Z]{16}\b",
            r"|\beyJ[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}",
        ))
        .expect("pattern"),
        assignment_key: Regex::new(r#"(?P<key>[A-Za-z_][\w.-]*)(?P<sep>["']?\s*[:=]\s*)"#)
            .expect("pattern"),
        assignment_value: Regex::new(r#"^(?:"[^"\n]*"|'[^'\n]*'|[^\s"',;&)}\]]+)"#)
            .expect("pattern"),
        env_reference: Regex::new(r"^\$\{?(?P<name>[A-Za-z_][A-Za-z0-9_]*)\}?$").expect("pattern"),
    })
}

/// The runs of `a-z0-9` in `lowered` (a split on `[^a-z0-9]+`). Without a
/// regex: every run's redactor checks each environment variable's name, and
/// compiling [`patterns`] for that was most of `opentide --version` (#830).
fn parts(lowered: &str) -> Vec<&str> {
    lowered
        .split(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit()))
        .filter(|part| !part.is_empty())
        .collect()
}

/// Whether a variable, option or key called `name` holds a secret.
pub fn is_secret_name(name: &str) -> bool {
    let lowered = name.to_lowercase();
    if SECRET_WORDS.iter().any(|word| lowered.contains(word)) {
        return true;
    }
    parts(&lowered).iter().any(|part| {
        SECRET_PARTS.contains(part) || SECRET_SUFFIXES.iter().any(|suffix| part.ends_with(suffix))
    })
}

fn identifies_tenant(key: &str) -> bool {
    let lowered = key.to_lowercase();
    IDENTIFYING_WORDS.iter().any(|word| lowered.contains(word))
        || parts(&lowered)
            .iter()
            .any(|part| IDENTIFYING_PARTS.contains(part))
}

fn is_builtin_splunk_app(key: &str, value: &str) -> bool {
    if !parts(&key.to_lowercase()).contains(&"app") {
        return false;
    }
    let name = value.trim().to_lowercase();
    BUILTIN_SPLUNK_APPS.contains(&name.as_str())
        || BUILTIN_SPLUNK_APP_PREFIXES
            .iter()
            .any(|prefix| name.starts_with(prefix))
}

fn meaningful(value: &str, minimum: usize) -> bool {
    let value = value.trim();
    if !value.is_empty() && value.chars().all(|c| c.is_ascii_digit()) {
        return value.len() >= MIN_NUMERIC_LENGTH;
    }
    value.chars().count() >= minimum
        && !BOOLEAN_LITERALS.contains(&value.to_lowercase().as_str())
        && value != REDACTED
}

/// A `--proxy` value for `Debug` output: `scheme://host[:port]` without its
/// user and password, `***` when it is no proxy URL, so that no part of the
/// credentials is printed.
pub fn proxy_shown(proxy: Option<&str>) -> Option<String> {
    proxy.map(|value| opentide_connectors::proxy::redact(value).unwrap_or_else(|| "***".to_owned()))
}

/// Removes credentials and tenant identifiers from text.
#[derive(Clone, Default)]
pub struct Redactor {
    /// Replaced wherever they occur, longest first.
    pub secrets: Vec<String>,
    /// Replaced as whole words only (`prod` does not eat `production`), longest first.
    pub identifiers: Vec<String>,
    /// The `name`s of the tenants and sharing destinations: replaced as
    /// identifiers are, except in the run's log lines
    /// ([`showing_names`](Self::showing_names)), which name the tenant as the
    /// result's `tenant` does (#3415). Longest first.
    pub names: Vec<String>,
}

impl std::fmt::Debug for Redactor {
    /// Counts only: `secrets` are what must never be printed, and the
    /// identifiers are the tenant names it hides.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Redactor")
            .field("secrets", &format_args!("{} masked", self.secrets.len()))
            .field(
                "identifiers",
                &format_args!("{} masked", self.identifiers.len()),
            )
            .field("names", &format_args!("{} masked", self.names.len()))
            .finish()
    }
}

fn longest_first(values: impl IntoIterator<Item = String>, minimum: usize) -> Vec<String> {
    let mut out: Vec<String> = values
        .into_iter()
        .map(|value| value.trim().to_owned())
        .filter(|value| meaningful(value, minimum))
        .collect();
    out.sort();
    out.dedup();
    out.sort_by_key(|value| std::cmp::Reverse(value.len()));
    out
}

impl Redactor {
    /// A redactor of these secrets and identifiers.
    pub fn new(
        secrets: impl IntoIterator<Item = String>,
        identifiers: impl IntoIterator<Item = String>,
    ) -> Redactor {
        Redactor {
            secrets: longest_first(secrets, MIN_SECRET_LENGTH),
            identifiers: longest_first(identifiers, MIN_IDENTIFIER_LENGTH),
            names: Vec::new(),
        }
    }

    /// This redactor with the tenants' and destinations' `names` replaced
    /// too.
    #[must_use]
    pub fn with_names(mut self, names: impl IntoIterator<Item = String>) -> Redactor {
        self.names = longest_first(names, MIN_IDENTIFIER_LENGTH);
        self
    }

    /// This redactor for the run's log lines: the secrets and identifiers
    /// replaced, the names shown. A tenant's name is a label the workspace
    /// gives it, which the result's `tenant` and its table print; a log
    /// line that hid it could not say which tenant a warning is about
    /// (#3415). A name that is also an identifier (a host, an id) stays
    /// hidden.
    #[must_use]
    pub fn showing_names(&self) -> Redactor {
        Redactor {
            names: Vec::new(),
            ..self.clone()
        }
    }

    /// `text` redacted.
    ///
    /// A secret is replaced as written, as Rust's `{:?}` writes it
    /// (`"` and `\` escaped, controls as `\n` or `\u{..}`) and as JSON
    /// writes it in a string (controls as `\u00..`), so a value a Debug field
    /// or a JSON document quoted before it got here is caught too.
    pub fn redact(&self, text: &str) -> String {
        let literals = self.literals();
        let mut text = mask_literals(text, &literals);
        if !self.identifiers.is_empty() || !self.names.is_empty() {
            text = self.redact_identifiers(&text);
        }
        let p = patterns();
        text = p
            .url_credentials
            .replace_all(&text, format!("${{scheme}}{REDACTED}@").as_str())
            .into_owned();
        text = p
            .auth_field
            .replace_all(&text, |caps: &regex::Captures<'_>| {
                format!("{}{}{}", &caps["key"], &caps["sep"], masked(&caps["value"]))
            })
            .into_owned();
        text = p
            .auth_scheme
            .replace_all(&text, |caps: &regex::Captures<'_>| {
                let scheme = caps
                    .name("scheme")
                    .or_else(|| caps.name("basic"))
                    .map_or("", |m| m.as_str());
                format!("{scheme}{REDACTED}")
            })
            .into_owned();
        text = p.token_shapes.replace_all(&text, REDACTED).into_owned();
        let text = redact_assignments(&text);
        // The identifiers and the patterns above keep pieces of the text and
        // write `***` (and quotes, around a quoted value) between them: an
        // occurrence of a secret that is not in one piece holds one of those
        // characters. A secret with none of them was masked for good by the
        // first pass, so the last pass runs only for a secret that holds one.
        if literals.iter().any(|literal| literal.contains(WRITTEN)) {
            mask_literals(&text, &literals)
        } else {
            text
        }
    }

    /// `text` with each secret masked, as written, as `{:?}` writes it and
    /// as JSON writes it, and nothing else changed: for text that is not opentide's own words
    /// (a rule, a query, an identifier a client sent), which the patterns of
    /// [`redact`](Self::redact) would cut into.
    pub fn mask_secrets(&self, text: &str) -> String {
        mask_literals(text, &self.literals())
    }

    /// Each secret as written, as `{:?}` writes it and as JSON writes it
    /// in a string (`serde_json`: `\u0001` where `{:?}` writes `\u{1}`), when
    /// those differ: a JSON document an answer carries as text holds the
    /// last (#3901).
    fn literals(&self) -> Vec<String> {
        let mut literals = Vec::with_capacity(self.secrets.len());
        for secret in &self.secrets {
            literals.push(secret.clone());
            let escaped = secret.escape_debug().to_string();
            if escaped != *secret {
                literals.push(escaped);
            }
            let quoted = serde_json::Value::from(secret.as_str()).to_string();
            let json = quoted.get(1..quoted.len() - 1).unwrap_or(secret).to_owned();
            if !literals.contains(&json) {
                literals.push(json);
            }
        }
        literals
    }

    /// `text` with each identifier that is a whole word replaced: proved
    /// (`opentide_core::mask::mask_words`) to replace nothing else, so `prod`
    /// never eats `production`.
    fn redact_identifiers(&self, text: &str) -> String {
        let mut identifiers: Vec<&str> = self
            .identifiers
            .iter()
            .chain(&self.names)
            .map(String::as_str)
            .collect();
        // Longest first, as each list is.
        identifiers.sort_by_key(|identifier| std::cmp::Reverse(identifier.len()));
        mask_identifiers(text, &identifiers, REDACTED)
    }

    /// `argv` with the value of every option named like a secret replaced.
    pub fn argv(&self, argv: &[String]) -> Vec<String> {
        let mut out = Vec::with_capacity(argv.len());
        let mut hide_next = false;
        for token in argv {
            if hide_next {
                out.push(REDACTED.to_owned());
                hide_next = false;
                continue;
            }
            let mut token = token.clone();
            if token.starts_with('-') && token != "--" {
                let (name, has_value) = match token.split_once('=') {
                    Some((name, _)) => (name.to_owned(), true),
                    None => (token.clone(), false),
                };
                if is_secret_name(name.trim_start_matches('-')) {
                    if has_value {
                        token = format!("{name}={REDACTED}");
                    } else {
                        hide_next = true;
                    }
                }
            }
            out.push(self.redact(&token));
        }
        out
    }

    /// This redactor with `secrets` added.
    #[must_use]
    pub fn with_secrets(&self, secrets: impl IntoIterator<Item = String>) -> Redactor {
        Redactor::new(
            self.secrets.iter().cloned().chain(secrets),
            self.identifiers.clone(),
        )
        .with_names(self.names.clone())
    }
}

/// `text` with every occurrence of every one of `literals` replaced by
/// [`REDACTED`], those that overlap one another as one, and no literal left
/// (`opentide_core::mask::scrub`, proved).
fn mask_literals(text: &str, literals: &[String]) -> String {
    if literals.is_empty() {
        return text.to_owned();
    }
    let literals: Vec<&str> = literals.iter().map(String::as_str).collect();
    mask_secrets(text, &literals, REDACTED)
}

fn masked(value: &str) -> String {
    match value.chars().next() {
        Some(quote @ ('\'' | '"')) => format!("{quote}{REDACTED}{quote}"),
        _ => REDACTED.to_owned(),
    }
}

#[expect(
    clippy::string_slice,
    reason = "every index is the end of a regex match on `text`, or of one on \
              the text after it: a char boundary"
)]
fn redact_assignments(text: &str) -> String {
    let p = patterns();
    let mut out = String::with_capacity(text.len());
    let mut position = 0;
    let mut search = 0;
    while let Some(caps) = p.assignment_key.captures_at(text, search) {
        let whole = caps.get(0).map_or(0..0, |m| m.range());
        // The key's match stops before the value, which is matched apart:
        // the next search starts after the key and separator (never empty:
        // the key is not), and past a value once one is masked.
        search = whole.end;
        if whole.start < position || !is_secret_name(&caps["key"]) {
            continue;
        }
        let Some(value) = p.assignment_value.find(&text[whole.end..]) else {
            continue;
        };
        if is_http_status(value.as_str(), &text[whole.end + value.end()..]) {
            // `refused the access token: HTTP 401`: a status, not a value.
            continue;
        }
        out.push_str(&text[position..whole.end]);
        out.push_str(&masked(value.as_str()));
        position = whole.end + value.end();
        search = search.max(position);
        if search >= text.len() {
            break;
        }
    }
    out.push_str(&text[position..]);
    out
}

/// Whether `value`, then `rest`, read `HTTP <status>`: what a message says
/// a tenant answered, never a secret (#1658, E12).
fn is_http_status(value: &str, rest: &str) -> bool {
    value == "HTTP"
        && rest.strip_prefix(' ').is_some_and(|rest| {
            let after = rest.trim_start_matches(|c: char| c.is_ascii_digit());
            rest.len() - after.len() == 3 && !after.starts_with(char::is_alphanumeric)
        })
}

/// The password (as written, percent escapes kept) and the host of a
/// URL-shaped value.
pub fn url_secrets(value: &str) -> (Vec<String>, Vec<String>) {
    if !value.contains("://") {
        return (Vec::new(), Vec::new());
    }
    let Ok(url) = url::Url::parse(value.trim()) else {
        return (Vec::new(), Vec::new());
    };
    let password = url.password().map(str::to_owned).into_iter().collect();
    let host = url
        .host_str()
        .map(|host| host.trim_matches(['[', ']']).to_lowercase())
        .into_iter()
        .collect();
    (password, host)
}

/// Why a configuration file is not read as text: its bytes are not UTF-8.
pub(crate) const NOT_UTF8: &str = "the file is not valid UTF-8";

/// Where a configuration file's parse error is, never its message: that may
/// quote the file, and with it a credential.
pub(crate) fn toml_position(error: &opentide_schema::configuration::toml::ParseError) -> String {
    if error.too_deep {
        return "nested too deep".to_owned();
    }
    match (error.line, error.column) {
        (Some(line), Some(column)) => format!("line {line}, column {column}"),
        _ => "position unknown".to_owned(),
    }
}

fn expand(value: &str, env: &Env) -> String {
    match patterns().env_reference.captures(value.trim()) {
        Some(caps) => env.get(&caps["name"]).unwrap_or_default().to_owned(),
        None => value.to_owned(),
    }
}

/// What [`walk`] collects: the secrets, the identifiers, and the names.
#[derive(Default)]
struct Found {
    secrets: Vec<String>,
    identifiers: Vec<String>,
    names: Vec<String>,
}

/// Whether `key = value` chooses which credential an Entra tenant signs in
/// with (`auth = "oidc"`): a word of the connector's, which setup errors
/// name (`azure_client_secret names the environment variable …`), not a
/// credential. Any other `auth` value is still one (#3901).
fn chooses_a_credential(key: &str, value: &str) -> bool {
    use opentide_connectors::{entra, microsoft_defender, sentinel};
    [
        sentinel::CREDENTIALS.auth,
        microsoft_defender::CREDENTIALS.auth,
    ]
    .contains(&key)
        && entra::AUTH_CHOICES.contains(&value)
}

fn walk(node: &toml::Value, env: &Env, found: &mut Found, tenant: bool) {
    match node {
        toml::Value::Array(items) => {
            for item in items {
                walk(item, env, found, tenant);
            }
        }
        toml::Value::Table(table) => {
            for (key, value) in table {
                match value {
                    toml::Value::Table(_) | toml::Value::Array(_) => {
                        walk(value, env, found, tenant || key == "tenants");
                    }
                    toml::Value::Integer(number) => {
                        if tenant && identifies_tenant(key) {
                            found.identifiers.push(number.to_string());
                        }
                    }
                    toml::Value::String(text) => {
                        let text = expand(text, env);
                        let (passwords, hosts) = url_secrets(&text);
                        found.secrets.extend(passwords);
                        if is_secret_name(key) && !chooses_a_credential(key, &text) {
                            found.secrets.push(text);
                        } else if tenant && key == "name" {
                            found.names.push(text);
                            found.identifiers.extend(hosts);
                        } else if tenant && identifies_tenant(key) {
                            if !is_builtin_splunk_app(key, &text) {
                                found.identifiers.push(text);
                            }
                            found.identifiers.extend(hosts);
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

/// `platforms/sysdig.toml` without each tenant's `[[tenants.setup.policies]]`:
/// policy ids and labels, which rule blocks commit and deploy prints, not
/// the tenant's identity (#3447). Another platform's `policies` is walked.
fn without_sysdig_policies(document: &mut toml::Value) {
    let Some(tenants) = document
        .get_mut("tenants")
        .and_then(toml::Value::as_array_mut)
    else {
        return;
    };
    for tenant in tenants {
        if let Some(setup) = tenant.get_mut("setup").and_then(toml::Value::as_table_mut)
            && setup
                .get("policies")
                .is_some_and(|policies| policies.is_array() || policies.is_table())
        {
            setup.remove("policies");
        }
    }
}

/// A redactor for this environment and these workspaces' tenants and sharing
/// destinations.
pub fn workspace_redactor(workspaces: &[PathBuf], env: &Env) -> Redactor {
    let mut found = Found::default();
    for (name, value) in env.iter() {
        found.secrets.extend(url_secrets(value).0);
        if is_secret_name(name) {
            found.secrets.push(value.to_owned());
        }
    }
    let mut seen: Vec<PathBuf> = Vec::new();
    for workspace in workspaces {
        let configurations = workspace.join(".opentide").join("configurations");
        let mut files: Vec<(PathBuf, bool)> = vec![(configurations.join("sharing.toml"), true)];
        if let Ok(read) = opentide_workspace::fs::list(&configurations.join("platforms")) {
            let mut platforms: Vec<PathBuf> = read
                .into_iter()
                .map(opentide_workspace::fs::Listed::into_path)
                .filter(|path| path.extension().is_some_and(|ext| ext == "toml"))
                .collect();
            platforms.sort();
            files.extend(platforms.into_iter().map(|path| (path, false)));
        }
        for (path, destinations) in files {
            let resolved = path.canonicalize().unwrap_or_else(|_| path.clone());
            if seen.contains(&resolved) || !path.is_file() {
                continue;
            }
            seen.push(resolved);
            let Some(mut document) = read_toml(&path) else {
                continue;
            };
            if path.file_stem().is_some_and(|stem| stem == "sysdig") {
                without_sysdig_policies(&mut document);
            }
            walk(&document, env, &mut found, destinations);
        }
    }
    // A name that is also an identifier (a host, an id) is hidden everywhere.
    let names: Vec<String> = found
        .names
        .into_iter()
        .filter(|name| {
            !found
                .identifiers
                .iter()
                .any(|identifier| identifier.trim() == name.trim())
        })
        .collect();
    Redactor::new(found.secrets, found.identifiers).with_names(names)
}

fn read_toml(path: &Path) -> Option<toml::Value> {
    let text = std::fs::read_to_string(path).ok()?;
    text.parse::<toml::Table>().ok().map(toml::Value::Table)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_splits_into_the_parts_the_pattern_gave() {
        let pattern = Regex::new(r"[^a-z0-9]+").unwrap();
        for name in [
            "",
            "_",
            "api_key",
            "__x__y__",
            "opentide_proxy",
            "aws-secret.access2key",
            "élan_token",
            "a\u{a0}b",
            "ÄBC_def",
            "x9__",
        ] {
            let lowered = name.to_lowercase();
            let expected: Vec<&str> = pattern
                .split(&lowered)
                .filter(|part| !part.is_empty())
                .collect();
            assert_eq!(parts(&lowered), expected, "{name:?}");
        }
    }

    #[test]
    fn framework_redact_secret_names() {
        for name in [
            "SPLUNK_TOKEN",
            "client_secret",
            "api_key",
            "Authorization",
            "password",
            "privateKey",
            "x-auth",
        ] {
            assert!(is_secret_name(name), "{name}");
        }
        for name in ["KeyError", "path", "OPENTIDE_REPO_ROOT", "keyboard"] {
            assert!(!is_secret_name(name), "{name}");
        }
    }

    #[test]
    fn framework_redact_patterns() {
        let redactor = Redactor::default();
        assert_eq!(
            redactor.redact("http://user:hunter22@proxy:8080"),
            "http://***@proxy:8080"
        );
        assert_eq!(
            redactor.redact("Authorization: Bearer abc.def"),
            "Authorization: ***"
        );
        assert_eq!(redactor.redact("sent bearer abcdef123"), "sent bearer ***");
        // Any case, outside an Authorization field too.
        assert_eq!(redactor.redact("sent BEARER abcdef123"), "sent BEARER ***");
        assert_eq!(
            redactor.redact("got Basic QWxhZGRpbjpvcGVu"),
            "got Basic ***"
        );
        // A secret as `{:?}` writes it.
        let quoted = Redactor::new(["ab\"cd\\ef".to_owned()], Vec::new());
        assert_eq!(quoted.redact("x=\"ab\\\"cd\\\\ef\""), "x=\"***\"");
        assert_eq!(redactor.redact("basic QWxhZGRpbjpvcGVu"), "basic ***");
        assert_eq!(
            redactor.redact("token ghp_abcdefghijklmnopqrstuvwxyz"),
            "token ***"
        );
        assert_eq!(redactor.redact("api_key=s3cr3t&x=1"), "api_key=***&x=1");
        assert_eq!(
            redactor.redact(r#"{"password": "pw"}"#),
            r#"{"password": "***"}"#
        );
        assert_eq!(
            redactor.redact("https://host token=abc"),
            "https://host token=***"
        );
        assert_eq!(redactor.redact("conn: ok"), "conn: ok");
        // A status after a secret's name is not its value (#1658, E12).
        assert_eq!(
            redactor.redact("refused the access token: HTTP 401"),
            "refused the access token: HTTP 401"
        );
        assert_eq!(
            redactor.redact("refused the API key: HTTP 403 Forbidden"),
            "refused the API key: HTTP 403 Forbidden"
        );
        assert_eq!(redactor.redact("token: HTTP"), "token: ***");
        assert_eq!(redactor.redact("token: HTTP 4011"), "token: *** 4011");
        assert_eq!(redactor.redact("token: HTTPabc"), "token: ***");
        assert_eq!(redactor.redact("a=b"), "a=b");
    }

    #[test]
    fn overlapping_secrets_are_masked_whole() {
        // Longest first, the literal pass left `CDEFGH` of `ABCDEFGH` in
        // clear once `12345678AB` was replaced (#2632).
        let redactor = Redactor::new(
            ["12345678AB".to_owned(), "ABCDEFGH".to_owned()],
            std::iter::empty(),
        );
        assert_eq!(redactor.redact("12345678ABCDEFGH"), "***");
        assert_eq!(redactor.redact("x 12345678AB y ABCDEFGH"), "x *** y ***");
    }

    #[test]
    fn no_known_secret_survives_what_the_mask_joins() {
        // `swordfish42` masked beside `Pr0d-key-admin` made `Pr0d-key-admin***`,
        // which holds the first secret (#2632).
        let secrets = ["Pr0d-key-admin*".to_owned(), "swordfish42".to_owned()];
        let redactor = Redactor::new(secrets.clone(), std::iter::empty());
        let out = redactor.redact("Pr0d-key-adminswordfish42");
        for secret in &secrets {
            assert!(!out.contains(secret.as_str()), "{out}");
            let debug = format!("{secret:?}");
            assert!(!out.contains(debug.trim_matches('"')), "{out}");
        }
        // Masking is idempotent.
        assert_eq!(redactor.redact(&out), out);
    }

    #[test]
    fn framework_redact_identifiers_as_whole_words() {
        let redactor = Redactor::new(
            Vec::new(),
            vec!["prod".to_owned(), "acme.example".to_owned()],
        );
        assert_eq!(
            redactor.redact("prod production acme.example x"),
            "*** production *** x"
        );
        assert_eq!(redactor.redact("my-prod prod_1 prod"), "my-prod prod_1 ***");
        let secrets = Redactor::new(
            vec!["hunter22".to_owned(), "x".to_owned(), "true".to_owned()],
            vec![],
        );
        assert_eq!(secrets.secrets, vec!["hunter22".to_owned()]);
        assert_eq!(secrets.redact("pw hunter22!"), "pw ***!");
        assert_eq!(
            secrets
                .with_secrets(["abcdefg".to_owned()])
                .redact("abcdefg"),
            "***"
        );
        let numbers = Redactor::new(vec!["12345".into(), "1234567".into()], vec![]);
        assert_eq!(numbers.secrets, vec!["1234567".to_owned()]);
    }

    #[test]
    fn multi_byte_text_around_identifiers_and_assignments_is_kept() {
        // #1946: the text is walked by characters, never by a byte index
        // that could fall inside `é` or `😀`.
        let redactor = Redactor::new(Vec::new(), vec!["prodé".to_owned(), "😀acme".to_owned()]);
        assert_eq!(
            redactor.redact("😀 prodé, 😀acme é prodéx éprodé"),
            "😀 ***, *** é prodéx éprodé"
        );
        assert_eq!(redactor.redact("é😀"), "é😀");
        assert_eq!(redactor.redact("é😀 token=sécret😀 é"), "é😀 token=*** é");
        assert_eq!(
            redactor.redact("le jeton é: HTTP 401 😀"),
            "le jeton é: HTTP 401 😀"
        );
        assert_eq!(redactor.redact("token: HTTP 401é"), "token: *** 401é");
        assert_eq!(redactor.redact("token: HTTP 40é"), "token: *** 40é");
    }

    #[test]
    fn framework_redact_argv() {
        let redactor = Redactor::default();
        let argv: Vec<String> = [
            "--api-key",
            "abc",
            "--token=xyz",
            "--",
            "--password",
            "x",
            "plain",
        ]
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
        assert_eq!(
            redactor.argv(&argv),
            vec![
                "--api-key",
                "***",
                "--token=***",
                "--",
                "--password",
                "***",
                "plain"
            ]
        );
    }

    #[test]
    fn framework_redact_url_secrets() {
        assert_eq!(
            url_secrets("http://u:p%40ss@Proxy.Example:8080"),
            (vec!["p%40ss".to_owned()], vec!["proxy.example".to_owned()])
        );
        assert_eq!(url_secrets("no url"), (vec![], vec![]));
        assert_eq!(url_secrets("://"), (vec![], vec![]));
    }

    #[test]
    fn a_tenant_name_that_is_also_its_host_stays_hidden_in_log_lines() {
        let dir =
            std::env::temp_dir().join(format!("opentide-cli-redact-names-{}", std::process::id()));
        let platforms = dir.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("graylog.toml"),
            "[[tenants]]\nname = \"graylog.acme.example\"\nurl = \"https://graylog.acme.example\"\n\n\
             [[tenants]]\nname = \"lab\"\n",
        )
        .unwrap();
        let redactor = workspace_redactor(std::slice::from_ref(&dir), &Env::default());
        assert_eq!(redactor.names, ["lab"]);
        assert_eq!(
            redactor.showing_names().redact("graylog.acme.example lab"),
            "*** lab"
        );
        assert_eq!(redactor.redact("graylog.acme.example lab"), "*** ***");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn framework_redact_workspace_tenants_and_env() {
        let dir = std::env::temp_dir().join(format!("opentide-cli-redact-{}", std::process::id()));
        let platforms = dir.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("sentinel.toml"),
            "[[tenants]]\nname = \"contoso-prod\"\nworkspace_id = \"$WS_ID\"\naccount_id = 1234567890\nclient_secret = \"supersecret\"\nurl = \"https://splunk.contoso.example\"\napp = \"search\"\n",
        )
        .unwrap();
        std::fs::write(platforms.join("broken.toml"), "not = [toml").unwrap();
        std::fs::write(
            dir.join(".opentide/configurations/sharing.toml"),
            "[misp]\nname = \"misp-main\"\nurl = \"https://misp.example\"\n",
        )
        .unwrap();
        let env = Env::from_pairs([
            ("WS_ID", "0000-1111-2222"),
            ("SPLUNK_TOKEN", "tok-123456"),
            ("HTTPS_PROXY", "http://u:proxypass@proxy"),
        ]);
        let redactor = workspace_redactor(&[dir.clone(), dir.clone()], &env);
        let text = "contoso-prod 0000-1111-2222 1234567890 supersecret splunk.contoso.example \
                    tok-123456 proxypass misp-main misp.example search";
        let redacted = redactor.redact(text);
        assert_eq!(redacted, "*** *** *** *** *** *** *** *** *** search");
        // The log lines name the tenants and destinations (#3415); the rest
        // stays hidden.
        assert_eq!(
            redactor.showing_names().redact(text),
            "contoso-prod *** *** *** *** *** *** misp-main *** search"
        );
        // A secret added later keeps the names hidden where they were.
        let more = redactor.with_secrets(["another-secret".to_owned()]);
        assert_eq!(more.redact("contoso-prod another-secret"), "*** ***");
        assert_eq!(
            more.showing_names().redact("contoso-prod another-secret"),
            "contoso-prod ***"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// Names alone, with no identifier, are redacted too, and shown by the
    /// log lines' redactor.
    #[test]
    fn names_alone_are_redacted() {
        let redactor = Redactor::new(Vec::<String>::new(), Vec::<String>::new())
            .with_names(["contoso-prod".to_owned()]);
        assert_eq!(
            redactor.redact("tenant contoso-prod failed"),
            "tenant *** failed"
        );
        assert_eq!(
            redactor
                .showing_names()
                .redact("tenant contoso-prod failed"),
            "tenant contoso-prod failed"
        );
    }

    /// A number identifies a tenant only inside a tenant and under a key
    /// that identifies one: a tenant's other numbers, and an identifying key
    /// outside the tenants, stay readable.
    #[test]
    fn a_number_identifies_only_a_tenant_s_identifying_key() {
        let dir = std::env::temp_dir().join(format!(
            "opentide-cli-redact-numbers-{}",
            std::process::id()
        ));
        let platforms = dir.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("splunk.toml"),
            "org_id = 4242424\n\n[[tenants]]\nname = \"lab\"\nretries = 777\naccount_id = 1234567890\n",
        )
        .unwrap();
        let redactor = workspace_redactor(std::slice::from_ref(&dir), &Env::default());
        assert_eq!(
            redactor.redact("4242424 777 1234567890 lab"),
            "4242424 777 *** ***"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A Sysdig tenant's `[[tenants.setup.policies]]` holds policy ids and
    /// labels, which deploy prints in its warnings: none is hidden, while the
    /// tenant's own name, host and identifying keys still are (#3447).
    #[test]
    fn a_sysdig_tenants_policy_ids_and_labels_stay_readable() {
        let dir = std::env::temp_dir().join(format!(
            "opentide-cli-redact-policies-{}",
            std::process::id()
        ));
        let platforms = dir.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("sysdig.toml"),
            "[[tenants]]\nname = \"eu3-lab\"\n[tenants.setup]\nurl = \"https://eu3.sysdig.example\"\n\
             account_id = 1234567890\n[[tenants.setup.policies]]\nid = 10150401\nname = \
             \"runtime detections\"\ndescription = \"Custom syscall detections\"\n",
        )
        .unwrap();
        let redactor = workspace_redactor(std::slice::from_ref(&dir), &Env::default());
        assert_eq!(
            redactor.redact("policy 10150401 'runtime detections' eu3.sysdig.example 1234567890"),
            "policy 10150401 'runtime detections' *** ***"
        );
        assert!(
            !redactor
                .names
                .iter()
                .any(|name| name == "runtime detections")
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// Another platform's `policies` table under a tenant is still read for
    /// what identifies the tenant: only Sysdig's is skipped.
    #[test]
    fn another_platforms_policies_table_is_still_read() {
        let dir = std::env::temp_dir().join(format!(
            "opentide-cli-redact-other-policies-{}",
            std::process::id()
        ));
        let platforms = dir.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("splunk.toml"),
            "[[tenants]]\nname = \"lab\"\n[tenants.setup.policies]\naccount_id = 1234567890\n",
        )
        .unwrap();
        let redactor = workspace_redactor(std::slice::from_ref(&dir), &Env::default());
        assert_eq!(redactor.redact("1234567890"), "***");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// `auth`'s words choose how an Entra tenant signs in (#3901): neither is
    /// a secret, so a setup error that names `azure_client_secret` reads in
    /// clear. Any other `auth` value still is one, and so is either word
    /// under another key named like a secret.
    #[test]
    fn an_auth_choice_is_no_secret() {
        let dir =
            std::env::temp_dir().join(format!("opentide-cli-redact-auth-{}", std::process::id()));
        let platforms = dir.join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("sentinel.toml"),
            "[[tenants]]\nname = \"lab\"\n[tenants.setup]\nauth = \"client_secret\"\n\n\
             [[tenants]]\nname = \"ci\"\n[tenants.setup]\nauth = \"oidc\"\n\n\
             [[tenants]]\nname = \"odd\"\n[tenants.setup]\nauth = \"Not-a-ch0ice\"\n",
        )
        .unwrap();
        std::fs::write(
            platforms.join("microsoft_defender.toml"),
            "[[tenants]]\nname = \"lab\"\n[tenants.setup]\nauth = \"Client_Secret\"\n",
        )
        .unwrap();
        let redactor = workspace_redactor(std::slice::from_ref(&dir), &Env::default());
        assert_eq!(redactor.secrets, ["Client_Secret", "Not-a-ch0ice"]);
        let message = "sentinel tenant 'lab' setup: azure_client_secret names the environment \
                       variable AZURE_CLIENT_SECRET, which is unset";
        assert_eq!(redactor.mask_secrets(message), message);
        assert_eq!(
            redactor.showing_names().redact(message),
            message,
            "the command line's log line"
        );
        std::fs::remove_dir_all(&dir).unwrap();
        // The word under a key that does not choose the credential.
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("splunk.toml"),
            "[[tenants]]\nname = \"lab\"\n[tenants.setup]\nauth_token = \"client_secret\"\n",
        )
        .unwrap();
        let redactor = workspace_redactor(std::slice::from_ref(&dir), &Env::default());
        assert_eq!(redactor.secrets, ["client_secret"]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// #3901: a secret is masked as written, as `{:?}` writes it and as
    /// JSON writes it in a string, which differ for a control character.
    #[test]
    fn a_secret_is_masked_as_json_escapes_it() {
        let secret = "ctl\u{1}secret\u{7f}";
        let redactor = Redactor::new([secret.to_owned()], Vec::<String>::new());
        let json = serde_json::Value::from(secret).to_string();
        assert_eq!(json, "\"ctl\\u0001secret\u{7f}\"");
        let debug = format!("{secret:?}");
        assert_eq!(debug, "\"ctl\\u{1}secret\\u{7f}\"");
        for text in [json.as_str(), debug.as_str(), &format!("\"{secret}\"")] {
            assert_eq!(redactor.mask_secrets(text), "\"***\"", "{text:?}");
            assert_eq!(redactor.redact(text), "\"***\"", "{text:?}");
        }
        assert_eq!(
            redactor.literals(),
            [secret, "ctl\\u{1}secret\\u{7f}", "ctl\\u0001secret\u{7f}"]
        );
        // A secret JSON and `{:?}` write alike is one literal more, not two.
        let quoted = Redactor::new(["qu\"ote-token".to_owned()], Vec::<String>::new());
        assert_eq!(quoted.literals(), ["qu\"ote-token", "qu\\\"ote-token"]);
    }

    #[test]
    fn a_secret_name_with_no_value_is_left_and_a_later_secret_is_still_masked() {
        let masked = redact_assignments("token: , password=hunter2");
        assert_eq!(masked, "token: , password=***");
    }

    #[test]
    fn a_parse_error_says_where_and_never_what() {
        let at = |line, column, too_deep| {
            toml_position(&opentide_schema::configuration::toml::ParseError {
                message: "token = hunter2".to_owned(),
                line,
                column,
                too_deep,
            })
        };
        assert_eq!(at(Some(3), Some(7), false), "line 3, column 7");
        assert_eq!(at(Some(3), None, false), "position unknown");
        assert_eq!(at(Some(3), Some(7), true), "nested too deep");
    }
}
