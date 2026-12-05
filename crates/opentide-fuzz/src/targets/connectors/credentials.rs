//! Credentials, TLS, proxies and the CI event (#2780): what a person's setup
//! and environment hand the connectors, and what `deploy` reads from the CI
//! platform's variables and the GitHub event file.
//!
//! Oracles: an error is a typed value; no secret planted in a value the
//! connectors only carry appears in an error, a `Debug` or a message
//! (`no_secret`).

use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;

use arbitrary::Unstructured;
use opentide_compile::git;
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::{self, Mode, Origin};
use opentide_connectors::entra::{self, CredentialNames, FederationNames};
use opentide_connectors::google_secops::auth;
use opentide_connectors::proxy;
use opentide_connectors::tenant::Tenant;
use opentide_connectors::{Credential, Environment, HttpClient, HttpSettings, Secret, tls};
use opentide_core::json::{Json, Object};
use tokio_util::sync::CancellationToken;

use super::values::{list, object, string};
use crate::input::rest;
use crate::{Target, known, oracles};

/// The `credentials` target.
pub const TARGET: Target = Target {
    name: "credentials",
    format: 1,
    run: credentials,
};

/// A token that must not come out anywhere: it is put in the values a
/// connector holds as a secret.
const SECRET: &str = "s3cr3t-Tok3n-ZZ91";

/// The setup keys of Entra-backed tenants.
const SETUP_KEYS: &[&str] = &[
    "auth",
    "azure_tenant_id",
    "azure_client_id",
    "azure_client_secret",
    "oidc_token",
    "oidc_token_file",
    "oidc_request_url",
    "oidc_request_token",
    "oidc_audience",
    "credentials",
    "ssl",
    "ca_bundle",
    "proxy",
];

/// A value that is no key, planted in the credentials value that names none.
const PLANTED_VALUE: &str = "PLANTED-value-0xC0FFEE";

/// The setup keys that hold a secret.
const SECRET_KEYS: &[&str] = &[
    "azure_client_secret",
    "oidc_token",
    "oidc_request_token",
    "credentials",
];

const NAMES: CredentialNames = CredentialNames {
    auth: "auth",
    tenant_id: "azure_tenant_id",
    client_id: "azure_client_id",
    client_secret: "azure_client_secret",
    federation: FederationNames {
        token: "oidc_token",
        token_file: "oidc_token_file",
        request_url: "oidc_request_url",
        request_token: "oidc_request_token",
        audience: "oidc_audience",
    },
};

/// `HttpClient`'s `Debug` holds no planted proxy password. It does today
/// (`ProxySettings` derives `Debug`, #2832), so this one check fails under its
/// own code, which `known.toml` tolerates until the fix; every other check of
/// this target stays strict.
fn http_client_debug(client: &HttpClient) {
    if format!("{client:?}").contains(SECRET) {
        known::fail(
            "no_secret_http_client_debug",
            "no_secret_http_client_debug: an HttpClient's Debug holds the planted proxy password \
             (#2832)",
        );
    }
}

/// Nothing planted is in what a value shows of itself (`Debug`).
fn debug_of(planted: &[&str], value: &impl std::fmt::Debug) {
    oracles::no_secret(planted, &format!("{value:?}"));
}

/// Nothing planted is in what a result shows of itself, a value's `Debug`
/// or an error's `Display` and `Debug`.
fn shows<T: std::fmt::Debug, E: std::fmt::Display + std::fmt::Debug>(
    planted: &[&str],
    result: &Result<T, E>,
) {
    match result {
        Ok(value) => debug_of(planted, value),
        Err(error) => oracles::no_secret(planted, &format!("{error} {error:?}")),
    }
}

fn credentials(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match u.int_in_range(0..=5)? {
        0 => resolve(u),
        1 => entra_source(u),
        2 => adc(u),
        3 => bundle_and_proxy(u),
        4 => ci_event(u),
        _ => revision(u),
    }
}

/// A setup value: `$NAME`, `${NAME}`, the secret itself, a literal.
fn setup_value(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    Ok(match u.int_in_range(0..=5)? {
        0 => format!("${}", variable(u)?),
        1 => format!("${{{}}}", variable(u)?),
        2 => SECRET.to_owned(),
        3 => format!("${SECRET}"),
        _ => string(u)?,
    })
}

fn variable(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    Ok(match u.int_in_range(0..=3)? {
        0 => "TOKEN".to_owned(),
        1 => "AZ-SECRET".to_owned(),
        _ => string(u)?,
    })
}

/// An environment of a few variables, one of them holding the secret.
fn environment(u: &mut Unstructured<'_>) -> arbitrary::Result<Environment> {
    let mut pairs = list(u, 5, |u| Ok((variable(u)?, string(u)?)))?;
    if u.arbitrary::<bool>()? {
        pairs.push(("TOKEN".to_owned(), SECRET.to_owned()));
    }
    if u.ratio(1, 4)? {
        let name = *u.choose(&["HTTPS_PROXY", "HTTP_PROXY", "ALL_PROXY"])?;
        pairs.push((
            name.to_owned(),
            format!("http://user:{SECRET}@{}", string(u)?),
        ));
    }
    Ok(Environment::from_pairs(pairs))
}

fn mode(u: &mut Unstructured<'_>) -> arbitrary::Result<Mode> {
    Ok(if u.arbitrary()? {
        Mode::Counting
    } else {
        Mode::Required
    })
}

/// The secret is in the environment: the resolved value is `***` wherever it
/// is shown, and a refusal names the variable, not its value.
fn resolve(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let value = setup_value(u)?;
    let env = environment(u)?;
    let origin = Origin {
        platform: "sentinel",
        tenant: "t",
        key: "client_secret",
    };
    shows(
        &[SECRET],
        &credentials::resolve(&value, &env, mode(u)?, origin),
    );
    Ok(())
}

fn tenant_setup(u: &mut Unstructured<'_>) -> arbitrary::Result<Object> {
    let mut setup = Object::new();
    for key in SETUP_KEYS {
        if u.ratio(1, 3)? {
            let value = if *key == "auth" {
                Json::Str((*u.choose(&["client_secret", "oidc", "other"])?).to_owned())
            } else if u.ratio(1, 8)? {
                Json::Object(object(u, 1, SETUP_KEYS)?)
            } else if *key == "proxy" && u.arbitrary::<bool>()? {
                // A proxy URL with a password: the likeliest value to be echoed.
                Json::Str(format!("http://user:{SECRET}@{}", string(u)?))
            } else if SECRET_KEYS.contains(key) {
                Json::Str(setup_value(u)?)
            } else {
                // A setting that is no credential is echoed in the errors that
                // name it, as written: it holds no planted secret.
                Json::Str(string(u)?)
            };
            setup.insert((*key).to_owned(), value);
        }
    }
    Ok(setup)
}

/// A tenant's setup through `Tenant::from_setup`, then the Entra credential it
/// chose; the secret is in the tenant and must not be in a message.
fn entra_source(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let setup = tenant_setup(u)?;
    let env = environment(u)?;
    let defaults = HttpSettings::default();
    let made = Tenant::from_setup("sentinel", "t", &setup, &env, mode(u)?, &defaults);
    shows(&[SECRET], &made);
    let Ok(tenant) = made else {
        return Ok(());
    };
    let client = HttpClient::new(&tenant.label, &tenant.http, &env, None);
    match &client {
        Ok(http) => http_client_debug(http),
        Err(error) => oracles::no_secret(&[SECRET], &format!("{error} {error:?}")),
    }
    let Ok(http) = client else {
        return Ok(());
    };
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    shows(&[SECRET], &entra::source(cx, NAMES));
    Ok(())
}

/// Google SecOps credentials: a service account key as JSON or a path, and the
/// Application Default Credentials the environment names.
fn adc(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let Ok(dir) = tempfile::tempdir() else {
        return Ok(());
    };
    let key_file = dir.path().join("key.json");
    let mut members = object(
        u,
        2,
        &[
            "type",
            "client_email",
            "private_key",
            "private_key_id",
            "token_uri",
            "client_id",
            "client_secret",
            "refresh_token",
            "quota_project_id",
            "project_id",
        ],
    )?;
    // The private parts are unique markers, so a match is a leak and not a
    // generated word that the message happens to hold.
    for name in ["private_key", "client_secret", "refresh_token"] {
        if members
            .get(name)
            .is_some_and(|value| value.as_str().is_some())
        {
            members.insert(
                name.to_owned(),
                Json::Str(format!("PLANTED-{name}-0xC0FFEE")),
            );
        }
    }
    let key = Json::Object(members);
    let key_text = if u.arbitrary::<bool>()? {
        key.to_compact()
    } else {
        string(u)?
    };
    if std::fs::write(&key_file, &key_text).is_err() {
        return Ok(());
    }
    let path = key_file.to_string_lossy().into_owned();
    let mut pairs = vec![("HOME".to_owned(), dir.path().to_string_lossy().into_owned())];
    if u.arbitrary::<bool>()? {
        pairs.push((auth::credentials_variable(), path.clone()));
    }
    if u.ratio(1, 4)? {
        pairs.push(("GCE_METADATA_HOST".to_owned(), string(u)?));
    }
    let env = Environment::from_pairs(pairs);
    let value = match u.int_in_range(0..=4)? {
        0 => None,
        1 => Some(Credential::Value(Secret::new(path))),
        2 => Some(Credential::Value(Secret::new(key_text))),
        3 => Some(Credential::Value(Secret::new(format!(
            "{PLANTED_VALUE}{}",
            string(u)?
        )))),
        _ => Some(Credential::Placeholder {
            variable: string(u)?,
        }),
    };
    // The key's private parts, and a value that is no key, are never in the
    // loaded credentials' `Debug` or in the reason (`LoadError` has no `Display`).
    let mut planted: Vec<&str> = ["private_key", "client_secret", "refresh_token"]
        .iter()
        .filter_map(|name| key.get(name).and_then(Json::as_str))
        .collect();
    planted.push(PLANTED_VALUE);
    let loaded = auth::load(value.as_ref(), &env);
    match &loaded {
        Ok(credentials) => {
            let _ = credentials.quota_project();
            debug_of(&planted, credentials);
        }
        Err(error) => debug_of(&planted, error),
    }
    Ok(())
}

/// A CA bundle of any bytes, and a proxy URL of any text.
fn bundle_and_proxy(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    if u.arbitrary::<bool>()? {
        let plant = u.arbitrary::<bool>()?;
        let mut bytes = rest(u).to_vec();
        if plant {
            // A line of the secret in the file: a refusal must not quote it.
            bytes.extend_from_slice(format!("\n{SECRET}\n").as_bytes());
        }
        let Ok(dir) = tempfile::tempdir() else {
            return Ok(());
        };
        let path = dir.path().join("bundle.pem");
        if std::fs::write(&path, bytes).is_ok() {
            let read = tls::read_bundle(&path);
            if let Ok(certificates) = &read {
                assert!(!certificates.is_empty(), "an empty bundle was accepted");
            }
            // Certificates are public; the error is what could quote the file.
            if let Err(error) = &read {
                oracles::no_secret(&[SECRET], &format!("{error} {error:?}"));
            }
        }
        return Ok(());
    }
    let text = if u.ratio(1, 2)? {
        format!(
            "{}://user:{SECRET}@{}",
            *u.choose(&["http", "https", "socks5", ""])?,
            string(u)?
        )
    } else {
        string(u)?
    };
    match proxy::parse(&text) {
        Ok(_) => {
            // The `Url` itself holds the password (its `Debug` prints it, as a
            // URL does); what a command shows is `redact`'s origin: no user, no
            // password.
            if let Some(shown) = proxy::redact(&text) {
                oracles::no_secret(&[SECRET], &shown);
            }
        }
        Err(error) => oracles::no_secret(&[SECRET], &format!("{error} {error:?}")),
    }
    Ok(())
}

/// A repository of two commits that touch `rules/`, built once with the `git`
/// program. It is fixed data that no input changes, so one copy serves every
/// input and every process: it lives at one path in the temp directory and is
/// reused, so a run leaves no directory behind but that one. It is built in a
/// folder of its own and renamed into place, so two processes starting
/// together never see a half-built one.
fn repository() -> Option<&'static std::path::Path> {
    static REPOSITORY: OnceLock<Option<PathBuf>> = OnceLock::new();
    REPOSITORY
        .get_or_init(|| {
            let fixed = std::env::temp_dir().join("opentide-fuzz-git-repository-v1");
            if fixed.join(".git/refs/heads/main").is_file() {
                return Some(fixed);
            }
            let built = tempfile::tempdir_in(std::env::temp_dir()).ok()?;
            let dir = built.path().to_path_buf();
            let git_in = |args: &[&str]| {
                Command::new("git")
                    .args(args)
                    .current_dir(&dir)
                    .env("GIT_CONFIG_NOSYSTEM", "1")
                    .env("GIT_CONFIG_GLOBAL", "/dev/null")
                    .env("GIT_AUTHOR_NAME", "t")
                    .env("GIT_AUTHOR_EMAIL", "t@example.invalid")
                    .env("GIT_COMMITTER_NAME", "t")
                    .env("GIT_COMMITTER_EMAIL", "t@example.invalid")
                    .output()
                    .ok()
                    .filter(|output| output.status.success())
            };
            git_in(&["init", "-q", "-b", "main"])?;
            std::fs::create_dir_all(dir.join("rules")).ok()?;
            std::fs::write(dir.join("rules/a.yaml"), "name: a\n").ok()?;
            git_in(&["add", "-A"])?;
            git_in(&["commit", "-q", "-m", "first"])?;
            std::fs::write(dir.join("rules/b.yaml"), "name: b\n").ok()?;
            std::fs::write(dir.join("rules/a.yaml"), "name: a2\n").ok()?;
            git_in(&["add", "-A"])?;
            git_in(&["commit", "-q", "-m", "second"])?;
            // Renamed into place; if another process got there first, its copy
            // is the one used and `built` (dropped here) is removed.
            let built = built.keep();
            if std::fs::rename(&built, &fixed).is_err() {
                let _ = std::fs::remove_dir_all(&built);
            }
            fixed
                .join(".git/refs/heads/main")
                .is_file()
                .then_some(fixed)
        })
        .as_deref()
}

/// The commit the repository's HEAD is at.
fn head_of(repo: &std::path::Path) -> Option<String> {
    let head = std::fs::read_to_string(repo.join(".git/refs/heads/main")).ok()?;
    Some(head.trim().to_owned())
}

/// The variables of a CI run (GitHub's, GitLab's, Azure's) and the event file
/// GitHub writes: the diff source, the pushed branch, the default branch, and
/// the files changed in a repository of two commits.
fn ci_event(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let (Ok(dir), Some(repo)) = (tempfile::tempdir(), repository()) else {
        return Ok(());
    };
    let event = dir.path().join("event.json");
    let body = if u.ratio(3, 4)? {
        Json::Object(object(
            u,
            3,
            &[
                "before",
                "after",
                "ref",
                "repository",
                "default_branch",
                "pull_request",
                "base",
                "head",
                "sha",
                "number",
                "commits",
                "forced",
                "created",
            ],
        )?)
        .to_compact()
    } else {
        string(u)?
    };
    if std::fs::write(&event, body).is_err() {
        return Ok(());
    }
    let mut vars: Vec<(&str, String)> = Vec::new();
    for name in [
        "GITHUB_ACTIONS",
        "GITHUB_EVENT_NAME",
        "GITHUB_REF",
        "GITHUB_SHA",
        "GITHUB_BASE_REF",
        "TF_BUILD",
        "BUILD_REASON",
        "BUILD_SOURCEBRANCH",
        "CI",
        "CI_PIPELINE_SOURCE",
        "CI_COMMIT_BRANCH",
        "CI_COMMIT_BEFORE_SHA",
        "CI_DEFAULT_BRANCH",
        "OPENTIDE_DEFAULT_BRANCH",
        "OPENTIDE_PUSH_BASE",
    ] {
        if u.ratio(1, 3)? {
            let value = match name {
                "GITHUB_ACTIONS" | "TF_BUILD" | "CI" => "true".to_owned(),
                "GITHUB_EVENT_NAME" => {
                    (*u.choose(&["push", "pull_request", "schedule"])?).to_owned()
                }
                "GITHUB_REF" => format!("refs/heads/{}", string(u)?),
                _ => string(u)?,
            };
            vars.push((name, value));
        }
    }
    if u.arbitrary::<bool>()? {
        vars.push(("GITHUB_EVENT_PATH", event.to_string_lossy().into_owned()));
    }
    vars.push(("GITHUB_TOKEN", SECRET.to_owned()));
    // The checkout of each platform is the repository.
    for name in [
        "GITHUB_WORKSPACE",
        "CI_PROJECT_DIR",
        "BUILD_SOURCESDIRECTORY",
    ] {
        vars.push((name, repo.to_string_lossy().into_owned()));
    }
    // A commit the repository holds, among the ones it does not.
    let named = u.ratio(1, 2)?;
    if let Some(head) = head_of(repo).filter(|_| named) {
        vars.push(("GITHUB_SHA", head.clone()));
        vars.push(("CI_COMMIT_SHA", head.clone()));
        vars.push(("BUILD_SOURCEVERSION", head));
    }
    let lookup = |name: &str| {
        vars.iter()
            .find(|(key, _)| *key == name)
            .map(|(_, value)| value.clone())
    };
    let ci = git::ci(&lookup);
    let _ = git::is_change_request(ci, &lookup);
    let _ = git::pushed_branch(ci, &lookup);
    let _ = git::default_branch(ci, &lookup);
    let _ = git::default_branch_push(ci, &lookup);
    let source = git::diff_source(&lookup);
    if let Err(error) = git::changed_paths_noted(repo, repo, &lookup, source) {
        oracles::no_secret(&[SECRET], &format!("{} {error:?}", error.message()));
        assert!(
            matches!(error.exit_code(), 1 | 2),
            "an exit code of {}",
            error.exit_code()
        );
    }
    Ok(())
}

/// A rev spec of any text through `commit_changes` in a repository of two
/// commits: the files of a commit, or an error that says something.
fn revision(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let Some(repo) = repository() else {
        return Ok(());
    };
    let spec = match u.int_in_range(0..=6)? {
        0 => "HEAD".to_owned(),
        1 => format!("HEAD~{}", string(u)?),
        2 => format!("HEAD^{{{}}}", string(u)?),
        3 => format!("{}^{{{}}}", string(u)?, string(u)?),
        4 => format!("@{{{}}}", string(u)?),
        5 => format!(":/{}", string(u)?),
        _ => string(u)?,
    };
    let folder = (*u.choose(&["", "rules", "rules/a.yaml", "."])?).to_owned();
    let folder = if u.ratio(1, 4)? { string(u)? } else { folder };
    let no_env = |_: &str| None::<std::ffi::OsString>;
    match git::commit_changes(repo, &no_env, &spec, &folder) {
        Ok(changes) => {
            // Sorted by path, as `git diff` lists them.
            let paths: Vec<&str> = changes.iter().map(|change| change.path.as_str()).collect();
            let mut sorted = paths.clone();
            sorted.sort_unstable();
            assert_eq!(
                paths, sorted,
                "the changes of {spec:?} are not in path order"
            );
        }
        Err(error) => assert!(
            !error.message().is_empty(),
            "an error with no message for {spec:?}"
        ),
    }
    Ok(())
}
