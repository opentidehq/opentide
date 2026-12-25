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

/// What every marker planted in Google's credentials starts with.
const PLANTED: &str = "PLANTED-";

/// `text` with every planted marker defused, for a value the connectors show
/// as it is (a host, a client id, a variable's name): the fuzzer learns the
/// markers from `no_secret`'s comparisons and spells them in drawn text, and a
/// marker there is no leak (#3496: a `GCE_METADATA_HOST` that held one).
fn unplanted(text: &str) -> String {
    text.replace(PLANTED, "planted-")
}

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

/// `HttpClient`'s `Debug` holds no planted proxy password (#2832: `ProxySettings`
/// printed its proxy URLs as set, userinfo included).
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
    // A member the credentials show (`client_email`, `token_uri`, `type`)
    // holds no marker of its own.
    for (_, value) in &mut members {
        if let Json::Str(text) = value {
            *text = unplanted(text);
        }
    }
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
        unplanted(&string(u)?)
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
        pairs.push(("GCE_METADATA_HOST".to_owned(), unplanted(&string(u)?)));
    }
    let env = Environment::from_pairs(pairs);
    let value = adc_value(u, &path, &key_text)?;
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

/// What the setup's credential value holds: none, the key file's path, the key
/// itself, a value that is no key, or a placeholder for a variable.
fn adc_value(
    u: &mut Unstructured<'_>,
    path: &str,
    key_text: &str,
) -> arbitrary::Result<Option<Credential>> {
    Ok(match u.int_in_range(0..=4)? {
        0 => None,
        1 => Some(Credential::Value(Secret::new(path))),
        2 => Some(Credential::Value(Secret::new(key_text))),
        3 => Some(Credential::Value(Secret::new(format!(
            "{PLANTED_VALUE}{}",
            string(u)?
        )))),
        _ => Some(Credential::Placeholder {
            variable: unplanted(&string(u)?),
        }),
    })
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

/// The value a CI variable is given: `true` for the flags, an event name, a
/// branch ref, or any text.
fn ci_value(u: &mut Unstructured<'_>, name: &str) -> arbitrary::Result<String> {
    Ok(match name {
        "GITHUB_ACTIONS" | "TF_BUILD" | "CI" => "true".to_owned(),
        "GITHUB_EVENT_NAME" => (*u.choose(&["push", "pull_request", "schedule"])?).to_owned(),
        "GITHUB_REF" => format!("refs/heads/{}", string(u)?),
        _ => string(u)?,
    })
}

/// The variables of a CI run (GitHub's, GitLab's, Azure's) and the event file
/// GitHub writes: the diff source, the pushed branch, the default branch, and
/// the files changed in a repository of two commits.
/// The value of the variable `name` in a CI environment built by hand.
fn variable_in(vars: &[(&str, String)], name: &str) -> Option<String> {
    vars.iter()
        .find(|(key, _)| *key == name)
        .map(|(_, value)| value.clone())
}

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
            let value = ci_value(u, name)?;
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
    let lookup = |name: &str| variable_in(&vars, name);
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

/// A rev spec: `HEAD`, an ancestor, a peeled ref, a reflog or a search, each
/// of any text, or any text at all.
fn revision_spec(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    Ok(match u.int_in_range(0..=6)? {
        0 => "HEAD".to_owned(),
        1 => format!("HEAD~{}", string(u)?),
        2 => format!("HEAD^{{{}}}", string(u)?),
        3 => format!("{}^{{{}}}", string(u)?, string(u)?),
        4 => format!("@{{{}}}", string(u)?),
        5 => format!(":/{}", string(u)?),
        _ => string(u)?,
    })
}

/// A rev spec of any text through `commit_changes` in a repository of two
/// commits: the files of a commit, or an error that says something.
fn revision(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let Some(repo) = repository() else {
        return Ok(());
    };
    let spec = revision_spec(u)?;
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

#[cfg(test)]
mod tests {
    use super::super::values::{drawing_arm, seeded_inputs};
    use super::*;
    use opentide_connectors::TenantLabel;

    type Arm = fn(&mut Unstructured<'_>) -> arbitrary::Result<()>;

    /// The arms of `credentials`, in the order of its draw.
    const ARMS: [Arm; 6] = [
        resolve,
        entra_source,
        adc,
        bundle_and_proxy,
        ci_event,
        revision,
    ];

    #[test]
    fn a_variable_is_found_by_its_name_and_the_first_one_wins() {
        let vars = vec![
            ("A", "one".to_owned()),
            ("B", "two".to_owned()),
            ("A", "three".to_owned()),
        ];
        assert_eq!(variable_in(&vars, "A").as_deref(), Some("one"));
        assert_eq!(variable_in(&vars, "B").as_deref(), Some("two"));
        assert_eq!(variable_in(&vars, "C"), None);
        assert_eq!(variable_in(&[], "A"), None);
    }

    #[derive(Debug)]
    struct Leaky(&'static str);

    impl std::fmt::Display for Leaky {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "refused {}", self.0)
        }
    }

    #[test]
    fn credentials_runs_the_arm_its_first_draw_names() {
        let _held = crate::global::hold("credentials");
        for bytes in seeded_inputs().take(1200) {
            let arm = Unstructured::new(&bytes)
                .int_in_range(0..=5)
                .expect("bytes");
            let mut whole = Unstructured::new(&bytes);
            let mut by_hand = Unstructured::new(&bytes);
            by_hand.int_in_range(0..=5).expect("bytes");
            let ran = credentials(&mut whole);
            let expected = ARMS[arm](&mut by_hand);
            assert_eq!(ran, expected, "arm {arm}");
            assert_eq!(whole.len(), by_hand.len(), "arm {arm} read other bytes");
        }
    }

    #[test]
    fn each_arm_of_credentials_draws_from_its_input() {
        let _held = crate::global::hold("credentials");
        for (arm, run) in ARMS.iter().enumerate() {
            let mut most = 0;
            for bytes in seeded_inputs().take(300) {
                let mut u = Unstructured::new(&bytes);
                // A short run is one of the inputs that ran out, not an error here.
                let _ = run(&mut u);
                most = most.max(bytes.len() - u.len());
            }
            assert!(most > 10, "arm {arm} read at most {most} bytes");
        }
    }

    #[test]
    fn a_drawn_value_holds_no_planted_marker() {
        // #3496: the fuzzer spelled the marker in `GCE_METADATA_HOST`.
        let drawn = format!("Hbg\n{PLANTED_VALUE}e8 PLANTED-private_key-0xC0FFEE");
        assert_eq!(
            unplanted(&drawn),
            "Hbg\nplanted-value-0xC0FFEEe8 planted-private_key-0xC0FFEE"
        );
        assert!(!unplanted(&drawn).contains(PLANTED));
        assert_eq!(
            unplanted("metadata.google.internal"),
            "metadata.google.internal"
        );
    }

    #[test]
    fn a_secret_in_what_a_value_shows_is_found() {
        let result = std::panic::catch_unwind(|| debug_of(&[SECRET], &format!("x {SECRET} y")));
        assert!(result.is_err());
        debug_of(&[SECRET], &"nothing planted");
    }

    #[test]
    fn a_secret_in_a_result_is_found_whether_it_is_a_value_or_an_error() {
        let in_value = std::panic::catch_unwind(|| {
            shows(&[SECRET], &Ok::<_, Leaky>(format!("value {SECRET}")));
        });
        assert!(in_value.is_err(), "a planted secret in a value");
        let in_display = std::panic::catch_unwind(|| {
            shows(&[SECRET], &Err::<(), _>(Leaky(SECRET)));
        });
        assert!(in_display.is_err(), "a planted secret in an error");
        shows(&[SECRET], &Ok::<_, Leaky>("clean"));
        shows(&[SECRET], &Err::<(), _>(Leaky("clean")));
    }

    #[test]
    fn a_client_that_shows_a_planted_secret_in_its_debug_is_found() {
        let _held = crate::global::hold("credentials");
        let env = Environment::default();
        let settings = HttpSettings::default();
        let clean = HttpClient::new(&TenantLabel::new("sentinel", "t"), &settings, &env, None)
            .expect("a client");
        http_client_debug(&clean);
        // The label is part of a client's `Debug`.
        let leaky = HttpClient::new(&TenantLabel::new("sentinel", SECRET), &settings, &env, None)
            .expect("a client");
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            http_client_debug(&leaky);
        }));
        assert!(result.is_err());
    }

    fn drawn<T>(
        max: u8,
        arm: u8,
        draw: impl Fn(&mut Unstructured<'_>) -> arbitrary::Result<T>,
    ) -> Vec<T> {
        drawing_arm(max, arm)
            .take(40)
            .map(|bytes| draw(&mut Unstructured::new(&bytes)).expect("bytes"))
            .collect()
    }

    #[test]
    fn a_setup_value_is_a_reference_the_secret_or_a_string() {
        for value in drawn(5, 0, setup_value) {
            assert!(
                value.starts_with('$') && !value.ends_with('}') || value.starts_with("${"),
                "{value}"
            );
        }
        for value in drawn(5, 1, setup_value) {
            assert!(value.starts_with("${") && value.ends_with('}'), "{value}");
        }
        assert!(drawn(5, 2, setup_value).iter().all(|v| v == SECRET));
        assert!(
            drawn(5, 3, setup_value)
                .iter()
                .all(|v| *v == format!("${SECRET}"))
        );
        let strings = drawn(5, 4, setup_value);
        assert!(strings.iter().any(|v| !v.is_empty()));
        assert!(strings.iter().all(|v| v != SECRET));
        assert!(drawn(5, 0, setup_value).iter().any(|v| v == "$TOKEN"));
        assert!(drawn(5, 1, setup_value).iter().any(|v| v == "${AZ-SECRET}"));
    }

    #[test]
    fn a_variable_is_token_az_secret_or_a_string() {
        assert!(drawn(3, 0, variable).iter().all(|v| v == "TOKEN"));
        assert!(drawn(3, 1, variable).iter().all(|v| v == "AZ-SECRET"));
        let strings = drawn(3, 2, variable);
        assert!(strings.iter().any(|v| !v.is_empty() && v != "TOKEN"));
    }

    #[test]
    fn an_environment_holds_the_secret_in_a_variable_and_in_a_proxy_url() {
        let (mut with_token, mut with_proxy, mut pairs) = (0, 0, 0);
        for bytes in seeded_inputs().take(1000) {
            let env = environment(&mut Unstructured::new(&bytes)).expect("bytes");
            pairs += env.iter().count();
            if env.get("TOKEN") == Some(SECRET) {
                with_token += 1;
            }
            if ["HTTPS_PROXY", "HTTP_PROXY", "ALL_PROXY"]
                .iter()
                .any(|name| env.get(name).is_some_and(|url| url.contains(SECRET)))
            {
                with_proxy += 1;
            }
        }
        assert!(pairs > 1000, "{pairs}");
        assert!((300..700).contains(&with_token), "{with_token}");
        assert!((100..400).contains(&with_proxy), "{with_proxy}");
    }

    #[test]
    fn a_tenant_setup_names_a_few_keys_and_auth_is_one_of_three_words() {
        let (mut auth, mut keys) = (0, 0);
        for bytes in seeded_inputs().take(1000) {
            let setup = tenant_setup(&mut Unstructured::new(&bytes)).expect("bytes");
            keys += setup.len();
            for (key, value) in &setup {
                assert!(SETUP_KEYS.contains(&key.as_str()), "{key}");
                if key == "auth" {
                    auth += 1;
                    let word = value.as_str();
                    // Or the one in eight that is an object of its own.
                    assert!(
                        word.is_none_or(|w| ["client_secret", "oidc", "other"].contains(&w))
                            || matches!(value, Json::Object(_)),
                        "{value:?}"
                    );
                }
            }
        }
        assert!(keys > 2000, "{keys}");
        assert!(auth > 100, "{auth}");
    }

    #[test]
    fn a_tenant_setup_keeps_auth_to_its_words_and_the_other_keys_to_theirs() {
        let mut other_words = 0;
        for bytes in seeded_inputs().take(1500) {
            let setup = tenant_setup(&mut Unstructured::new(&bytes)).expect("bytes");
            for (key, value) in &setup {
                if key == "auth" {
                    if let Some(word) = value.as_str() {
                        assert!(["client_secret", "oidc", "other"].contains(&word), "{word}");
                    }
                } else if value.as_str() == Some("client_secret") {
                    other_words += 1;
                }
            }
        }
        assert_eq!(other_words, 0);
    }

    #[test]
    fn the_repository_holds_two_commits_and_its_head_is_the_main_ref() {
        let repo = repository().expect("git builds the repository");
        assert!(repo.join("rules/a.yaml").is_file());
        assert!(repo.join("rules/b.yaml").is_file());
        let head = head_of(repo).expect("a head");
        let file = std::fs::read_to_string(repo.join(".git/refs/heads/main")).unwrap();
        assert_eq!(head, file.trim());
        assert_eq!(head.len(), 40, "{head}");
        assert!(head.bytes().all(|b| b.is_ascii_hexdigit()));
        assert_eq!(head_of(&repo.join("rules")), None);
    }

    #[test]
    fn a_credential_value_is_none_a_path_a_key_a_planted_value_or_a_placeholder() {
        let path = "/tmp/key.json";
        let key = "{\"type\":\"service_account\"}";
        let draw = |u: &mut Unstructured<'_>| adc_value(u, path, key);
        assert!(drawn(4, 0, draw).iter().all(Option::is_none));
        for value in drawn(4, 1, draw) {
            assert!(matches!(&value, Some(Credential::Value(s)) if s.expose() == path));
        }
        for value in drawn(4, 2, draw) {
            assert!(matches!(&value, Some(Credential::Value(s)) if s.expose() == key));
        }
        for value in drawn(4, 3, draw) {
            assert!(
                matches!(&value, Some(Credential::Value(s)) if s.expose().starts_with(PLANTED_VALUE))
            );
        }
        assert!(
            drawn(4, 4, draw)
                .iter()
                .all(|v| matches!(v, Some(Credential::Placeholder { .. })))
        );
    }

    #[test]
    fn a_ci_variable_is_given_the_value_its_name_calls_for() {
        let bytes: Vec<u8> = (0..=255).collect();
        for name in ["GITHUB_ACTIONS", "TF_BUILD", "CI"] {
            let value = ci_value(&mut Unstructured::new(&bytes), name).expect("bytes");
            assert_eq!(value, "true", "{name}");
        }
        let mut events = std::collections::BTreeSet::new();
        for bytes in seeded_inputs().take(200) {
            events.insert(
                ci_value(&mut Unstructured::new(&bytes), "GITHUB_EVENT_NAME").expect("bytes"),
            );
        }
        assert_eq!(
            events.into_iter().collect::<Vec<_>>(),
            ["pull_request", "push", "schedule"]
        );
        let reference = ci_value(&mut Unstructured::new(&bytes), "GITHUB_REF").expect("bytes");
        assert!(reference.starts_with("refs/heads/"), "{reference}");
        let other = ci_value(&mut Unstructured::new(&bytes), "CI_COMMIT_BRANCH").expect("bytes");
        assert!(
            !other.starts_with("refs/heads/") && other != "true",
            "{other}"
        );
    }

    #[test]
    fn a_rev_spec_has_the_shape_its_draw_names() {
        let draw = revision_spec;
        assert!(drawn(6, 0, draw).iter().all(|s| s == "HEAD"));
        assert!(drawn(6, 1, draw).iter().all(|s| s.starts_with("HEAD~")));
        for spec in drawn(6, 2, draw) {
            assert!(spec.starts_with("HEAD^{") && spec.ends_with('}'), "{spec}");
        }
        for spec in drawn(6, 3, draw) {
            assert!(spec.contains("^{") && spec.ends_with('}'), "{spec}");
        }
        assert!(drawn(6, 3, draw).iter().any(|s| !s.starts_with("HEAD^{")));
        for spec in drawn(6, 4, draw) {
            assert!(spec.starts_with("@{") && spec.ends_with('}'), "{spec}");
        }
        assert!(drawn(6, 5, draw).iter().all(|s| s.starts_with(":/")));
        let plain = drawn(6, 6, draw);
        assert!(plain.iter().all(|s| s != "HEAD" && !s.starts_with("HEAD~")));
        assert!(plain.iter().any(|s| !s.is_empty()));
    }
}
