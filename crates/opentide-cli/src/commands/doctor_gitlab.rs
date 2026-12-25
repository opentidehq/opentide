//! `doctor`'s `gitlab_resource_group` check (#2298): the generated GitLab
//! pipeline puts `deploy_production` in `resource_group: opentide-production`,
//! whose process mode is `unordered` until someone sets `oldest_first`
//! through the API (nothing in a pipeline file can). Two queued production
//! jobs then run newest first, GitLab's "Prevent outdated deployment jobs"
//! fails the older one, and that push's rules are not deployed. The check
//! reads the mode with one `GET` and warns; it never writes (`PUT` would
//! need a token that can change the project, and the group exists only after
//! the first production job).

use std::time::Duration;

use opentide_connectors::{Environment, HttpClient, HttpSettings, TenantLabel};
use tokio_util::sync::CancellationToken;

/// The resource group the generated pipeline's production job is in.
pub const GROUP: &str = "opentide-production";

/// The resource group the deploy jobs share when a tenant accepts both
/// strategies (#3680).
pub const SHARED_GROUP: &str = "opentide-deploy";

/// The group the pipeline's production job is in: [`SHARED_GROUP`] or
/// [`GROUP`], read from a `resource_group:` line, itself read as YAML (its
/// quotes, its comment); `None` for a pipeline that is neither (not the
/// generated one). The file is not read whole: GitLab's own tags
/// (`!reference`), which a job of the user's may hold, are not YAML's.
pub fn group_of(pipeline: &str) -> Option<&'static str> {
    let has = |group: &str| {
        pipeline
            .lines()
            .map(str::trim)
            .filter(|line| line.starts_with("resource_group:"))
            .filter_map(|line| opentide_schema::node::load(line).ok())
            .any(|line| {
                line.root_node()
                    .and_then(|line| line.get("resource_group")?.as_str())
                    == Some(group)
            })
    };
    [SHARED_GROUP, GROUP].into_iter().find(|group| has(group))
}

/// The one mode that deploys in pipeline order.
pub const WANTED: &str = "oldest_first";

/// Seconds the request may take to connect, and then to read.
const TIMEOUT: Duration = Duration::from_secs(5);

/// What GitLab said about the group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// `process_mode` is `oldest_first`.
    Ordered,
    /// Any other `process_mode`, or none the answer names.
    Other(String),
    /// No such group: it exists after the first production job.
    Missing,
    /// GitLab refused the token (401, 403) for this project.
    Refused(u16),
    /// Another answer, or one that is not what the API documents.
    Unexpected(String),
}

/// What an answer of `status` with `body` says.
pub fn outcome_of(status: u16, body: &[u8]) -> Outcome {
    match status {
        404 => Outcome::Missing,
        401 | 403 => Outcome::Refused(status),
        200 => match serde_json::from_slice::<serde_json::Value>(body)
            .ok()
            .as_ref()
            .and_then(|parsed| parsed.get("process_mode"))
            .and_then(serde_json::Value::as_str)
        {
            Some(WANTED) => Outcome::Ordered,
            Some(mode) => Outcome::Other(mode.to_owned()),
            None => Outcome::Unexpected("the answer has no `process_mode`".to_owned()),
        },
        other => Outcome::Unexpected(format!("GitLab answered HTTP {other}")),
    }
}

/// Where a project is: the API's base URL and the project as the API's path
/// takes it (its path with `/` as `%2F`, or the numeric id).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Project {
    /// `https://gitlab.example.com/api/v4`.
    pub api: String,
    /// `group%2Fsubgroup%2Fproject`, or `1234`.
    pub id: String,
}

impl Project {
    /// The URL of `group`, one of [`GROUP`] and [`SHARED_GROUP`].
    pub fn url_of(&self, group: &str) -> String {
        format!("{}/projects/{}/resource_groups/{group}", self.api, self.id)
    }
}

/// The project `origin` names, on the host `origin` is on: `https://host/g/p.git`,
/// `ssh://git@host:2222/g/p.git` and `git@host:g/p.git` (the API is on
/// https, on `https://` origin's own port). `project` (the id or the path)
/// replaces the path `origin` names. None when neither names a project.
pub fn project_of(origin: Option<&str>, project: Option<&str>) -> Option<Project> {
    let (api, from_origin) = origin.and_then(read_origin).unzip();
    let named = project.map(str::trim).filter(|text| !text.is_empty());
    let path = named.map(str::to_owned).or(from_origin)?;
    Some(Project {
        api: api?,
        id: encode(&path),
    })
}

/// Whether `host` (with or without a port) is this machine: the one host the
/// token may be sent to without TLS, which is how the tests reach a listener.
pub(crate) fn is_loopback(host: &str) -> bool {
    let name = match host.strip_prefix('[') {
        Some(rest) => rest.split(']').next().unwrap_or(""),
        None => host.split(':').next().unwrap_or(""),
    };
    name.eq_ignore_ascii_case("localhost")
        || name
            .parse::<std::net::IpAddr>()
            .is_ok_and(|address| address.is_loopback())
}

/// The API's base URL and the path of the project of an origin URL. An
/// `http://` origin is read only on this machine: the token never travels
/// unencrypted to another host.
fn read_origin(url: &str) -> Option<(String, String)> {
    let url = url.trim();
    let (scheme, rest) = match url.split_once("://") {
        Some((scheme, rest)) => (scheme.to_ascii_lowercase(), rest),
        None => ("ssh".to_owned(), url),
    };
    // `user:password@` is never kept.
    let (host_part, path) = if scheme == "ssh" && !url.contains("://") {
        // `git@host:group/project.git`: the colon ends the host.
        let (host, path) = rest.split_once(':')?;
        (host.rsplit_once('@').map_or(host, |(_, host)| host), path)
    } else {
        let (authority, path) = rest.split_once('/')?;
        (
            authority
                .rsplit_once('@')
                .map_or(authority, |(_, host)| host),
            path,
        )
    };
    let host = if scheme == "http" || scheme == "https" {
        host_part
    } else {
        // A port is the SSH server's, not the web server's.
        host_part
            .rsplit_once(':')
            .filter(|(_, port)| port.chars().all(|c| c.is_ascii_digit()))
            .map_or(host_part, |(host, _)| host)
    };
    let path = path
        .trim_matches('/')
        .trim_end_matches(".git")
        .trim_end_matches('/');
    if host.is_empty() || path.is_empty() || path.contains(char::is_whitespace) {
        return None;
    }
    if scheme == "http" && !is_loopback(host) {
        return None;
    }
    let web = if scheme == "http" { "http" } else { "https" };
    Some((format!("{web}://{host}/api/v4"), path.to_owned()))
}

/// The API's spelling of a project path: a numeric id as it is, a path with
/// its `/` as `%2F`.
fn encode(project: &str) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    for byte in project.trim_matches('/').bytes() {
        match byte {
            b'/' => out.push_str("%2F"),
            b'-' | b'_' | b'.' => out.push(char::from(byte)),
            b if b.is_ascii_alphanumeric() => out.push(char::from(b)),
            other => {
                let _ = write!(out, "%{other:02X}");
            }
        }
    }
    out
}

/// The group's process mode from GitLab, through the proxy and CA bundles
/// the environment names, except that a request to this machine goes direct:
/// a proxy would receive the token in clear over `http://`, and could not
/// reach this machine's listener anyway. The token goes in the
/// `PRIVATE-TOKEN` header only and is in no message. `Err` says in words why
/// GitLab was not asked or did not answer.
pub fn fetch(
    group_url: &str,
    token: &str,
    env: &Environment,
    proxy: Option<&str>,
) -> Result<Outcome, String> {
    let settings = HttpSettings {
        timeout: TIMEOUT,
        ..HttpSettings::default()
    };
    let parsed =
        url::Url::parse(group_url).map_err(|_| "the GitLab URL is not valid".to_owned())?;
    // `host_str` keeps an IPv6 address's brackets (`[::1]`), as `is_loopback` reads it.
    let host = parsed.host_str().unwrap_or("gitlab");
    let loopback = is_loopback(host);
    if parsed.scheme() == "http" && !loopback {
        return Err(format!(
            "not sending the token to {host} over http: the API is read over https"
        ));
    }
    let label = TenantLabel::new("gitlab", host);
    let client = if loopback {
        HttpClient::direct(&label, &settings, env)
    } else {
        HttpClient::new(&label, &settings, env, proxy)
    }
    .map_err(|error| error.to_string())?;
    let stopped = || "the request stopped unexpectedly".to_owned();
    opentide_connectors::runtime::sync_call(|| {
        opentide_connectors::runtime::block_on(async {
            let cancel = CancellationToken::new();
            let request = client
                .request(opentide_connectors::transport::Method::GET, group_url)
                .header("PRIVATE-TOKEN", token)
                .build()
                .map_err(|error| error.to_string())?;
            let answer = client
                .send(request, &cancel)
                .await
                .map_err(|error| error.to_string())?;
            let status = answer.status().as_u16();
            let body = client
                .bytes(answer, &cancel)
                .await
                .map_err(|error| error.to_string())?;
            Ok(outcome_of(status, &body))
        })
        .unwrap_or_else(|_| Err(stopped()))
    })
    .unwrap_or_else(|_| Err(stopped()))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    #[test]
    fn only_oldest_first_passes() {
        let answer = |mode: &str| format!(r#"{{"id": 1, "key": "x", "process_mode": "{mode}"}}"#);
        assert_eq!(
            outcome_of(200, answer("oldest_first").as_bytes()),
            Outcome::Ordered
        );
        for mode in ["unordered", "newest_first", "newest_ready_first"] {
            assert_eq!(
                outcome_of(200, answer(mode).as_bytes()),
                Outcome::Other(mode.to_owned())
            );
        }
        for body in ["{}", "[]", "<html>", r#"{"process_mode": 1}"#] {
            assert!(matches!(
                outcome_of(200, body.as_bytes()),
                Outcome::Unexpected(_)
            ));
        }
    }

    #[test]
    fn a_missing_group_a_refused_token_and_other_statuses_are_told_apart() {
        assert_eq!(outcome_of(404, b"{}"), Outcome::Missing);
        assert_eq!(outcome_of(401, b""), Outcome::Refused(401));
        assert_eq!(outcome_of(403, b""), Outcome::Refused(403));
        assert_eq!(
            outcome_of(502, b""),
            Outcome::Unexpected("GitLab answered HTTP 502".to_owned())
        );
    }

    #[test]
    fn the_project_is_read_from_origin_in_every_spelling() {
        let api = "https://gitlab.example.com/api/v4";
        for origin in [
            "https://gitlab.example.com/detections/catalogue.git",
            "https://user:secret@gitlab.example.com/detections/catalogue",
            "git@gitlab.example.com:detections/catalogue.git",
            "ssh://git@gitlab.example.com:2222/detections/catalogue.git",
            "https://gitlab.example.com/detections/catalogue/",
        ] {
            assert_eq!(
                project_of(Some(origin), None),
                Some(Project {
                    api: api.to_owned(),
                    id: "detections%2Fcatalogue".to_owned()
                }),
                "{origin}"
            );
        }
        // A subgroup keeps every segment; an https port stays.
        assert_eq!(
            project_of(Some("https://gitlab.local:8443/a/b/c.git"), None),
            Some(Project {
                api: "https://gitlab.local:8443/api/v4".to_owned(),
                id: "a%2Fb%2Fc".to_owned()
            })
        );
        // The token goes over http to this machine only: any other `http://`
        // origin names no project, with or without `OPENTIDE_GITLAB_PROJECT`.
        for origin in [
            "http://gitlab.example.com/a/b.git",
            "http://gitlab.local:8080/a/b.git",
            "http://127.0.0.1.example.com/a/b.git",
            "http://localhost.example.com/a/b.git",
        ] {
            assert_eq!(project_of(Some(origin), None), None, "{origin}");
            assert_eq!(project_of(Some(origin), Some("1234")), None, "{origin}");
        }
        for origin in [
            "http://127.0.0.1:8080/a/b.git",
            "http://localhost/a/b.git",
            "http://[::1]:3000/a/b.git",
        ] {
            assert!(project_of(Some(origin), None).is_some(), "{origin}");
        }
        // The named project replaces origin's path, not its host.
        assert_eq!(
            project_of(Some("git@gitlab.example.com:old/name.git"), Some(" 4321 ")),
            Some(Project {
                api: api.to_owned(),
                id: "4321".to_owned()
            })
        );
        assert_eq!(project_of(None, Some("a/b")), None);
        assert_eq!(project_of(Some("not a url"), None), None);
        assert_eq!(project_of(Some("https://host/"), None), None);
    }

    /// The production job's group is read from a `resource_group:` line,
    /// quoted or commented as YAML allows, shared or not; any other pipeline
    /// has none.
    #[test]
    fn the_pipelines_group_is_the_shared_one_or_the_production_one() {
        assert_eq!(
            group_of("deploy_production:\n  resource_group: opentide-production\n"),
            Some("opentide-production")
        );
        assert_eq!(
            group_of("deploy_staging:\n  resource_group: opentide-deploy\n"),
            Some("opentide-deploy")
        );
        assert_eq!(
            group_of(
                "deploy:\n  script: !reference [.a, script]\n  resource_group: \"opentide-production\" # one at a time\n"
            ),
            Some("opentide-production")
        );
        // Not a group of this pipeline: another name, a longer name, a comment.
        for text in [
            "",
            "  resource_group: other\n",
            "  resource_group: opentide-deploys\n",
            "  resource_group: opentide-staging\n",
            "  resource_group: opentide-deploy#x\n",
            "# resource_group: opentide-deploy\n",
        ] {
            assert_eq!(group_of(text), None, "{text:?}");
        }
        let project = project_of(Some("git@gitlab.example.com:g/p.git"), None).unwrap();
        assert_eq!(
            project.url_of(SHARED_GROUP),
            "https://gitlab.example.com/api/v4/projects/g%2Fp/resource_groups/opentide-deploy"
        );
    }

    #[test]
    fn the_group_url_is_the_documented_endpoint() {
        let project = project_of(Some("git@gitlab.example.com:g/p.git"), None).unwrap();
        assert_eq!(
            project.url_of(GROUP),
            "https://gitlab.example.com/api/v4/projects/g%2Fp/resource_groups/opentide-production"
        );
    }

    /// One answer from a listener on a free port: the port, and what was asked.
    pub(crate) fn serve(status: &str, body: &str) -> (u16, std::thread::JoinHandle<String>) {
        use std::io::{Read as _, Write as _};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let answer = format!(
            "HTTP/1.1 {status}\r\ncontent-type: application/json\r\ncontent-length: {}\r\nconnection: close\r\n\r\n{body}",
            body.len()
        );
        let handle = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut asked = Vec::new();
            let mut chunk = [0_u8; 1024];
            while !asked.windows(4).any(|window| window == b"\r\n\r\n") {
                let read = stream.read(&mut chunk).unwrap();
                if read == 0 {
                    break;
                }
                asked.extend_from_slice(&chunk[..read]);
            }
            stream.write_all(answer.as_bytes()).unwrap();
            String::from_utf8_lossy(&asked).into_owned()
        });
        (port, handle)
    }

    fn group_url(port: u16) -> String {
        format!("http://127.0.0.1:{port}/api/v4/projects/7/resource_groups/opentide-production")
    }

    #[test]
    fn the_mode_is_read_with_the_token_in_a_header() {
        let environment = Environment::from_pairs([("NO_PROXY", "127.0.0.1")]);
        for (status, body, expected) in [
            (
                "200 OK",
                r#"{"process_mode": "unordered"}"#,
                Outcome::Other("unordered".to_owned()),
            ),
            (
                "200 OK",
                r#"{"process_mode": "oldest_first"}"#,
                Outcome::Ordered,
            ),
            (
                "404 Not Found",
                r#"{"message": "404 Not found"}"#,
                Outcome::Missing,
            ),
        ] {
            let (port, asked) = serve(status, body);
            let outcome = fetch(&group_url(port), "glpat-secret", &environment, None).unwrap();
            assert_eq!(outcome, expected);
            let request = asked.join().unwrap().to_lowercase();
            assert!(
                request.starts_with("get /api/v4/projects/7/resource_groups/opentide-production ")
            );
            assert!(request.contains("private-token: glpat-secret"), "{request}");
        }
    }

    /// A request to this machine never goes through a proxy, whether the
    /// environment or `--proxy` names it: the stand-in proxy is not asked,
    /// and the token reaches GitLab's listener in its header.
    #[test]
    fn a_loopback_origin_bypasses_every_proxy() {
        for (variable, explicit) in [
            ("HTTP_PROXY", false),
            ("http_proxy", false),
            ("ALL_PROXY", false),
            ("OPENTIDE_PROXY", false),
            ("HTTP_PROXY", true),
        ] {
            let proxy = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
            proxy.set_nonblocking(true).unwrap();
            let proxy_url = format!("http://127.0.0.1:{}", proxy.local_addr().unwrap().port());
            let environment = if explicit {
                Environment::from_pairs([("HTTP_PROXY", "http://127.0.0.1:9")])
            } else {
                Environment::from_pairs([(variable, proxy_url.as_str())])
            };
            let (port, asked) = serve("200 OK", r#"{"process_mode": "unordered"}"#);
            let outcome = fetch(
                &group_url(port),
                "glpat-secret",
                &environment,
                explicit.then_some(proxy_url.as_str()),
            );
            assert_eq!(
                outcome,
                Ok(Outcome::Other("unordered".to_owned())),
                "{variable} explicit={explicit}"
            );
            assert!(
                proxy.accept().is_err(),
                "the proxy was asked ({variable}, explicit={explicit})"
            );
            let request = asked.join().unwrap().to_lowercase();
            assert!(request.contains("private-token: glpat-secret"), "{request}");
        }
    }

    /// `http://[::1]` is this machine: the host is `[::1]`, not `[`, so the
    /// token is not refused as going to another host. Nothing listens, so the
    /// answer is a failed connection.
    #[test]
    fn a_bracketed_ipv6_loopback_origin_is_this_machine() {
        // Port 1: no other test's server is ever given it.
        let url = "http://[::1]:1/api/v4/projects/7/resource_groups/opentide-production";
        let environment = Environment::from_pairs([("NO_PROXY", "*")]);
        let error = fetch(url, "glpat-secret", &environment, None).unwrap_err();
        assert!(!error.contains("over http"), "{error}");
        assert!(!error.contains("glpat-secret"), "{error}");
        // Another IPv6 host is still another host.
        let error = fetch(
            "http://[2001:db8::1]/api/v4/projects/7/resource_groups/opentide-production",
            "glpat-secret",
            &environment,
            None,
        )
        .unwrap_err();
        assert!(error.contains("over http"), "{error}");
        assert!(error.contains("[2001:db8::1]"), "{error}");
    }

    #[test]
    fn the_token_is_never_sent_over_http_to_another_host() {
        let environment = Environment::from_pairs([("NO_PROXY", "*")]);
        let error = fetch(
            "http://gitlab.example.com/api/v4/projects/7/resource_groups/opentide-production",
            "glpat-secret",
            &environment,
            None,
        )
        .unwrap_err();
        assert!(error.contains("over http"), "{error}");
        assert!(!error.contains("glpat-secret"), "{error}");
    }

    #[test]
    fn an_unreachable_gitlab_is_an_error_that_does_not_quote_the_token() {
        // Port 1: nothing listens there, and no server of a test running at
        // the same time can take it, as a port bound and released can be
        // (#3749).
        let url = "http://127.0.0.1:1/api/v4/projects/7/resource_groups/opentide-production";
        let environment = Environment::from_pairs([("NO_PROXY", "127.0.0.1")]);
        let error = fetch(url, "glpat-secret", &environment, None).unwrap_err();
        assert!(!error.contains("glpat-secret"), "{error}");
    }

    /// `-`, `_` and `.` are written as they are; every other byte that is not
    /// a letter or a digit is percent-encoded, a multi-byte character byte by
    /// byte.
    #[test]
    fn a_project_path_is_percent_encoded_as_the_api_reads_it() {
        let project = project_of(Some("git@host.example:g/p.git"), Some("a-b_c.d/é x?"));
        assert_eq!(project.unwrap().id, "a-b_c.d%2F%C3%A9%20x%3F");
    }

    /// A GitLab on another host is asked through `--proxy`: the stand-in
    /// proxy is sent the tunnel request, never the token.
    #[test]
    fn a_gitlab_on_another_host_is_asked_through_the_proxy() {
        let (port, asked) = serve("403 Forbidden", "");
        let proxy = format!("http://127.0.0.1:{port}");
        let url = "https://gitlab.invalid/api/v4/projects/7/resource_groups/opentide-production";
        let environment = Environment::default();
        let error = fetch(url, "glpat-secret", &environment, Some(&proxy)).unwrap_err();
        assert!(!error.contains("glpat-secret"), "{error}");
        let request = asked.join().unwrap();
        assert!(
            request.starts_with("CONNECT gitlab.invalid:443 HTTP/1.1\r\n"),
            "{request}"
        );
        assert!(!request.contains("glpat-secret"), "{request}");
    }
}
