//! The connection between the real connectors and the vendors in memory, and
//! what can go wrong on it.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use opentide_connectors::connector::BoxFuture;
use opentide_connectors::transport::{
    HeaderMap, Request, Response, SetupError, StatusCode, Transport, TransportFactory,
    TransportFailure, TransportSpec,
};
use tokio_util::sync::CancellationToken;

use super::vendors::microsoft_defender::directory;
use super::vendors::{Asked, Remote, Reply, Vendor};

/// What happens to one request of a job.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trouble {
    /// The tenant refuses it (`403`) and does nothing. The job goes on.
    Refused,
    /// The tenant takes it, but its answer never arrives. The job goes on.
    Unanswered,
    /// The tenant takes it, and a gateway before it answers `504`. The job
    /// goes on.
    Gateway,
    /// The tenant takes it, and the deploy is killed (a job's time limit).
    /// The pipeline still publishes what the deploy had written by then.
    Killed,
    /// The tenant takes it, and the machine is lost: nothing is published.
    MachineLost,
}

/// One request a job sent, and what it met.
#[derive(Clone, Debug)]
pub struct Exchange {
    /// The host of the tenant it went to.
    pub host: &'static str,
    /// The request.
    pub asked: Asked,
    /// The status answered, when an answer arrived.
    pub status: Option<u16>,
    /// What the tenant held then, when the request may have written.
    pub left: Option<Vec<Remote>>,
}

/// A tenant's place on the wire.
struct Host {
    name: &'static str,
    vendor: Box<dyn Vendor>,
}

struct State {
    hosts: Vec<Host>,
    exchanges: Vec<Exchange>,
    /// The trouble the job meets, at its request of this number (from 0).
    planned: Option<(usize, Trouble)>,
    /// The trouble it met.
    met: Option<Trouble>,
}

/// The network of a history: every request of every job goes through it.
pub struct Wire {
    state: Mutex<State>,
    stopped: AtomicBool,
    /// The checkout the jobs run in, and where its `.opentide` is kept as it
    /// was when a job is killed.
    job: PathBuf,
    kept: PathBuf,
}

impl Wire {
    /// The wire to *vendors*, each a tenant's by its host; the jobs run in *job*.
    pub fn new(
        vendors: Vec<(&'static str, Box<dyn Vendor>)>,
        job: PathBuf,
        kept: PathBuf,
    ) -> Arc<Self> {
        let hosts = vendors
            .into_iter()
            .map(|(name, vendor)| Host { name, vendor })
            .collect();
        Arc::new(Self {
            state: Mutex::new(State {
                hosts,
                exchanges: Vec::new(),
                planned: None,
                met: None,
            }),
            stopped: AtomicBool::new(false),
            job,
            kept,
        })
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Starts a job, whose request of *planned*'s number meets its trouble.
    pub fn start(&self, planned: Option<(usize, Trouble)>) {
        self.stopped.store(false, Ordering::SeqCst);
        let mut state = self.state();
        state.exchanges.clear();
        state.planned = planned;
        state.met = None;
    }

    /// What the job sent, and the trouble it met.
    pub fn finish(&self) -> (Vec<Exchange>, Option<Trouble>) {
        let mut state = self.state();
        (std::mem::take(&mut state.exchanges), state.met.take())
    }

    /// Whether the job was killed: it sends nothing more.
    pub fn stopped(&self) -> bool {
        self.stopped.load(Ordering::SeqCst)
    }

    /// What the tenant at *host* holds now.
    pub fn rules(&self, host: &str) -> Vec<Remote> {
        self.with(host, |vendor| vendor.rules())
    }

    /// Reaches for the vendor at *host*, as a person at its console does.
    pub fn with<T>(&self, host: &str, reach: impl FnOnce(&mut dyn Vendor) -> T) -> T {
        let mut state = self.state();
        let host = state.hosts.iter_mut().find(|held| held.name == host);
        reach(host.expect("a configured tenant").vendor.as_mut())
    }

    fn exchange(&self, request: &Request) -> Result<Reply, TransportFailure> {
        if self.stopped() {
            return Err(TransportFailure::Cancelled);
        }
        if let Some(token) = sign_in(request) {
            return Ok(token);
        }
        let mut state = self.state();
        let number = state.exchanges.len();
        let trouble = state
            .planned
            .filter(|(at, _)| *at == number)
            .map(|(_, trouble)| trouble);
        state.met = state.met.or(trouble);
        let asked = asked(request);
        let mut name = request.url().host_str().unwrap_or_default();
        if name == "graph.microsoft.com" || name == "management.azure.com" {
            let bearer = request.headers().get("authorization");
            let bearer = bearer.and_then(|value| value.to_str().ok());
            name = bearer
                .and_then(|value| value.strip_prefix("Bearer token-of-"))
                .unwrap_or_default();
        }
        let host = state
            .hosts
            .iter_mut()
            .find(|host| tenant_at(name) == Some(host.name) || name == directory(host.name))
            .unwrap_or_else(|| panic!("no tenant at {name}: {asked}"));
        let name = host.name;
        let reply = match trouble {
            Some(Trouble::Refused) => Reply {
                status: 403,
                body: "{\"message\": \"Forbidden\"}".to_owned(),
            },
            _ => host.vendor.answer(&asked),
        };
        let left = (!asked.reads()).then(|| host.vendor.rules());
        let reply = match trouble {
            Some(Trouble::Gateway) => Reply {
                status: 504,
                body: "<html><body>504 Gateway Time-out</body></html>".to_owned(),
            },
            _ => reply,
        };
        let lost = matches!(
            trouble,
            Some(Trouble::Unanswered | Trouble::Killed | Trouble::MachineLost)
        );
        state.exchanges.push(Exchange {
            host: name,
            asked,
            status: (!lost).then_some(reply.status),
            left,
        });
        if matches!(trouble, Some(Trouble::Killed | Trouble::MachineLost)) {
            copy_folder(&self.job.join(".opentide"), &self.kept);
            self.stopped.store(true, Ordering::SeqCst);
            return Err(TransportFailure::Cancelled);
        }
        if lost {
            return Err(TransportFailure::Unreachable {
                reason: "the connection was lost before the answer".to_owned(),
            });
        }
        Ok(reply)
    }
}

/// The tenant a request's host name is of: its first label. A CrowdStrike
/// tenant has no address of its own, only a cloud, so each takes one.
fn tenant_at(name: &str) -> Option<&str> {
    match name {
        "api.crowdstrike.com" => Some("production"),
        "api.us-2.crowdstrike.com" => Some("staging"),
        "api.eu-1.crowdstrike.com" => Some("shared"),
        _ => name.split('.').next(),
    }
}

/// A token for a connector that signs in somewhere else than at its tenant.
/// It is no request of the tenant's: no trouble meets it, and no law sees it.
fn sign_in(request: &Request) -> Option<Reply> {
    let url = request.url();
    let token = match (url.host_str()?, url.path()) {
        ("metadata.google.internal", path) if path.ends_with("/token") => "a-token".to_owned(),
        // The token says which directory it is for: Graph and ARM have one
        // address each.
        ("login.microsoftonline.com", path) => {
            format!("token-of-{}", path.split('/').nth(1)?)
        }
        _ => return None,
    };
    Some({
        let token = serde_json::json!({"access_token": token, "token_type": "Bearer",
            "expires_in": 3600});
        Reply::json(200, &token)
    })
}

/// The request as a vendor reads it.
fn asked(request: &Request) -> Asked {
    Asked {
        method: request.method().to_string(),
        path: request.url().path().to_owned(),
        query: request.url().query_pairs().into_owned().collect(),
        body: String::from_utf8_lossy(request.body().unwrap_or_default()).into_owned(),
    }
}

/// Makes *to* a copy of the folder *from*, or removes it when *from* is not
/// there.
pub fn copy_folder(from: &Path, to: &Path) {
    if to.exists() {
        std::fs::remove_dir_all(to).unwrap();
    }
    if !from.exists() {
        return;
    }
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_folder(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// The wire as the connectors take it.
pub struct Factory(pub Arc<Wire>);

impl TransportFactory for Factory {
    fn make(&self, _: &TransportSpec<'_>) -> Result<Arc<dyn Transport>, SetupError> {
        Ok(Arc::new(Line(Arc::clone(&self.0))))
    }
}

struct Line(Arc<Wire>);

impl std::fmt::Debug for Line {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Line")
    }
}

impl Transport for Line {
    fn execute<'a>(
        &'a self,
        request: Request,
        _: &'a CancellationToken,
    ) -> BoxFuture<'a, Result<Response, TransportFailure>> {
        Box::pin(async move {
            let reply = self.0.exchange(&request)?;
            let mut headers = HeaderMap::new();
            let kind = if reply.body.starts_with('<') {
                "text/xml"
            } else {
                "application/json"
            };
            headers.insert("content-type", kind.parse().unwrap());
            if request.url().host_str() == Some("metadata.google.internal") {
                headers.insert("metadata-flavor", "Google".parse().unwrap());
            }
            Ok(Response::new(
                StatusCode::from_u16(reply.status).unwrap(),
                headers,
                request.url().clone(),
                (Duration::ZERO, Duration::ZERO),
                Ok(reply.body.into_bytes()),
            ))
        })
    }
}
