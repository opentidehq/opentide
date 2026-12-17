//! `cargo xtask route-proxy`: the recording proxy of `opentide-cassette`,
//! started to route fixed hosts to local stand-in tenants (the nightly's
//! platform lifecycle, `scripts/platform_e2e/`).
//!
//! Some connectors reach a vendor at a host their settings cannot change
//! (CrowdStrike's `api = "EU-1"` is `api.eu-1.crowdstrike.com`). The proxy
//! answers `CONNECT` for a routed host with a certificate from a CA made
//! for the run and forwards each request inside the tunnel to the stand-in
//! the host is routed to, over plain HTTP; any other host goes to the
//! network. The proxy records every exchange in memory, as it does when a
//! cassette is recorded: here the recording is discarded.
//!
//! The command prints one line of JSON on stdout, once the proxy accepts
//! connections (`{"proxy": "http://127.0.0.1:PORT", "port": PORT, "ca":
//! "/path/ca.pem", "routes": {...}}`), then runs until it is killed, or, with
//! `--exit-on-stdin-eof`, until its standard input closes (a parent that
//! holds the pipe stops it by dying).
//!
//! The client under test is pointed at it with `OPENTIDE_PROXY` (or `--proxy`)
//! and the CA with `SSL_CERT_FILE`.

use std::collections::BTreeMap;
use std::io::Read;
use std::path::PathBuf;

use anyhow::{Context, Result, anyhow, bail};
use clap::Args;
use opentide_cassette::{Mode, Proxy, Redaction};

/// `cargo xtask route-proxy`.
#[derive(Args)]
#[command(after_help = "Exit status: 0 stopped (standard input closed), 2 usage error or the \
    proxy could not start. Killed by a signal otherwise.")]
pub struct RouteProxyArgs {
    /// Send HOST (`api.eu-1.crowdstrike.com`, or `host:port`) to the stand-in
    /// at URL (`http://127.0.0.1:8123`); repeatable
    #[arg(long = "route", value_name = "HOST=URL", required = true)]
    pub routes: Vec<String>,
    /// Write the run's CA certificate (PEM) here; default: a file in the
    /// system's temporary directory named for the process
    #[arg(long, value_name = "FILE")]
    pub ca_out: Option<PathBuf>,
    /// Stop when standard input reaches end of file (a parent holding the
    /// pipe stops the proxy by exiting)
    #[arg(long)]
    pub exit_on_stdin_eof: bool,
}

/// The routes `--route` arguments name: host to stand-in URL.
///
/// A route needs a non-empty host and an `http://` or `https://` URL; a host
/// named twice is refused rather than silently resolved.
pub fn parse_routes(routes: &[String]) -> Result<BTreeMap<String, String>> {
    let mut parsed = BTreeMap::new();
    for route in routes {
        let (host, url) = route
            .split_once('=')
            .ok_or_else(|| anyhow!("route {route:?} is not HOST=URL"))?;
        let host = host.trim();
        let url = url.trim();
        if host.is_empty() || host.contains("://") || host.contains('/') {
            bail!("route {route:?}: the host is a bare name (`host` or `host:port`)");
        }
        if !(url.starts_with("http://") || url.starts_with("https://")) || url.len() < 9 {
            bail!("route {route:?}: the stand-in's URL starts with http:// or https://");
        }
        if parsed.insert(host.to_owned(), url.to_owned()).is_some() {
            bail!("route {route:?}: the host is routed twice");
        }
    }
    Ok(parsed)
}

/// Runs the proxy; returns when standard input closes with
/// `--exit-on-stdin-eof`, and never otherwise.
pub fn run(args: &RouteProxyArgs) -> Result<u8> {
    let routes = parse_routes(&args.routes)?;
    let proxy = Proxy::start(
        Mode::Record {
            routes: routes.clone(),
        },
        Redaction::default(),
    )
    .map_err(|error| anyhow!("the proxy did not start: {error}"))?;
    let ca = args
        .ca_out
        .clone()
        .unwrap_or_else(|| std::env::temp_dir().join(format!("route-proxy-{}.pem", std::process::id())));
    std::fs::write(&ca, proxy.ca_pem()).with_context(|| format!("write {}", ca.display()))?;
    let url = proxy.url();
    let port: u16 = url
        .rsplit(':')
        .next()
        .and_then(|port| port.parse().ok())
        .ok_or_else(|| anyhow!("the proxy's URL {url:?} names no port"))?;
    let line = serde_json::json!({
        "proxy": url,
        "port": port,
        "ca": ca,
        "routes": routes,
    });
    println!("{line}");
    if args.exit_on_stdin_eof {
        let mut sink = [0_u8; 256];
        let mut stdin = std::io::stdin().lock();
        while stdin.read(&mut sink).unwrap_or(0) > 0 {}
        return Ok(0);
    }
    loop {
        std::thread::park();
    }
}

#[cfg(test)]
mod tests {
    use super::parse_routes;

    fn routes(items: &[&str]) -> Vec<String> {
        items.iter().map(|item| (*item).to_owned()).collect()
    }

    #[test]
    fn a_route_is_a_host_and_the_stand_ins_url() {
        let parsed = parse_routes(&routes(&[
            "api.eu-1.crowdstrike.com=http://127.0.0.1:8123",
            "tenant.invalid:8443 = https://127.0.0.1:9",
        ]))
        .unwrap();
        assert_eq!(
            parsed.get("api.eu-1.crowdstrike.com").map(String::as_str),
            Some("http://127.0.0.1:8123")
        );
        assert_eq!(
            parsed.get("tenant.invalid:8443").map(String::as_str),
            Some("https://127.0.0.1:9")
        );
    }

    #[test]
    fn a_malformed_or_repeated_route_is_refused() {
        for bad in [
            "no-equals",
            "=http://127.0.0.1:1",
            "host=",
            "host=127.0.0.1:1",
            "https://host=http://127.0.0.1:1",
            "host/path=http://127.0.0.1:1",
            "host=http://",
        ] {
            assert!(parse_routes(&routes(&[bad])).is_err(), "{bad}");
        }
        assert!(parse_routes(&routes(&["h=http://127.0.0.1:1", "h=http://127.0.0.1:2"])).is_err());
    }
}
