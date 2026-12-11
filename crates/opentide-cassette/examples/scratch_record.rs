//! Scratch recorder (not committed): records a scenario through `Proxy`.
//! Usage: scratch_record <scenario> <out.json> <token> <tenant-cmd...> -- <client-cmd...>
#![allow(clippy::unwrap_used, clippy::expect_used, missing_docs)]
use std::collections::BTreeMap;
use std::io::BufRead;
use std::process::{Command, Stdio};

use opentide_cassette::{Cassette, Mode, Proxy, Redaction};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let scenario = &args[0];
    let out = &args[1];
    let token = &args[2];
    let host = &args[3];
    let sep = args.iter().position(|a| a == "--").unwrap();
    let tenant_cmd = &args[4..sep];
    let client_cmd = &args[sep + 1..];
    let mut tenant = Command::new(&tenant_cmd[0])
        .args(&tenant_cmd[1..])
        .env("SYSDIG_SECURE_API_TOKEN", token)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    std::io::BufReader::new(tenant.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    let port = line.trim().to_owned();
    let mut routes = BTreeMap::new();
    routes.insert(host.clone(), format!("http://127.0.0.1:{port}"));
    let proxy = Proxy::start(Mode::Record { routes }, Redaction::new([token.clone()])).unwrap();
    let ca = std::env::temp_dir().join("scratch-record-ca.pem");
    std::fs::write(&ca, proxy.ca_pem()).unwrap();
    let mut client = Command::new(&client_cmd[0]);
    client.args(&client_cmd[1..]);
    for (k, v) in proxy.client_env(ca.to_str().unwrap()) {
        client.env(k, v);
    }
    client.env_remove("NO_PROXY").env_remove("no_proxy");
    client.env("SYSDIG_SECURE_API_TOKEN", token);
    let status = client.status().unwrap();
    eprintln!("client exited {status}");
    let _ = tenant.kill();
    let recorded_from: Vec<String> = std::env::var("RECORDED_FROM")
        .map(|v| serde_json::from_str(&v).unwrap())
        .unwrap();
    let cassette = Cassette::new(scenario, recorded_from, proxy.interactions());
    std::fs::write(out, cassette.to_text()).unwrap();
    eprintln!("{} interactions", cassette.interactions.len());
}
