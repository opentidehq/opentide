//! The files a run reads.
use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::Path;
use std::time::Duration;

#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Simulation {
    pub simulation: Settings,
    pub policy: Policy,
    #[serde(default)]
    pub machines: Vec<Machine>,
}
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Settings {
    pub owner: String,
    pub timeout: String,
    pub wait: String,
    #[serde(default = "avoid")]
    pub real_alerts: String,
    /// Rules whose real alerts are accepted on every machine, also under `avoid`.
    #[serde(default)]
    pub real_alerts_from: Vec<String>,
}
fn avoid() -> String {
    "avoid".into()
}
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub every: String,
    pub budget: String,
}
#[derive(Deserialize, Clone, Debug)]
#[serde(deny_unknown_fields)]
pub struct Machine {
    pub name: String,
    pub host: String,
    pub user: String,
    pub key: String,
    pub host_key: String,
    pub labels: Vec<String>,
    pub seen_as: Vec<String>,
    pub tenants: Vec<String>,
    pub connect: Option<String>,
    pub reset: Option<String>,
    pub real_alerts: Option<String>,
}
#[derive(Deserialize, Clone)]
pub struct Tenant {
    pub url: String,
    pub user: String,
    pub password: String,
    pub index: String,
}
#[derive(Deserialize, Clone)]
pub struct Threat {
    pub name: String,
    pub uuid: String,
    pub kind: String,
    pub surface: Vec<String>,
    pub procedures: Vec<Procedure>,
}
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Procedure {
    pub name: String,
    pub uuid: String,
    pub steps: Vec<Step>,
    pub setup: Option<String>,
    pub cleanup: Option<String>,
}
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Step {
    pub action: String,
    pub command: Option<String>,
    pub machine: Option<String>,
    #[serde(default)]
    pub traces: Vec<Trace>,
}
#[derive(Deserialize, Clone)]
pub struct Trace {
    pub log: String,
    /// Stands in for RFC 0051's `locate`: a Lucene query for the trace.
    pub find: String,
}
#[derive(Deserialize, Clone)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub name: String,
    pub uuid: String,
    #[serde(rename = "type")]
    pub language: String,
    pub tenant: String,
    pub query: String,
    /// `event`: judges each event alone. `group`: puts events together.
    pub judges: String,
    #[serde(default)]
    pub wide: bool,
    pub schedule: Schedule,
    #[serde(default)]
    pub entities: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub exclusions: Vec<String>,
    pub implements: Vec<String>,
    #[serde(default)]
    pub correlates: bool,
}
#[derive(Deserialize, Clone)]
pub struct Schedule {
    pub every: String,
    pub lookback: String,
}

pub struct Workspace {
    pub simulation: Simulation,
    pub tenants: BTreeMap<String, Tenant>,
    pub threats: Vec<Threat>,
    pub rules: Vec<Rule>,
}

pub fn duration(s: &str) -> Duration {
    let (n, unit) = s.split_at(s.len() - 1);
    let n: u64 = n.parse().unwrap_or_else(|_| panic!("not a duration: {s}"));
    Duration::from_secs(
        n * match unit {
            "s" => 1,
            "m" => 60,
            "h" => 3600,
            "d" => 86400,
            _ => panic!("not a duration: {s}"),
        },
    )
}
/// `$NAME` is read from the environment, anything else is refused: a key in the file would be a leak.
pub fn secret(s: &str) -> String {
    let name = s
        .strip_prefix('$')
        .unwrap_or_else(|| panic!("not a secret reference"));
    std::env::var(name).unwrap_or_else(|_| panic!("{name} is not set"))
}
fn yamls<T: serde::de::DeserializeOwned>(dir: &Path) -> Vec<T> {
    let mut files: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    files.sort();
    files
        .iter()
        .map(|f| {
            serde_yaml_ng::from_str(&std::fs::read_to_string(f).unwrap())
                .unwrap_or_else(|e| panic!("{}: {e}", f.display()))
        })
        .collect()
}
impl Workspace {
    pub fn read(dir: &Path) -> Self {
        let text = |f: &str| std::fs::read_to_string(dir.join(f)).unwrap();
        Self {
            simulation: toml::from_str(&text("simulation.toml"))
                .unwrap_or_else(|e| panic!("simulation.toml: {e}")),
            tenants: toml::from_str(&text("tenants.toml")).unwrap(),
            threats: yamls(&dir.join("threats")),
            rules: yamls(&dir.join("rules")),
        }
    }
}
