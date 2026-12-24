//! Read-only queries. The rule's text is sent as it is written; times and exclusions go into the request's `filter`,
//! as Elastic's own rules do.
use crate::config::{Rule, Tenant, secret};
use serde_json::{Value, json};
use std::sync::atomic::{AtomicU64, Ordering};

pub struct Elastic {
    pub tenant: Tenant,
    auth: String,
    pub queries: AtomicU64,
}

/// Which records a query may read. Times are seconds since 1970.
#[derive(Clone, Default)]
pub struct Read {
    pub from: f64,
    pub to: f64,
    pub arrived_by: Option<f64>,
    pub without: Vec<Value>,
}

pub struct Answer {
    pub complete: bool,
    pub error: Option<String>,
    pub rows: Vec<Value>,
}

fn iso(t: f64) -> Value {
    json!((t * 1000.0).round() as i64)
}

fn base64(s: &str) -> String {
    const T: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    s.as_bytes()
        .chunks(3)
        .map(|c| {
            let n = (u32::from(c[0]) << 16)
                | (u32::from(*c.get(1).unwrap_or(&0)) << 8)
                | u32::from(*c.get(2).unwrap_or(&0));
            (0..4)
                .map(|i| {
                    if i <= c.len() {
                        T[(n >> (18 - 6 * i) & 63) as usize] as char
                    } else {
                        '='
                    }
                })
                .collect::<String>()
        })
        .collect()
}
impl Elastic {
    pub fn new(tenant: &Tenant) -> Self {
        Self {
            auth: format!(
                "Basic {}",
                base64(&format!("{}:{}", tenant.user, secret(&tenant.password)))
            ),
            tenant: tenant.clone(),
            queries: AtomicU64::new(0),
        }
    }
    pub fn post(&self, path: &str, body: &Value) -> Result<Value, String> {
        self.queries.fetch_add(1, Ordering::Relaxed);
        let agent: ureq::Agent = ureq::Agent::config_builder()
            .http_status_as_error(false)
            .timeout_global(Some(std::time::Duration::from_secs(60)))
            .proxy(None)
            .build()
            .into();
        let mut r = agent
            .post(format!("{}{path}", self.tenant.url))
            .header("authorization", &self.auth)
            .header("content-type", "application/json")
            .send(body.to_string())
            .map_err(|e| e.to_string())?;
        let status = r.status();
        let v: Value =
            serde_json::from_str(&r.body_mut().read_to_string().map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
        if status.is_success() {
            Ok(v)
        } else {
            Err(v["error"]["reason"]
                .as_str()
                .unwrap_or("?")
                .chars()
                .take(300)
                .collect())
        }
    }
    fn filter(read: &Read) -> Value {
        let mut must = vec![
            json!({"range": {"@timestamp": {"gte": iso(read.from), "lt": iso(read.to), "format": "epoch_millis"}}}),
        ];
        if let Some(t) = read.arrived_by {
            must.push(
                json!({"range": {"event.ingested": {"lte": iso(t), "format": "epoch_millis"}}}),
            );
        }
        json!({"bool": {"filter": must, "must_not": read.without}})
    }
    pub fn lucene(q: &str) -> Value {
        json!({"query_string": {"query": q, "analyze_wildcard": true}})
    }

    /// The rule's own query, over `read`.
    pub fn rule(&self, rule: &Rule, read: &Read) -> Answer {
        let filter = Self::filter(read);
        let index = &self.tenant.index;
        const MOST: usize = 1000;
        let r = match rule.language.as_str() {
            "esql" => self
                .post(
                    "/_query?format=json",
                    &json!({"query": rule.query, "filter": filter}),
                )
                .map(|v| {
                    let names: Vec<&str> = v["columns"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|c| c["name"].as_str().unwrap())
                        .collect();
                    let rows: Vec<Value> = v["values"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|r| {
                            Value::Object(
                                names
                                    .iter()
                                    .map(|n| (*n).to_string())
                                    .zip(r.as_array().unwrap().iter().cloned())
                                    .collect(),
                            )
                        })
                        .collect();
                    (rows.len() < MOST && v["is_partial"] != json!(true), rows)
                }),
            "eql" => self
                .post(
                    &format!("/{index}/_eql/search"),
                    &json!({"query": rule.query, "filter": filter, "size": 100}),
                )
                .map(|v| {
                    let rows: Vec<Value> = v["hits"]["sequences"]
                        .as_array()
                        .or(v["hits"]["events"].as_array())
                        .cloned()
                        .unwrap_or_default();
                    (rows.len() < 100 && v["is_partial"] != json!(true), rows)
                }),
            "query" => self
                .search(
                    &json!({"bool": {"must": [Self::lucene(&rule.query)], "filter": [filter]}}),
                    MOST,
                )
                .map(|rows| (rows.len() < MOST, rows)),
            other => Err(format!("no query check for {other}")),
        };
        match r {
            Ok((complete, rows)) => Answer {
                complete,
                error: None,
                rows,
            },
            Err(e) => Answer {
                complete: false,
                error: Some(e),
                rows: vec![],
            },
        }
    }
    pub fn search(&self, query: &Value, size: usize) -> Result<Vec<Value>, String> {
        self.post(
            &format!("/{}/_search?ignore_unavailable=true", self.tenant.index),
            &json!({"query": query, "size": size, "sort": [{"@timestamp": "asc"}]}),
        )
        .map(|v| v["hits"]["hits"].as_array().cloned().unwrap_or_default())
    }
}
/// Every value at a dotted column, in a flat row, in a document, or in the events of a sequence.
pub fn values(row: &Value, column: &str) -> Vec<String> {
    fn text(v: &Value, out: &mut Vec<String>) {
        match v {
            Value::Array(a) => a.iter().for_each(|x| text(x, out)),
            Value::Null => {}
            Value::String(s) => out.push(s.clone()),
            Value::Object(_) => {}
            o => out.push(o.to_string()),
        }
    }
    let mut out = vec![];
    if let Some(v) = row.get(column) {
        text(v, &mut out);
        return out;
    }
    if let Some(e) = row.get("events").and_then(Value::as_array) {
        for x in e {
            out.extend(values(x, column));
        }
        return out;
    }
    let mut at = row.get("_source").unwrap_or(row);
    if let Some(v) = at.get(column) {
        text(v, &mut out);
        return out;
    }
    for part in column.split('.') {
        match at.get(part) {
            Some(v) => at = v,
            None => return out,
        }
    }
    text(at, &mut out);
    out
}
