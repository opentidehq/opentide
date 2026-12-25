//! Lowers queries to modules, one JSON object a line in and out:
//! `{"id": …, "source": …, "language": "kql" | "sigma" | "eql" | "esql"}` gives
//! `{"id": …, "module": …, "gave_up": …, "left_out": …}` or `{"id": …, "refused": …}`.
//!
//! `language` is `kql` when left out, and `"dialect": "defender"` then reads it
//! as Defender does.
//!
//! ```sh
//! cargo run -q -p opentide-lower --example lower < queries.jsonl
//! ```

use std::io::{BufRead as _, Write as _};

use opentide_kql::Dialect;
use opentide_lower::{eql, esql, sigma};
use serde_json::{Value, json};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let given: Value = serde_json::from_str(&line?)?;
        let source = given["source"].as_str().unwrap_or_default();
        let dialect = match given["dialect"].as_str() {
            Some("defender") => Dialect::Defender,
            _ => Dialect::Sentinel,
        };
        let lowered = match given["language"].as_str() {
            Some("sigma") => opentide_lower::sigma::lower(source, &sigma::Context::default()),
            Some("eql") => opentide_lower::eql::lower(source, eql::Context::default()),
            Some("esql") => opentide_lower::esql::lower(source, esql::Context::default()),
            None | Some("kql") => opentide_lower::kql::lower(source, dialect),
            Some(other) => return Err(format!("no lowering of `{other}` here").into()),
        };
        let made = match lowered {
            Ok(lowered) => json!({
                "id": given["id"],
                "module": serde_json::from_str::<Value>(&lowered.module.write())?,
                "gave_up": lowered.gave_up,
                "left_out": lowered
                    .left_out
                    .iter()
                    .map(|l| json!([l.at.start, l.at.end, l.because]))
                    .collect::<Vec<_>>(),
            }),
            Err(refused) => json!({"id": given["id"], "refused": refused.to_string()}),
        };
        writeln!(out, "{made}")?;
    }
    Ok(())
}
