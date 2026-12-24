//! Lowers queries to modules, one JSON object a line in and out:
//! `{"id": …, "source": …, "dialect": "sentinel" | "defender"}` gives
//! `{"id": …, "module": …, "gave_up": …, "left_out": …}` or `{"id": …, "refused": …}`.
//!
//! ```sh
//! cargo run -q -p opentide-lower --example lower < queries.jsonl
//! ```

use std::io::{BufRead as _, Write as _};

use opentide_kql::Dialect;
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
        let made = match opentide_lower::kql::lower(source, dialect) {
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
