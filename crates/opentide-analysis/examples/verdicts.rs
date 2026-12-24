//! The engine's side of `scripts/engine/oracles/short.py`: the diagnostics of each query of
//! stdin, one query per line, as one JSON array of `[severity, code, message]` per line.
//!
//! One process answers for all of them, where `opentide-lsp analyze` needs one per query.
//!
//!     cargo run -p opentide-analysis --example verdicts -- kql < queries.txt

use std::io::{BufRead, BufWriter, Write};

use opentide_analysis::{QueryRequest, analyze_query};
use opentide_core::LanguageId;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let name = std::env::args()
        .nth(1)
        .ok_or("usage: verdicts <language>")?;
    let language = LanguageId::parse(&name).ok_or("not a query language")?;
    let mut out = BufWriter::new(std::io::stdout().lock());
    for query in std::io::stdin().lock().lines() {
        let found: Vec<_> = analyze_query(&QueryRequest::new(language, query?))
            .into_iter()
            .map(|d| (d.severity, d.code, d.message))
            .collect();
        serde_json::to_writer(&mut out, &found)?;
        out.write_all(b"\n")?;
    }
    out.flush()?;
    Ok(())
}
