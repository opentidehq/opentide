#![allow(warnings)]
use opentide_kql::Dialect;
#[test]
fn census() {
    for f in std::env::var("FILES").unwrap().split_whitespace() {
        let q = std::fs::read_to_string(f).unwrap();
        eprintln!("FILE {f}");
        match opentide_lower::kql::lower(&q, Dialect::Sentinel) {
            Ok(l) => { if l.module.write().len() == 0 { eprintln!("EMPTY"); } }
            Err(e) => eprintln!("UNCOV refused ::: {}", e.to_string().lines().next().unwrap_or("")),
        }
    }
}
