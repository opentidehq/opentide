//! A spike of RFC 0052: attack test machines over SSH, wait for their logs, run the rules' queries, say what was caught.
mod config;
#[allow(unused, clippy::all)]
mod contracts;
mod elastic;
mod judge;
mod night;
mod range;
mod ssh;

use config::Workspace;
use std::path::{Path, PathBuf};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let flag = |f: &str| args.iter().any(|a| a == f);
    let value = |f: &str| {
        args.iter()
            .position(|a| a == f)
            .and_then(|i| args.get(i + 1))
            .cloned()
    };
    let dir = PathBuf::from(value("--workspace").unwrap_or_else(|| "workspace".into()));
    let w = Workspace::read(&dir);
    match args.first().map(String::as_str) {
        Some("generate") => {
            std::fs::write(dir.join("exclusions.generated.toml"), range::file(&w)).unwrap()
        }
        Some("validate") => std::process::exit(validate(&w, &dir)),
        // Stands in for the deploy: says that the current exclusions are on the tenant.
        Some("applied") => {
            std::fs::create_dir_all(dir.join("state")).unwrap();
            std::fs::write(dir.join("state/applied"), range::file(&w)).unwrap()
        }
        Some("show-deployed") => {
            for r in &w.rules {
                println!(
                    "{}\n  filter {}\n  esql   {}",
                    r.name,
                    serde_json::json!(range::filter(&w, r)),
                    range::esql(&w, r)
                )
            }
        }
        Some("identify") => night::identify(&w),
        Some("simulate") => {
            let o = night::Options {
                dry: flag("--dry-run"),
                plan: flag("--plan"),
                wrapper: value("--wrapper").unwrap_or_else(|| "stdin".into()),
                allow: flag("--allow-real-alerts"),
                only: value("--procedure"),
                json: value("--json"),
                die_after: value("--die-after"),
                steal: flag("--steal-lock"),
                record: !flag("--no-record"),
            };
            std::process::exit(night::simulate(&w, &dir, &o));
        }
        _ => {
            eprintln!(
                "simulate-spike generate | validate | applied | show-deployed | identify | simulate [--plan] [--dry-run] [--procedure uuid] [--allow-real-alerts] [--json file]"
            );
            std::process::exit(2)
        }
    }
}
fn validate(w: &Workspace, dir: &Path) -> i32 {
    let mut code = 0;
    if std::fs::read_to_string(dir.join("exclusions.generated.toml")).unwrap_or_default()
        != range::file(w)
    {
        println!(
            "error range_exclusion_stale: the generated file is not what simulation.toml gives. Fix: simulate-spike generate"
        );
        code = 1;
    }
    for r in &w.rules {
        if let Some(why) = range::cannot(r) {
            println!(
                "advisory range_exclusion_unreachable: \"{}\" cannot take the range's exclusion: {why}",
                r.name
            )
        }
    }
    for t in &w.threats {
        for p in &t.procedures {
            if p.steps.iter().any(|s| s.command.is_some()) && p.cleanup.is_none() {
                println!(
                    "advisory: \"{}\" has commands and no cleanup, so it never runs",
                    p.name
                )
            }
        }
    }
    code
}
