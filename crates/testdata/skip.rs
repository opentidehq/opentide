// `gate::run`: apart from `gate.rs`, which the gate's own test includes whole.

#[path = "gate.rs"]
mod verdicts;

/// `true` when the test has *what* and runs. Without it: a panic in a job of
/// *jobs*, else `SKIPPED` on stderr and `false`.
#[must_use]
pub fn run(have: bool, jobs: &[&str], what: &str) -> bool {
    match verdicts::verdict(have, std::env::var("GITHUB_JOB").ok().as_deref(), jobs) {
        verdicts::Verdict::Run => true,
        verdicts::Verdict::Fail => panic!("this CI job is meant to have {what}"),
        verdicts::Verdict::Skip => {
            eprintln!("SKIPPED, nothing was checked: no {what}");
            false
        }
    }
}
