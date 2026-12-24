// The one decision a test takes when something it needs is missing: a variable,
// a fixture, a tool, a privilege. Included by path (`#[path = ".../gate.rs"] mod
// gate;`); `xtask/tests/lint_policy.rs` fails a test that returns early on its own.

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Run,
    Fail,
    Skip,
}

/// `jobs` are the CI jobs meant to have it, as `<workflow file>:<job id>`; *job*
/// is `GITHUB_JOB`, the id of the running one.
pub fn verdict(have: bool, job: Option<&str>, jobs: &[&str]) -> Verdict {
    let meant = |job: &str| {
        jobs.iter()
            .any(|named| named.rsplit_once(':').is_some_and(|(_, id)| id == job))
    };
    if have {
        Verdict::Run
    } else if job.is_some_and(meant) {
        Verdict::Fail
    } else {
        Verdict::Skip
    }
}
