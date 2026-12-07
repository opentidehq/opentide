//! The SDK's entry point, `Workspace::from_files`: a workspace in memory from
//! files drawn from the bytes, then each read the facade has over it.
//!
//! The files are what a workspace has: configuration TOML, rule, threat and
//! objective files from the corpus, edited by the bytes, at the paths a
//! workspace has and at ones it does not (a path out of the root, an empty
//! one, an absolute one).

use arbitrary::{Result, Unstructured};
use opentide::validate::QueriesMode;
use opentide::{LintOptions, ValidateOptions, Workspace};

use crate::oracles;

/// The most bytes of files a run builds: a workspace of a few kilobytes is
/// what an author has, and a bigger one only slows each run.
const MAX_BYTES: usize = 24 * 1024;

macro_rules! corpus {
    ($path:literal) => {
        include_str!(concat!(
            "../../../../testdata/workspaces/tide_corpus/objects/",
            $path
        ))
    };
}

/// Real objects, which the bytes edit.
const OBJECTS: &[(&str, &str)] = &[
    (
        "rules/rule-0001-sentinel-kql.yaml",
        corpus!("rules/rule-0001-sentinel-kql.yaml"),
    ),
    (
        "rules/rule-0003-splunk-spl.yaml",
        corpus!("rules/rule-0003-splunk-spl.yaml"),
    ),
    (
        "rules/rule-0006-crowdstrike-deploy-only.yaml",
        corpus!("rules/rule-0006-crowdstrike-deploy-only.yaml"),
    ),
    (
        "threats/threat-0001-simulated-actor.yaml",
        corpus!("threats/threat-0001-simulated-actor.yaml"),
    ),
    (
        "objectives/objective-0001-credential-access.yaml",
        corpus!("objectives/objective-0001-credential-access.yaml"),
    ),
];

/// The configuration files and what is in them.
const CONFIGURATIONS: &[(&str, &str)] = &[
    (
        ".opentide/configurations/paths.toml",
        "[paths]\nobjects = \"objects\"\n",
    ),
    (
        ".opentide/configurations/global.toml",
        "[global]\nstrict = true\n",
    ),
    (
        ".opentide/configurations/platforms/sentinel.toml",
        "[platform]\nenabled = true\n",
    ),
    (
        ".opentide/configurations/platforms/splunk.toml",
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"main\"\n",
    ),
    (
        ".opentide/configurations/visibility.toml",
        "[[logsources]]\nname = \"SecurityEvent\"\nsystem = \"sentinel\"\n",
    ),
    (".opentide/configurations/deployment.toml", "[deployment]\n"),
];

/// The roots a workspace is opened at.
const ROOTS: &[&str] = &["/ws", "/", "ws", "", ".", "/w s/é", "/ws/../ws", "//ws//"];

/// Paths a workspace does not read.
const STRAY: &[&str] = &[
    "",
    "../outside.yaml",
    "/abs/file.yaml",
    "objects",
    "objects/rules",
];

/// Edits to `base` from the bytes: a file as an author leaves it, broken.
fn edited(u: &mut Unstructured<'_>, base: &str) -> Result<Vec<u8>> {
    let mut bytes = base.as_bytes().to_vec();
    for _ in 0..u.int_in_range(0..=3)? {
        if bytes.is_empty() {
            break;
        }
        let at = u.int_in_range(0..=bytes.len() - 1)?;
        match u.int_in_range(0..=4)? {
            0 => bytes.truncate(at),
            1 => bytes[at] = u.arbitrary()?,
            2 => {
                let end = (at + u.int_in_range(0..=16)?).min(bytes.len());
                bytes.drain(at..end);
            }
            3 => {
                let piece: Vec<u8> = u.arbitrary::<Vec<u8>>()?.into_iter().take(16).collect();
                bytes.splice(at..at, piece);
            }
            _ => {
                let end = (at + u.int_in_range(0..=40)?).min(bytes.len());
                let copy = bytes[at..end].to_vec();
                bytes.splice(at..at, copy);
            }
        }
    }
    Ok(bytes)
}

/// One file: a path and its bytes.
fn file(u: &mut Unstructured<'_>) -> Result<(String, Vec<u8>)> {
    Ok(match u.int_in_range(0..=5)? {
        0 | 1 => {
            let (path, base) = OBJECTS[usize::from(u.arbitrary::<u8>()?) % OBJECTS.len()];
            (format!("objects/{path}"), edited(u, base)?)
        }
        2 | 3 => {
            let (path, base) =
                CONFIGURATIONS[usize::from(u.arbitrary::<u8>()?) % CONFIGURATIONS.len()];
            (path.to_owned(), edited(u, base)?)
        }
        4 => (
            STRAY[usize::from(u.arbitrary::<u8>()?) % STRAY.len()].to_owned(),
            u.arbitrary()?,
        ),
        _ => (u.arbitrary::<String>()?, u.arbitrary()?),
    })
}

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    let root = ROOTS[usize::from(u.arbitrary::<u8>()?) % ROOTS.len()];
    let mut files = Vec::new();
    let mut total = 0;
    for _ in 0..u.int_in_range(0..=6)? {
        let (path, bytes) = file(u)?;
        total += bytes.len() + path.len();
        if total > MAX_BYTES {
            break;
        }
        files.push((path, bytes));
    }
    let queries = u.arbitrary::<bool>()?;
    let technique = u.arbitrary::<String>()?;

    let workspace = match Workspace::from_files(root, files.clone()) {
        Ok(workspace) => workspace,
        Err(error) => {
            // A refusal says what is wrong.
            assert!(!error.to_string().is_empty(), "{error:?}");
            return Ok(());
        }
    };
    // Every read of the facade, none of which may panic.
    let options = ValidateOptions::default().queries(if queries {
        QueriesMode::default()
    } else {
        QueriesMode::Off
    });
    let validation = workspace.validate(&options);
    assert!(
        matches!(validation.exit_code(), 0..=2),
        "exit {}",
        validation.exit_code()
    );
    assert_eq!(
        validation.exit_code() == 1,
        validation.failed && validation.refused.is_none()
    );
    for issue in &validation.report.issues {
        assert!(!issue.code.is_empty(), "{issue:?}");
    }
    // The same workspace, the same findings: asked a second time on a
    // sample of inputs.
    let key: Vec<u8> = files
        .iter()
        .flat_map(|(p, b)| p.bytes().chain(b.iter().copied()))
        .collect();
    oracles::deterministic(&key, || {
        workspace
            .validate(&options)
            .report
            .issues
            .iter()
            .map(|issue| issue.code.clone())
            .collect::<Vec<_>>()
    });
    let lint = workspace.lint(&LintOptions::default());
    assert!(
        matches!(lint.exit_code, 0..=2),
        "lint exit {}",
        lint.exit_code
    );
    let info = workspace.info();
    assert_eq!(info.root, workspace.root());
    let _ = (
        workspace.rules(),
        workspace.threats(),
        workspace.objectives(),
    );
    let _ = workspace.coverage(&technique);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_draws_files_and_reads_them_through_the_facade() {
        for first in 0_u8..8 {
            let mut bytes = vec![first, 3, first, 0, 1, 2, 3];
            bytes.extend((0..200_u16).map(|i| (i * 7 + u16::from(first)) as u8));
            let mut u = Unstructured::new(&bytes);
            assert!(run(&mut u).is_ok(), "{first}");
            assert!(u.len() < bytes.len() - 2, "{first}: little was read");
        }
    }
}
