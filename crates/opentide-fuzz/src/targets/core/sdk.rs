//! The SDK's entry point, `Workspace::from_files`: a workspace in memory from
//! files drawn from the bytes, then each read the facade has over it.
//!
//! The files are what a workspace has: configuration TOML, rule, threat and
//! objective files from the corpus, edited by the bytes, at the paths a
//! workspace has and at ones it does not (a path out of the root, an empty
//! one, an absolute one).

use arbitrary::{Result, Unstructured};
use opentide::validate::QueriesMode;
use opentide::{LintOptions, ValidateOptions, Validation, Workspace};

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

/// One edit of `bytes` at `at`: cut off there, a byte changed, a run (up to
/// 16 bytes) removed, up to 16 bytes inserted, or a run (up to 40) repeated.
fn apply_edit(kind: u32, at: usize, u: &mut Unstructured<'_>, bytes: &mut Vec<u8>) -> Result<()> {
    match kind {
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
    Ok(())
}

/// Edits to `base` from the bytes: a file as an author leaves it, broken.
fn edited(u: &mut Unstructured<'_>, base: &str) -> Result<Vec<u8>> {
    let mut bytes = base.as_bytes().to_vec();
    for _ in 0..u.int_in_range(0..=3)? {
        if bytes.is_empty() {
            break;
        }
        let at = u.int_in_range(0..=bytes.len() - 1)?;
        apply_edit(u.int_in_range(0..=4)?, at, u, &mut bytes)?;
    }
    Ok(bytes)
}

/// A file: a path and its bytes.
type File = (String, Vec<u8>);

/// One file: a path and its bytes.
fn file(u: &mut Unstructured<'_>) -> Result<File> {
    file_for(u.int_in_range(0..=5)?, u)
}

/// The file a draw picks: an object or a configuration the bytes edit, a
/// stray path with any bytes, or any path with any bytes.
fn file_for(choice: u32, u: &mut Unstructured<'_>) -> Result<File> {
    Ok(match choice {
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

/// The root and the files of a run: up to six, within [`MAX_BYTES`] together.
fn drawn_files(u: &mut Unstructured<'_>) -> Result<(&'static str, Vec<File>)> {
    files_within(u, MAX_BYTES)
}

/// [`drawn_files`] with a size of `max` bytes of paths and contents.
fn files_within(u: &mut Unstructured<'_>, max: usize) -> Result<(&'static str, Vec<File>)> {
    let root = ROOTS[usize::from(u.arbitrary::<u8>()?) % ROOTS.len()];
    let mut files = Vec::new();
    let mut total = 0;
    for _ in 0..u.int_in_range(0..=6)? {
        let (path, bytes) = file(u)?;
        total += bytes.len() + path.len();
        if total > max {
            break;
        }
        files.push((path, bytes));
    }
    Ok((root, files))
}

/// A run with the default options, which refuse nothing and are not strict,
/// passes (exit code 0) exactly when it found no error, and an error is
/// always told by a check that says `failed`. `validate` gives each error to
/// a check by lists of codes, so a new code that no list holds would fail the
/// run while every check says `passed`.
fn verdict_told(validation: &Validation) {
    let issues: Vec<&str> = validation
        .report
        .issues
        .iter()
        .map(|issue| issue.code.as_str())
        .collect();
    assert_eq!(
        validation.exit_code() == 0,
        issues.is_empty(),
        "exit {} with the errors {issues:?}",
        validation.exit_code()
    );
    assert_eq!(
        validation
            .checks
            .iter()
            .any(|(_, status)| *status == "failed"),
        !issues.is_empty(),
        "the errors {issues:?} with the checks {:?}",
        validation.checks
    );
}

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    let (root, files) = drawn_files(u)?;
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
    verdict_told(&validation);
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

    /// What `validate` says of a workspace with one rule that is no YAML.
    fn a_failed_run() -> Validation {
        let files = vec![("objects/rules/rule-0001.yaml".to_owned(), b"a: [".to_vec())];
        let run = Workspace::from_files("/ws", files)
            .expect("a workspace")
            .validate(&ValidateOptions::default());
        assert!(!run.report.issues.is_empty());
        run
    }

    #[test]
    fn the_verdict_of_a_run_is_told_by_its_checks() {
        verdict_told(&a_failed_run());
        let empty = Workspace::from_files("/ws", Vec::<File>::new()).expect("a workspace");
        verdict_told(&empty.validate(&ValidateOptions::default()));
    }

    #[test]
    #[should_panic(expected = "with the checks")]
    fn an_error_that_no_check_tells_fails_the_target() {
        let mut run = a_failed_run();
        for (_, status) in &mut run.checks {
            *status = "passed";
        }
        verdict_told(&run);
    }

    #[test]
    #[should_panic(expected = "exit 0 with the errors")]
    fn an_error_that_exits_0_fails_the_target() {
        let mut run = a_failed_run();
        run.failed = false;
        verdict_told(&run);
    }

    #[test]
    fn the_size_of_a_workspace_is_a_few_kilobytes() {
        assert_eq!(MAX_BYTES, 24_576);
    }

    #[test]
    fn an_edit_cuts_changes_removes_inserts_or_repeats() {
        let base = b"abcdefghij".to_vec();
        let edit = |kind, at, input: &[u8]| {
            let mut bytes = base.clone();
            apply_edit(kind, at, &mut Unstructured::new(input), &mut bytes).expect("an edit");
            bytes
        };
        assert_eq!(edit(0, 3, &[]), b"abc");
        assert_eq!(edit(1, 3, b"Z"), b"abcZefghij");
        // A run of the first byte's remainder by 17, from `at`.
        assert_eq!(edit(2, 2, &[3]), b"abfghij");
        assert_eq!(edit(2, 8, &[9]), b"abcdefgh");
        let mut grew = false;
        for seed in 0..40_u8 {
            let input: Vec<u8> = (0..24)
                .map(|i| seed.wrapping_mul(7).wrapping_add(i))
                .collect();
            let inserted = edit(3, 4, &input);
            assert!(inserted.len() <= base.len() + 16, "{inserted:?}");
            assert_eq!(&inserted[..4], b"abcd");
            let added = inserted.len() - base.len();
            // An insert puts new bytes there; a repeat would put the run that follows.
            let shown = added.min(6);
            grew |= added > 0 && inserted[4..4 + shown] != base[4..4 + shown];
        }
        assert!(grew, "an insert never added bytes of its own");
        let repeated = edit(4, 2, &[4]);
        assert_eq!(repeated.len(), base.len() + 4, "{repeated:?}");
        assert_eq!(&repeated[2..6], &repeated[6..10], "{repeated:?}");
    }

    #[test]
    fn an_edited_file_is_the_base_cut_changed_removed_or_grown() {
        let base = "0123456789".repeat(8);
        let (mut same, mut shorter, mut longer, mut changed) = (0, 0, 0, 0);
        for seed in 0..500_u32 {
            let bytes: Vec<u8> = (0..200)
                .map(|i| (seed.wrapping_mul(31).wrapping_add(i * 7) >> 1) as u8)
                .collect();
            let out = edited(&mut Unstructured::new(&bytes), &base).expect("an edit");
            match out.len().cmp(&base.len()) {
                std::cmp::Ordering::Less => shorter += 1,
                std::cmp::Ordering::Greater => longer += 1,
                std::cmp::Ordering::Equal if out == base.as_bytes() => same += 1,
                std::cmp::Ordering::Equal => changed += 1,
            }
        }
        assert!(
            same > 10 && shorter > 50 && longer > 50 && changed > 10,
            "{same} {shorter} {longer} {changed}"
        );
        assert_eq!(
            edited(&mut Unstructured::new(&[]), "").expect("an edit"),
            b""
        );
    }

    #[test]
    fn a_file_is_an_object_a_configuration_a_stray_path_or_anything() {
        for byte in 0..=255_u8 {
            let input = [byte, 0, 0, 0, 0];
            for choice in [0, 1] {
                let (path, bytes) =
                    file_for(choice, &mut Unstructured::new(&input)).expect("a file");
                let (name, _) = OBJECTS[usize::from(byte) % OBJECTS.len()];
                assert_eq!(path, format!("objects/{name}"));
                assert!(!bytes.is_empty());
            }
            for choice in [2, 3] {
                let (path, _) = file_for(choice, &mut Unstructured::new(&input)).expect("a file");
                assert_eq!(
                    path,
                    CONFIGURATIONS[usize::from(byte) % CONFIGURATIONS.len()].0
                );
            }
            let (path, _) = file_for(4, &mut Unstructured::new(&input)).expect("a file");
            assert_eq!(path, STRAY[usize::from(byte) % STRAY.len()]);
        }
        let (path, bytes) =
            file_for(5, &mut Unstructured::new(b"stray path and bytes")).expect("a file");
        assert!(
            !STRAY.contains(&path.as_str()) && !bytes.is_empty()
                || path.is_empty()
                || bytes.is_empty()
        );
        assert!(!path.starts_with("objects/"));
    }

    #[test]
    fn a_run_is_opened_at_a_root_with_at_most_six_files_within_the_size_a_run_allows() {
        for byte in 0..=255_u8 {
            let (root, _) = drawn_files(&mut Unstructured::new(&[byte, 0, 0, 0])).expect("files");
            assert_eq!(root, ROOTS[usize::from(byte) % ROOTS.len()]);
        }
        let mut most = 0;
        for seed in 0..300_u32 {
            let bytes: Vec<u8> = (0..60_000_u32)
                .map(|i| {
                    (seed
                        .wrapping_mul(2_654_435_761)
                        .wrapping_add(i.wrapping_mul(40_503))
                        >> 11) as u8
                })
                .collect();
            let (_, files) = drawn_files(&mut Unstructured::new(&bytes)).expect("files");
            assert!(files.len() <= 6);
            let total: usize = files.iter().map(|(p, b)| p.len() + b.len()).sum();
            assert!(total <= MAX_BYTES, "{total} bytes");
            most = most.max(files.len());
        }
        assert!(most >= 4, "{most}");
    }

    #[test]
    fn a_drawn_file_is_an_object_a_configuration_a_stray_path_or_any_path() {
        let (mut objects, mut configs, mut strays) = (false, false, false);
        for seed in 0..300_u32 {
            let bytes: Vec<u8> = (0..400_u32)
                .map(|i| {
                    (seed
                        .wrapping_mul(2_654_435_761)
                        .wrapping_add(i.wrapping_mul(40_503))
                        >> 9) as u8
                })
                .collect();
            let (path, _) = file(&mut Unstructured::new(&bytes)).expect("a file");
            objects |= path.starts_with("objects/rules/");
            configs |= path.starts_with(".opentide/configurations/");
            strays |= STRAY.contains(&path.as_str()) && !path.is_empty();
        }
        assert!(objects && configs && strays, "{objects} {configs} {strays}");
    }

    #[test]
    fn files_are_kept_while_their_paths_and_contents_fit_the_size() {
        let bytes: Vec<u8> = (0..4000_u32)
            .map(|i| (i.wrapping_mul(2_654_435_761) >> 13) as u8)
            .collect();
        let (_, all) = files_within(&mut Unstructured::new(&bytes), usize::MAX).expect("files");
        assert!(all.len() >= 2, "{}", all.len());
        let size = |f: &File| f.0.len() + f.1.len();
        // The first file alone fits a size of exactly its own.
        let (_, one) = files_within(&mut Unstructured::new(&bytes), size(&all[0])).expect("files");
        assert_eq!(one, all[..1]);
        // One byte less keeps nothing; a size for two keeps two, one less one.
        let (_, none) =
            files_within(&mut Unstructured::new(&bytes), size(&all[0]) - 1).expect("files");
        assert!(none.is_empty());
        let two = size(&all[0]) + size(&all[1]);
        let (_, kept) = files_within(&mut Unstructured::new(&bytes), two).expect("files");
        assert_eq!(kept, all[..2]);
        let (_, kept) = files_within(&mut Unstructured::new(&bytes), two - 1).expect("files");
        assert_eq!(kept, all[..1]);
    }
}
