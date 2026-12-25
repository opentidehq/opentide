//! `opentide validate --watch`: `opentide-workspace`'s watcher, shown as a
//! live view redrawn in place and cropped to the terminal (`human`), or as
//! each pass's frames and one outcome line (`plain`). `validate::refuse`
//! has already refused the other modes. Ctrl-C stops it with exit 0.

use std::io::Write;
use std::path::{Path, PathBuf};

use opentide_workspace::OsFs;
use opentide_workspace::validate::{STRICT_EXEMPT_WARNINGS, Summary};
use opentide_workspace::watch::{WatchRun, Watcher, WorkspaceValidate};

use super::findings::diagnostic;
use super::placement;
use super::validate::{Args, Context, outcome_line};
use crate::mode::Mode;
use crate::queries::EngineQueries;
use crate::render::codeframe::QueryHighlighter;
use crate::render::diagnostic::{Diagnostic, SourceFiles};
use crate::render::outcome::{OutcomeKind, outcome_text};
use crate::render::text::Text;
use anstyle::Style;

/// The folder that holds every watched one, relative to `cwd`.
pub fn shown(roots: &[PathBuf], cwd: &Path) -> String {
    let Some(first) = roots.first() else {
        return "nothing: no object folder exists".to_owned();
    };
    let mut common: PathBuf = first.clone();
    for root in &roots[1..] {
        while !root.starts_with(&common) {
            if !common.pop() {
                break;
            }
        }
    }
    let posix = |path: &Path| {
        path.components()
            .map(|part| part.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/")
    };
    match common.strip_prefix(cwd) {
        Ok(rest) if rest.as_os_str().is_empty() => ".".to_owned(),
        Ok(rest) => posix(rest),
        Err(_) => common.to_string_lossy().replace('\\', "/"),
    }
}

/// A pass's outcome line, without the queries count a pass does not keep.
pub fn describe(run: &WatchRun) -> String {
    if run.failed && run.objects == 0 && run.errors == 0 && run.warnings == 0 {
        return format!(
            "Validation failed: no detection objects were found, and --strict requires at \
             least one · {:.1}s",
            run.elapsed.as_secs_f64()
        );
    }
    let mut summary = Summary::default();
    summary.objects = run.objects;
    summary.errors = run.errors;
    summary.warnings = run.warnings;
    summary.files = run.files;
    summary.fixable = run.fixable;
    outcome_line(&summary, run.failed, run.elapsed.as_secs_f64(), None)
}

fn kind(run: &WatchRun) -> OutcomeKind {
    if run.failed {
        OutcomeKind::Failed
    } else {
        OutcomeKind::Ok
    }
}

/// `watching objects · changed rule.yaml · 12:42:23 · Ctrl-C to stop`.
pub fn footer(watching: &str, run: &WatchRun, clock: &str) -> String {
    let mut parts = vec![format!("watching {watching}")];
    if let Some(first) = run.changed.first() {
        let mut what = first
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default();
        if run.changed.len() > 1 {
            what.push_str(&format!(" and {} more", run.changed.len() - 1));
        }
        parts.push(format!(
            "{} {what}",
            if run.scoped { "re-checked" } else { "changed" }
        ));
    }
    parts.push(clock.to_owned());
    parts.push("Ctrl-C to stop".to_owned());
    parts.join(" · ")
}

/// The live view's lines: the frames that fit above the outcome line and the
/// footer in `height` rows (`… N more lines` when they do not), then both.
pub fn live_lines(
    frames: &[Text],
    outcome: Text,
    footer: Text,
    width: usize,
    height: usize,
) -> Vec<Text> {
    let rows = |line: &Text| line.cell_len().div_ceil(width.max(1)).max(1);
    let room = height.saturating_sub(rows(&outcome) + rows(&footer));
    let heights: Vec<usize> = frames.iter().map(rows).collect();
    let mut out: Vec<Text> = Vec::new();
    if heights.iter().sum::<usize>() > room {
        let (mut kept, mut used) = (0, 1);
        while kept < frames.len() && used + heights[kept] <= room {
            used += heights[kept];
            kept += 1;
        }
        out.extend(frames[..kept].iter().cloned());
        out.push(Text::styled(
            &format!("… {} more lines", frames.len() - kept),
            &Style::new().dimmed(),
        ));
    } else {
        out.extend(frames.iter().cloned());
    }
    out.push(outcome);
    out.push(footer);
    out
}

/// The watcher over the workspace's object folders, and how to name them.
fn build_watcher<'a>(
    workspace: opentide_workspace::Workspace,
    args: &Args,
    cx: &Context<'_>,
) -> (Watcher<'a, WorkspaceValidate<'a>>, String) {
    let mut validate = WorkspaceValidate::new(workspace, args.selection.clone());
    validate.check = args.check;
    validate.strict = args.strict;
    validate.queries = args.queries.unwrap_or_default();
    validate.query_check = Some(&EngineQueries);
    validate.platform_configurations = crate::plugins::configurations();
    validate.compile_check = Some(&opentide_compile::validate::Compilers);
    validate.drift_policy = Some(&opentide_connectors::drift::policy::Check);
    let roots: Vec<PathBuf> = validate
        .roots()
        .into_iter()
        .filter(|root| root.is_dir())
        .collect();
    let watching = shown(&roots, cx.cwd);
    let watcher = Watcher::new(
        &OsFs,
        roots,
        validate,
        args.strict,
        args.selection.is_empty(),
        STRICT_EXEMPT_WARNINGS,
    )
    // `--strict` fails a full run that finds no object, as one run does.
    .requiring_objects(
        args.strict && !args.allow_empty && args.selection.is_empty() && args.check.is_none(),
    );
    (watcher, watching)
}

/// What one pass writes: the redrawn live view (`human`) or its frames and
/// outcome line, and in the live view the rows drawn so far.
fn pass_text(
    pass: &WatchRun,
    watching: &str,
    terminal: &super::Terminal,
    frames: &crate::render::codeframe::Frames,
    drawn: &mut usize,
) -> String {
    let human = terminal.mode == Mode::Human;
    let shown: Vec<Diagnostic> = if human {
        &pass.diagnostics
    } else {
        &pass.found
    }
    .iter()
    .map(diagnostic)
    .filter(|item| !terminal.quiet || item.severity == crate::render::diagnostic::Severity::Error)
    .collect();
    let outcome = outcome_text(kind(pass), &describe(pass), terminal.stdout.colour);
    if human {
        let mut sources = SourceFiles::default();
        let mut highlighter = QueryHighlighter::default();
        let mut lines = Vec::new();
        for item in crate::render::diagnostic::sort_diagnostics(&shown) {
            lines.extend(frames.diagnostic_lines(
                item,
                &mut sources,
                frames.highlight.then_some(&mut highlighter),
            ));
            lines.push(Text::default());
        }
        let (width, height) = terminal_size::terminal_size()
            .map_or((terminal.width.unwrap_or(80), 24), |(w, h)| {
                (usize::from(w.0), usize::from(h.0))
            });
        let clock = jiff::ZonedDateTime::now().strftime("%H:%M:%S").to_string();
        let footer = Text::styled(&footer(watching, pass, &clock), &Style::new().dimmed());
        let lines = live_lines(&lines, outcome, footer, width, height);
        let mut text = String::new();
        if *drawn > 0 {
            text.push_str(&format!("\x1b[{drawn}A\r\x1b[J"));
        }
        *drawn = 0;
        for mut line in lines {
            line.expand_tabs();
            *drawn += line.cell_len().div_ceil(width.max(1)).max(1);
            text.push_str(&line.render(terminal.stdout.colour, frames.links));
            text.push('\n');
        }
        text
    } else {
        let mut text = frames.render(&shown, &mut SourceFiles::default(), false);
        text.push_str(&terminal.stdout.line(&outcome));
        text
    }
}

/// Runs the watch until `stop` says so; the exit code.
///
/// # Errors
///
/// stdout cannot be written.
pub fn run(
    args: &Args,
    cx: &Context<'_>,
    out: &mut dyn Write,
    err: &mut dyn Write,
    stop: &dyn Fn() -> bool,
) -> std::io::Result<i32> {
    let terminal = cx.terminal;
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = match super::open_for("validate", options) {
        Ok(workspace) => workspace,
        Err(report) => {
            // `path:line:column: problem` for a TOML file that does not parse.
            let message = report.outcome.message;
            err.write_all(
                terminal
                    .stderr
                    .error(&message, &[], terminal.mode, false)
                    .as_bytes(),
            )?;
            return Ok(1);
        }
    };
    let (mut watcher, watching) = build_watcher(workspace, args, cx);
    let frames = terminal.frames(cx.cwd, cx.env);
    let human = terminal.mode == Mode::Human;
    let mut drawn = 0usize;
    let failure: std::cell::RefCell<Option<std::io::Error>> = std::cell::RefCell::new(None);
    if human {
        out.write_all(b"\x1b[?25l")?;
    }
    let result = watcher.run(
        |pass| {
            if failure.borrow().is_some() {
                return;
            }
            let text = pass_text(pass, &watching, terminal, &frames, &mut drawn);
            if let Err(error) = out.write_all(text.as_bytes()).and_then(|()| out.flush()) {
                *failure.borrow_mut() = Some(error);
            }
        },
        || stop() || failure.borrow().is_some(),
    );
    if human {
        out.write_all(b"\x1b[?25h")?;
    }
    out.flush()?;
    if let Some(error) = failure.into_inner() {
        return Err(error);
    }
    if let Err(error) = result {
        err.write_all(
            terminal
                .stderr
                .error(
                    &format!("cannot watch the object folders: {error}"),
                    &[],
                    terminal.mode,
                    false,
                )
                .as_bytes(),
        )?;
        return Ok(1);
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn pass(changed: Vec<PathBuf>, scoped: bool) -> WatchRun {
        WatchRun {
            number: 1,
            diagnostics: Vec::new(),
            found: Vec::new(),
            objects: 3,
            errors: 1,
            warnings: 0,
            files: 1,
            failed: true,
            fixable: 0,
            scoped,
            changed,
            elapsed: Duration::from_millis(120),
        }
    }

    #[test]
    fn the_footer_names_the_change_and_how_to_stop() {
        let run = pass(vec!["/w/a.yaml".into(), "/w/b.yaml".into()], true);
        assert_eq!(
            footer("objects", &run, "12:00:00"),
            "watching objects · re-checked a.yaml and 1 more · 12:00:00 · Ctrl-C to stop"
        );
        assert_eq!(
            footer("objects", &pass(Vec::new(), false), "12:00:00"),
            "watching objects · 12:00:00 · Ctrl-C to stop"
        );
        assert_eq!(
            describe(&run),
            "1 error in 1 file · 3 objects checked · 0.1s"
        );
    }

    #[test]
    fn the_live_view_crops_frames_to_keep_the_outcome_on_screen() {
        let frames: Vec<Text> = (0..10).map(|n| Text::plain(&format!("line {n}"))).collect();
        let lines = live_lines(
            &frames,
            Text::plain("outcome"),
            Text::plain("footer"),
            80,
            6,
        );
        let plain: Vec<String> = lines.iter().map(Text::as_plain).collect();
        assert_eq!(
            plain,
            [
                "line 0",
                "line 1",
                "line 2",
                "… 7 more lines",
                "outcome",
                "footer"
            ]
        );
        let lines = live_lines(&frames[..2], Text::plain("o"), Text::plain("f"), 80, 6);
        assert_eq!(lines.len(), 4);
    }

    #[test]
    fn the_watched_folder_is_their_common_parent() {
        let cwd = Path::new("/w");
        let roots = vec![
            PathBuf::from("/w/objects/rules"),
            PathBuf::from("/w/objects/threats"),
        ];
        assert_eq!(shown(&roots, cwd), "objects");
        assert_eq!(shown(&[], cwd), "nothing: no object folder exists");
        assert_eq!(shown(&[PathBuf::from("/x/r")], cwd), "/x/r");
    }

    #[test]
    fn a_strict_run_over_no_object_says_why_it_failed() {
        let mut run = pass(Vec::new(), false);
        (run.objects, run.errors, run.files) = (0, 0, 0);
        run.elapsed = Duration::from_millis(2340);
        assert_eq!(
            describe(&run),
            "Validation failed: no detection objects were found, and --strict requires at \
             least one · 2.3s"
        );
        // Without the failure, an empty workspace passes.
        run.failed = false;
        assert_eq!(describe(&run), "Validation passed · 2.3s");
        assert!(matches!(kind(&run), OutcomeKind::Ok));
    }

    #[test]
    fn folders_that_share_no_parent_are_named_by_the_first_ones_root() {
        let roots = [PathBuf::from("/w/objects"), PathBuf::from("/srv/objects")];
        assert_eq!(shown(&roots, Path::new("/w")), "/");
    }

    /// A repository with one threat that does not parse.
    fn broken_workspace() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(".opentide")).unwrap();
        std::fs::create_dir_all(dir.path().join("objects/threats")).unwrap();
        std::fs::write(dir.path().join("objects/threats/menace.yaml"), "name: [\n").unwrap();
        dir
    }

    /// `run` in `mode` over `root`, stopped after its first pass.
    fn watched(root: &Path, mode: Mode, out: &mut dyn Write) -> (std::io::Result<i32>, String) {
        let env = crate::env::Env::from_pairs([(
            "GIT_CEILING_DIRECTORIES",
            root.to_string_lossy().into_owned(),
        )]);
        let terminal = crate::commands::Terminal::plain(mode);
        let cwd = dunce::canonicalize(root).unwrap();
        let cx = Context {
            repo: None,
            env: &env,
            cwd: &cwd,
            version: "9.9.9",
            terminal: &terminal,
            proxy: None,
        };
        let mut err = Vec::new();
        let code = run(&Args::default(), &cx, out, &mut err, &|| true);
        (code, String::from_utf8(err).unwrap())
    }

    #[test]
    fn a_plain_watch_prints_each_passs_findings_and_one_outcome_line() {
        let dir = broken_workspace();
        let mut out = Vec::new();
        let (code, err) = watched(dir.path(), Mode::Plain, &mut out);
        assert_eq!((code.unwrap(), err.as_str()), (0, ""));
        let out = String::from_utf8(out).unwrap();
        assert!(out.starts_with("error["), "{out}");
        assert!(out.contains("objects/threats/menace.yaml"), "{out}");
        let last = out.lines().last().unwrap();
        assert!(last.contains("1 error in 1 file · "), "{out}");
        // No live view: nothing is hidden, moved or footed.
        assert!(!out.contains('\x1b'), "{out:?}");
        assert!(!out.contains("Ctrl-C to stop"), "{out}");
    }

    /// The live view crops to the terminal's size, and `cargo test` leaves the
    /// standard streams on the terminal it runs in. Runs the test `name` again
    /// with none of them on one, so that it takes 80 by 24. `false` in that
    /// second run, where the test goes on.
    fn ran_without_a_terminal(name: &str) -> bool {
        const CHILD: &str = "OPENTIDE_WATCH_TEST_CHILD";
        if std::env::var_os(CHILD).is_some() {
            return false;
        }
        // `output` gives the child pipes and no stdin.
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &format!("commands::watch::tests::{name}")])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            output.status.success() && stdout.contains("1 passed"),
            "{stdout}\n{stderr}"
        );
        true
    }

    #[test]
    fn a_live_watch_hides_the_cursor_and_foots_the_view_with_how_to_stop() {
        if ran_without_a_terminal(
            "a_live_watch_hides_the_cursor_and_foots_the_view_with_how_to_stop",
        ) {
            return;
        }
        let dir = broken_workspace();
        let mut out = Vec::new();
        let (code, err) = watched(dir.path(), Mode::Human, &mut out);
        assert_eq!((code.unwrap(), err.as_str()), (0, ""));
        let out = String::from_utf8(out).unwrap();
        let view = out
            .strip_prefix("\x1b[?25l")
            .and_then(|rest| rest.strip_suffix("\x1b[?25h"))
            .unwrap_or_else(|| panic!("the cursor is not hidden and shown again: {out:?}"));
        let lines: Vec<&str> = view.lines().collect();
        assert!(view.contains("objects/threats/menace.yaml"), "{view}");
        let outcome = lines[lines.len() - 2];
        assert!(outcome.contains("1 error in 1 file · "), "{view}");
        // A blank line parts the finding from the outcome.
        assert_eq!(lines[lines.len() - 3], "", "{view}");
        let footer = lines[lines.len() - 1];
        assert!(
            footer.starts_with("watching objects/threats · "),
            "{footer}"
        );
        assert!(footer.ends_with(" · Ctrl-C to stop"), "{footer}");
    }

    #[test]
    fn a_live_view_is_redrawn_over_the_rows_it_drew_and_quiet_keeps_errors_only() {
        if ran_without_a_terminal(
            "a_live_view_is_redrawn_over_the_rows_it_drew_and_quiet_keeps_errors_only",
        ) {
            return;
        }
        let env = crate::env::Env::default();
        let mut terminal = crate::commands::Terminal::plain(Mode::Human);
        let frames = terminal.frames(Path::new("/w"), &env);
        let run = pass(Vec::new(), false);
        let mut drawn = 0;
        let first = pass_text(&run, "objects", &terminal, &frames, &mut drawn);
        assert!(!first.contains('\x1b'), "nothing to move over: {first:?}");
        assert_eq!((first.lines().count(), drawn), (2, 2), "{first}");
        let second = pass_text(&run, "objects", &terminal, &frames, &mut drawn);
        assert!(second.starts_with("\x1b[2A\r\x1b[J"), "{second:?}");
        assert_eq!(drawn, 2);

        let dir = broken_workspace();
        let (_, options) = placement(None, &env, dir.path());
        let workspace = crate::commands::open_for("validate", options).unwrap();
        let cx = Context {
            repo: None,
            env: &env,
            cwd: dir.path(),
            version: "9.9.9",
            terminal: &terminal,
            proxy: None,
        };
        let (mut watcher, _) = build_watcher(workspace, &Args::default(), &cx);
        let mut found = watcher.start();
        let mut warning = found.diagnostics[0].clone();
        warning.severity = opentide_workspace::diagnostic::Severity::Warning;
        warning.message = "seulement un avis".to_owned();
        found.diagnostics.push(warning);
        let frames = terminal.frames(dir.path(), &env);
        let all = pass_text(&found, "objects", &terminal, &frames, &mut 0);
        assert!(all.contains("seulement un avis"), "{all}");
        terminal.quiet = true;
        let quiet = pass_text(&found, "objects", &terminal, &frames, &mut 0);
        assert!(!quiet.contains("seulement un avis"), "{quiet}");
        assert!(quiet.contains("menace.yaml"), "{quiet}");
    }

    #[test]
    fn a_watch_over_a_broken_configuration_says_where_and_exits_1() {
        let dir = broken_workspace();
        let platforms = dir.path().join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(platforms.join("splunk.toml"), "[platform\n").unwrap();
        let mut out = Vec::new();
        let (code, err) = watched(dir.path(), Mode::Plain, &mut out);
        assert_eq!(code.unwrap(), 1);
        assert_eq!(out, b"");
        assert!(err.starts_with("error"), "{err}");
        assert!(err.contains("splunk.toml:1:"), "{err}");
    }

    /// Takes `room` writes, then the reader is gone.
    struct Closing {
        room: usize,
        written: Vec<u8>,
    }

    impl Write for Closing {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            if self.room == 0 {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::BrokenPipe,
                    "reader gone",
                ));
            }
            self.room -= 1;
            self.written.extend_from_slice(bytes);
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn a_watch_whose_pass_cannot_be_written_ends_with_that_error() {
        let dir = broken_workspace();
        // Plain mode writes only the pass, and that write fails.
        let mut out = Closing {
            room: 0,
            written: Vec::new(),
        };
        let (code, _) = watched(dir.path(), Mode::Plain, &mut out);
        let error = code.unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::BrokenPipe);
        assert_eq!(error.to_string(), "reader gone");
    }
}
