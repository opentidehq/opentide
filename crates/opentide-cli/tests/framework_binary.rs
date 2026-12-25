//! The `opentide` binary end to end: `main`, the process's streams and exit
//! codes, and the catalogue it prints.

#![expect(
    clippy::unwrap_used,
    reason = "a test helper: a binary that does not start is a failure"
)]

use std::process::Command;

fn opentide(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_opentide-cli"))
        .args(args)
        .env_clear()
        .env("OPENTIDE_OUTPUT", "plain")
        .output()
        .unwrap()
}

#[test]
fn framework_binary_prints_the_catalogue_and_usage_errors() {
    let catalogue = opentide(&["--json", "commands"]);
    assert_eq!(catalogue.status.code(), Some(0));
    let text = String::from_utf8(catalogue.stdout).unwrap();
    assert!(text.starts_with("{\"program\":\"opentide\",\"version\":\""));
    assert!(text.ends_with("\"failure\":null}\n"));
    assert!(catalogue.stderr.is_empty());

    let typo = opentide(&["valdiate"]);
    assert_eq!(typo.status.code(), Some(2));
    assert!(typo.stdout.is_empty());
    assert_eq!(
        String::from_utf8(typo.stderr).unwrap(),
        "error: unrecognized subcommand 'valdiate'\n\n  tip: some similar subcommands exist: 'lint', 'validate'\n\nUsage: opentide [OPTIONS] <COMMAND>\n\nFor more information, try '--help'.\n"
    );

    let version = opentide(&["--version"]);
    assert!(
        String::from_utf8(version.stdout)
            .unwrap()
            .starts_with("opentide ")
    );
}

/// The binary on pipes (both streams captured) with only the colour
/// variables set: `FORCE_COLOR` and `CLICOLOR_FORCE` colour `--help` and a
/// usage error, `NO_COLOR` and `FORCE_COLOR=0` win or switch it off (#2201).
/// The precedence and every `0`/empty value are `Env::colour_choice`'s unit
/// tests; this holds that the process environment reaches them.
#[test]
fn framework_binary_colours_a_pipe_as_the_environment_asks() {
    let run = |args: &[&str], vars: &[(&str, &str)]| {
        let out = Command::new(env!("CARGO_BIN_EXE_opentide-cli"))
            .args(args)
            .env_clear()
            .envs(vars.iter().copied())
            .output()
            .unwrap();
        let text = |bytes: Vec<u8>| String::from_utf8(bytes).unwrap().contains('\u{1b}');
        (text(out.stdout), text(out.stderr))
    };
    // A pipe with nothing set: plain text.
    assert_eq!(run(&["--help"], &[]), (false, false));
    assert_eq!(run(&["valdiate"], &[]), (false, false));
    // Forced on, by either variable.
    assert_eq!(run(&["--help"], &[("FORCE_COLOR", "1")]), (true, false));
    assert_eq!(run(&["valdiate"], &[("FORCE_COLOR", "1")]), (false, true));
    assert_eq!(run(&["--help"], &[("CLICOLOR_FORCE", "1")]), (true, false));
    assert_eq!(
        run(&["valdiate"], &[("CLICOLOR_FORCE", "1")]),
        (false, true)
    );
    // Off: NO_COLOR beats FORCE_COLOR, FORCE_COLOR=0 beats CLICOLOR_FORCE=1,
    // an empty value counts as unset.
    let off = [("FORCE_COLOR", "1"), ("NO_COLOR", "1")];
    assert_eq!(run(&["--help"], &off), (false, false));
    assert_eq!(run(&["valdiate"], &off), (false, false));
    let zero = [("FORCE_COLOR", "0"), ("CLICOLOR_FORCE", "1")];
    assert_eq!(run(&["--help"], &zero), (false, false));
    assert_eq!(run(&["valdiate"], &zero), (false, false));
    let empty = [("FORCE_COLOR", "1"), ("NO_COLOR", "")];
    assert_eq!(run(&["--help"], &empty), (true, false));
    // The flag wins over the environment, and --json never takes colour.
    assert_eq!(
        run(&["--no-color", "--help"], &[("FORCE_COLOR", "1")]),
        (false, false)
    );
    assert_eq!(
        run(&["--json", "commands"], &[("FORCE_COLOR", "1")]),
        (false, false)
    );
}

#[cfg(target_os = "linux")]
#[test]
fn a_version_line_that_cannot_be_written_exits_1_and_says_why_unless_the_reader_left() {
    let run = |stdout: std::process::Stdio| {
        Command::new(env!("CARGO_BIN_EXE_opentide-cli"))
            .arg("--version")
            .env_clear()
            .envs(std::env::var_os("LLVM_PROFILE_FILE").map(|path| ("LLVM_PROFILE_FILE", path)))
            .stdout(stdout)
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap()
            .wait_with_output()
            .unwrap()
    };
    let full = std::fs::File::options()
        .write(true)
        .open("/dev/full")
        .unwrap();
    let out = run(full.into());
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        "error: the version could not be written: No space left on device (os error 28)\n"
    );

    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let out = run(writer.into());
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(String::from_utf8(out.stderr).unwrap(), "");
}
