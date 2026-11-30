//! `cargo xtask` as a command: the cases in tests/cmd/*.trycmd run the built
//! binary and compare its output and exit status (crates/testdata/cmd_cases.rs;
//! `SNAPSHOTS=overwrite` rewrites the expected output after an intended
//! change).

#[path = "../../crates/testdata/cmd_cases.rs"]
mod cmd_cases;

#[test]
fn cli() {
    cmd_cases::Cases::default()
        .bin("xtask", env!("CARGO_BIN_EXE_xtask"))
        .run("tests/cmd");
}
