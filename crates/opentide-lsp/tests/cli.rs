//! The `opentide-lsp` command line, outside the editor protocol: the cases
//! in tests/cmd/*.trycmd run the built binary and compare its output and exit
//! status (crates/testdata/cmd_cases.rs; `SNAPSHOTS=overwrite` rewrites the
//! expected output after an intended change). The CLI prints plain JSON or
//! text, never JSON-RPC.

#[path = "../../testdata/cmd_cases.rs"]
mod cmd_cases;

#[test]
fn cli() {
    cmd_cases::Cases::default()
        .bin("opentide-lsp", env!("CARGO_BIN_EXE_opentide-lsp"))
        .run("tests/cmd");
}
