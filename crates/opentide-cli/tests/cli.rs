//! The `opentide` command line as a person or a script types it: the cases in
//! tests/cmd/*.toml run the built binary and compare its output and exit
//! status (crates/testdata/cmd_cases.rs; `SNAPSHOTS=overwrite` rewrites the
//! expected output after an intended change).

#[path = "../../testdata/cmd_cases.rs"]
mod cmd_cases;

#[test]
fn cli() {
    cmd_cases::Cases::default()
        .bin("opentide", env!("CARGO_BIN_EXE_opentide-cli"))
        .run("tests/cmd");
}

/// The keys of a case's `fs` table this file reads; the harness reads the rest.
#[derive(serde::Deserialize)]
struct CaseFs {
    cwd: Option<String>,
    sandbox: Option<bool>,
}

#[derive(serde::Deserialize)]
struct Case {
    fs: Option<CaseFs>,
}

/// A case that runs in a folder of the checkout runs in a copy of it
/// (`fs.sandbox`), never in place: with `env.inherit = false` an instrumented
/// binary (the nightly's coverage job) writes its profile into its working
/// directory, and a `default_*.profraw` left in `tests/fixtures/tide_corpus`
/// was copied with the corpus into the Python conformance runner's workspace,
/// which read it as text and failed (#1749).
#[test]
fn a_case_with_a_working_directory_runs_in_a_copy_of_it() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cmd");
    let mut in_place = Vec::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "toml") {
            continue;
        }
        let case: Case = toml::from_str(&std::fs::read_to_string(&path).unwrap())
            .unwrap_or_else(|err| panic!("{}: {err}", path.display()));
        if let Some(fs) = case.fs
            && fs.cwd.is_some()
            && fs.sandbox != Some(true)
        {
            in_place.push(path.file_name().unwrap().to_string_lossy().into_owned());
        }
    }
    assert!(
        in_place.is_empty(),
        "cases that run in the checkout (set fs.sandbox = true): {in_place:?}"
    );
}
