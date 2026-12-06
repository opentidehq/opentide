# Fuzzing (#182)

`cargo-fuzz` targets for each engine and for the LSP host. Each language
target runs what an editor asks of a document (`crates/opentide-fuzz/src/targets/lang.rs::exercise`):
`analyze()`, then hover, completion and signature help at a few offsets, and
for Tide its index, outline, links, lens and inlay hints. `protocol` frames
each `\0`-separated chunk of its input as a message and runs a session
through `opentide_lsp::serve`; `framing` hands its input to `serve` unframed,
so the header reader sees what a client could send. `config` is configuration
TOML as the engine sees it (`opentide_analysis::config`): its first byte picks
a file, then the buffer, then `\0`-separated field paths that a stand-in host
checker reports, for the engine to place; hover and completion walk the
schemas in `crates/testdata/config/schemas/`. A panic, or an input that runs
past `-timeout`, is a failure.

| Target | Seeds |
| --- | --- |
| `kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `falco`, `cql`, `yara`, `exabeam`, `yaral`, `datadog`, `query_at` | `crates/testdata/corpus/<lang>/`, `crates/testdata/conformance/external/<lang>/` |
| `tide` | `crates/testdata/objects/`, `crates/testdata/workspaces/tide_corpus/objects/` |
| `protocol` | `crates/opentide-fuzz/seeds/protocol/` |
| `framing` | `crates/opentide-fuzz/seeds/framing/` (the protocol seeds, framed) |
| `config` | `crates/opentide-fuzz/seeds/config/` (opentide's configuration templates, `src/opentide/data/configurations/`, each with its file byte and a few field paths) |
| `cli` | `crates/opentide-fuzz/seeds/cli/` (`\0`-separated command lines: the framework goldens' usage errors, hoisting, `--version`, `--help`) |
| `serve` | `crates/opentide-fuzz/seeds/serve/` (sessions: the recorded `serve` goldens' input, protocol problems, cancels, `invalidate`, shutdown) |
| `from_node` | `crates/opentide-fuzz/seeds/from_node/` (every document of `crates/opentide-schema/tests/oracle/*_cases.toml`, and the sample fixture) |
| `semantic` | `crates/opentide-fuzz/seeds/semantic/` (a rule with a valid block for every built-in platform, and the inputs of #1926, #1927 and #1928 on it) |
| `tide` | `crates/opentide-fuzz/seeds/tide/` (object files, raw after a `0` byte, and objects drawn by the generators) |
| `revisions` | `crates/opentide-fuzz/seeds/revisions/` (object files with registered, unregistered and other families' revisions; generated objects) |
| `config_resolve` | `crates/opentide-fuzz/seeds/config_resolve/` (configuration files, raw; generated folders) |
| `vocabularies` | `crates/opentide-fuzz/seeds/vocabularies/` (a version, then a vocabulary document; generated) |
| `lint`, `fix`, `index` | `crates/opentide-fuzz/seeds/<target>/` (bytes the workspace generator draws a workspace from: objects with references, a configuration folder, a `lint.toml`; a few with a file that is not an object) |

`semantic` (#1946) is the layer behind the parsers: its input is a rule file,
written into a workspace in memory that enables every built-in platform
(`crates/opentide-fuzz/src/targets/tide.rs::semantic`), then `validate` runs (the models, the platform
checks, the compile check, the queries) and the dry run compiles every block
for `PREVIEW` and `RELEASE`, with `Json::from_node` on the way. Inputs over
16 KiB are skipped. A panic, a dry run that ends in an exit code the command
does not have, or an issue without a code is the failure.

## Targets the plan adds later

UC-X.1 (#843) asks for four more inputs to be fuzzed, and each has Rust code
today and a target here: configuration TOML (`config`), the message reader
(`framing`, the language server's; `protocol` covers what follows it), the
`opentide` command line (`cli`, UC-3.3: `\0`-separated arguments through the
clap tree, hoisting, the output modes and the usage errors of
`opentide_cli::run`; a crash report, `error[internal]`, is the failure, since
the run catches its own panics), and `from_node` (UC-1.2, #808): a Tide object
from arbitrary YAML, through the YAML loader and the structural conversion of
every model in `opentide-schema` (`crates/opentide-fuzz/src/targets/tide.rs::from_node`: the samples
and UC-1.3's object models, the rules with UC-1.4's platform blocks; each new
model is added there). `opentide serve`'s message reader has its target too (`serve`, UC-3.8,
#830): arbitrary bytes as a client's stdin, read one message a line by the
Rust host (`opentide_cli::serve::read_lines`) and served to the end of the
session with runs that run nothing (`crates/opentide-fuzz/src/targets/cli.rs::serve`); a panic, an
answer that is not one JSON-RPC message on one line, a `-32603` or a session
that does not end is the failure.

```bash
rustup toolchain install "$(cat fuzz/NIGHTLY)"   # the dated nightly CI fuzzes with
cargo +"$(cat fuzz/NIGHTLY)" install cargo-fuzz --locked --version 0.13.2
cargo +"$(cat fuzz/NIGHTLY)" fuzz run kql fuzz/corpus/kql crates/testdata/corpus/kql -- -timeout=10 -max_total_time=300
```

The first corpus directory is where libFuzzer keeps what it learns
(`fuzz/corpus/`, not committed); the others are read-only seeds.
`scripts/engine/fuzz.sh <target> [seconds]` runs one target with its seeds.

A crash is saved under `fuzz/artifacts/<target>/`. Fix it, then copy the
input to `crates/opentide-fuzz/regressions/<target>/` with a name that says what
it was (`spl-prev-sibling-cycle`): `crates/opentide-fuzz` replays every saved input
(its `<target>_saved` tests, `crates/opentide-fuzz/README.md`), the seeds
and the language corpora with them, on stable Rust in the normal test run.
Add a unit test that names what was wrong, too, failing before the
fix (`crates/opentide-lsp/src/protocol.rs`,
`a_length_longer_than_the_input_ends_it_without_allocating_the_length`, came
from `framing`).

The targets themselves are functions in `crates/opentide-fuzz` (#2760); each
`fuzz_targets/<name>.rs` here only hands libFuzzer's bytes to one of them
(`opentide_fuzz::find("<name>")`). cargo-fuzz goes with this directory in #2765.

`.github/workflows/engine-fuzz.yml` runs every target for ten minutes in CI's
nightly (ci.yml calls it through nightly.yml; Run workflow runs it alone), keeps
each target's corpus in the Actions cache, and uploads what crashed: a panic or
a timeout fails the nightly, which opens its `nightly-failure` issue.
`tests/test_ci/test_workflows.py` fails when a target is missing from its
matrix.
