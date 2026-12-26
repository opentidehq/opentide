# opentide-fuzz — agent guide

The fuzz targets as plain functions (epic [#2759](https://github.com/opentidehq/opentide/issues/2759),
[#2760](https://github.com/opentidehq/opentide/issues/2760)), and the replay that runs every saved
input and a few seconds of random ones on every PR, under nextest, on stable. Never shipped
(`publish = false`). [`README.md`](README.md) is the user guide: the targets, how to add one, how to
replay, `known.toml`, `FORMAT`.

| Path | What |
|------|------|
| `src/lib.rs` | `Target { name, format, run }`, `all()`, `find()`: the whole API the drivers use |
| `src/targets/{lang,tide,lsp,cli,connectors,core,parse}.rs`, `src/targets/tide/objects.rs` (the mode byte; `revisions`, `config_resolve`, `vocabularies`) | The targets by area, each a `pub const TARGETS`; `connectors` is empty until #2779 |
| `src/targets/lower.rs` | `lower` (#5113): the lowerings of every language, one target; its corpus seeds are every language's, behind a header of its own (`saved::directories`) |
| `src/targets/tide/workspace.rs` | `lint`, `fix` and `index` over generated workspaces (#2775): one module, three checks each with a code of its own |
| `src/targets/tide/state_rewriters/` | `state`, `promotion`, `rewriters` and `docs` (#2776), one module each, listed in `state_rewriters.rs`; each module's header says its input and its oracles |
| `src/targets/tide/inflight/` | `inflight` (#4502): a mode a module (`deployment`, `named`, `writes`, `states`); the header of `inflight.rs` has the modes |
| `src/generate/` | Public generators (#2774, #2775): `objects` (rules for the 14 platforms, threat, objective), `config` (a configuration folder), `vocab`, `fault` (one field wrong), `alias` (a chain of anchors and aliases), `render` (YAML, TOML), `pools` (fixture blocks, vocabularies), `workspace` (objects with references drawn over the set, a configuration folder, `lint.toml`, in a `MemoryFs`), `Draw` (the choices). #2775 builds on them; `tests/generators.rs` holds them to the models |
| `src/dictionary.rs` | The tokens of a language target (the engines' keyword tables and catalog function names) for the engine's token mutations (#2762); a short list of multi-byte characters, duration units, anchors and aliases for `semantic`, `tide` and `from_node` (#2992, #2993); none for other targets |
| `src/input.rs` | `rest` and `text`: how a target reads its bytes (the longest valid UTF-8 prefix for text) |
| `src/bin/fuzz-render.rs` | Reads saved inputs of the language targets as the targets read them (`targets::lang::rendered`) and prints each query's text and dialect as a JSON line: the weekly differentials feed other parsers and the last release with the nightly's corpus (`.github/workflows/engine-fuzz-weekly.yml`) |
| `src/saved.rs` | The saved inputs of a target (language corpora without their first line, `seeds/`, `regressions/`, `$OPENTIDE_FUZZ_CORPUS`) and `known.toml` |
| `src/expected.rs`, `src/targets/lang/answer.rs` | Known answers: the known seeds of `seeds/<target>/known/` held to their `<name>.expected.json` (the engine's findings, tokens, hover, signature help and completion for that input; for `tide`, the document API's for the object file), and `OPENTIDE_FUZZ_UPDATE_ANSWERS=1`, which rewrites them (refused under `CI`) |
| `src/random.rs` | arbtest runs: seeded by the name under `CI`, a failure prints its seed |
| `tests/replay.rs` | `<target>_saved` and `<target>_random` for every target, from one macro |
| `tests/corpus.rs`, `tests/faults.rs` | What the replay reads; the faults `semantic` and `from_node` found, each named |
| `seeds/<target>/`, `regressions/<target>/`, `known.toml` | Hand-written seeds, saved inputs that reproduce found bugs, and bugs not fixed yet. Nothing grown by a fuzzer is committed |

## Place

tooling layer, beside `xtask-verus` (`xtask/layers.toml`): it calls into any crate under test and no
crate depends on it. The engine's driver crate (#2761) is the tier above.

## Rules

- A target is a function of its input alone: no clock, no environment, no files outside a scratch
  folder, no state kept from one input to the next that changes its verdict (`OnceLock` caches of
  fixed data are fine).
- A change to how a target reads its bytes bumps its `format` and converts its saved inputs in the same change.
- Never add a saved input that fails to `seeds/` or `regressions/`: a bug a target finds goes to
  `known.toml` with its issue, and its fix moves the input to `regressions/<target>/`.
- A new target gets its two lines in `tests/replay.rs`'s `target!`; `every_target_has_its_two_replay_tests`
  fails until it does.
- Do not fix product bugs here. Do not read `crates/testdata/corpus/` without dropping its first line: use `saved::inputs`.
