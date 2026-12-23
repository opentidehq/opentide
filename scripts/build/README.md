# Build maintenance scripts

Maintainer-only helpers for syncing bundled package data from canonical upstream
repositories.

## Vocabulary and pin sync

`cargo xtask vocab sync` (`xtask/src/vocab/sync.rs`) mirrors canonical vocabulary files from
`specifications/vocabularies/*.vocab.toml` into
`src/opentide/data/vocabulary/` and schema pins from
`specifications/schemas/pins/*.toml` into `src/opentide/data/pins/`, then
refreshes `data/specifications.lock.json`.
The ingest (`cargo xtask vocab ingest --apply`,
[`scripts/vocabulary/README.md`](../vocabulary/README.md)) runs this sync step
after writing canonical vocabularies.

Vocabularies must match byte for byte. Pins are compared table by table, the
way opentide loads them: a missing or extra `[schema::M.m]` revision, a
missing or extra dot-path key, or a different `field::M.m` contract is drift.
Comments and layout are not, so sync leaves a bundled pin file alone when only
those differ. A pin file that does drift is replaced whole, comments included,
so notes about the bundled pins belong in
[`docs/internal/vocab-upstream.md`](../../docs/internal/vocab-upstream.md).
Sync refuses to run against a specifications clone with no
`schemas/pins/`, because it would delete every bundled pin.

Run commands from the repository root.

Default specifications root is a sibling clone at `../specifications` relative
to this repository root. Override it with:

```bash
export OPENTIDE_SPECIFICATIONS_ROOT="/absolute/path/to/specifications"
```

### Commands

```bash
# Synchronize bundled vocabularies and pins, and rewrite the lockfile
cargo xtask vocab sync

# Verification mode: report drift and exit 1 (what CI runs)
cargo xtask vocab sync --check
```

It replaced the Python `sync_vocabularies.py`, which computed the same
lockfile and was removed once nothing ran it (UC-6.3).

If the specifications repository is not available locally, sync mode writes a
baseline lockfile from the currently bundled vocabularies and pins, and
`--check` validates that lockfile against the bundled files. That baseline
check cannot tell a synced bundle from a hand edit with a refreshed lockfile.

CI therefore checks out `opentidehq/specifications` at `main` and runs
`cargo xtask vocab sync --check` against it whenever bundled vocabularies, pins,
the lockfile or `xtask/src/vocab/sync.rs` change. A bundle that differs from specifications fails, whatever the
lockfile says. Merge the specifications change first, then re-run the opentide
PR's CI. A change made only in specifications reaches opentide through the
weekly vocab-upstream workflow, which syncs from specifications `main` and opens
the opentide PR. The lockfile's `specifications_git_sha` records which
specifications commit was checked out for the sync, and `specifications_tag` the tag on
it. They are provenance only and `--check` does not compare them with the checkout, so
the check still passes after specifications `main` moves on without a vocabulary
or pin change.

### The specifications tag

specifications tags the states of its `main` as `spec-YYYY.MM.DD.N`
([its GOVERNANCE.md, "Tags"](https://github.com/opentidehq/specifications/blob/main/GOVERNANCE.md)).
A tag names a state, not a version.

| The checkout a sync reads | `specifications_tag` |
|---|---|
| HEAD has a tag, `vocabularies/` and `schemas/pins/` are unchanged | that tag |
| HEAD has no tag, or the clone did not fetch it | `null` |
| `vocabularies/` or `schemas/pins/` hold an edit or an untracked file | `null` |
| No checkout (the baseline lockfile), or not a git one | `null` |

It never records the nearest earlier tag: that names another state. To record a
tag, sync from it (`git -C "$OPENTIDE_SPECIFICATIONS_ROOT" fetch --tags`, then
check out the tag). `--check` fails on a tag that is not of this form, that has
no commit beside it, or that the checkout has on another commit. A checkout
without the tag proves nothing, so CI, whose clone is shallow, fetches the
recorded tag first; without a checkout, `--check` stays offline. A lockfile
without the key, from before the tags, reads as `null`. The key is optional
provenance, so `lock_version` stays 2.

## Sentinel's ATT&CK v18 list

`cargo xtask vocab sentinel-attack` writes `src/opentide/data/sentinel/attack-v18.json`
from MITRE's STIX bundles of ATT&CK 18.1 and of the release the `att&ck`
vocabulary was built from (its `source_version`); `--check` exits 1 when the
file would change, and `--stix-dir DIR` reads an attack-stix-data checkout
instead of downloading.

## Diagnostic code reference

`cargo xtask codegen` writes `docs/cli/diagnostics.md` from the
`opentide explain` pages (`src/opentide/data/diagnostics/`, and the analysis
engine's codes), through `opentide_cli::explain::reference_markdown`. Edit a
page there, then run it; `cargo xtask codegen --check` (CI's lint job) exits 1
when the committed reference is stale. A `<` in prose that cannot open a tag is
written `&lt;`, so the page stays MDX that opentide.org can render.

## MDX check of the docs

`check_docs_mdx.py` fails on prose in `docs/` that MDX cannot parse: a `<`
that cannot open a tag (`<=>`, `a < b`) or a bare `{` or `}`, outside code,
tags, comments and frontmatter. opentide.org renders `docs/` as MDX, and one
such page stops its docs sync. `scripts/validate-docs.sh` runs it, and
`tests/test_docs/test_docs_mdx.py` runs it over `docs/`.

```bash
python3 scripts/build/check_docs_mdx.py [DOCS_DIR]
```

## The Rust the packages build with

`scripts/build/install-rust.sh [TARGET ...]` installs `rust-toolchain.toml`'s release with the
minimal profile (rustc, cargo, rust-std; no rustfmt, clippy or docs) and the targets named, then
names it in `RUSTUP_TOOLCHAIN` (and, in GitHub Actions, in `GITHUB_ENV` for the later steps).
`release-pipeline.yml`'s `native` job runs it before every platform's builds; the wheels' PyO3/maturin-action
installs the same release (in the manylinux container on Linux) and sets it as the directory's
override. Without it, rustup read `rust-toolchain.toml` in the checkout
and installed the release with its components in the middle of the build, which failed now and
then (`detected conflict: 'bin/cargo-clippy'`, `'cargo' is not installed for the toolchain`).
`tests/test_ci/test_workflows.py` holds the workflows and the script to this.
