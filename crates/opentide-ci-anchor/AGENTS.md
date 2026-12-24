# opentide-ci-anchor — agent guide

A crate with no code, never shipped (`publish = false`). CI builds it with every shard of the Rust
tests (`ANCHOR` in [`scripts/ci/changes.py`](../../scripts/ci/changes.py)); nothing depends on it.

**Why.** A push builds the whole workspace's tests and saves the compiler cache; a pull request's
shard builds a few crates and restores it. Cargo turns on only the features those few crates ask
for, and a library with other features is another entry of the cache: without the anchor each shard
compiles 30 to 80 third-party libraries, and opentide-schema, that the push already compiled. Each
dependency in [`Cargo.toml`](Cargo.toml) names features that some workspace crate turns on and some
shard would not.

**When a check sends you here.** `python3 scripts/ci/anchor_drift.py` (seconds, compiles nothing)
plans every crate's build with the anchor and compares it with the workspace's. A drift slows the
shards down and breaks nothing, and a plain dependency bump can cause one: ci.yml's `engine-lint`
warns (`--warn`), and the nightly's `shard-anchor` fails. It prints each library whose features
differ, with those the push builds:

- the push has a feature more: add it to that dependency here (a new line when there is none);
- the push has a feature less: nothing needs it any more, take it out.

Then `cargo metadata --format-version 1 > /dev/null` updates `Cargo.lock`; run the check again.

Name third-party crates with the root manifest's version where it has one (`workspace = true`), and
a workspace crate only when nearly every shard compiles it anyway (opentide-schema and what is below
it). One that only some shards build goes behind a feature those shards turn on (`queries`, with
`SHARD_FEATURES` in `changes.py`). What proc macros and build scripts are built on is a
build-dependency: cargo resolves their features apart.

**What it hides.** A crate that uses a feature it does not declare still builds and passes in every
shard, because the anchor, like the push's `--workspace`, turns the feature on. Two checks build
without it, both in the nightly:

- `packages` runs the release's `cargo package`, which compiles each shipped crate with the features
  it declares: a missing one that stops the build fails there.
- `shard-anchor` runs opentide-analysis's tests without `queries`.

Nothing catches a test of another crate that builds and fails only without a hidden feature.
