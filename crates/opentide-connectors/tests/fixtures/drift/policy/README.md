# Drift policy fixtures

Copied unchanged from the specifications repository,
[opentidehq/specifications](https://github.com/opentidehq/specifications),
`fixtures/drift/policy/` (commit `c8fbb69527e91e1ec34a302094a48831b5852937` of
`main`), the fixtures of `specs/drift.md`, *The drift policy*
(`drift.policy::1.0`, RFC 0024). Each file is a `drift.toml`.

- `valid/*.toml`: every one loads.
- `invalid/*.toml`: every one raises `drift_policy_invalid`; the first line of
  each, `# expect: <code>`, names the code.

`tests/drift_policy.rs` runs every file of both folders (it fails on a folder
that is empty or on an invalid file without its `# expect:` line). To take a
newer version, copy the two folders again and say the commit here; do not
edit a file to make a test pass.
