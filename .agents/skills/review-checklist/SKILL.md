---
name: review-checklist
description: opentide's correctness checklist for writing and reviewing code — the defect classes that have actually shipped here (HTTP timeouts and TLS, swallowed errors, exit codes and --json purity, file encodings and line endings, overwriting user files, YAML/KQL/Markdown built from strings, per-tenant settings, CI diff bases, stale caches; in Rust, panics on user input, unsafe, suppressions and layering; whether a function is in scope for formal verification with Verus; snapshot rules (what a snapshot may hold, reviewed diffs, no loosened net)) plus the definition of done for a change. Use before committing any fix or feature, when reviewing a diff or PR, and when touching the connectors (crates/opentide-connectors), the command line (crates/opentide-cli), the Python package (src/opentide) or anything else in the Rust workspace.
---

# Review checklist — opentide

Each item below is a bug class that reached `development` at least once. Check every diff
against the sections it touches. A finding is real only if you can name the input that
triggers it; drop anything you cannot tie to a trigger.

## First: the five that repeat

December 2026 had 414 fix pull requests. 154 of them repaired an earlier fix, or repeated a
mistake already fixed somewhere else. Check these on every diff, before the sections below.

- [ ] **A fix covers every place that has the bug.** The PR body gives the command that lists the
      sibling sites (`rg ...`, or the registry: 14 platforms, 14 languages) and says of each one:
      fixed, not affected and why, or its issue. Better: move the sites onto one function, or hold
      them with a test that walks `PLATFORMS` or `QUERY_LANGUAGES`, so a new one cannot miss it.
- [ ] **"Could not tell" is never "nothing there".** An unreadable file, a failed listing, a
      partial answer, a 200 of another shape: each is an error or an explicit unknown, never an
      absent rule, 0 rows or a pass. `.ok()`, `unwrap_or_default()`, `let Ok(..) else { return }`
      and `is_file()` on a result that decides a delete, a create or a verdict are findings. Files:
      `FileSystem::read_if_present` and `kind_if_present`.
- [ ] **One meaning, one reader.** Before parsing a value, a setting, a duration or a vendor's
      answer, find who already does (`rg` the field name) and call it. Two readers need a test
      that gives both the same inputs and compares.
- [ ] **A claim about a vendor names its evidence**: a recorded answer, a documentation link, or
      the word "assumed" in the code, the fake tenant and the PR. A fake we wrote agrees with our
      own reading, so it proves nothing about the vendor. A Verus proof whose spec states what
      another program does proves only that our code matches our reading: compare it with that
      program's own answers too.
- [ ] **The test can fail, and checks both sides.** What must happen and what must not. A test
      that returns early without its fixture or variable, asserts that nothing was logged with
      logging off, or loops over an empty list passes on broken code.

## Network calls (crates/opentide-connectors, platform plugins)

- [ ] **Every request has a timeout.** reqwest, `requests` and `urllib` wait forever by default,
      and a silent tenant hangs a CI job until the runner kills it. Everything opentide sends goes
      through the tenant's `opentide_connectors::HttpClient`, whose `HttpSettings` set the connect
      and read timeout (`http::DEFAULT_TIMEOUT`, 120 s, when a platform names none); a request
      that may wait longer sets its own (`RequestBuilder::timeout`). Never build a second client
      beside it. A platform plugin's own requests pass `timeout=` (the `Tenant.timeout` it gets).
- [ ] **TLS follows the tenant's `ssl` on every call**, token requests included: sign-ins go
      through the same tenant's `HttpClient`, whose `TlsSettings` come from that tenant's `ssl`
      (`tenant.rs`, `tls.rs`). With `ssl = false`, an exported `SSL_CERT_FILE`,
      `REQUESTS_CA_BUNDLE` or `CURL_CA_BUNDLE` never turns verification back on
      (psf/requests#3829). A plugin passes `Tenant.verify_tls` to its own client.
- [ ] **A non-2xx answer is a failure.** Check the status before parsing; a 3xx the client
      cannot follow (e.g. a gateway's 307) is not success. Don't parse an error body as the
      API's JSON without guarding for non-JSON (`answer::Answer::not_json_detail`,
      `describe_answer`).
- [ ] **Read a response stream once.** `body.read()` twice returns `b""` the second time.
- [ ] **Pagination is followed** (`nextLink`, `@odata.nextLink`, `page`), or the limit is
      stated in the docs.
- [ ] **Right URL, right method.** Retries are `HttpClient`'s (`retry.rs`'s `RetryPolicy`,
      which re-sends the same request and never re-sends a non-idempotent one after an answer);
      a fallback posts to the same endpoint, with the same method, as the first attempt.

## Errors and exit status

- [ ] **No `except Exception` that turns a failure into success.** "Not found" is a specific
      exception (`KeyError`, a 404); catch that, and let auth/transport errors propagate.
- [ ] **Every failure path sets the failure signal** (`status: failed`, `_exit_code`, the
      `*_ERROR_RAISED` flag the caller reads) and the command exits non-zero.
- [ ] **No retry that hides the original error** (e.g. retrying with another signature on
      `TypeError`); chain with `raise ... from exc`.
- [ ] **`--json` stdout carries only the JSON document.** Logs go to stderr (structlog/Rich);
      no `print()` (`T20` enforces it).
- [ ] **Options are never silently dropped.** A group that returns early when a subcommand
      is named discards group-level options; refuse or hand them down (`setup`'s options
      reach its subcommands in `crates/opentide-cli`).
- [ ] **Environment flags are strings.** `os.environ.get("X") == True` is never true; parse
      leniently (`1/true/yes/on`) and never let a foreign convention (`DEBUG=*`) crash startup.

## Files the user owns

- [ ] `encoding="utf-8"` on every text read/write (Windows defaults differ).
- [ ] **Rewriting a user file keeps its line endings**: read bytes and decode, write with
      `newline=""`. Generated shell scripts/hooks are written with `newline="\n"` and compared
      as bytes.
- [ ] **Never overwrite a file the user may have edited** (`.mcp.json`, `AGENTS.md`,
      `CLAUDE.md`, `.pre-commit-config.yaml`, `.vscode/*`): merge into it or skip with a
      warning. After editing structured text, re-parse the result and refuse to write
      invalid output.
- [ ] **Names derived from titles collide**: two rules slug to the same filename, or differ
      only by case on macOS/Windows. Detect the collision (suffix with the UUID) and use
      `Path.samefile` for case-only renames.
- [ ] **A path has more than one name**: the folder a user opens can be under a link (macOS's temporary
      folder is). Compare resolved paths, name a file as the user named its root, and ask whether a
      link leads somewhere before calling it broken. CI's Rust tests run in a linked temporary folder.
- [ ] **State writes are atomic** (a temporary file beside it, then a rename: `write_durable` in
      `crates/opentide-cli/src/commands/deploy_state.rs`).
- [ ] **Paths from data stay inside the workspace** (no `..`, no absolute paths from YAML).

## Serialising data

- [ ] **Build structures and dump them** (`yaml.safe_dump`, `json.dumps`); never concatenate
      YAML from values. Titles with `:`, values like `yes`/`1.0`/`{{Column}}`, quotes and
      backslashes all break or silently change hand-built YAML.
- [ ] **Escape for the target language**: KQL string literals (`\` and `"`), Markdown table
      cells (`|` and newlines), shell arguments (pass lists to `subprocess`, never `shell=True`).
- [ ] **Generated CI YAML never interpolates `${{ github.event.* }}` into `run:`**; pass it
      through `env:`.

## Data shape and configuration

- [ ] **Optional means optional everywhere**: a field the model makes optional must not be
      read with `dict.pop(key)` / `data[key]`, and a YAML block whose keys are all commented
      out loads as `None` — guard `isinstance(block, dict)` before `.get`.
- [ ] **Per-tenant settings are resolved per tenant**, inside the tenant loop — never from
      `tenants[0]` in `__init__`.
- [ ] **Filters only narrow.** `--type`, `--file`, `--tenant` must restrict every step,
      including ledger/state-driven ones (retract, prune).
- [ ] **Validators check what they claim**: `UUID(s, version=4)` does not check the version;
      `x is str` is not `isinstance(x, str)`; `type(x) == dict` excludes ruamel's
      `CommentedMap`.
- [ ] **Recursive walks over YAML handle aliases** (a visited set), and `RecursionError` is
      reported as a parse error, not a crash.

## CI and deployment semantics

- [ ] **Diff bases**: on a PR, `GITHUB_SHA` / `BUILD_SOURCEVERSION` is the merge commit — diff
      from its first parent, not from the merge base. A push may land several commits — use
      the event's `before`, not `HEAD^1`.
- [ ] **Deploy and validate read the files on disk**; preview overlays (inflight shards) are
      for preview output only.
- [ ] **Concurrency groups never cancel pending production runs** — put `concurrency:` on the
      job that needs it, not the workflow.

## Long-lived processes

- [ ] **Caches have an invalidation story.** The MCP server lives for hours: tools that answer
      "is this valid now?" must not serve the index from start-up.

## Rust (crates/, bindings/python/, xtask/)

The workspace's lints catch most of these at compile time; review what they cannot see. The loop
and the lint policy: [`rust`](../rust/SKILL.md), [`crates/AGENTS.md`](../../../crates/AGENTS.md).

- [ ] **No panic on user input.** `unwrap`, `expect`, indexing (`v[i]`, `&s[a..b]`), `as` casts
      that narrow, and arithmetic that overflows on a file, an argument, an environment variable or
      a network answer. Return a diagnostic or a typed error. An `#[expect(clippy::expect_used)]`
      is right only where the value cannot fail (a catalog compiled in, a regex literal), and its
      `reason` says why.
- [ ] **Byte offsets land on char boundaries.** Slicing a `&str` at a byte offset taken from an
      LSP position, a column or a search panics inside a multi-byte character. Convert through
      `opentide_core` ([`rust-engine`](../rust-engine/SKILL.md)), and test with `é`, a CJK and a
      non-BMP character.
- [ ] **No `unsafe`**: the workspace forbids it and no crate holds any. A change that adds it
      (or a C dependency to the engine) fails review even if the crate's lints were changed to
      accept it.
- [ ] **Every suppression names its reason**: `#[expect(lint, reason = "...")]` on the narrowest
      item, rather than `#[allow]`, and never a crate-wide allow to quiet one site. Growing the
      workspace allow-list in `Cargo.toml` is a decision of its own, never part of a fix.
- [ ] **Dependencies point down the layer table.** `cargo xtask check-layers` passes. A new crate
      is placed in `xtask/layers.toml` in the same change, with its reason. Moving a crate between
      layers to get green is a design change, not a fix.
- [ ] **One value type per job (#1967).** `opentide_core::json::Json` for what opentide owns or
      writes; `serde_json::Value` only to read JSON someone else wrote, inside the code that parses
      it; `toml` types only where TOML text is read or written. A crate-local converter between
      `Json`, `serde_json::Value` and `toml` is a finding: conversions live in
      `opentide-core/src/json.rs` ([`crates/AGENTS.md`](../../../crates/AGENTS.md)).
- [ ] **Engines stay I/O-free.** No `std::fs`, environment or network in the engine crates'
      `src/`; the host passes text in (`scripts/engine/check-io-free.sh`).
- [ ] **`Cargo.lock` changes only with a dependency change.** CI builds with `--locked`.
- [ ] **No test was weakened to get green**: no new `#[ignore]`, no deleted test or loosened
      assertion, no `pytest.skip` / `xfail`, no retry.
- [ ] **For new or changed Rust logic, the tests would notice the code changing**: each function's
      exact result asserted, every arm and each side of a condition and boundary taken, every
      oracle or checker seen to fail, in the package that holds the code, test tooling included
      ([`mutants`](../mutants/SKILL.md) section 6 has the seven habits and why: #2872).
- [ ] **No equivalent mutant is left where the code can be simpler.** An `equivalent:` miss
      means the mutated guard, operator or arm does nothing: ask for the code without it (a
      guard a later `get` repeats, a clamp applied twice, an `i + 1` whose value does not matter)
      before accepting the verdict. A comment in the code explaining an equivalent mutant is a
      finding: it holds nothing, and the nightly files the mutant again when the line changes
      ([`mutants`](../mutants/SKILL.md) section 5, "Equivalent mutants"; #3315 → #3367).
- [ ] **A fuzz generator's choices are `choose!` or `dispatch!`**, each arm a `format!` or a call
      (a condition or a loop in a named function), and its file's census test still passes and
      sees each guard both ways, with its pinned digest unchanged unless the PR says the
      generator's output changed (a new digest in a refactor is a finding); a guarded arm only
      where no later arm but the last takes its draw ([`mutants`](../mutants/SKILL.md) section 6,
      habit 6). No shape test per arm.
- [ ] **A fuzz oracle names the bug it catches.** The targets and `oracles.rs` are not mutated
      (`.cargo/mutants.toml`), so the review is their check: each new check says what engine
      fault it fails on, and was seen failing once (on the fault it was written for, or by
      hand).
- [ ] **A `cfg` gate is whole.** Each item gated by `cfg(unix)`, `target_os` or `target_arch` has
      its callers gated alike (no `dead_code` on the other OS), a `harness = false` test target
      has a `main` on every platform, and a test that reads a file by bytes reads a file that is
      LF on Windows too (`.gitattributes`: every text file `eol=lf`, a file with a CR `-text`).
      `scripts/ci/cross-check.sh` lints the Windows and macOS targets from Linux (the rust skill,
      "Other OSes, from Linux"); behaviour that differs by OS is not seen there, so say how the
      change was checked on it, or what the nightly's Engine tests will see.
- [ ] **Errors keep their meaning.** A public error is a typed enum mapped to a stable code, or in
      an engine crate an `opentide_core::Diagnostic` with its code; `anyhow` stays in binaries. A
      diagnostic code is a constant in `opentide_core::codes`, never a second string at the call
      site.

## Formal verification (any Rust change)

Some code earns a proof rather than more tests: [`verus`](../verus/SKILL.md) says which, and how.

- [ ] **Is a changed function in scope for formal verification?** Apply the five rules in
      [`verus`](../verus/SKILL.md) section 1 to every new or changed function that computes an
      offset, a span, a bound, a count, an ordering, a routing decision or a round trip: an exact
      spec, a costly and quiet failure, an input space beyond tests, within Verus's reach, a stable
      spec. All five pass → the pull request proves it (once its module is verified), or links its
      proof issue under the Verus epic (#2587), or opens one. One fails → nothing to do; a reviewer
      who disagrees names the rule.
- [ ] **The scope gate is green.** `cargo xtask verify-scope` passes: a new crate is verified or has
      its `unverified` entry (the rule it fails, or the issue that plans its proofs), a new file in
      a verified crate holds a proof or a `//! Verus:` line, and `[modules] baseline` did not grow
      ([`verus`](../verus/SKILL.md) section 1).
- [ ] **A verified module stays verified.** `cargo xtask verify` is green; a changed `requires` or
      `ensures` is reviewed as an API change and called out in the PR body; no new `admit`,
      `assume`, `external_body` or `assume_specification` outside the trusted list in
      `docs/internal/proofs.md`.
- [ ] **A hand-rolled copy of a shared kernel is a finding.** A quote scan, an escape table, a
      masker, a char-boundary cut, a line splitter or a framer written beside the kernel in
      [`verus`](../verus/SKILL.md) section 1's table (or a comparison against a literal the kernel
      already decides) is replaced by the kernel, or the kernel is extended so every user gains.
      A writer moved onto a kernel uses its theorem through an agreement lemma; it does not
      re-prove it. Search for the pattern (`rg 'fn cut\('` — the CLI's `tui/text.rs` `cut` is a display helper, not a copy — and `rg 'fn quote_end'`) before you
      approve a new scanner.
- [ ] **A trusted edge supports a proved claim.** Delete each new `external_body`, re-verify, and
      see what fails; an edge that nothing rests on is removed. A one-way `ensures` ("only when
      ...") on a function about losing data lets one that drops every result verify: ask for the
      converse. An `ensures` that restates the body proves nothing: the spec comes from the
      documentation or the issue, and says so.
- [ ] **Write the contract before you trust the code.** Stating the property for every input is
      how fifteen bugs were found in code the tests passed (#2587): saturating arithmetic that
      stops saturating (#2594), a depth cap that bounds depth but not work (#2593), a memo or cap
      that drops the one reading that mattered (#2590), `from_str_radix` taking a sign (#2592).
      When the contract fails on today's code, it is a bug: fix it with its regression test first.

## Snapshots (the command line's behaviour)

Behaviour is held by unit and end-to-end tests. The Rust-owned snapshots hold the `--json`
contract, the files a command writes, exit codes and a small rendering set; the rules:
[`golden`](../golden/SKILL.md).

- [ ] **A behaviour change is deliberate and in a changelog fragment**, with a test at the level it is
      used. A change to the `--json` document, a written file, an exit code or the rendering set
      also has its snapshot diff (`crates/opentide-cli/tests/cli_snapshots/`) in the same pull
      request, each changed line following from the change.
- [ ] **No wording is pinned by a snapshot.** A new case runs in json mode; a text mode is added
      only for a behaviour no other test holds, with the reason. A message, help or explain-page
      edit that rewrites a lint, validate or generated-corpus snapshot is a defect of the case's
      view.
- [ ] **Snapshots are reviewed, never hand-edited**: `cargo insta review`, no `.snap.new`
      committed. A changed snapshot has a cause in the same pull request: a code change, a new or
      changed case in `cases.toml`, a fixture change, or a normalisation rule with its unit test.
- [ ] **The net is not loosened.** A normalisation rule hides only a value that differs between
      two runs of the same case or two hosts, and is code in
      `crates/opentide-cli/tests/common/normalise.rs` with a unit test; no widened rule; no
      skipped, deleted or `#[ignore]`d case.
- [ ] **No plan §3 invariant moves** in a port: the CLI contract, the command tree, diagnostic
      codes, cross-repository contracts, MCP, workspace formats, SDK import paths, platforms, the
      security posture. A change to one is a separate decision with its own changelog entry.
- [ ] **Secrets never reach a recording**: goldens, cassettes, compare reports and fixtures.

## Definition of done

1. A regression test that **fails without the fix** (prove it: stash the fix, run the test)
   and passes with it, next to the existing tests for that module. Mutation testing and fuzzing
   are the nightly's: a pull request runs neither ([`mutants`](../mutants/SKILL.md) section 6).
2. `scripts/ci-local.sh` green (`--full` before pushing anything that touches `src/` or tests).
   A Rust change also passes `cargo fmt --all --check`, `cargo xtask verusfmt --check`,
   `cargo clippy --workspace --all-targets -- -D warnings`, `cargo xtask check-layers`,
   `cargo nextest run --workspace` and `cargo test --workspace --doc` with the pinned toolchain
   ([`rust`](../rust/SKILL.md)).
3. No new `# noqa` / `# ty: ignore` without a reason on the same line; new and touched
   functions fully annotated.
4. User-visible behaviour change → a changelog fragment (`changelog.d/<issue>-<slug>.<category>.md`,
   the engine's in `crates/changelog.d/`), in the right part and the house style
   ([`release-notes`](../release-notes/SKILL.md): a bold lead naming the change or the symptom it
   fixes, then the effect, then the issue link). A diff that edits `## [Unreleased]` in
   `CHANGELOG.md` or `crates/CHANGELOG.md` instead is a finding: it conflicts with every other open
   PR.
5. CLI/MCP/SDK surface change → docs updated ([`docs-maintenance`](../docs-maintenance/SKILL.md)).
6. Mechanical refactors (formatting, renames, lint autofixes, string splitting) are verified
   behaviour-preserving with `uv run python scripts/ast_equivalence.py <base-rev>`: it lists the
   changed files whose AST differs from the base, ignoring imports and annotations. Review
   every file it prints.
7. A change the agent skills describe → a companion pull request on
   [opentidehq/skills](https://github.com/opentidehq/skills), linked from this one:
   a platform added, renamed or removed; a platform gaining or losing deploy, `--live`
   validation or `opentide query`; a platform's rule types, query languages or deploy
   behaviour changing; a CLI command, flag or MCP tool/resource that skills name renamed or
   removed. A new platform needs a platform skill and a `coverage.json` entry
   ([process](https://github.com/opentidehq/skills/blob/main/AGENTS.md#keeping-skills-in-step-with-opentide)).
8. A platform added, or a platform's block fields, deploy calls or query language changed → a
   companion pull request on [opentidehq/specifications](https://github.com/opentidehq/specifications),
   linked from this one: `specs/platforms/<id>-1.0.md`
   (and `specs/languages/<id>-1.0.md` for a new language), the fixtures and request goldens. Only
   a new platform or a new major revision of its block also takes a platform RFC, to its
   `platform-rfc` skill; a correction is a spec update with no RFC, even when it is breaking
   ([the test](https://github.com/opentidehq/specifications/blob/main/GOVERNANCE.md#when-a-change-needs-an-rfc)).
   The companion merges first: specs are canonical and opentide implements them. An RFC written in this
   repository's `docs/internal/` is a draft, not the spec; plan its move as a tracked issue, not
   as a "phase 0" inside another one. `cargo xtask spec-fields` fails while any platform of the
   registry has no spec with a row matching its model (`datadog` shipped in 1.2.0 without one,
   opentidehq/specifications#115).
   The spec and the change both hold **pull-request staging: create, adopt by marker, retire**
   ([#4229](https://github.com/opentidehq/opentide/issues/4229)): the platform deploys to a
   staging tenant from a pull or merge request (create, update, disable, delete) as from the
   production job. Where the vendor assigns the rule id, the spec's "Pull-request staging" section
   names the marker deploy writes and the listing call that finds it (so a rerun without the
   deployment shard adopts the rule rather than creating a second one), and the change sets the
   registry row's `adopts_by_marker` and writes the id to the pull request's inflight id record.
   On every platform, whoever assigns the id, the spec names the read that proves a staging copy
   is opentide's before `opentide deploy retire-staging` deletes it, and the change implements
   `Deployer::retire_staged` with `retires_staged()` true. The command line's tests run the
   deploy as a pull request (`GITHUB_ACTIONS=true GITHUB_EVENT_NAME=pull_request`, in
   `crates/opentide-cli/tests/deploy_adopt.rs` and `deploy_send.rs`) and the retire in
   `deploy_retire_staging_platforms.rs`, on recorded fixtures: create, rerun by id, rerun by
   marker, two matches, a failed lookup, and a retire of an owned copy, a foreign one and one
   already gone. A change that refuses a pull-request create (`deployment_state_unpersisted`) on
   a built-in platform or a name-keyed state, a platform that does not retire, an exception
   added to `xtask/tests/platform_docs.rs`'s staging checks (they have none now) without an
   issue, or a doc that tells users to give a platform no staging tenant, is a finding.

## Related

- [`python-typing`](../python-typing/SKILL.md), [`ruff`](../ruff/SKILL.md) — the static bar
- [`python-testing-patterns`](../python-testing-patterns/SKILL.md) — how to write the regression test
- [`steward`](../steward/SKILL.md) — driving a PR to green
- [`verus`](../verus/SKILL.md) — formal verification: scope, proofs in place, the verify job
