---
name: docs-maintenance
description: >-
  Maintain opentide documentation in docs/ — Fumadocs structure, frontmatter,
  meta.json navigation, and keeping CLI/MCP/SDK pages in sync with code.
---

# opentide documentation maintenance

Use this skill when adding features, changing CLI/MCP/SDK surface area, or authoring pages under `docs/`.

## Doc structure (four tabs)

| Tab | Path | Update when |
|-----|------|-------------|
| Usage | `docs/usage/` | Setup flows, workflows, concepts, migration |
| CLI | `docs/cli/` | Commands, flags, behaviour (the Rust command line) |
| MCP | `docs/mcp/` | Tools, resources, config templates |
| SDK | `docs/sdk/` | Public Python API: Workspace, models, plugins, query checks |

Internal maintainer docs: `docs/internal/` (excluded from public site root).

Authoring conventions: [`docs/README.md`](../../../docs/README.md).

## Page template

Every new page:

```markdown
---
title: Human title
description: One sentence for cards and search
---

# Human title

First paragraph explains purpose in plain language.
```

Optional Fumadocs fields: `icon`, `full`.

## Navigation

Add the page slug to the folder's `meta.json` `pages` array. Root tabs use `"root": true`.

```json
{
  "pages": ["index", "---Section---", "new-page"]
}
```

## Code change checklist

When modifying source, update docs in the **same PR**:

| Source file | Doc target |
|-------------|------------|
| `crates/opentide-cli/src/tree.rs`, `crates/opentide-cli/src/commands/*.rs` | `docs/cli/*.md` |
| `crates/opentide-cli/src/commands/setup/` | `docs/cli/setup.md`, `docs/usage/repository-setup.md` |
| `crates/opentide-cli/data/mcp/manifest.json`, `crates/opentide-cli/src/mcp/` | `docs/mcp/tools.md`, `docs/mcp/resources.md` |
| `src/opentide/models/`, the Python classes in `crates/opentide-schema/src/objects/` | `docs/sdk/models.md` |
| `src/opentide/plugins.py`, `bindings/python/src/plugins.rs` | `docs/sdk/platforms.md` |
| `src/opentide/analysis.py` | `docs/sdk/validation.md` |
| `src/opentide/sdk.py`, `bindings/python/src/sdk.rs` | `docs/sdk/workspace.md` (its snippets run in `tests/test_docs/test_sdk_snippets.py`) |
| `src/opentide/__init__.py` | `docs/sdk/index.md` |
| `crates/opentide-connectors/` (platforms) | `docs/usage/concepts/platforms.md` (capability matrix only) |
| `crates/opentide-schema/src/objects/platform/` | Do not restate keys under `docs/`. Change `specs/platforms/` in [opentidehq/specifications](https://github.com/opentidehq/specifications) first. Usage and SDK pages only link there. |
| `src/opentide/data/setup/skills/` | `docs/usage/workflows/agentic-setup.md` |

## Verify CLI accuracy

Extract live help when documenting flags:

```bash
uv run opentide --help
uv run opentide <command> --help
```

Do not document flags that do not exist (e.g. legacy `--scope` on `document` — use subcommands).

## Validation

```bash
scripts/validate-docs.sh
```

Fixes: missing frontmatter, broken internal links, orphan pages not listed in meta.json.

### Golden command runner

`scripts/validate-docs.sh` is structural. Command accuracy is enforced by
`tests/test_docs/test_docs_commands_golden.py`, which reads every `opentide …`
invocation out of the `bash` / `sh` / `shell` / `console` fences in `docs/`:

```bash
uv run pytest tests/test_docs/test_docs_commands_golden.py -q
```

| Gate | What fails |
|------|------------|
| Resolution | A documented subcommand, flag, or positional count the command tree (`opentide --json commands`) does not have |
| Execution | A read-only sample (`validate`, `lint`, `info`, `generate`, `explain`, `commands`) that raises or does not emit one JSON envelope |
| Output samples | A `text`/`json` fence tagged `output-of="opentide …"` whose lines the command no longer prints, or whose `exit=N` the command or its section contradicts |
| Unchecked samples | A `text`/`json`/unlabelled fence under `docs/cli/` or `docs/usage/` that reads like CLI output (`"ok"`/`"status"` keys, or a line starting `OK `, `SKIPPED `, `WARNING `, `DEPRECATED `, `FATAL`, `== … ==`) with neither `output-of=` nor `illustrative` |

Failures name the page and line, so fix the page — or the CLI — rather than
loosening the test. Extraction lives in `tests/docs_commands.py`; add a page
and it is picked up automatically.

Writing a sample means committing to it. Capture real output from a scaffolded
repo and tag the fence with the command that printed it, e.g.
`` ```text output-of="opentide deploy metadata --platform splunk" exit=2 ``.
The command must also appear in a shell fence on the page; see
[`docs/README.md`](../../../docs/README.md#output-samples) for the matching rules.
A failure the finished tutorial cannot produce names the repository edit it
needs, e.g. `state=dangling-reference`; the edits are `REPO_STATES` in the
golden test — add one there rather than leave the sample unchecked.

Write samples as plain text, the `--no-color` view: the website colours CLI output fences itself (`lib/mdx/cli-output.mjs` in opentidehq/website), so never paste ANSI codes. When the CLI's styles change (`crates/opentide-cli/src/render/`), update that file too. A command goes in a `bash` fence and a query in its language's (`kql`, `datadog`, …), never in `text`.

Tagging is not optional for CLI output: an untagged fence that reads like CLI
output fails the unchecked-samples gate. Mark a fence `illustrative` only when
no command in the golden repository can print it, and say so in the prose. MCP
pages (`docs/mcp/`) are exempt.

## Platform capability rule

All fourteen platforms deploy; eleven validate queries on a tenant (`--live`), all fourteen offline, and
twelve run `opentide query`. CrowdStrike, Sysdig and Bitdefender are **`supported: false`**
for `--live`, and so is a HarfangLab run of YARA rules alone. The matrix, from the registry
(`crates/opentide-schema/src/platforms.rs`), is in the root [`AGENTS.md`](../../../AGENTS.md#platforms):
document it the same way in Usage, CLI, MCP and SDK pages, and check a claim against the registry
before writing it (`opentide info --json` prints only `can_deploy`, `can_validate` and `can_query`).
`xtask/tests/platform_docs.rs` holds the tables of `AGENTS.md`, `docs/cli/new.md`,
`docs/cli/validate.md`, `docs/cli/query.md`, `docs/cli/setup.md`, `docs/usage/installation.md` and
`docs/usage/concepts/platforms.md` to the registry, and every list of the platforms that "keep vendor
ids (…)" in `AGENTS.md` and `docs/` to `state_platforms()`: name them by product, in parentheses
after that phrase, or say "the platforms that keep vendor ids" without a list.

## Cross-linking

- Usage → CLI/MCP/SDK for "technical reference"
- CLI/MCP/SDK → Usage for "getting started"
- Relative paths only; no hardcoded `github.com/.../blob/` for in-repo pages

## Fumadocs site repo

**Build and deploy:** [opentidehq/website](https://github.com/opentidehq/website). This repo ships content under `docs/` only.

After CLI/Usage changes, the website still needs `pnpm sync:content` so `content/docs/` picks up new pages (`lint`, `migrate`) and nav. Landing hero copy in `components/landing/hero-terminal.tsx` is independent of this tree — keep it aligned with the first-user sequence (`setup` → `generate` → `validate` → `deploy --dry-run`).

Notes: [`docs/fumadocs/`](../../../docs/fumadocs/).
