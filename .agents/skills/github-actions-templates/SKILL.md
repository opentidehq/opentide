---
name: github-actions-templates
description: Create production-ready GitHub Actions workflows for automated testing, building, and deploying applications. Use when setting up CI/CD with GitHub Actions, automating development workflows, or creating reusable workflow templates.
---

# GitHub Actions Templates

## opentide conventions

This repository's workflows follow these rules:

- **Pin every action by full commit SHA** with a `# vX.Y.Z` comment. Dependabot's
  `github-actions` ecosystem updates both in one grouped PR per week.
- **Least privilege:** workflow-level `permissions: contents: read`; widen per job only.
- **No untrusted interpolation into `run:`.** Pass `${{ github.event.* }}`, branch names and
  PR titles through `env:` and quote them in the script.
- **Concurrency:** `ci.yml` cancels stale runs of the same ref. Never put a `concurrency`
  group on a workflow whose pending runs deploy — scope it to the job that needs it.
- **uv everywhere:** `astral-sh/setup-uv` with cache, then `uv sync --group dev`; run tools
  with `uv run`.
- **Every job feeds `PR gate`**, the one required check: the gate needs every job of
  `ci.yml` but `throughput` and fails unless each needed one passed, a skipped one counting as passed (`tests/test_ci/test_workflows.py`, with pinned
  actions, least privilege and concurrency). The tiers and the jobs: [`.github/AGENTS.md`](../../../.github/AGENTS.md).
- **CodeQL action stays on v4** (see [`codeql`](../codeql/SKILL.md)).
- Workflows opentide *generates* for client repos (`opentide setup ci`) are minijinja
  templates in `crates/opentide-compile/src/ci/templates/`, rendered by `ci/mod.rs`, tested by
  `crates/opentide-compile/tests/setup_ci.rs` against the cases in `crates/opentide-compile/tests/ci/` and, for
  GitLab, linted by `tests/test_ci/test_gitlab_pipeline_lint.py`; change them there, not by
  hand in a client repo.
