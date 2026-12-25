[![opentide: Detection at machine speed. People above the loop.](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/opentide.svg)](https://opentide.org)

# opentide

**Spec-driven development for agentic detection engineering.** Your coding agent writes and checks the rules, you approve the merge, and your pipeline deploys them.

[Quickstart](https://opentide.org/docs/usage/quickstart/) · [Docs](https://opentide.org/docs/usage/) · [Specifications](https://opentide.org/docs/specifications/) · [Blog](https://opentide.org/blog/) · [Changelog](https://opentide.org/changelog/)

[![PyPI](https://img.shields.io/pypi/v/opentide?label=pypi&style=flat-square&color=001489&labelColor=0a0a0b)](https://pypi.org/project/opentide/)
[![npm](https://img.shields.io/npm/v/%40opentide%2Fopentide?label=npm&style=flat-square&color=001489&labelColor=0a0a0b)](https://www.npmjs.com/package/@opentide/opentide)
[![crates.io](https://img.shields.io/crates/v/opentide?label=crates.io&style=flat-square&color=001489&labelColor=0a0a0b)](https://crates.io/crates/opentide)
[![CI](https://img.shields.io/github/actions/workflow/status/opentidehq/opentide/ci.yml?branch=development&style=flat-square&label=ci&labelColor=0a0a0b)](https://github.com/opentidehq/opentide/actions/workflows/ci.yml)
[![Licence: EUPL-1.2](https://img.shields.io/badge/licence-EUPL--1.2-001489?style=flat-square&color=001489&labelColor=0a0a0b)](https://github.com/opentidehq/opentide/blob/development/LICENSE)

## Find the mistake before the platform does

opentide reads the query languages themselves. A mistake shows up on your machine, at its line, before anything reaches a tenant.

![opentide validate --strict finds a type error in a KQL query, at its line and column. Once the rule is fixed, the same command passes.](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/terminal.svg)

## Get started

```bash
pip install opentide==1.5.2
opentide setup          # a detection repository: your platforms, CI, editor and agent
opentide validate       # check every object and every query, offline
```

No SIEM account is needed to try it: the [quickstart](https://opentide.org/docs/usage/quickstart/) takes five minutes. The same release is on [npm](https://www.npmjs.com/package/@opentide/opentide) (`npm install @opentide/opentide`) and [crates.io](https://crates.io/crates/opentide) (`cargo install opentide --features cli`).

**With a coding agent**, paste this:

```text
Read https://opentide.org/llms.txt and install opentide with `pip install opentide`.
Set this repository up with `opentide setup`, then draft a detection for a stolen CI key.
Run `opentide --json validate --strict` until it passes. Show me the plan from
`opentide deploy --dry-run`. Do not deploy.
```

## Start from the threat

A detection is three kinds of YAML file in your repository. Each one names the one it answers to, so you can always say why a rule exists, and which threats have none.

![Three files. The threat Poisoned npm package in CI, the objective Stolen CI key in use, which names the threat, and the rule CI key used outside CI, which names the objective and holds a query for Sentinel and one for Splunk.](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/chain.svg)

What each field means is public, in the [specifications](https://opentide.org/docs/specifications/). The [tutorial](https://opentide.org/docs/usage/tutorial/) writes this chain step by step.

## One rule file, every platform you run

A rule has a block for each platform, with that platform's own fields and its own query language.

[![Microsoft Sentinel](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/sentinel.svg)](https://opentide.org/docs/usage/platforms/sentinel/)
[![Microsoft Defender](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/microsoft-defender.svg)](https://opentide.org/docs/usage/platforms/microsoft-defender/)
[![Splunk](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/splunk.svg)](https://opentide.org/docs/usage/platforms/splunk/)
[![Elastic Security](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/elastic.svg)](https://opentide.org/docs/usage/platforms/elastic/)
[![CrowdStrike Falcon](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/crowdstrike.svg)](https://opentide.org/docs/usage/platforms/crowdstrike/)
[![SentinelOne](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/sentinel-one.svg)](https://opentide.org/docs/usage/platforms/sentinel-one/)
[![Google SecOps](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/google-secops.svg)](https://opentide.org/docs/usage/platforms/google-secops/)
[![Datadog Cloud SIEM](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/datadog.svg)](https://opentide.org/docs/usage/platforms/datadog/)
[![Sysdig Secure](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/sysdig.svg)](https://opentide.org/docs/usage/platforms/sysdig/)
[![Carbon Black Cloud](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/carbon-black-cloud.svg)](https://opentide.org/docs/usage/platforms/carbon-black-cloud/)
[![HarfangLab](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/harfanglab.svg)](https://opentide.org/docs/usage/platforms/harfanglab/)
[![Graylog](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/graylog.svg)](https://opentide.org/docs/usage/platforms/graylog/)
[![Exabeam](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/exabeam.svg)](https://opentide.org/docs/usage/platforms/exabeam/)
[![Bitdefender GravityZone](https://raw.githubusercontent.com/opentidehq/.github/main/assets/readme/platforms/bitdefender.svg)](https://opentide.org/docs/usage/platforms/bitdefender/)

What opentide does on each one, from offline checks to backtests, is in [Platforms](https://opentide.org/docs/usage/concepts/platforms/).

## From a draft to production

| Step | Command | What it does |
| --- | --- | --- |
| Write | [`opentide new`](https://opentide.org/docs/cli/new/) | Starts a threat, an objective or a rule from its template |
| Check | [`opentide validate`](https://opentide.org/docs/cli/validate/) | Checks objects and queries offline, or on your tenant with `validate query --live` |
| Measure | [`opentide backtest`](https://opentide.org/docs/cli/backtest/) | Counts the alerts a rule would raise over a past window, against its budget |
| Ship | [`opentide deploy`](https://opentide.org/docs/cli/deploy/) | Shows the plan with `--dry-run`, then deploys and reads each rule back |
| Watch | [`opentide drift`](https://opentide.org/docs/cli/drift/) | Reports the rules someone changed in a console |

`opentide setup ci` writes the pipeline that runs these on GitHub, GitLab or Azure DevOps. Today one step waits for a person, the merge. We are building towards people who set the limits and see only the exceptions: [Where people stand](https://opentide.org/docs/usage/why-opentide/#where-people-stand).

## Use it from

| | |
| --- | --- |
| **A terminal or CI** | [The CLI](https://opentide.org/docs/cli/), with `--json` on every command |
| **A coding agent** | [The MCP server](https://opentide.org/docs/mcp/) and the [skills](https://github.com/opentidehq/skills) |
| **An editor** | [The VS Code extension](https://github.com/opentidehq/vscode-extension), or any editor that speaks the language server protocol |
| **Code** | [The SDKs](https://opentide.org/docs/sdk/) for Python, TypeScript and Rust |

## The opentide project

| Repository | What it is |
| --- | --- |
| [specifications](https://github.com/opentidehq/specifications) | What a threat, an objective, a rule and each platform's block mean |
| [library](https://github.com/opentidehq/library) | Threats, objectives and rules anyone can reuse |
| [explorer](https://github.com/opentidehq/explorer) | An app to read a detection library and see its gaps |
| [vscode-extension](https://github.com/opentidehq/vscode-extension) | The workbench for VS Code, Cursor and other editors |
| [skills](https://github.com/opentidehq/skills) | What a coding agent should know before it writes a detection |
| [website](https://github.com/opentidehq/website) | [opentide.org](https://opentide.org): the docs, the blog and the changelog |

## Contributing

[CONTRIBUTING.md](https://github.com/opentidehq/opentide/blob/development/CONTRIBUTING.md) goes from a fresh clone to a pull request, and [AGENTS.md](https://github.com/opentidehq/opentide/blob/development/AGENTS.md) is the map of the repository, for people and agents. The trunk is `development`. Each release is in the [changelog](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md).

## Licence

[EUPL-1.2](https://github.com/opentidehq/opentide/blob/development/LICENSE). Platform names and marks belong to their owners.
