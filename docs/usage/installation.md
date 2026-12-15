---
title: Installation
description: Install opentide from PyPI — one package, CLI, MCP, and all platforms.
---

<Callout type="info">
One install gets the CLI, the MCP server (`opentide mcp start`), all fourteen platform adapters, validate, generate, and deploy. Enable platforms in your repo with `opentide setup platforms` — not at pip install time.
</Callout>

## Requirements

- Python **3.11–3.15**
- A detection content repository (or use `opentide setup repo` to scaffold one)
- Platform credentials when deploying or running live queries — configured under `.opentide/configurations/`, see [Configuration → credentials](./configuration.md#credentials)

## Recommended: an isolated environment

Install opentide into a virtual environment so its dependencies never collide with other tools:

<Tabs items={['venv + pip', 'uv']}>

<Tab value="venv + pip">

```bash
python -m venv .venv
source .venv/bin/activate        # Windows: .venv\Scripts\activate.ps1
```

</Tab>

<Tab value="uv">

```bash
uv venv
```

</Tab>

</Tabs>

## PyPI install

The latest release is **1.3.1** (12 December 2026), which `pip install opentide` installs. The first public release was **0.1.0** (9 September 2026). Notes: [Releases](./releases.md).

<Tabs items={['venv + pip', 'uv']}>

<Tab value="venv + pip">

```bash
pip install opentide              # latest on PyPI
# python -m pip install opentide  # in constrained environments
pip install 'opentide==1.3.1'      # pin the current release
```

</Tab>

<Tab value="uv">

```bash
uv pip install opentide              # latest on PyPI
uv pip install 'opentide==1.3.1'     # pin the current release
```

</Tab>

</Tabs>

That installs all of opentide: the `opentide` CLI, validation, generation, deploy adapters, the MCP server, the language server and its query analysis engine, and all fourteen platforms. `pip install opentide` is the only install: the package has no Python dependencies, and its one extra, `plugins` (pydantic), is for writing a [platform plugin](../sdk/platforms.md). You do **not** pick Sentinel or Splunk at install time — enable platforms in your repo with `opentide setup platforms` (writes `.opentide/configurations/platforms/*.toml`).

### Binaries, crates and npm

Each release publishes the same version everywhere: PyPI, crates.io, npm and a GitHub Release with binaries. `uv tool install opentide` and `pipx install opentide` install the command line as a tool.

**crates.io**

```bash
cargo install opentide --features cli --locked      # the opentide binary
cargo install opentide-lsp --locked                 # the language server alone
```

The same crate is the [Rust SDK](../sdk/rust.md): `cargo add opentide`.

**npm**

```bash
npm install @opentide/opentide        # the TypeScript SDK and the opentide command
npx @opentide/opentide --version
```

See the [TypeScript SDK](../sdk/typescript.md). A release candidate publishes under the dist-tag `next`, never `latest`.

**GitHub Release binaries**

The `v1.3.1` [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.3.1) carries the `opentide` and `opentide-lsp` binaries for glibc Linux and macOS, and an installer that installs both. There are no Windows binaries: on Windows, install from PyPI or npm, as [Windows](#windows) describes.

```bash
curl --proto '=https' --tlsv1.2 -sSfLO \
  https://github.com/opentidehq/opentide/releases/download/v1.3.1/opentide-installer.sh
sh opentide-installer.sh                 # into ~/.local/bin; OPENTIDE_INSTALL_DIR changes it
opentide --version                       # opentide 1.3.1
opentide-lsp --version                   # opentide-lsp 1.3.1
```

The installer checks each binary against the release's `SHA256SUMS` before it installs it. To check what you downloaded yourself, and where it was built:

```bash
BASE=https://github.com/opentidehq/opentide/releases/download/v1.3.1
curl -sSfLO "$BASE/SHA256SUMS"
curl -sSfLO "$BASE/opentide-v1.3.1-x86_64-unknown-linux-gnu"
sha256sum --check --ignore-missing SHA256SUMS
gh attestation verify opentide-v1.3.1-x86_64-unknown-linux-gnu -R opentidehq/opentide
```

`sha256sum --check` names each file that matches. `gh attestation verify` checks the file's build provenance, an attestation signed by the release workflow (`publish.yml` of opentidehq/opentide); it exits 0 when the file is genuine and prints nothing on a non-terminal, so check the exit status (add `--format json` to see the workflow). There are no musl binaries: on Alpine, install from the sdist or `cargo install`, as [below](#the-analysis-engine-and-the-language-server) describes.

### MCP server

For agent/MCP hosts, remember the path to this environment's `opentide` binary — you point the host at `opentide mcp start` in [MCP configuration](../mcp/configuration.md).

The base install above already ships the MCP server. There is no extra step:

```bash
opentide mcp start        # the server is compiled into opentide
```

An older command such as `pip install 'opentide[mcp]'` still installs opentide: pip and uv warn that the extra does not exist and install the package anyway. Drop the brackets when you next touch it. See [MCP installation](../mcp/installation.md).

### The analysis engine and the language server

The offline query checks (`opentide validate`, `opentide validate query`, `opentide lint`), the language server (`opentide lsp start`) and MCP `validate_query` run a compiled engine, which is part of the opentide package: `pip install opentide` installs it, with nothing else to install. There is no `opentide[lsp]` extra and no separate `opentide-lsp` to install.

opentide has a wheel for CPython 3.11 and later on Linux (x86_64 and arm64, glibc), macOS (Intel and Apple silicon) and Windows (x64 and Arm), with the engine compiled in. There is no wheel for musl Linux (Alpine), by decision. On musl, on any other platform, or on a free-threaded interpreter (`python3.14t`), pip builds opentide from its sdist, which compiles the engine and needs a Rust toolchain ([rustup.rs](https://rustup.rs)) and a C compiler. On Alpine:

```bash
apk add build-base curl
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
. "$HOME/.cargo/env"
pip install opentide
```

The build takes several minutes. `opentide doctor` reports it (`analysis_engine`); see [`opentide lsp`](../cli/lsp.md) to set up an editor.

### Windows

On Windows, install opentide from PyPI or npm. There is no standalone `opentide.exe` or `opentide-lsp.exe` to download and no PowerShell installer, so that no unsigned executable is downloaded on its own. The recommended install is a uv tool, which puts `opentide` on `PATH` in an environment of its own:

```powershell
uv tool install opentide                 # or: uv tool install 'opentide==1.3.1'
opentide --version
```

`pipx install opentide`, `pip install opentide` in a virtual environment, or `npm i -g @opentide/opentide` (the npm package) give you the same `opentide` command: a launcher that uv, pip or pipx writes, or Node.js. Each ships wheels or native packages for Windows x64 and Arm, with the engine compiled in.

**The language server** on Windows is the command line's: point Neovim, Helix, Zed or any other LSP client at `opentide lsp start` (stdio) where it would run `opentide-lsp` ([`opentide lsp`](../cli/lsp.md)). The VS Code extension runs its own WebAssembly build and needs nothing installed.

On Windows on Arm, `pip install opentide` installs opentide's own Arm wheel and nothing else: the package has no Python dependencies. Only the `plugins` extra adds one, pydantic, whose pydantic-core publishes Windows on Arm wheels from CPython 3.11, the oldest Python opentide supports.

If `opentide` is not found, the launcher's directory is not on `PATH` (`uv tool update-shell` adds uv's; pip puts it in the active environment's `Scripts` directory):

1. Find the path of the `opentide` launcher:

```powershell
Get-Command opentide -All
where.exe opentide
```

opentide does not ship or generate `opentide.bat`. Inspect any bat wrapper reported by these commands before using it; it may have been created by local tooling or an agent.

2. Check that its directory is on `PATH`:

```powershell
Get-ChildItem Env:PATH    # via the Env: drive
```

3. Run it:

```powershell
opentide --help
```

In a constrained environment you may define a PowerShell function instead:

```powershell
function opentide { python -m opentide @args }
opentide --help
```

## Environment variables

| Variable | Purpose |
|----------|---------|
| `OPENTIDE_REPO_ROOT` | Root of the detection content repository (objects, configurations). See [Repository setup](./repository-setup.md) |
| `OPENTIDE_DATA_ROOT` | Changes only `--technique` shell completion: the vocabularies and default configurations the commands read are compiled into opentide |
| `DEBUG` | Enable debug logging when set |

## Verify installation

```bash
export OPENTIDE_REPO_ROOT=/path/to/detection-repo     # see Repository setup for other ways
opentide --version         # opentide <version>
opentide validate          # should return OK
opentide generate
opentide --json info
opentide info         # concise tabular view
```

Expected: package version, rule/threat/objective counts, and per-platform capability flags.

### Vendor SDKs

None: each platform's connector, compiled into opentide's Rust core, speaks its vendor's REST API itself, so live deploy, `opentide validate query --live`, `opentide query` and the importers work for every platform on a stock install, including in the pipelines `opentide setup ci` generates. Sentinel deploys through the ARM `alertRules` REST API.

`deploy --dry-run` compiles each rule into the exact request a live deploy sends. A bare `opentide validate query` checks the queries offline with the analysis engine; `generate`, `validate`, offline query checks and dry-run deploy need no credentials.

Releases up to 0.28.0 installed the vendors' Python SDKs (`azure-identity`, `azure-monitor-query`, `splunk-sdk`, `carbon-black-cloud-sdk` with `boto3`, `pymisp`, `google-auth`) for the Python implementation; opentide no longer depends on them. Releases up to 0.15.0 shipped them as extras (`opentide[sentinel]`, `opentide[splunk]`, `opentide[carbon-black]`); an install command that still names one installs opentide with a warning about the unknown extra.

### Platform identifiers

These `--platform` values are built into the package:

| `--platform` | Product | Backtest |
|--------------|---------|----------|
| `sentinel` | Microsoft Sentinel | no (target: replayed) |
| `microsoft_defender` | Microsoft Defender | no (target: replayed) |
| `elastic` | Elastic Security | no (target: native) |
| `splunk` | Splunk Enterprise Security | no (target: replayed) |
| `sentinel_one` | SentinelOne | no (target: estimated) |
| `carbon_black_cloud` | Carbon Black Cloud | no (target: estimated) |
| `crowdstrike` | CrowdStrike Falcon | no (target: replayed) |
| `harfanglab` | HarfangLab | no |
| `sysdig` | Sysdig Secure (Falco) | no |
| `bitdefender` | Bitdefender GravityZone | no |
| `graylog` | Graylog | no (target: replayed) |
| `exabeam` | Exabeam New-Scale SIEM | no (target: replayed) |
| `google_secops` | Google Security Operations (YARA-L 2.0) | no (target: native) |
| `datadog` | Datadog Cloud SIEM (Datadog search syntax) | no (target: estimated) |

See [Platforms](./concepts/platforms.md) for deploy vs query-validation capabilities. `pending` in the Backtest column is the fidelity the platform's [backtest](../cli/backtest.md) targets; no platform has shipped one yet, and `opentide backtest` stays hidden until one has.

## Contributing to opentide

To work on the [opentide](https://github.com/opentidehq/opentide) package itself:

```bash
git clone https://github.com/opentidehq/opentide.git
cd opentide
uv sync --group dev
uv run pre-commit install --install-hooks
```

## Normative reference

Workspace layout and configuration files are defined in the [Specifications](/docs/specifications/specs/workspace/) and [Configuration](/docs/specifications/specs/configuration/) specs.

## Next steps

- [Quickstart](./quickstart.md)
- [Repository setup](./repository-setup.md)
- [Platforms](./concepts/platforms.md)
