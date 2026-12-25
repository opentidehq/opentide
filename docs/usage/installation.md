---
title: Installation
description: Install opentide with pip, uv, npm, cargo or a downloaded binary, on Linux, macOS and Windows.
moved:
  the-analysis-engine-and-the-language-server: /docs/usage/installation/#alpine-and-other-systems-without-a-wheel
  platform-identifiers: /docs/usage/concepts/platforms/#capability-matrix
---

# Installation

One package holds everything: the CLI, the language server, the MCP server, the Python SDK and every platform. You choose your platforms later, in your repository.

You need Python 3.11 or later, unless you install from npm or a binary.

<Tabs items={['pip', 'uv', 'npm']}>

<Tab value="pip">

Use a virtual environment, so opentide stays apart from your other tools:

```bash
python -m venv .venv
source .venv/bin/activate
pip install opentide
```

On Windows, activate it with `.venv\Scripts\activate.ps1`.

</Tab>

<Tab value="uv">

As a tool you can run from any folder:

```bash
uv tool install opentide
```

</Tab>

<Tab value="npm">

```bash
npm install -g @opentide/opentide
```

This also installs the [TypeScript SDK](../sdk/typescript.md).

</Tab>

</Tabs>

Check that it works:

```bash
opentide --version
```

Then go to the [quickstart](./quickstart.md), or run `opentide doctor` in a repository you already have.

## Pin a version

In CI, install the version you tested. The latest release is **1.5.2** (24 December 2026); [Releases](./releases.md) lists them all.

```bash
pip install 'opentide==1.5.2'
```

Every release has the same version number on PyPI, npm and crates.io.

## Windows

Install from PyPI or npm. There is no standalone `.exe` and no PowerShell installer. The simplest way is uv, which puts `opentide` on your `PATH`:

```powershell
uv tool install opentide
opentide --version
```

Both x64 and Arm are supported.

<details>
<summary>Windows says that opentide is not found</summary>

The folder that holds the `opentide` launcher is not on your `PATH`. With uv, `uv tool update-shell` adds it. pip puts the launcher in the environment's `Scripts` folder, so activate the environment first.

See which launcher Windows finds:

```powershell
Get-Command opentide -All
```

opentide never creates an `opentide.bat`. If you see one, another tool made it: read it before you run it.

You can always run the package without the launcher:

```powershell
python -m opentide --help
```

</details>

## Binaries, crates and npm

<Tabs items={['Installer', 'cargo', 'npm']}>

<Tab value="Installer">

For macOS and for Linux with glibc. It installs `opentide` and `opentide-lsp` into `~/.local/bin`, or into `OPENTIDE_INSTALL_DIR` when you set it:

```bash
curl --proto '=https' --tlsv1.2 -sSfLO \
  https://github.com/opentidehq/opentide/releases/download/v1.5.2/opentide-installer.sh
sh opentide-installer.sh
```

The installer checks each binary against the release's `SHA256SUMS`.

</Tab>

<Tab value="cargo">

```bash
cargo install opentide --features cli --locked
```

The language server alone is `cargo install opentide-lsp --locked`. The same `opentide` crate is the [Rust SDK](../sdk/rust.md).

</Tab>

<Tab value="npm">

Run opentide without installing it:

```bash
npx @opentide/opentide --version
```

</Tab>

</Tabs>

<details>
<summary>Verify a downloaded binary yourself</summary>

```bash
BASE=https://github.com/opentidehq/opentide/releases/download/v1.5.2
curl -sSfLO "$BASE/SHA256SUMS"
curl -sSfLO "$BASE/opentide-v1.5.2-x86_64-unknown-linux-gnu"
sha256sum --check --ignore-missing SHA256SUMS
gh attestation verify opentide-v1.5.2-x86_64-unknown-linux-gnu -R opentidehq/opentide
```

`sha256sum` names each file that matches. `gh attestation verify` checks that opentide's release workflow built the file. It exits `0` when that is true, and prints nothing outside a terminal.

</details>

## Alpine and other systems without a wheel

PyPI has ready-made wheels for Linux with glibc (x86_64 and arm64), macOS (Intel and Apple silicon) and Windows (x64 and Arm). On musl Linux such as Alpine, and on free-threaded Python (`python3.14t`), pip compiles opentide. That takes several minutes and needs a Rust toolchain and a C compiler:

```bash
apk add build-base curl
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
. "$HOME/.cargo/env"
pip install opentide
```

## Run opentide from another folder

opentide looks for your repository from the current folder upwards. To run it from elsewhere, set `OPENTIDE_REPO_ROOT`:

```bash
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate
```

## Related

- [Quickstart](./quickstart.md)
- [Set up your repository](./repository-setup.md)
- [Set up your editor](../cli/lsp.md)
