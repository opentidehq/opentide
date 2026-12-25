---
title: Moving from the language-server distribution
description: Switch your editor from the old opentidehq/language-server releases to the server that opentide ships.
---

# Moving from the language-server distribution

The language server used to have its own repository, opentidehq/language-server, with versions up to 0.12.0. opentide ships it now, at opentide's version. Use this page if your editor still runs the old one.

It is the same server, with the same languages, language ids, diagnostics, settings and custom requests.

## Pick how you run it

| You run | Editor command | Choose it when |
|---------|----------------|----------------|
| `opentide lsp start` | `opentide lsp start` | opentide is installed. The editor and `validate` then share one version |
| `opentide-lsp` on its own | `opentide-lsp --stdio` | You do not want Python |

### Install it

- **`opentide lsp start`:** `pip install opentide`. The server is compiled into the package.
- **`opentide-lsp`:** from an opentide [GitHub Release](https://github.com/opentidehq/opentide/releases), take `opentide-lsp-vX.Y.Z-<target>`. Or run `opentide-installer.sh` from it, which installs `opentide` too.
- **With Cargo:** `cargo binstall opentide-lsp` or `cargo install opentide-lsp`.

The `opentide-lsp` binary ships for Linux and macOS, not Windows. On Windows, use `opentide lsp start`.

There is no musl build. On Alpine, run `cargo install opentide-lsp`, or install opentide from source ([Installation](../installation.md#the-analysis-engine-and-the-language-server)).

## Update your editor

<Steps>

<Step>

### Replace the binary

Delete the `opentide-lsp` you downloaded from the old repository, then install one of the above. Running `cargo install opentide-lsp` again fetches opentide's, since the crate keeps its name.

</Step>

<Step>

### Check the command

`opentide-lsp --stdio` keeps working. To run through opentide, use `opentide lsp start`. See [configuring an editor](../../cli/lsp.md#configuring-an-editor) for Neovim and Helix.

</Step>

<Step>

### Update samples and grammars

The Helix, Neovim and Zed samples are in opentide's [`editors/`](https://github.com/opentidehq/opentide/tree/development/editors) folder.

If your editor copies the TextMate grammars or the Monaco and Helix maps, take `highlights-vX.Y.Z.zip` from opentide's release. The browser build is `opentide-wasm-web-vX.Y.Z.zip`. The names are unchanged.

</Step>

<Step>

### Update version checks

The server now reports opentide's version (1.0.0 or later), not 0.12.0 or earlier. This affects `--version`, `serverInfo.version` and `capabilities.experimental.opentide.engine`.

Under `opentide lsp start`, `capabilities.experimental.opentide.host` names opentide. From `opentide-lsp` alone it is `null` ([server identity](../../cli/lsp.md#server-identity)).

</Step>

</Steps>

In VS Code, the opentide extension (`opentide.opentide-vscode`) includes the server. You have nothing to change.

## What the server reads now

- **Catalogs:** the server builds field catalogs and configuration schemas from its models and your configuration. A committed `.opentide/lsp/catalogs/generated/` is no longer read.
- **Configuration files:** `opentide-lsp` alone now checks `.opentide/configurations/**/*.toml` too, with hover and completion ([configuration files](../../cli/lsp.md#configuration-files)).
- **Object findings:** they are those of `opentide validate`, plus some of `lint`'s file name and metadata findings.

If a setting or suppression list names an old code, rename it:

| Old codes | New codes |
|-----------|-----------|
| `filename_slug`, `filename_pattern` | `filename_mismatch` |
| `missing_author`, `missing_organisation` | `metadata_recommended` |

## Verify a download

Check an `opentide-lsp` binary against the release's `SHA256SUMS`. Check its build provenance with `--repo opentidehq/opentide`, as [the crate's page](https://github.com/opentidehq/opentide/tree/development/crates/opentide-lsp#releases) shows.

An old release (0.12.0 or earlier) still verifies with `--repo opentidehq/language-server`.

## Related

- [`opentide lsp`](../../cli/lsp.md)
- [Installation](../installation.md)
- [Report a language server issue](https://github.com/opentidehq/opentide/issues)
