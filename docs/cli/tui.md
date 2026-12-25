---
title: opentide tui
description: Browse your objects, their findings and your ATT&CK coverage in the terminal.
---

# opentide tui

A terminal UI for your detection repository. It shows what `validate`, `generate` and `deploy --dry-run` would print, next to your objects.

```bash
opentide tui
opentide --repo path/to/detections tui
```

## The tabs

| Tab | Key | What it shows |
|-----|-----|---------------|
| Catalogue | `1` | Threats → objectives → rules, with counts. The right pane shows the [selected object](#read-an-object) |
| Coverage | `2` | One row per [ATT&CK technique](#coverage), with the rules that detect it |
| Results | `3` | What each command you ran from the UI printed |
| Visibility | `4` | [Your log sources](#visibility) and the detections that use them |
| Configuration | `5` | [Your settings](#configuration), with credentials hidden |
| Chains | `6` | [How threats link](#chains), drawn as an attack flow |

Objectives that name no threat, rules that name no known objective and files that failed to load get their own groups.

## Keys and commands

`ctrl+p` opens the command palette.

| Key | What it does |
|-----|--------------|
| `v` | Run `opentide validate` |
| `g` | Run `opentide generate`. It writes docs and exports into the repository |
| `d` | Run `opentide deploy --dry-run --strategy PREVIEW --all`. No platform is called |
| `r` | Reload every object file, after editing one elsewhere |
| `y` | Switch between the object's page and its file |
| `f` | Open the object the selected one refers to |
| `n`, `p` | Go to the next or previous [finding](#findings-in-place) |
| `q` | Quit. A running command finishes first |

The palette also runs `opentide deploy --dry-run --strategy RELEASE --all`. Commands run one at a time in the background. Objects with findings then show `✗ 2` (errors) or `! 1` (warnings).

## Read an object

The right pane shows the object as a page, not as raw YAML:

- **Header:** version, dates and the TLP badge.
- **Sections:** an overview, then each block of the object.
- **Vocabulary values** carry what they mean, and severity is a coloured badge.
- **References** show the name of the object instead of its UUID. Click it or press `f` to open it.
- **Queries** have their own panel, coloured by language.
- **Not set (N)** lists the optional fields you left out, with their descriptions. `★` marks a recommended one.

Press `y` for the file, with line numbers and editor colouring.

## The language server

The UI checks each file as your editor's [`opentide lsp start`](./lsp.md#lsp-start) does, including the queries inside rules. It does this at start, after `r` and after each command.

```text illustrative
Language server
✗ 1  on line 31  · n next finding, p previous

Last validate run
Not validated yet: press v to run opentide validate.

 30        | summarize Reads = count() by UserIdentityUserName, SourceIpAddress
 31 ✗      | wher Reads > 3
         ╰─ error[kql_unknown_operator]: unknown tabular operator 'wher' · help: did you mean 'where'?
```

[`opentide validate`](./validate.md) decides whether an object deploys.

### Findings in place

Each finding sits under its line, with code, message and help. The gutter shows `✗` (error), `!` (warning) or `·` (note).

- **Mouse:** hover a finding to see the field's description or the object a UUID names.
- **Keyboard:** `n` and `p` move between findings. The status line shows the current one.

If the query engine does not load, the status line says how to reinstall it, and nothing is checked ([`engine_unavailable`](./diagnostics.md#engine_unavailable)).

## Coverage

A rule covers a technique it lists in `techniques`, or one it inherits from its objective or that objective's threats. A technique also counts the rules on its sub-techniques.

A row with `0` rules is a gap. `Enter` opens the first rule. The counts match `opentide info coverage --technique T1555.006`.

## Visibility

This tab reads `.opentide/configurations/visibility.toml` as a table. The tiles at the top show what needs attention:

- Log sources with no columns, so column checks cannot run on them.
- Log sources no rule uses.
- Datasets rules read that no log source declares (shown in red).

Type in the filter to search by name or description, or `system:sentinel` for one system. Highlight a log source to see its columns, and the rules and objectives that use it.

<details>
<summary>When a rule counts as using a log source</summary>

- Its query reads the dataset: a table, sourcetype or index pattern, custom tables such as `MyApp_CL` included.
- Or it implements a signal, or the objective of a signal, whose `data.logsources` names it, ignoring case.

Names match as in the query checks: `*` is the only wildcard, and Splunk sourcetypes ignore case. Without the query engine, the datasets queries read are unknown, and the tab says so.

</details>

## Configuration

This tab shows `deployment.toml`, `lint.toml`, `documentation.toml`, `sharing.toml` and each platform file, read as settings:

- Each setting with its effective value, what it does, and whether your workspace set it or it is the default.
- Findings from the `validate` configuration checks, under their setting.
- The options nothing sets.
- For a platform: whether it is enabled, and each tenant with its strategies, credentials and the rules that reach it.

Press `t` for the raw file.

**No credential value is ever shown**, the raw file included. You see the variable name and whether it is set (`${AZURE_CLIENT_SECRET}  unset`), or `•••• hidden` for a literal.

<details>
<summary>What is hidden, and when there is no raw view</summary>

- Any value in a `setup` table, or under a key that names a secret (`key`, `token`, `password`, `secret`, `auth`, `credentials`).
- The user and password of a URL.
- A file that is not valid TOML has no raw view. `t` says where the error is, never what the line holds.
- A file whose redaction cannot be proven has no raw view either. Its settings are still listed.

</details>

## Chains

This tab draws how threats link to each other (`threat.chaining`). It starts around the threat selected in the Catalogue, one link away.

- Sequence links (`precedes`, `succeeds`) run left to right: `──▶` between steps.
- Each box shows its rules, in red when there are none, and how many of its techniques are covered.
- Other links (`enables`, `implemented by`, `synergizes with`) are listed beside the flow.

| Key | What it does |
|-----|--------------|
| `Enter` | Open the highlighted threat in the Catalogue |
| `c` | Centre the chain on it |
| `+`, `-` | Add or remove a hop (up to 4) |
| `l` | Cycle the relations shown: all, sequence, atomicity, support |

A link written from both ends is shown once.

## Terminal required

The UI needs a real terminal. Under `--json`, in a pipe, in CI or under a coding agent it exits `2` with `usage_tui_needs_tty`:

```text output-of="opentide tui" exit=2
error: opentide tui needs an interactive terminal; this run is in plain mode
→ opentide info · catalogue counts and platforms
→ opentide validate · diagnostics for every object
```

```bash
opentide --json tui
```

```json output-of="opentide --json tui" exit=2
{
  "ok": false,
  "status": "failed",
  "message": "opentide tui needs an interactive terminal; this run is in json mode",
  "command": "tui",
  "exit_code": 2,
  "failure": { "code": "usage_tui_needs_tty", "argument": null, "suggestion": null }
}
```

`NO_COLOR`, `--no-color`, `FORCE_COLOR=0`, `TERM=dumb` and `OPENTIDE_OUTPUT=plain` also count as not interactive. To open the UI without colour:

```bash
NO_COLOR=1 OPENTIDE_OUTPUT=human opentide tui
```

## Related

- [Language server](./lsp.md)
- [validate](./validate.md)
- [info](./info.md)
