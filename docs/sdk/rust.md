---
title: Rust SDK
description: "Open, check and deploy a detection repository from Rust with the opentide crate."
---

# Rust SDK

The `opentide` crate is opentide's Rust API. It is the only opentide crate with a stability promise: the `opentide-*` crates under it are internal.

## Install

The crate is on [crates.io](https://crates.io/crates/opentide), and the API reference is on [docs.rs](https://docs.rs/opentide).

```bash
cargo add opentide
```

```toml
[dependencies]
opentide = "1"
```

You need Rust 1.95 or later. The `connectors` and `cli` features also need a C compiler, for their TLS library.

The default features open a workspace, validate and lint it (queries checked offline) and plan a deploy.

To install the command line:

```bash
cargo install opentide --features cli --locked
```

For the language server alone, run `cargo install opentide-lsp --locked`, or use the [release binaries](../usage/installation.md#binaries-crates-and-npm).

## Open a workspace

A workspace is your detection repository. `Workspace::open` takes its folder (the one with `.opentide/` and `objects/`). `Workspace::from_files` opens one held in memory, for an editor's buffers, a browser or a test:

```rust
use opentide::validate::QueriesMode;
use opentide::{ValidateOptions, Workspace};

fn main() -> Result<(), opentide::Error> {
    let ws = Workspace::from_files(
        "/ws",
        [(
            "objects/rules/example.yaml",
            "name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  schema: rule::1.1\n",
        )],
    )?;
    assert_eq!(ws.info().counts.rules, 1);
    let validation = ws.validate(&ValidateOptions::default().queries(QueriesMode::Off));
    for finding in validation.report.issues.iter().chain(&validation.report.warnings) {
        println!("{}: {}", finding.code, finding.message);
    }
    Ok(())
}
```

Opening reads every object file once. Keep the `Workspace` and run as many operations on it as you need.

## Validate a workspace

`validate` runs every check of `opentide validate` and returns what `validate --json` reports. Each finding is a `Diagnostic` with its code, severity, file, line, column, field path, suggestion and fix.

Run the `validate` example from a checkout:

```bash
cargo run -p opentide --example validate -- path/to/workspace
```

```rust no_run
use opentide::validate::{Check, QueriesMode};
use opentide::{Options, ValidateOptions, Workspace};

fn main() -> Result<(), opentide::Error> {
    let ws = Workspace::open("path/to/workspace", &Options::default())?;
    let options = ValidateOptions::default()
        .check(Check::Schema)
        .object_type("rule")
        .strict(true)
        .queries(QueriesMode::Off);
    let validation = ws.validate(&options);
    for finding in &validation.report.issues {
        println!(
            "{}:{}: {}",
            finding.path.as_deref().unwrap_or("-"),
            finding.line.unwrap_or(0),
            finding.message
        );
    }
    std::process::exit(validation.exit_code());
}
```

`lint` runs `opentide lint` the same way (`LintOptions`, `LintReport`), without `--fix`.

The default `ValidateOptions` check queries offline, which needs the `queries` feature. This example turns that check off with `QueriesMode::Off`.

<Callout type="warn">
Without `queries` (with `default-features = false`), a queries check is never skipped. `validate` reports `engine_unavailable` and fails for every workspace, and `lint` fails with that code. Add `features = ["queries"]` or turn the check off.
</Callout>

## Print the catalogue

`info`, `catalog` and `coverage` return the data of `opentide info`, `info catalog` and `info coverage`. Each serialises with `serde` to the command line's JSON.

```bash
cargo run -p opentide --example catalog -- path/to/workspace T1555.006
```

```rust no_run
use opentide::{Options, Workspace};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ws = Workspace::open("path/to/workspace", &Options::default())?;
    let info = ws.info();
    println!("{} rules, {} load errors", info.counts.rules, info.load_errors);
    let catalogue = ws.catalog();
    println!("{}", serde_json::to_string(&catalogue)?);
    let coverage = ws.coverage("T1555.006");
    println!("{} rules cover {}", coverage.count, coverage.technique);
    Ok(())
}
```

### A Sysdig tenant's snapshot

`sysdig_tenants` lists the tenants that [`opentide sync sysdig`](../cli/sync.md) saved, and `sysdig_snapshot` reads one:

```rust no_run
use opentide::{Options, Workspace};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ws = Workspace::open("path/to/workspace", &Options::default())?;
    for tenant in ws.sysdig_tenants() {
        if let Some(synced) = ws.sysdig_snapshot(&tenant)? {
            let custom = synced.snapshot.policies.iter().filter(|policy| !policy.managed).count();
            println!("{tenant}: {custom} custom policies, taken {}", synced.meta.taken);
        }
    }
    Ok(())
}
```

- You get `meta` and `snapshot` (`policies`, `rules`, `macros`, `lists`), or `None` for a tenant without one.
- `meta.url` never carries a user, password, query or fragment.
- A file that the sync did not write is `Error::Configuration` with the code `sysdig_snapshot_invalid`.

## Plan a deploy

`deploy_plan` is `opentide deploy --dry-run`: nothing is sent or written. The `deploy_plan` example does that:

```bash
cargo run -p opentide --example deploy_plan -- path/to/workspace PREVIEW
```

```rust no_run
use opentide::{DeployPlanOptions, Options, Strategy, Workspace};

fn main() -> Result<(), opentide::Error> {
    let ws = Workspace::open("path/to/workspace", &Options::default())?;
    let plan = ws.deploy_plan(&DeployPlanOptions::new(Strategy::Preview))?;
    for change in plan.document().value()["changes"].as_array().into_iter().flatten() {
        println!("{} {} on {}", change["action"], change["name"], change["platform"]);
    }
    println!("{}", plan.document());
    Ok(())
}
```

The plan is a `Document`. Its text keeps the command line's key order, and its value is a `serde_json::Value`. Each rule's `api_request` is [what a real run would send](../cli/deploy-results.md#payloads).

`DeployPlanOptions::environment` says where `$NAME` credentials are looked up, to report the unset ones. Without it, the process's environment is used.

## Query, check and deploy on tenants

Enable the `connectors` feature. A `Connection` then reaches one tenant (one instance of a platform), with its own TLS, CA bundle, proxy, timeout and retries.

| Operation | Command line | Returns |
|-----------|--------------|---------|
| `Connection::query(&QueryRequest)` | `opentide query` | `QueryOutcome`: columns, rows, `truncated`, warnings |
| `Connection::validate_query(&QueryRequest)` | `opentide validate query --live` | `LiveCheck`: the one-row result and its `errors` |
| `Connection::deploy(&DeployRequest)` | one rule of `opentide deploy` | `DeployOutcome`: the rule's platform id and warnings |
| `Connection::backtest(&Rule, &BacktestOptions)` | `opentide backtest` | `BacktestResult` ([Backtest a rule](./backtest.md)) |

### Run a query

The `query` example runs a query on the workspace's first tenant of a platform:

```bash
cargo run -p opentide --features connectors --example query -- path/to/workspace splunk spl 'index=main | head 5'
```

```rust ignore
use std::io::Write;
use std::path::Path;

use opentide::connectors::{self, ConnectOptions, Connection, QueryRequest, TimeWindow, Timestamp};
use opentide::{Options, Workspace};

/// Runs `query`, written in `language` (`spl`, `kql`, `esql`, `powerquery`,
/// ...), on the first tenant the workspace at `path` configures for
/// `platform`, over the last 24 hours, and writes each row to `out` as one
/// JSON line.
pub fn run(
    path: &Path,
    platform: &str,
    language: &str,
    query: &str,
    options: &ConnectOptions,
    out: &mut dyn Write,
) -> Result<(), Box<dyn std::error::Error>> {
    let ws = Workspace::open(path, &Options::default())?;
    let Some(tenant) = ws.tenants(platform)?.into_iter().next() else {
        return Err(format!("{} configures no {platform} tenant", path.display()).into());
    };
    let connection = Connection::open(&tenant, options)?;
    let now = Timestamp::now();
    let window = TimeWindow {
        start: now.checked_sub(std::time::Duration::from_hours(24))?,
        end: now,
    };
    let mut request = QueryRequest::new(query, language, window);
    request.limit = 10;
    // A synchronous caller runs the async operation on the process's runtime;
    // in a tokio task, `connection.query(&request).await?` instead.
    let outcome = connectors::block_on(connection.query(&request))??;
    for row in &outcome.rows {
        writeln!(out, "{}", serde_json::to_string(row)?)?;
    }
    if outcome.truncated {
        writeln!(out, "(more than {} rows)", request.limit)?;
    }
    Ok(())
}
```

`Workspace::tenants(platform)` lists the workspace's `[[tenants]]`, and `TenantConfig::new` describes one in code. An unknown platform is `Error::Usage` (`usage_invalid_choice`). A `limit` outside 1 to `connectors::MAX_QUERY_LIMIT` (5000) is `usage_invalid_value`.

- The operations are `async`, on [tokio](https://tokio.rs).
- From synchronous code, use `opentide::connectors::block_on`. Inside a runtime, or on its `spawn_blocking` threads, it answers `runtime_unavailable`.
- `Connection::canceller()` stops a running operation, which then fails with `interrupted`.
- A platform that cannot do an operation answers `operation_unsupported`. `opentide::connectors::capabilities(platform)` says which.

Credentials, TLS and timeouts work as in the [Python SDK](./workspace.md#tls-proxies-and-timeouts). Set them on `ConnectOptions`.

### Build a deploy request

A `DeployRequest` carries one rule's compiled body for one tenant. The body and `rule_id` differ per platform: see [deploy one rule, per platform](./platforms.md#deploy-one-rule-per-platform).

| Constructor or method | What it does |
|-----------------------|--------------|
| `DeployRequest::new(rule_id, operation, body)` | Create, update, disable or delete |
| `DeployRequest::delete(rule_id)` | A delete, with no body (not on HarfangLab) |
| `.with_policy_ids(ids)`, `.with_policies(..)` | A Sysdig rule's policies, as integers or decimal text |
| `.at(now)` | Fixes the time a platform stamps on what it writes, such as a Carbon Black Cloud report |
| `.refusing_recreate(failure)` | Fails a rule the tenant lost, instead of creating it again |
| `.adopting()` | Says the rule has no recorded id, so look it up by its marker first |
| `.marked(uuid, bound)` | Names the rule's UUID, and the ids already bound to other rules |

`DeployOutcome::warnings` and `::events` are as in [read the outcome](./platforms.md#read-the-outcome). A whole deploy run is `cli::run_json` with `deploy`.

<details>
<summary>Adoption by marker and Sysdig bindings</summary>

Adoption applies on platforms that [find rules by their marker](../cli/deploy-cleanup.md#rules-found-by-their-marker). Others ignore it.

- With `.adopting()`, opentide lists the tenant's rules that carry the marker before writing. Build the request under the rule's UUID.
- One match: your operation applies to it (a `create` updates it), with the event `<platform>_rule_adopted`.
- No match creates the rule. Several fail with `<platform>_rule_duplicated`.
- With `.marked(uuid, bound)`, a recorded rule that the tenant lost is looked up by marker, then adopted or created again.
- Without a UUID, a lost rule is created again on Bitdefender and Google SecOps. SentinelOne and CrowdStrike return the tenant's refusal.

A `Deployer` you register for `sysdig` states the binding on each create or update, with `DeployOutcome::with_sysdig`:

- `SysdigBinding::new(id, Recorded::new(name, policies))` holds the rule id, name and policies. A Sysdig id alone is refused.
- A tuning has no policies and sets `.with_tuning(true)`, so a delete or prune leaves no policy.
- `SysdigBinding`, `Recorded` and `Replaced` are non-exhaustive. Use their constructors, such as `Recorded::new(..).replacing(..)` and `Replaced::new(id, name)`.

</details>

## Run the command line

With the `cli` feature, `opentide::cli::run_json` runs one command and returns its `--json` document. `opentide::cli::main` is the whole program.

```rust ignore
fn main() -> Result<(), opentide::Error> {
    let info = opentide::cli::run_json(["--repo", "path/to/workspace", "info"])?;
    println!("{}", info.value()["counts"]["rules"]);
    Ok(())
}
```

## Errors

Every fallible call returns `opentide::Error`. Match on `Error::code`, not the message, and keep a wildcard arm. Findings about the workspace are not errors: they are `Diagnostic`s in a report.

The codes are those of the [Python SDK](./workspace.md#codes), plus `lsp_failed` and, in the WASI build only, `network_unavailable`.

| Variant | When |
|---------|------|
| `Error::Connector` | A tenant operation failed, with the platform, tenant and `detail` |
| `Error::Deploy` (`DeployFailed`) | A deploy failed. Never returned as a `DeployOutcome` |
| `Error::Backtest` (`BacktestFailed`) | A backtest failed and may have left a job on the tenant |

`DeployFailed` has `scope` (`FailureScope::Rule` or `::Tenant`), `status`, `fields`, `partial` and `more_failures`. They mean [the same as in Python](./workspace.md#when-a-deploy-fails). Record `partial`'s `remote_id`, or the rule is created twice. An interrupted deploy stays `Error::Connector`.

For `Error::Backtest`, `cause` is the failure and `jobs` the job names (`Error::jobs()` reads them on any error). Delete those jobs on the tenant.

A custom `Deployer` returns a `DeployError` (`scope`, `DeployFailure`, `.with_partial(outcome)`). `From<ConnectorError>` builds one, and `deploying` adapts a future. Messages name a tenant by scheme, host and port only, and no `Debug` prints a secret.

## Features

| Feature | Default | What it adds |
|---------|:-------:|--------------|
| `schema` | yes | `opentide::models`: every revision of every object model |
| `analysis` | no | `opentide::analysis`: check and highlight one text without a workspace |
| `workspace` | yes | `Workspace`: open, `validate`, `lint`, `info`, `catalog`, `coverage` |
| `compile` | yes | `deploy_plan`, `opentide::deploy` and validate's compile check |
| `queries` | yes | Offline query checks behind `validate` and `lint` |
| `cli` | no | `opentide::cli` and the `opentide` binary; implies `compile` and `queries` |
| `cli-core` | no | `opentide::cli` without the terminal UI and `setup` prompts; implies `compile` and `queries` |
| `lsp` | no | `opentide::lsp`: the language server |
| `connectors` | no | `opentide::connectors`: reach tenants; implies `compile` |
| `plugins` | no | `opentide::plugins`: host platform plugins; implies `connectors` |
| `stubs` | no | PyO3 data for generating Python stubs |

- Without `compile`, `validate` compiles nothing.
- `try_highlight` refuses a text of 4 GiB or more with `TextTooLarge`.
- `opentide::cli` also offers `main_with_version(argv, version)`.

## Stability

The crate follows semantic versioning:

- Only a new major version breaks the API.
- Platforms, query languages and diagnostic codes are open sets. A minor release can add one, so use a wildcard arm.
- Structs and enums that may grow are `#[non_exhaustive]`. Use constructors and builders, such as `ValidateOptions::default().strict(true)`.
- `LanguageId` and `RuleConfigurations` are non-exhaustive. Start from `RuleConfigurations::default()`.
- The JSON documents follow the [command line's contract](../cli/json-output.md), which only grows.
- Raising the minimum Rust version (`rust-version`) is a minor release.

The promise covers every exported item, including re-exported types. To build the reference yourself, run `cargo doc -p opentide --all-features --open`.

## Related

- [Deploy one rule, per platform](./platforms.md#deploy-one-rule-per-platform)
- [Backtest a rule](./backtest.md)
- [Python SDK](./workspace.md)
