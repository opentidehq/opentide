---
title: TypeScript SDK
description: "Check, read and deploy a detection repository from Node.js with the @opentide/opentide package."
---

# TypeScript SDK

`@opentide/opentide` is opentide for Node.js. One package is both the library and the `opentide` command line, with TypeScript types included.

## Install

```bash
npm install @opentide/opentide
```

It needs Node.js 18 or later, on Linux x64 or arm64 (glibc, so not Alpine), macOS, or Windows. npm also installs the one native package your machine needs.

On any other platform the install succeeds, but loading the package fails, naming the native package it looked for.

Releases are published under the npm tag `latest`, and release candidates under `next`.

<details>
<summary>Build from a checkout</summary>

You need Rust 1.95 or later and a C compiler.

```bash
cd bindings/node
npm ci
npm run build
```

</details>

## Run the command line with npx

The package's `opentide` command takes the same commands, flags, `--json` documents and exit codes as the Python package's:

```bash
npx @opentide/opentide --json validate
npx @opentide/opentide info coverage --technique T1555.006
npx @opentide/opentide deploy --dry-run --all --strategy PREVIEW
```

`npx opentide` works too. Ctrl-C stops the run, which exits 130. It cannot load [platform plugins](./platforms.md#platform-plugins), which are Python packages.

## Open a workspace

A workspace is your detection repository. `Workspace.open` takes its folder (the one with `.opentide/` and `objects/`). `Workspace.fromFiles` opens one held in memory, for an editor's buffers or a test:

```js
const { Workspace } = require('@opentide/opentide')

const ws = Workspace.fromFiles('/ws', {
  'objects/rules/example.yaml':
    'name: Example\nmetadata:\n  uuid: 11111111-1111-4111-8111-111111111111\n  schema: rule::1.1\n',
})
console.log(ws.info().counts.rules) // 1
const validation = ws.validate({ queries: 'off' })
for (const finding of [...validation.report.issues, ...validation.report.warnings]) {
  console.log(`${finding.code}: ${finding.message}`)
}
```

A path that is not a folder rejects with `usage_invalid_value`. Opening reads every object file once, so keep the `Workspace` and reuse it.

| Returns a promise | Runs synchronously |
|-------------------|--------------------|
| `Workspace.open`, `deployPlan`, `runJson`, `main`, tenant operations | `fromFiles`, `validate`, `lint`, `info`, `catalog`, `rules`, `coverage`, `tenants` |

## Validate and lint

```js
const { Workspace } = require('@opentide/opentide')

async function main() {
  const ws = await Workspace.open('.')
  const validation = ws.validate({ types: ['rule'], strict: true })
  for (const finding of validation.report.issues) {
    console.log(`${finding.path}:${finding.line}: ${finding.message}`)
  }
  console.log(validation.summary.objects, 'objects checked')

  const lint = ws.lint({ checks: ['filenames', 'metadata'] })
  console.log(lint.status, lint.findings.length)
  process.exitCode = validation.exitCode
}

main()
```

`validate` returns `checks`, `report` and `summary` as `validate --json` writes them, with `failed` and `exitCode`. The options are the command's flags: `check`, `files`, `uuids`, `types`, `strict` and `queries`.

`lint` runs without `--fix`. Its `findings`, `allowed` and `summary` are those of `lint --json`.

## Read the catalogue and coverage

`info`, `catalog` and `coverage` return the data of `opentide info`, `info catalog` and `info coverage`. `rules`, `objectives` and `threats` return one row per object, as in [Python](./workspace.md#list-the-objects).

```js
const { Workspace } = require('@opentide/opentide')

Workspace.open('.').then((ws) => {
  const info = ws.info()
  console.log(`${info.counts.rules} rules, ${info.load_errors} load errors`)
  const catalogue = ws.catalog()
  console.log(catalogue.objects.length, 'objects,', catalogue.edges.length, 'edges')
  const coverage = ws.coverage('T1555.006')
  console.log(`${coverage.count} rules cover ${coverage.technique}`)
  for (const rule of ws.rules()) console.log(rule.uuid, rule.name)
  console.log(ws.objectives().length, 'objectives,', ws.threats().length, 'threats')
})
```

## Plan a deploy

`deployPlan` is `opentide deploy --dry-run`: nothing is sent or written.

```js
const { Workspace } = require('@opentide/opentide')

async function main() {
  const ws = await Workspace.open('.')
  const plan = await ws.deployPlan({ strategies: ['PREVIEW'] })
  console.log(plan.ok, plan.document.strategies, Object.keys(plan.document.plan))
}

main()
```

It resolves to `{ document, summary, ok }`. `document` is the `result` of `deploy --dry-run --json`, with each rule's [`api_request`](../cli/deploy-results.md#payloads).

`environment` is where `$NAME` credentials are looked up, to report unset ones. `ws.info(environment)` uses it too. Without it, the process's environment is used.

## Tenant operations

A `Connection` talks to one tenant (one instance of a platform). `ws.tenants(platform)` returns the tenants your workspace configures:

```toml
# .opentide/configurations/platforms/sentinel_one.toml
[[tenants]]
name = "soc"
[tenants.setup]
url = "$S1_URL"
api_token = "$S1_API_TOKEN"
account_id = 42
```

An unknown platform throws `usage_invalid_choice`. You can also write a tenant in code: `new TenantConfig('sentinel_one', 'soc', { url, api_token: '$S1_API_TOKEN' })`. Its `setupKeys` names the keys, never the values.

`Connection.open(tenant, options)` resolves the tenant's `$NAME` credentials and sends nothing. An unset one throws `credential_unset`, naming it.

The options are `environment`, `proxy` and `timeout`. They work as in [Python](./workspace.md#tls-proxies-and-timeouts).

### Run a query

```js
const { Connection, Workspace } = require('@opentide/opentide')

async function hunt() {
  const ws = await Workspace.open('.')
  const tenant = ws.tenants('sentinel_one')[0]
  console.log(tenant.name) // soc
  const connection = Connection.open(tenant)
  console.log(connection.capabilities.liveValidation) // true
  const [check, found] = await Promise.all([
    connection.validateQuery("event.type = 'Process Creation'"),
    connection.query("event.type = 'Process Creation'", { limit: 10 }),
  ])
  console.log(check.errors, found.columns, found.truncated)
  return found.rows
}

hunt().then((rows) => console.log(rows.length)) // 2
```

`query(text, options)` searches the last 24 hours unless you give `start` and `end`, as a `Date` or an RFC 3339 string. It resolves to a `QueryResult` and saves nothing on the tenant.

- `limit` is 1 to 5000, default 100.
- `language`, `index` and `timeout` mean the same as in [Python](./workspace.md#connect-and-run-a-query). `dataView` is Elastic's.
- A `QueryResult` has `columns`, `rows`, `truncated`, `partial`, `warnings`, `vendorQueryId`, `sent` and `language`.

`validateQuery` takes the same options. It searches one row over the last minute and resolves to a `LiveCheck` (`result`, `errors`, `warnings`).

### Deploy one rule

```js
const { Connection, Workspace } = require('@opentide/opentide')

async function main() {
  const connection = Connection.open((await Workspace.open('.')).tenants('sentinel_one')[0])
  const rule = { data: { name: 'Example', queryType: 'events' } }
  const outcome = await connection.deploy('11111111-1111-4111-8111-111111111111', 'create', JSON.stringify(rule))
  console.log(outcome.operation, outcome.warnings) // create []
}

main()
```

`deploy(ruleId, operation, body, options)` takes `body` as a `Buffer`, `Uint8Array` or string. A delete takes none. `options.policies` sets Sysdig policy ids, as numbers or decimal text.

`ruleId` and `body` differ per platform: read [deploy one rule, per platform](./platforms.md#deploy-one-rule-per-platform). For a whole deploy run, use `runJson(['deploy', ...])`.

The `DeployOutcome` has `remoteId`, `warnings` and `events`. A warning is `{code, message, raised}`. An event is `{name, fields}`, with `fields` as `[key, value]` pairs.

### Stop an operation

Pass an `AbortSignal` as `signal` to `query`, `validateQuery`, or `deploy` (in its fourth argument). When it aborts, that operation rejects with `interrupted`.

```js
const { Connection, Workspace } = require('@opentide/opentide')

async function main() {
  const connection = Connection.open((await Workspace.open('.')).tenants('sentinel_one')[0])
  const end = new Date()
  const start = new Date(end.getTime() - 60 * 60 * 1000)
  try {
    const found = await connection.query("event.type = 'Process Creation'", {
      start,
      end,
      signal: AbortSignal.timeout(30_000),
    })
    console.log(found.rows.length) // 2
  } catch (error) {
    console.error(error.code) // `interrupted` if the search outlives 30 s
  }
}

main()
```

<Callout type="warn">
A deploy aborted after the tenant received it may have been applied.
</Callout>

A search is stopped on the tenant where the API allows it (CrowdStrike). `connection.canceller()` stops every operation of the connection, now and later.

### When a tenant cannot or will not

A platform that cannot do an operation rejects with `operation_unsupported`. CrowdStrike, Sysdig and Bitdefender cannot check a query live, and Sysdig runs no queries.

A refused query rejects with `tenant_refused`, with the vendor's words in `detail`:

```js
const { Connection, Workspace } = require('@opentide/opentide')

async function main() {
  const connection = Connection.open((await Workspace.open('.')).tenants('sentinel_one')[0])
  try {
    await connection.query("event.type = 'Process Creation' | syntax")
  } catch (error) {
    console.log(error.code) // tenant_refused
    console.log(error.detail)
  }
}

main()
```

`platforms()` lists the platforms you can connect to, and `capabilities(platform)` says what one can do.

## Backtest a rule

`plan(rule, platform, options)` says how a rule would be measured, offline. `connection.backtest(rule, options)` measures it. A rule is YAML text or an object.

```js
const { plan } = require('@opentide/opentide')

const rule = `name: Example
metadata:
  uuid: 11111111-1111-4111-8111-111111111111
  schema: rule::1.1
configurations:
  sentinel_one:
    status: RELEASE
    name: Example
    severity: HIGH
    condition:
      type: Single Event
      single_event:
        query: event.type = "Process Creation"
`

const planned = plan(rule, 'sentinel_one', { window: '14d' })
console.log(planned.plan, planned.fidelity) // estimate estimated
console.log(planned.window.days, planned.queries.length) // 14 1
```

```js
const { Connection, Workspace } = require('@opentide/opentide')

const rule = `name: Example
metadata:
  uuid: 11111111-1111-4111-8111-111111111111
  schema: rule::1.1
configurations:
  sentinel_one:
    status: RELEASE
    name: Example
    severity: HIGH
    condition:
      type: Single Event
      single_event:
        query: event.type = "Process Creation"
`

async function main() {
  const connection = Connection.open((await Workspace.open('.')).tenants('sentinel_one')[0])
  try {
    const result = await connection.backtest(rule, { window: '14d' })
    console.log(result.status, result.level, result.alerts, result.daily_peak)
  } catch (error) {
    // The facade's code, and the vendor's words when the tenant gave a reason.
    console.log(error.code, error.detail)
  }
}

main()
```

The result keeps the command's `snake_case` keys, such as `daily_peak`, and is typed as `BacktestResult`. Statuses, lower bounds, notes and jobs left on the tenant are explained in [Backtest a rule](./backtest.md#the-result).

| Option | What it does |
|--------|--------------|
| `window`, or `fromDate` and `toDate` | Days (1 to 90, default 14), or dates as `YYYY-MM-DD` |
| `maxQueriesPerRule` | Above it, runs are sampled. Default 200 |
| `phases` | Replays an aggregating rule at that many anchors. Default 1 |
| `timeout` | Seconds. Unfinished work is `incomplete` with `timed_out` |
| `budgetDailyMean`, `budgetDailyPeak` | Both or neither. Otherwise 5 and 25 |
| `compiled` | The rule as a deploy sends it, for the platform's own replay |
| `now` | A `Date` or RFC 3339 instant instead of the clock |
| `signal` | Aborts this backtest only |
| `path` | The file the rule came from |

An option that does not read, such as half a budget, rejects with `usage_invalid_value` before anything is sent. A job a backtest could not delete is in `error.jobs`, with `error.jobMayRemain` true.

## Run a command

`runJson(argv)` runs one command and resolves to its `--json` document. `main(argv)` is the whole program, and resolves to the exit code.

```js
const { runJson } = require('@opentide/opentide')

async function main() {
  const info = await runJson(['--repo', '.', 'info'])
  console.log(info.ok, info.counts.rules)
  const tree = await runJson(['commands'])
  console.log(tree.program, tree.version)
}

main()
```

A failed command still resolves, with `ok: false` and `failure.code`.

<Callout type="warn">
Do not change `process.env` or call `process.chdir` while a run is pending. Pass `--repo` instead.
</Callout>

## Errors

A call that cannot run throws, or rejects with, an `Error` whose `code` is stable. `detail` holds the vendor's words, or `null`. Match on the code.

```js
const { runJson } = require('@opentide/opentide')

runJson(['--version']).catch((error) => {
  console.log(error.code) // no_json_document
})
```

The codes are those of the [Python SDK](./workspace.md#codes). A failure inside the core is `internal_error` (`GenericFailure` from a synchronous method), never a crash of Node.

### When a deploy fails

A failed deploy always rejects. The error adds these fields, with the meaning they have [in Python](./workspace.md#when-a-deploy-fails):

| Field | Content |
|-------|---------|
| `scope` | `'rule'` or `'tenant'` |
| `status` | The HTTP status, when there is one |
| `fields` | An object: `platform`, `tenant`, `address`, `detail` |
| `partial` | What was done, with `remoteId` to record, or `null` |
| `moreFailures` | Each `{code, message, detail, scope, status, fields}` |

## Types

The declarations (`index.d.ts`) are generated from the Rust binding. Options, tenant results and backtest results are typed. Documents (`report`, `catalog()`, `rules()`, `document`, query rows) are `any` for now.

## Stability

The package's version is opentide's. The SDK follows the [Rust SDK's promise](./rust.md#stability), and the documents follow the [JSON output](../cli/json-output.md) contract, which only grows.

## Related

- [Deploy one rule, per platform](./platforms.md#deploy-one-rule-per-platform)
- [Backtest a rule](./backtest.md)
- [Python SDK](./workspace.md)
