// The SDK's backtest (#3665): `plan`, offline and synchronous, and
// `Connection.backtest`, a promise of the command's result document (the Python
// SDK's, tests/test_sdk/test_backtest.py). `Connection.backtest` runs against a
// SentinelOne console on loopback that answers a PowerQuery with timed rows
// (the cassette stand-in's rows have no time) and, for cancellation, one that
// never answers. Nothing reaches a real host.
import assert from 'node:assert/strict'
import { createServer } from 'node:http'
import { createRequire } from 'node:module'
import { test } from 'node:test'
import { PACKAGE } from './corpus.mjs'

const require = createRequire(import.meta.url)
const { Connection, TenantConfig, Workspace, plan } = require(PACKAGE)

const RULE = `name: Example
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
const RULE_DOCUMENT = {
  name: 'Example',
  metadata: { uuid: '11111111-1111-4111-8111-111111111111', schema: 'rule::1.1' },
  configurations: {
    sentinel_one: {
      status: 'RELEASE',
      name: 'Example',
      severity: 'HIGH',
      condition: { type: 'Single Event', single_event: { query: 'event.type = "Process Creation"' } },
    },
  },
}
const NOW = '2026-12-14T05:00:00Z'
const TOKEN = 'tok-3665-secret'

/** The result document's keys, in the command's order (`specs/backtest.md`, Output). */
const RESULT_KEYS = [
  'rule', 'platform', 'tenant', 'status', 'level', 'reason', 'fidelity', 'plan', 'window', 'schedule',
  'alerts', 'daily_mean', 'daily_peak', 'daily', 'interval', 'source_events', 'lower_bound', 'notes',
  'queries_sent', 'base', 'budget', 'breaches', 'exception', 'jobs',
]
/** The plan document's keys, in order. */
const PLAN_KEYS = [
  'plan', 'fidelity', 'language', 'window', 'runs', 'phases', 'required', 'retention_needed', 'chunks',
  'queries', 'sampled', 'self_check', 'incomplete', 'fallback', 'notes', 'warnings',
]

/**
 * The last UTC midnight. A result reads the tenant's retention back from the
 * real clock (14 days on SentinelOne), so a test of the status measures days
 * that are still kept.
 */
const TODAY = new Date().setUTCHours(0, 0, 0, 0)
const HOUR = 3_600_000
const KEPT_NOW = new Date(TODAY + 5 * HOUR).toISOString()
const kept = (days, hour) => TODAY + (hour - 24 * days) * HOUR
/** Three alerts in the three days before `KEPT_NOW`. */
const KEPT_DAYS = [
  [kept(3, 10), 'ws-1'],
  [kept(2, 10), 'ws-2'],
  [kept(2, 11), 'ws-3'],
]

/**
 * A SentinelOne console on loopback: it answers every request with `rows`, or
 * never when `stall` is set, and records each request. Resolves to
 * `{ url, asked, bodies, dropped, stop }`; `dropped` is a promise of the
 * connection of a stalled request closing.
 */
async function console_(rows, { stall = false, status = 200 } = {}) {
  const asked = []
  const bodies = []
  let drop
  const dropped = new Promise((resolve) => {
    drop = resolve
  })
  const server = createServer((request, response) => {
    asked.push(`${request.method} ${request.url.split('?')[0]}`)
    const chunks = []
    request.on('data', (chunk) => chunks.push(chunk))
    request.on('end', () => {
      bodies.push(Buffer.concat(chunks).toString('utf8'))
      if (stall) {
        response.on('close', drop)
        return
      }
      const body =
        status === 200
          ? {
              data: {
                status: 'FINISHED',
                progress: 100,
                queryId: 'q-1',
                columns: [{ name: 'event.time' }, { name: 'endpoint.name' }],
                data: rows,
              },
            }
          : {}
      response.writeHead(status, { 'content-type': 'application/json' })
      response.end(JSON.stringify(body))
    })
  })
  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve))
  return {
    url: `http://127.0.0.1:${server.address().port}`,
    asked,
    bodies,
    dropped,
    stop: () => {
      server.closeAllConnections()
      server.close()
    },
  }
}

function connect(url) {
  const tenant = new TenantConfig('sentinel_one', 'soc', { url, api_token: '$S1_API_TOKEN', account_id: '42' })
  return Connection.open(tenant, { environment: { S1_API_TOKEN: TOKEN } })
}

/** Runs `work` against a console; stops it after. */
async function withConsole(rows, options, work) {
  const stand = await console_(rows, options)
  try {
    return await work(stand)
  } finally {
    stand.stop()
  }
}

/** Asserts that `promise` rejects with an `Error` whose `code` is `code`; returns the error. */
async function rejects(promise, code) {
  let caught
  await assert.rejects(promise, (error) => {
    assert.ok(error instanceof Error, String(error))
    assert.equal(error.code, code, error.message)
    caught = error
    return true
  })
  return caught
}

/** The error `work` throws, whose `code` is `code`. */
function throws(work, code) {
  let caught
  assert.throws(work, (error) => {
    assert.ok(error instanceof Error, String(error))
    assert.equal(error.code, code, error.message)
    caught = error
    return true
  })
  return caught
}

// --------------------------------------------------------------------------
// The offline plan
// --------------------------------------------------------------------------

test('the plan of a streaming rule is an estimate of one search', () => {
  const planned = plan(RULE, 'sentinel_one', { window: '14d', now: NOW })
  assert.deepEqual(Object.keys(planned), PLAN_KEYS)
  assert.equal(planned.plan, 'estimate')
  assert.equal(planned.fidelity, 'estimated')
  assert.equal(planned.window.days, 14)
  assert.deepEqual(planned.window, { from: '2026-11-30T00:00:00Z', to: '2026-12-14T00:00:00Z', days: 14 })
  assert.equal(planned.queries.length, 1)
  assert.equal(planned.queries[0].kind, 'rows')
  assert.equal(planned.runs, 0)
  assert.equal(planned.sampled, false)
})

test('a plan is the same for the same rule and clock, and plan is synchronous', () => {
  const first = plan(RULE, 'sentinel_one', { now: NOW })
  assert.ok(!(first instanceof Promise))
  assert.deepEqual(plan(RULE, 'sentinel_one', { now: NOW }), first)
})

test('a rule is YAML text or an object, and a file it came from is named', () => {
  const fromText = plan(RULE, 'sentinel_one', { now: NOW })
  assert.deepEqual(plan(RULE_DOCUMENT, 'sentinel_one', { now: NOW }), fromText)
  assert.deepEqual(plan(JSON.stringify(RULE_DOCUMENT), 'sentinel_one', { now: NOW }), fromText)
  assert.deepEqual(plan(RULE, 'sentinel_one', { now: NOW, path: 'rules/a.yaml' }), fromText)
})

test('a window is days as text or a number, or two dates, and now is a Date or text', () => {
  const text = plan(RULE, 'sentinel_one', { window: '7d', now: NOW })
  const number = plan(RULE, 'sentinel_one', { window: 7, now: NOW })
  assert.equal(text.window.days, 7)
  assert.deepEqual(number, text)
  const between = plan(RULE, 'sentinel_one', { fromDate: '2026-12-01', toDate: '2026-12-04', now: NOW })
  assert.deepEqual(between.window, { from: '2026-12-01T00:00:00Z', to: '2026-12-04T00:00:00Z', days: 3 })
  assert.deepEqual(plan(RULE, 'sentinel_one', { window: 7, now: new Date(NOW) }), text)
})

test('options the command would refuse are usage errors, before anything is read', () => {
  const refused = [
    [{ window: '7d', fromDate: '2026-12-01', toDate: '2026-12-04' }, 'window: cannot be combined with fromDate or toDate'],
    [{ fromDate: '2026-12-01' }, 'fromDate: needs toDate'],
    [{ toDate: '2026-12-04' }, 'toDate: needs fromDate'],
    [{ phases: 0 }, 'phases: 0 is not a whole number from 1 up'],
    [{ phases: 1.5 }, 'phases: 1.5 is not a whole number from 1 up'],
    [{ maxQueriesPerRule: 0 }, 'maxQueriesPerRule: 0 is not a whole number from 1 up'],
    [{ window: 1.5 }, 'window: 1.5 is not a whole number of days'],
    [{ fromDate: '2026-13-01', toDate: '2026-12-04' }, 'fromDate: 2026-13-01 is not a date as YYYY-MM-DD'],
    [{ now: 'yesterday' }, 'now: `yesterday` is not an RFC 3339 instant'],
    [{ now: new Date('x') }, 'now: the Date is not a valid instant'],
  ]
  for (const [options, message] of refused) {
    const error = throws(() => plan(RULE, 'sentinel_one', options), 'usage_invalid_value')
    assert.ok(error.message.startsWith(message), `${JSON.stringify(options)}: ${error.message}`)
  }
  for (const window of ['0d', '91d', 'soon']) {
    throws(() => plan(RULE, 'sentinel_one', { window, now: NOW }), 'usage_invalid_value')
  }
})

test('a platform without a backtest is a typed error, not a plan', () => {
  for (const platform of ['sysdig', 'bitdefender']) {
    throws(() => plan(RULE.replace('sentinel_one', platform), platform, { now: NOW }), 'operation_unsupported')
  }
})

test('a platform that is not built in, a rule with no block for it and text that is not a rule are usage errors', () => {
  throws(() => plan(RULE, 'nowhere', { now: NOW }), 'usage_invalid_value')
  throws(() => plan(RULE, 'splunk', { now: NOW }), 'usage_invalid_value')
  throws(() => plan('a: [', 'sentinel_one'), 'usage_invalid_value')
  throws(() => plan({ cyclic: 1n }, 'sentinel_one'), 'usage_invalid_value')
})

// --------------------------------------------------------------------------
// Connection.backtest
// --------------------------------------------------------------------------

test('a backtest counts what the tenant returns and grades it', async () => {
  await withConsole(KEPT_DAYS, {}, async (stand) => {
    const pending = connect(stand.url).backtest(RULE, { window: '3d', now: KEPT_NOW })
    assert.ok(pending instanceof Promise)
    const result = await pending
    assert.deepEqual(Object.keys(result), RESULT_KEYS)
    assert.equal(result.status, 'within')
    assert.equal(result.level, 'off')
    assert.equal(result.platform, 'sentinel_one')
    assert.equal(result.tenant, 'soc')
    assert.equal(result.plan, 'estimate')
    assert.equal(result.fidelity, 'estimated')
    assert.equal(result.alerts, 3)
    assert.deepEqual(result.daily, [1, 2, 0])
    assert.deepEqual(result.daily_peak, { date: new Date(kept(2, 0)).toISOString().slice(0, 10), alerts: 2 })
    assert.equal(result.daily_mean, 1)
    assert.equal(result.window.days, 3)
    assert.deepEqual(result.lower_bound, [])
    assert.deepEqual(result.notes, ['streaming', 'time_relative_query'])
    assert.deepEqual(result.breaches, [])
    assert.equal(result.queries_sent, stand.asked.length)
    assert.ok(stand.asked.length >= 1)
    assert.deepEqual(result.rule, {
      uuid: '11111111-1111-4111-8111-111111111111',
      name: 'Example',
      path: '',
    })
    // The bundled budget grades it.
    assert.equal(result.budget.daily_mean, 5)
    assert.equal(result.budget.daily_peak, 25)
    // Counts only: no row of the tenant is in the document.
    const text = JSON.stringify(result)
    assert.ok(!text.includes('ws-1'))
    assert.ok(!text.includes('ws-2'))
  })
})

test('a rule given as an object, and the file it came from, give the same result', async () => {
  await withConsole(KEPT_DAYS, {}, async (stand) => {
    const text = await connect(stand.url).backtest(RULE, { window: 3, now: KEPT_NOW })
    const object = await connect(stand.url).backtest(RULE_DOCUMENT, { window: 3, now: KEPT_NOW })
    assert.deepEqual(object, text)
    const named = await connect(stand.url).backtest(RULE, { window: 3, now: KEPT_NOW, path: 'rules/a.yaml' })
    assert.equal(named.rule.path, 'rules/a.yaml')
    assert.deepEqual({ ...named, rule: text.rule }, text)
  })
})

test('a budget decides the status one key at a time', async () => {
  await withConsole(KEPT_DAYS, {}, async (stand) => {
    const graded = async (budgetDailyMean, budgetDailyPeak) =>
      (await connect(stand.url).backtest(RULE, { window: '3d', now: KEPT_NOW, budgetDailyMean, budgetDailyPeak })).breaches
    assert.deepEqual(await graded(0.5, 100), ['daily_mean'])
    assert.deepEqual(await graded(100, 1), ['daily_peak'])
    assert.deepEqual(await graded(100, 100), [])
    const result = await connect(stand.url).backtest(RULE, {
      window: '3d',
      now: KEPT_NOW,
      budgetDailyMean: 0.5,
      budgetDailyPeak: 100,
    })
    assert.equal(result.budget.daily_mean, 0.5)
    assert.equal(result.budget.daily_peak, 100)
  })
})

test('an option that does not read rejects the promise and sends nothing', async () => {
  await withConsole(KEPT_DAYS, {}, async (stand) => {
    const connection = connect(stand.url)
    const refused = [
      [{ budgetDailyMean: 1 }, 'budgetDailyPeak: needed with budgetDailyMean'],
      [{ budgetDailyPeak: 1 }, 'budgetDailyMean: needed with budgetDailyPeak'],
      [{ budgetDailyMean: 1, budgetDailyPeak: 1.5 }, 'budgetDailyPeak: 1.5 is not a whole number from 0 up'],
      [{ timeout: -1 }, 'timeout: -1 is not a number of seconds'],
      [{ phases: 0 }, 'phases: 0 is not a whole number from 1 up'],
      [{ window: '7d', fromDate: '2026-12-01', toDate: '2026-12-04' }, 'window: cannot be combined with fromDate or toDate'],
      [{ signal: true }, undefined],
    ]
    for (const [options, message] of refused) {
      let pending
      assert.doesNotThrow(() => {
        pending = connection.backtest(RULE, { now: KEPT_NOW, ...options })
      })
      const error = await rejects(pending, 'usage_invalid_value')
      if (message) assert.ok(error.message.startsWith(message), error.message)
    }
    assert.deepEqual(stand.asked, [])
  })
})

test('a timeout that passes is an incomplete result, not an error', async () => {
  // A tenant that never answers: the deadline, not a race with a fast loopback
  // answer, ends the run.
  await withConsole(KEPT_DAYS, { stall: true }, async (stand) => {
    const result = await connect(stand.url).backtest(RULE, { window: '3d', now: KEPT_NOW, timeout: 0.3 })
    assert.equal(result.status, 'incomplete')
    assert.ok(result.lower_bound.includes('timed_out'), JSON.stringify(result.lower_bound))
  })
})

test('a platform without a backtest rejects with operation_unsupported before anything is sent', async () => {
  const tenant = new TenantConfig('sysdig', 'lab', { url: 'http://127.0.0.1:9', api_token: '$SYSDIG_SECURE_API_TOKEN' })
  const connection = Connection.open(tenant, { environment: { SYSDIG_SECURE_API_TOKEN: 't' } })
  await rejects(connection.backtest(RULE.replace('sentinel_one', 'sysdig'), { now: KEPT_NOW }), 'operation_unsupported')
})

test('a rule with no block for the connections platform is a usage error, and nothing is sent', async () => {
  await withConsole(KEPT_DAYS, {}, async (stand) => {
    await rejects(connect(stand.url).backtest(RULE.replace('sentinel_one', 'splunk'), { now: KEPT_NOW }), 'usage_invalid_value')
    await rejects(connect(stand.url).backtest('a: [', { now: KEPT_NOW }), 'usage_invalid_value')
    assert.deepEqual(stand.asked, [])
  })
})

test('a tenant that refuses the credential rejects with authentication_failed', async () => {
  await withConsole([], { status: 401 }, async (stand) => {
    const error = await rejects(connect(stand.url).backtest(RULE, { window: '3d', now: KEPT_NOW }), 'authentication_failed')
    assert.equal(error.detail, null)
    // No job was created, so none may remain.
    assert.deepEqual(error.jobs, [])
    assert.equal(error.jobMayRemain, false)
    assert.equal(error.message, 'SentinelOne refused the API token on soc (HTTP 401)')
    assert.ok(!JSON.stringify(error, Object.getOwnPropertyNames(error)).includes(TOKEN))
  })
})

// --------------------------------------------------------------------------
// Cancellation, as query's
// --------------------------------------------------------------------------

test('an AbortSignal stops the backtest and the tenant sees the connection close', async () => {
  await withConsole(KEPT_DAYS, { stall: true }, async (stand) => {
    const controller = new AbortController()
    const pending = connect(stand.url).backtest(RULE, { window: '3d', now: KEPT_NOW, signal: controller.signal })
    for (let waited = 0; stand.asked.length === 0 && waited < 100; waited += 1) {
      await new Promise((resolve) => setTimeout(resolve, 50))
    }
    assert.equal(stand.asked.length, 1, 'the search was sent')
    const started = Date.now()
    controller.abort()
    await rejects(pending, 'interrupted')
    assert.ok(Date.now() - started < 1000)
    await stand.dropped
    assert.equal(stand.asked.length, 1, 'nothing more is sent after the stop')
  })
})

test('a signal already aborted rejects at once and sends nothing', async () => {
  await withConsole(KEPT_DAYS, {}, async (stand) => {
    const error = await rejects(
      connect(stand.url).backtest(RULE, { now: KEPT_NOW, signal: AbortSignal.abort() }),
      'interrupted',
    )
    assert.ok(error.message.startsWith('interrupted'), error.message)
    assert.deepEqual(stand.asked, [])
  })
})

test('a cancelled connection rejects its backtest with interrupted', async () => {
  await withConsole(KEPT_DAYS, { stall: true }, async (stand) => {
    const connection = connect(stand.url)
    const canceller = connection.canceller()
    const pending = connection.backtest(RULE, { window: '3d', now: KEPT_NOW })
    await new Promise((resolve) => setTimeout(resolve, 300))
    canceller.cancel()
    await rejects(pending, 'interrupted')
    await rejects(connection.backtest(RULE, { now: KEPT_NOW }), 'interrupted')
  })
})

test('the event loop stays free while a backtest waits on the tenant', async () => {
  await withConsole(KEPT_DAYS, { stall: true }, async (stand) => {
    const controller = new AbortController()
    const pending = connect(stand.url).backtest(RULE, { window: '3d', now: KEPT_NOW, signal: controller.signal })
    let ticks = 0
    const timer = setInterval(() => {
      ticks += 1
    }, 20)
    await new Promise((resolve) => setTimeout(resolve, 300))
    clearInterval(timer)
    assert.ok(ticks >= 5, `${ticks} ticks in 300 ms`)
    controller.abort()
    await rejects(pending, 'interrupted')
  })
})

// --------------------------------------------------------------------------
// A job the tenant keeps (backtest 1.4)
// --------------------------------------------------------------------------

const DATADOG_RULE = `name: Datadog jobs
metadata:
  uuid: 00000000-0000-4000-8051-000000000001
  schema: rule::1.0
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: PRODUCTION
    queries:
      - query: source:cloudtrail @evt.name:ConsoleLogin @evt.outcome:Failure
    cases:
      - condition: a > 5
        notify: [soc]
`
/** The rule as a deploy sends it to Datadog, which a historical job is made from. */
const DATADOG_COMPILED = JSON.stringify({
  name: 'Datadog jobs',
  queries: [{ name: 'a', query: 'source:cloudtrail @evt.name:ConsoleLogin', aggregation: 'count' }],
  cases: [{ name: '', status: 'high', condition: 'a > 5', notifications: ['@soc'] }],
})
const VENDOR_WORDS = 'vendor-words-must-not-reach-an-error'
const JOBS = '/api/v2/siem-historical-detections/jobs'

/** A Datadog tenant on loopback whose job fails the rule and cannot be cancelled or deleted. */
async function datadogRefusingToDelete() {
  const seen = []
  const server = createServer((request, response) => {
    const path = request.url.split('?')[0]
    seen.push(`${request.method} ${path}`)
    request.resume()
    const send = (status, body) => {
      response.writeHead(status, { 'content-type': 'application/json' })
      response.end(JSON.stringify(body))
    }
    if (request.method === 'GET' && path === '/api/v1/logs/config/indexes') {
      return send(200, { indexes: [{ name: 'main', num_retention_days: 15 }] })
    }
    if (request.method === 'POST' && path === JOBS) {
      return send(201, { data: { id: 'job-1', type: 'historicalDetectionsJob' } })
    }
    if (request.method === 'GET' && path === `${JOBS}/job-1`) {
      return send(200, {
        data: {
          id: 'job-1',
          type: 'historicalDetectionsJob',
          attributes: {
            jobName: 'x',
            jobStatus: 'failed',
            failure: { reason: 'rule_configuration', hint: VENDOR_WORDS },
          },
        },
      })
    }
    if (request.method === 'PATCH' && path === `${JOBS}/job-1/cancel`) return send(409, {})
    if (request.method === 'DELETE' && path === `${JOBS}/job-1`) return send(403, {})
    return send(404, {})
  })
  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve))
  const url = `http://127.0.0.1:${server.address().port}`
  const ws = Workspace.fromFiles('/ws', {
    '.opentide/configurations/platforms/datadog.toml':
      '[platform]\nenabled = true\n\n[[tenants]]\nname = "prod"\n[tenants.setup]\n' +
      `api_url = "${url}"\napi_key = "$DD_API"\napp_key = "$DD_APP"\n` +
      '[tenants.backtest]\nnative_jobs = true\n',
  })
  const connection = Connection.open(ws.tenants('datadog')[0], {
    environment: { DD_API: 'api-3665-secret', DD_APP: 'app-3665-secret' },
  })
  return {
    connection,
    seen,
    stop: () => {
      server.closeAllConnections()
      server.close()
    },
  }
}

test('a backtest that fails and leaves a job on the tenant names the job on the error', async () => {
  const stand = await datadogRefusingToDelete()
  try {
    const error = await rejects(
      stand.connection.backtest(DATADOG_RULE, { compiled: DATADOG_COMPILED, window: '3d', now: KEPT_NOW }),
      'tenant_refused',
    )
    assert.equal(error.jobMayRemain, true)
    assert.equal(error.jobs.length, 1)
    assert.match(error.jobs[0], /^opentide backtest: Datadog jobs \[[0-9a-f]+\] \(job job-1\)$/)
    // The job was created, cancelled and deleted (both refused), once each.
    assert.equal(stand.seen.filter((line) => line === `POST ${JOBS}`).length, 1)
    assert.equal(stand.seen.filter((line) => line === `PATCH ${JOBS}/job-1/cancel`).length, 1)
    assert.equal(stand.seen.filter((line) => line === `DELETE ${JOBS}/job-1`).length, 1)
    // The name is on the list, never in the message, and nor are the vendor's words or the keys.
    const shown = JSON.stringify(error, Object.getOwnPropertyNames(error))
    assert.ok(!error.message.includes('Datadog jobs ['), error.message)
    assert.ok(!error.message.includes('job-1'), error.message)
    assert.ok(!shown.includes(VENDOR_WORDS), shown)
    assert.ok(!shown.includes('secret'), shown)
  } finally {
    stand.stop()
  }
})

// --------------------------------------------------------------------------
// An aborted backtest cleans up before it settles (#3783)
// --------------------------------------------------------------------------

/** A Datadog tenant on loopback whose job runs until it is cancelled (its poll is slow). */
async function datadogRunningJob() {
  const seen = []
  const timers = []
  const server = createServer((request, response) => {
    const path = request.url.split('?')[0]
    seen.push(`${request.method} ${path}`)
    request.resume()
    const send = (status, body) => {
      response.writeHead(status, { 'content-type': 'application/json' })
      response.end(JSON.stringify(body))
    }
    if (request.method === 'GET' && path === '/api/v1/logs/config/indexes') {
      return send(200, { indexes: [{ name: 'main', num_retention_days: 15 }] })
    }
    if (request.method === 'POST' && path === JOBS) {
      return send(201, { data: { id: 'job-1', type: 'historicalDetectionsJob' } })
    }
    if (request.method === 'GET' && path === `${JOBS}/job-1`) {
      timers.push(
        setTimeout(() => {
          if (!response.destroyed) {
            send(200, {
              data: {
                id: 'job-1',
                type: 'historicalDetectionsJob',
                attributes: { jobName: 'x', jobStatus: 'running' },
              },
            })
          }
        }, 8000),
      )
      return undefined
    }
    if (request.method === 'PATCH' && path === `${JOBS}/job-1/cancel`) return send(204, {})
    if (request.method === 'DELETE' && path === `${JOBS}/job-1`) return send(204, {})
    return send(404, {})
  })
  await new Promise((resolve) => server.listen(0, '127.0.0.1', resolve))
  const url = `http://127.0.0.1:${server.address().port}`
  const ws = Workspace.fromFiles('/ws', {
    '.opentide/configurations/platforms/datadog.toml':
      '[platform]\nenabled = true\n\n[[tenants]]\nname = "abort"\n[tenants.setup]\n' +
      `api_url = "${url}"\napi_key = "$DD_API"\napp_key = "$DD_APP"\n` +
      '[tenants.backtest]\nnative_jobs = true\n',
  })
  const connection = Connection.open(ws.tenants('datadog')[0], {
    environment: { DD_API: 'api-3783-secret', DD_APP: 'app-3783-secret' },
  })
  return {
    connection,
    seen,
    stop: () => {
      for (const timer of timers) clearTimeout(timer)
      server.closeAllConnections()
      server.close()
    },
  }
}

test('an AbortSignal cancels and deletes the Datadog job before the backtest rejects', async () => {
  const stand = await datadogRunningJob()
  try {
    const controller = new AbortController()
    const pending = stand.connection.backtest(DATADOG_RULE, {
      compiled: DATADOG_COMPILED,
      window: '3d',
      now: KEPT_NOW,
      signal: controller.signal,
    })
    for (let waited = 0; !stand.seen.includes(`GET ${JOBS}/job-1`) && waited < 200; waited += 1) {
      await new Promise((resolve) => setTimeout(resolve, 50))
    }
    assert.ok(stand.seen.includes(`GET ${JOBS}/job-1`), 'the job was being polled')
    controller.abort()
    const error = await rejects(pending, 'interrupted')
    // By the time the promise rejected, the tenant had been sent the cancel and the delete.
    assert.equal(stand.seen.filter((line) => line === `PATCH ${JOBS}/job-1/cancel`).length, 1)
    assert.equal(stand.seen.filter((line) => line === `DELETE ${JOBS}/job-1`).length, 1)
    // The job was deleted: nothing may remain.
    assert.deepEqual(error.jobs, [])
    assert.equal(error.jobMayRemain, false)
  } finally {
    stand.stop()
  }
})
