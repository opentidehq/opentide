// The generated Tide grammar embeds the query languages whose path fixes the
// language (#171): a KQL token inside `configurations.sentinel.query: |`
// carries both the embedded region and a KQL scope. Elastic queries, whose
// language depends on the block's `type` and `language`, are embedded when
// those keys come first (#1809).
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import oniguruma from 'vscode-oniguruma';
import textmate from 'vscode-textmate';

const here = dirname(fileURLToPath(import.meta.url));
const generated = join(here, '..', 'generated');
const require = createRequire(import.meta.url);
const wasm = readFileSync(require.resolve('vscode-oniguruma/release/onig.wasm')).buffer;
await oniguruma.loadWASM(wasm);

const files = {
  'source.opentide-yaml': 'tide.tmLanguage.json',
  'source.kql': 'kql.tmLanguage.json',
  'source.spl': 'spl.tmLanguage.json',
  'source.lucene': 'lucene.tmLanguage.json',
  'source.opentide.esql': 'esql.tmLanguage.json',
  'source.eql': 'eql.tmLanguage.json',
  'source.kuery': 'kuery.tmLanguage.json',
  'source.falco': 'falco.tmLanguage.json',
  'source.opentide.cql': 'cql.tmLanguage.json',
  'source.exabeam': 'exabeam.tmLanguage.json',
  'source.datadog': 'datadog.tmLanguage.json',
};
const registry = new textmate.Registry({
  onigLib: Promise.resolve({
    createOnigScanner: (patterns) => new oniguruma.OnigScanner(patterns),
    createOnigString: (s) => new oniguruma.OnigString(s),
  }),
  loadGrammar: async (scope) => {
    const file = files[scope];
    if (!file) return null;
    return textmate.parseRawGrammar(readFileSync(join(generated, file), 'utf8'), join(generated, file));
  },
});
const tide = await registry.loadGrammar('source.opentide-yaml');

/** Every token of `text`, as `[text, scopes]`. */
function tokens(text) {
  let stack = textmate.INITIAL;
  const out = [];
  for (const line of text.split('\n')) {
    const result = tide.tokenizeLine(line, stack);
    for (const t of result.tokens) out.push([line.slice(t.startIndex, t.endIndex), t.scopes]);
    stack = result.ruleStack;
  }
  return out;
}

const scopesOf = (all, text) => all.filter(([t]) => t.trim() === text).map(([, s]) => s);

const RULE = `name: Rule
metadata:
  schema: rule::1.0
configurations:
  sentinel:
    query: |
      SecurityEvent
      | where EventID == 4688
  splunk:
    query: index=main | stats count by host
  carbon_black_cloud:
    query: process_name:cmd.exe
  sysdig:
    condition: >
      spawned_process and proc.name = bash
  crowdstrike:
    query: |
      #event_simpleName=ProcessRollup2
      | groupBy([aid], function=count())
  elastic:
    type: query
    language: lucene
    query: process.name:cmd.exe
description: where
`;

test('a KQL block under configurations.sentinel.query is embedded KQL', () => {
  const all = tokens(RULE);
  const where = scopesOf(all, 'where')[0];
  assert.ok(where.includes('meta.embedded.block.kql'), where.join(' '));
  // The KQL grammar's own keyword scope, inside the region.
  assert.ok(where.some((s) => s.startsWith('keyword.')), where.join(' '));
});

test('KQL literals: obfuscated strings, hex numbers and multi-line fences', () => {
  const rule = `name: Rule
metadata:
  schema: rule::1.0
configurations:
  sentinel:
    query: |
      SecurityEvent
      | where CommandLine has h"x // y" and Mask == 0x1F and $h"b" != "c"
      | extend Note = H\`\`\`first
      second // not a comment\`\`\`
      | where EventID == 4688
description: where
`;
  const all = tokens(rule);
  const kql = (scopes) => scopes.includes('meta.embedded.block.kql');
  const string = (scopes) => scopes.some((s) => s.startsWith('string.'));
  const number = (scopes) => scopes.some((s) => s.startsWith('constant.numeric'));
  // `h"x // y"` is one string: its `//` is not a comment.
  const obfuscated = scopesOf(all, 'h"x // y"');
  assert.equal(obfuscated.length, 1, JSON.stringify(all));
  assert.ok(kql(obfuscated[0]) && string(obfuscated[0]), obfuscated[0].join(' '));
  const hex = scopesOf(all, '0x1F');
  assert.equal(hex.length, 1, JSON.stringify(all));
  assert.ok(number(hex[0]), hex[0].join(' '));
  // After `$`, the `h` belongs to the name: only `"b"` is a string.
  assert.equal(scopesOf(all, '$h"b"').length, 0, JSON.stringify(all));
  assert.ok(string(scopesOf(all, '"b"')[0] ?? []), JSON.stringify(all));
  // The fence spans its two lines, `//` included; the query goes on after it.
  for (const piece of ['H\`\`\`', 'first', 'second // not a comment', '\`\`\`']) {
    const [scopes] = scopesOf(all, piece);
    assert.ok(scopes && string(scopes), `${piece}: ${JSON.stringify(all)}`);
  }
  const after = scopesOf(all, 'where').slice(-2, -1)[0];
  assert.ok(after && kql(after) && after.some((s) => s.startsWith('keyword.')), JSON.stringify(all));
});

test('a plain SPL scalar and a Carbon Black query are embedded too', () => {
  const all = tokens(RULE);
  const stats = scopesOf(all, 'stats')[0];
  assert.ok(stats.includes('meta.embedded.block.spl'), stats.join(' '));
  const cmd = all.find(([t, s]) => t.includes('process_name') && s.includes('meta.embedded.block.lucene'));
  assert.ok(cmd, 'carbon_black_cloud.query is embedded Lucene');
  const falco = all.find(([t, s]) => t.includes('spawned_process') && s.includes('meta.embedded.block.falco'));
  assert.ok(falco, 'sysdig.condition is embedded Falco');
});

test('a CrowdStrike query is embedded CQL, in the source.opentide.cql grammar', () => {
  const all = tokens(RULE);
  const groupBy = all.find(([t]) => t.includes('groupBy'));
  assert.ok(groupBy, 'groupBy is a token');
  assert.ok(groupBy[1].includes('meta.embedded.block.cql'), groupBy[1].join(' '));
  // The CQL grammar's own pipe scope, inside the region.
  const pipe = all.find(([t, s]) => t.trim() === '|' && s.includes('meta.embedded.block.cql'));
  assert.ok(pipe, 'the CQL pipe is a token of the region');
  assert.ok(pipe[1].includes('keyword.operator.pipe.opentide'), pipe[1].join(' '));
});

/** A rule with one Elastic block, `body` being its lines under `elastic:`. */
const elasticRule = (body) => `name: Rule
metadata:
  schema: rule::1.0
configurations:
  elastic:
${body}
description: where
`;

/** The tokens of `text` that carry `region`, joined. */
const inRegion = (all, region) =>
  all.filter(([, s]) => s.includes(region)).map(([t]) => t).join('');

test('the Elastic query is the language its type and language select (#1809)', () => {
  const cases = [
    ['    type: esql\n    query: |\n      FROM logs-* | WHERE process.name == "cmd.exe"', 'esql', 'FROM'],
    ['    type: eql\n    query: |\n      process where process.name == "cmd.exe"', 'eql', 'process where'],
    ['    type: query\n    language: kuery\n    query: process.name:cmd.exe and not user.name:root', 'kuery', 'and'],
    ['    type: query\n    query: process.name:cmd.exe or user.name:root', 'kuery', 'or'],
    ['    type: query\n    language: lucene\n    query: process.name:cmd.exe AND user.name:root', 'lucene', 'AND'],
    ['    type: eql\n    query: "process where true"', 'eql', 'process where'],
    ["    type: 'esql'\n    query: FROM logs-* | LIMIT 10", 'esql', 'FROM'],
  ];
  for (const [body, language, word] of cases) {
    const all = tokens(elasticRule(body));
    const region = `meta.embedded.block.${language}`;
    assert.ok(inRegion(all, region).includes(word), `${language}: ${JSON.stringify(all.filter(([, s]) => s.includes(region)))}`);
    // Only the query is in the region: not the keys, and YAML after it is YAML.
    for (const key of ['type', 'language', 'query', 'description']) {
      for (const scopes of scopesOf(all, key)) {
        assert.ok(!scopes.some((s) => s.startsWith('meta.embedded')), `${key}: ${scopes.join(' ')}`);
      }
    }
    const last = scopesOf(all, 'where').at(-1);
    assert.ok(!last.some((s) => s.startsWith('meta.embedded')), last.join(' '));
  }
});

test('the Elastic query languages are their own grammars', () => {
  const all = tokens(elasticRule('    type: esql\n    query: |\n      FROM logs-* | WHERE x == 1'));
  const from = all.find(([t, s]) => t.trim() === 'FROM' && s.includes('meta.embedded.block.esql'));
  assert.ok(from && from[1].some((s) => s.startsWith('keyword.')), JSON.stringify(from));
  const eql = tokens(elasticRule('    type: eql\n    query: |\n      process where true'));
  const where = eql.find(([t, s]) => t.includes('where') && s.includes('meta.embedded.block.eql'));
  assert.ok(where && where[1].some((s) => s.startsWith('keyword.')), JSON.stringify(where));
});

test('the Elastic key is a YAML key and its selector value an enumeration member, as the server colours them (#1809)', () => {
  const all = tokens(elasticRule('    type: esql\n    query: FROM logs-*'));
  const key = scopesOf(all, 'type')[0];
  assert.equal(key.at(-1), 'entity.name.tag.yaml.tide', key.join(' '));
  const value = scopesOf(all, 'esql')[0];
  assert.deepEqual(value.slice(-2), ['variable.other.enummember.tide', 'support.constant.enum.tide']);
});

test('every Elastic selector value the server reads is an enumeration member, any other `language` a plain value (#1809)', () => {
  for (const [head, word] of [
    ['    type: esql', 'esql'],
    ['    type: eql', 'eql'],
    ['    type: query', 'query'],
    ['    type: threshold', 'threshold'],
    ['    type: new_terms', 'new_terms'],
    ['    type: query\n    language: kuery', 'kuery'],
    ['    type: query\n    language: lucene', 'lucene'],
    ['    language: lucene', 'lucene'],
    ['    type: "esql"', 'esql'],
  ]) {
    const all = tokens(elasticRule(`${head}\n    query: x`));
    const scopes = scopesOf(all, word)[0];
    assert.deepEqual(scopes.slice(-2), ['variable.other.enummember.tide', 'support.constant.enum.tide'], head);
  }
  // `language: other` after an event type is no enumeration value: the server colours it as a string.
  const other = scopesOf(tokens(elasticRule('    type: query\n    language: other\n    query: x')), 'other')[0];
  assert.equal(other.at(-1), 'string.unquoted.plain.out.yaml.tide', other.join(' '));
});

test('the Elastic query is left to the server when no type or language selects it', () => {
  for (const body of [
    '    type: machine_learning\n    query: process.name:cmd.exe',
    '    query: process.name:cmd.exe\n    type: esql',
    '    query: process.name:cmd.exe',
    '    type: custom\n    query: process.name:cmd.exe',
  ]) {
    const all = tokens(elasticRule(body));
    const query = all.filter(([t]) => t.includes('process.name'));
    assert.ok(query.length > 0, body);
    for (const [, scopes] of query) {
      assert.ok(!scopes.some((s) => s.startsWith('meta.embedded')), `${body}: ${scopes.join(' ')}`);
    }
  }
});

test('only the Elastic block the type sits in is read, and a dedent ends the region', () => {
  const rule = `name: Rule
metadata:
  schema: rule::1.0
configurations:
  elastic:
    type: esql
    query: |
      FROM logs-*
  sentinel:
    query: |
      SecurityEvent
      | where EventID == 4688
  splunk:
    query: index=main
description: where
`;
  const all = tokens(rule);
  assert.ok(inRegion(all, 'meta.embedded.block.esql').includes('FROM'));
  const sentinel = scopesOf(all, 'SecurityEvent')[0];
  assert.ok(sentinel.includes('meta.embedded.block.kql'), sentinel.join(' '));
  assert.ok(!sentinel.includes('meta.embedded.block.esql'), sentinel.join(' '));
  // The nested query of a filter is no ES|QL either: it has no inline text.
  const filtered = tokens(elasticRule('    type: machine_learning\n    filters:\n      - field: a\n        query:\n          key: b'));
  assert.ok(!filtered.some(([, s]) => s.some((x) => x.startsWith('meta.embedded'))));
});

test('YAML keys after the Elastic query are YAML, for every selector (#1809)', () => {
  const heads = [
    ['    type: esql', 'esql'],
    ['    type: eql', 'eql'],
    ['    type: query', 'kuery'],
    ['    type: query\n    language: kuery', 'kuery'],
    ['    type: query\n    language: lucene', 'lucene'],
  ];
  const queries = [
    '    query: |\n      process.name:cmd.exe',
    '    query: process.name:cmd.exe',
    "    query: 'process.name:cmd.exe'",
  ];
  for (const [head, language] of heads) {
    for (const query of queries) {
      const all = tokens(elasticRule(`${head}\n${query}\n    risk_score: 5\n    index:\n      - logs-*`));
      const region = `meta.embedded.block.${language}`;
      assert.ok(inRegion(all, region).includes('process.name'), `${head} ${query}`);
      for (const text of ['risk_score', 'index', '5', 'logs-*']) {
        for (const scopes of scopesOf(all, text)) {
          assert.ok(!scopes.some((s) => s.startsWith('meta.embedded')), `${head} / ${query} / ${text}: ${scopes.join(' ')}`);
        }
      }
    }
  }
});

test('an Elastic language the server reads no query from embeds nothing', () => {
  for (const body of [
    '    type: query\n    language: eql\n    query: process.name:cmd.exe',
    '    type: query\n    language: "eql"\n    query: process.name:cmd.exe',
  ]) {
    const all = tokens(elasticRule(body));
    assert.ok(!all.some(([, s]) => s.some((x) => x.startsWith('meta.embedded'))), body);
  }
});

test('a line that keeps its carriage return still opens the Elastic region', () => {
  const all = tokens(elasticRule('    type: esql\r\n    query: |\r\n      FROM logs-*\r\n    risk_score: 5'));
  assert.ok(inRegion(all, 'meta.embedded.block.esql').includes('FROM'));
  const risk = scopesOf(all, 'risk_score')[0];
  assert.ok(!risk.some((s) => s.startsWith('meta.embedded')), risk.join(' '));
});

test('a comment after the Elastic type does not hide the query language', () => {
  const all = tokens(elasticRule('    type: esql  # ES|QL\n    query: |\n      FROM logs-*'));
  assert.ok(inRegion(all, 'meta.embedded.block.esql').includes('FROM'));
});

test('text after the block gets no region', () => {
  const all = tokens(RULE);
  // `description: where` is YAML again.
  const last = scopesOf(all, 'where').at(-1);
  assert.ok(!last.some((s) => s.startsWith('meta.embedded')), last.join(' '));
  const elastic = all.filter(([t]) => t.includes('process.name'));
  assert.ok(elastic.some(([, s]) => s.includes('meta.embedded.block.lucene')));
});

test('package-contributions.json maps each region to its language id', () => {
  const contributions = JSON.parse(readFileSync(join(generated, 'package-contributions.json'), 'utf8'));
  const grammar = contributions.contributes.grammars.find((g) => g.scopeName === 'source.opentide-yaml');
  assert.deepEqual(grammar.embeddedLanguages, {
    'meta.embedded.block.kql': 'kql',
    'meta.embedded.block.spl': 'spl',
    'meta.embedded.block.lucene': 'lucene',
    'meta.embedded.block.falco': 'falco',
    'meta.embedded.block.cql': 'cql',
    'meta.embedded.block.yaral': 'yaral',
    'meta.embedded.block.esql': 'esql',
    'meta.embedded.block.eql': 'eql',
    'meta.embedded.block.kuery': 'kuery',
    'meta.embedded.block.exabeam': 'exabeam',
    'meta.embedded.block.datadog': 'datadog',
    'meta.embedded.block.s1ql': 's1ql',
  });
});

const INLINE = `name: Rule
metadata:
  schema: rule::1.0
configurations:
  splunk:
    query: 'index=main | stats count by host' # a note
  sentinel:
    query: "SecurityEvent | where EventID == 4688"
  carbon_black_cloud:
    query: process_name:cmd.exe # plain, with a note
description: where
`;

test('a quoted inline query: YAML owns the quotes, the language owns the text', () => {
  const all = tokens(INLINE);
  const string = (scopes) => scopes.some((s) => s.startsWith('string.'));
  // The quotes are YAML's string punctuation.
  const quotes = all.filter(([t, s]) => (t === "'" || t === '"') && s.some((x) => x.startsWith('punctuation.definition.string')));
  assert.equal(quotes.length, 4, JSON.stringify(quotes));
  // Inside, no token carries a YAML string scope: the SPL and KQL ones are
  // their language's own.
  const inner = all.filter(([, s]) => s.includes('meta.embedded.block.spl') || s.includes('meta.embedded.block.kql'));
  assert.ok(inner.length > 8, JSON.stringify(inner));
  for (const [t, scopes] of inner) {
    assert.ok(!scopes.some((s) => s.startsWith('string.quoted.yaml')), `${t}: ${scopes.join(' ')}`);
  }
  const pipe = all.find(([t, s]) => t.trim() === '|' && s.includes('meta.embedded.block.spl'));
  assert.ok(pipe && pipe[1].includes('keyword.operator.pipe.opentide'), JSON.stringify(pipe));
  const stats = all.find(([t, s]) => t.trim() === 'stats' && s.includes('meta.embedded.block.spl'));
  assert.ok(stats && stats[1].some((s) => s.startsWith('keyword.')), JSON.stringify(stats));
  const where = all.find(([t, s]) => t.trim() === 'where' && s.includes('meta.embedded.block.kql'));
  assert.ok(where && where[1].some((s) => s.startsWith('keyword.')), JSON.stringify(where));
  assert.ok(![...inner].some(([, s]) => string(s) && s.some((x) => x.startsWith('string.quoted.yaml'))));
});

test('a trailing # note after an inline query stays a comment, quoted or not', () => {
  const all = tokens(INLINE);
  const notes = all.filter(([t]) => t.includes('# a note') || t.includes('# plain, with a note') || t.trim().startsWith('#'));
  assert.ok(notes.length >= 1, JSON.stringify(all));
  const note = all.find(([t]) => t.includes('a note'));
  assert.ok(note && note[1].some((s) => s.startsWith('comment')), JSON.stringify(note));
  assert.ok(!note[1].includes('meta.embedded.block.spl'), note[1].join(' '));
  const plain = all.find(([t]) => t.includes('plain, with a note'));
  assert.ok(plain && plain[1].some((s) => s.startsWith('comment')), JSON.stringify(plain));
  assert.ok(!plain[1].some((s) => s.startsWith('meta.embedded')), plain[1].join(' '));
  // The unquoted query before its note is still the embedded language.
  const cmd = all.find(([t]) => t.includes('process_name'));
  assert.ok(cmd && cmd[1].includes('meta.embedded.block.lucene'), JSON.stringify(cmd));
  // And YAML after it is YAML again.
  const last = scopesOf(all, 'where').at(-1);
  assert.ok(!last.some((s) => s.startsWith('meta.embedded')), last.join(' '));
});

// A list item's query (#1919): Exabeam's `sequences[].query` and Datadog's `queries[].query`
// are embedded regions of their language, whatever the item's key order, and the item's
// other keys stay YAML.
const LIST_RULE = (block) => `name: Rule
metadata:
  schema: rule::1.0
configurations:
${block}
tags:
  - after
`;

const embeddedIn = (all, language) =>
  all.filter(([, s]) => s.includes(`meta.embedded.block.${language}`));

test('Datadog queries[].query is embedded Datadog search syntax, a block scalar or inline', () => {
  const all = tokens(
    LIST_RULE(`  datadog:
    schema: platform::datadog::1.0
    queries:
      - name: failed
        query: |
          source:okta @evt.outcome:FAILURE
        group_by: ["@usr.email"]
      - query: "source:okta @evt.outcome:SUCCESS"  # note
        name: success
      - query: source:okta @evt.name:login
        name: third`),
  );
  const inner = embeddedIn(all, 'datadog');
  for (const word of ['FAILURE', 'SUCCESS', 'login']) {
    assert.ok(
      inner.some(([t]) => t.includes(word)),
      `${word} is Datadog: ${JSON.stringify(inner.map(([t]) => t))}`,
    );
  }
  // Only the queries: the item's `name` and `group_by` values are not.
  for (const word of ['failed', 'success', 'third', '@usr.email']) {
    assert.ok(!inner.some(([t]) => t.includes(word)), word);
  }
  const note = all.find(([t]) => t.includes('# note'));
  assert.ok(note && !note[1].some((s) => s.startsWith('meta.embedded')), 'the comment is YAML');
  // The dash and the key keep YAML's scopes.
  const dash = all.find(([t, s]) => t === '-' && s.some((x) => x.startsWith('punctuation.definition.list')));
  assert.ok(dash);
  const key = scopesOf(all, 'query')[0];
  assert.ok(!key.some((s) => s.startsWith('meta.embedded')), key.join(' '));
});

test('Exabeam sequences[].query is embedded Exabeam Query Language', () => {
  const all = tokens(
    LIST_RULE(`  exabeam:
    schema: platform::exabeam::1.0
    sequences:
      - query: |
          event_type = "login" AND outcome = "failed"
        name: one
      - name: two
        query: event_type = "logout"`),
  );
  const inner = embeddedIn(all, 'exabeam');
  assert.ok(inner.some(([t]) => t.includes('login')), JSON.stringify(inner.map(([t]) => t)));
  assert.ok(inner.some(([t]) => t.includes('logout')), JSON.stringify(inner.map(([t]) => t)));
  assert.ok(!inner.some(([t]) => t.includes('one') || t.includes('two')));
});

test('a list-item region ends with its list, and another platform keeps its own', () => {
  const all = tokens(
    LIST_RULE(`  datadog:
    schema: platform::datadog::1.0
    queries:
      - query: source:okta
    status: STAGING
  sentinel:
    query: |
      SecurityEvent | take 1`),
  );
  const status = scopesOf(all, 'STAGING')[0] ?? scopesOf(all, 'status')[0];
  assert.ok(status && !status.some((s) => s.startsWith('meta.embedded')), status?.join(' '));
  const take = all.find(([t]) => t.includes('take'));
  assert.ok(take[1].includes('meta.embedded.block.kql'), take[1].join(' '));
  const after = all.find(([t]) => t.trim() === 'after');
  assert.ok(after && !after[1].some((s) => s.startsWith('meta.embedded')));
});
