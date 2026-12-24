// ES|QL oracle: @elastic/esql's parser (ELv2, installed at CI time only).
// Usage: node esql.cjs <node_modules parent> <dir of .esql files, or - for one query per line of stdin>
const { createRequire } = require('module');
const path = require('path');
const { run } = require('./verdicts.cjs');
const { Parser } = createRequire(path.join(process.argv[2], 'package.json'))('@elastic/esql');
run(process.argv[3], '.esql', (src) => {
  try {
    const errs = Parser.parseErrors(src);
    return errs.length ? `${errs[0].startLineNumber}:${errs[0].startColumn} ${errs[0].message}` : null;
  } catch (e) {
    return `parser crash: ${String((e && e.message) || e)}`;
  }
});
