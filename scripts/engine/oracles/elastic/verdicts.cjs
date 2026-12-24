// What the Node oracles share: run `check` on each query and print its verdict.
//   run(<dir>, <extension>, check)   `<file>\tOK\t` or `<file>\tERR\t<message>` per file
//   run('-', <extension>, check)     `OK` or `ERR\t<message>` per line of stdin
// `check` returns the parser's error, or null when it accepts the query.
const fs = require('fs'), path = require('path');
const verdict = (error) => (error === null ? 'OK\t' : `ERR\t${error.replace(/\s+/g, ' ')}`);
exports.run = (source, extension, check) => {
  const out = source === '-'
    ? fs.readFileSync(0, 'utf8').split('\n').slice(0, -1).map((query) => verdict(check(query)).trimEnd())
    : fs.readdirSync(source).filter((f) => f.endsWith(extension)).sort()
      .map((f) => `${f}\t${verdict(check(fs.readFileSync(path.join(source, f), 'utf8')))}`);
  if (out.length) fs.writeFileSync(1, `${out.join('\n')}\n`);
};
