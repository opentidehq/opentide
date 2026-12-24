// EQL oracle: Elasticsearch's EqlBase.g4 (ELv2), generated with antlr-ng at
// CI time only. The grammar has no actions, so the parser is exact.
// Usage: node eql.mjs <generated dir> <antlr4 runtime dir> <dir of .eql files, or - for one query per line of stdin>
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import verdicts from './verdicts.cjs';
const [gen, runtime, dir] = process.argv.slice(2);
const { default: Lexer } = await import(pathToFileURL(path.join(gen, 'EqlBaseLexer.js')));
const { default: Parser } = await import(pathToFileURL(path.join(gen, 'EqlBaseParser.js')));
const antlr4 = (await import(pathToFileURL(path.join(runtime, 'dist', 'antlr4.node.mjs')))).default;
verdicts.run(dir, '.eql', (src) => {
  const errors = [];
  const listener = {
    syntaxError: (_r, _s, line, col, msg) => errors.push(`${line}:${col + 1} ${msg}`),
    reportAmbiguity() {}, reportAttemptingFullContext() {}, reportContextSensitivity() {},
  };
  const lexer = new Lexer(new antlr4.InputStream(src));
  lexer.removeErrorListeners(); lexer.addErrorListener(listener);
  const parser = new Parser(new antlr4.CommonTokenStream(lexer));
  parser.removeErrorListeners(); parser.addErrorListener(listener);
  parser.singleStatement();
  return errors[0] ?? null;
});
