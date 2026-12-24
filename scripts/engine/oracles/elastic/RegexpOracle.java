// Regexp oracle: what Lucene's RegexpQuery says of a `/regexp/` body, built as Elasticsearch's
// query_string builds it (every syntax flag, `~` too, and `max_determinized_states` 10 000).
// Lucene 10 (Elasticsearch 9.x) or 9 (8.19), by the jar on the class path (Apache-2.0,
// downloaded at CI time only).
// Usage: java -cp core.jar RegexpOracle.java < bodies
// One body a line in and `<verdict>\t<body>` out, the body escaped as crates/opentide-lucene/
// tests/regexp_oracle.rs reads it. Verdicts: OK, SYNTAX, COMPLEX, or DEPTH (Lucene 9's
// recursion limit).
import java.io.*;
import java.nio.charset.StandardCharsets;
import org.apache.lucene.index.Term;
import org.apache.lucene.search.*;
import org.apache.lucene.util.automaton.*;

public class RegexpOracle {
  static String unescape(String s) {
    StringBuilder out = new StringBuilder();
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      if (c != '\\' || i + 1 == s.length()) {
        out.append(c);
        continue;
      }
      char next = s.charAt(++i);
      out.append(next == 't' ? '\t' : next == 'n' ? '\n' : next == 'r' ? '\r' : next);
    }
    return out.toString();
  }

  /** `RegExp.ALL`, and `~`, which Lucene 10 took out of it and Elasticsearch adds back. */
  static int flags() {
    try {
      return RegExp.ALL | RegExp.class.getField("DEPRECATED_COMPLEMENT").getInt(null);
    } catch (ReflectiveOperationException e) {
      return RegExp.ALL; // Lucene 9: `~` is one of them.
    }
  }

  static final int FLAGS = flags();

  static String verdict(String body) {
    try {
      new RegexpQuery(
          new Term("f", body),
          FLAGS,
          0,
          RegexpQuery.DEFAULT_PROVIDER,
          10_000,
          MultiTermQuery.CONSTANT_SCORE_REWRITE);
      return "OK";
    } catch (TooComplexToDeterminizeException e) {
      return "COMPLEX";
    } catch (IllegalArgumentException e) {
      String message = String.valueOf(e.getMessage());
      return message.contains("input automaton is too large") ? "DEPTH" : "SYNTAX";
    }
  }

  public static void main(String[] args) throws Exception {
    var in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    var out = new PrintStream(new FileOutputStream(FileDescriptor.out), false, "UTF-8");
    for (String line; (line = in.readLine()) != null; ) {
      out.println(verdict(unescape(line)) + "\t" + line);
    }
    out.flush();
  }
}
