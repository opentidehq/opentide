// Lucene oracle: the classic QueryParser from the Lucene jars Elasticsearch
// pins (Apache-2.0), downloaded at CI time only. Leading wildcards on, as in
// Elasticsearch's query_string.
// Usage: java -cp core.jar:queryparser.jar LuceneOracle.java <dir of .lucene files, or - for one query per line of stdin>
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import org.apache.lucene.analysis.standard.StandardAnalyzer;
import org.apache.lucene.queryparser.classic.*;
import org.apache.lucene.search.IndexSearcher;

public class LuceneOracle {
  public static void main(String[] args) throws Exception {
    // Lucene stops at 1024 clauses; Elasticsearch sets the limit from its heap, far higher.
    IndexSearcher.setMaxClauseCount(1 << 20);
    try (var out = new PrintWriter(new BufferedWriter(new OutputStreamWriter(System.out, StandardCharsets.UTF_8)))) {
      if (args[0].equals("-")) {
        var in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
        for (String query; (query = in.readLine()) != null; ) out.println(verdict(query).stripTrailing());
        return;
      }
      List<Path> files = new ArrayList<>();
      try (var s = Files.list(Path.of(args[0]))) {
        s.filter(p -> p.toString().endsWith(".lucene")).sorted().forEach(files::add);
      }
      for (Path f : files) out.println(f.getFileName() + "\t" + verdict(Files.readString(f)));
    }
  }

  static String verdict(String query) {
    QueryParser p = new QueryParser("_default", new StandardAnalyzer());
    p.setAllowLeadingWildcard(true);
    try {
      p.parse(query);
      return "OK\t";
    } catch (ParseException | RuntimeException e) {
      // RuntimeException covers an invalid /regexp/ (IllegalArgumentException).
      return "ERR\t" + String.valueOf(e.getMessage()).lines().findFirst().orElse("");
    }
  }
}
