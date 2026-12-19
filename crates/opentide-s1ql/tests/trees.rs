//! The parser's trees as snapshots: a few hand-picked queries, and one tree per corpus file,
//! valid and invalid alike. A corpus file's first line is its `prod:` tag, not part of the query.

use opentide_s1ql::debug_tree;

#[test]
fn trees() {
    insta::assert_snapshot!(
        "precedence",
        debug_tree("a = 1 or b = 2 c = 3 and d = 4 || !e")
    );
    insta::assert_snapshot!(
        "comparisons",
        debug_tree("a contains:matchcase ('x', 'y') b not in (1, -2) c = * d != null")
    );
    insta::assert_snapshot!(
        "arithmetic",
        debug_tree("a + b * c - d / e % f > -g ? h : i")
    );
    insta::assert_snapshot!(
        "calls",
        debug_tree("lower(a.b).len() = net_ipsubnet(c, 'x') any(d, e\\ f) = 'g'")
    );
    insta::assert_snapshot!(
        "fields",
        debug_tree("resources[*].name = 'x' `y` = 1 #hash a.b-c.d")
    );
    insta::assert_snapshot!(
        "strings",
        debug_tree(r#"a = 'x' b = "y" c = """z""" d = r'\d' $"e\s""#)
    );
    insta::assert_snapshot!(
        "legacy",
        debug_tree("a ContainsCIS 'x' b In Contains ('y')")
    );
    insta::assert_snapshot!("pipe", debug_tree("a = 1 | limit 1 (b"));
    insta::assert_snapshot!("unclosed", debug_tree("(a = 1 and (b = 'x"));
    insta::assert_snapshot!("stray", debug_tree("a = 1) and = b @ c"));
}

#[test]
fn corpus_trees() {
    insta::glob!("../../testdata/corpus/s1ql", "*.s1ql", |path| {
        let text = std::fs::read_to_string(path).expect("a corpus file");
        let body: Vec<&str> = text.lines().skip(1).collect();
        insta::assert_snapshot!(debug_tree(&body.join("\n")));
    });
}
