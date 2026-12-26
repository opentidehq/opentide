//! The edges of the graph operators, as `crate::grammar` states them: an
//! optional part that is required, a required one that is left out, two
//! tokens that need not touch. The proof holds the parser to the grammar;
//! these hold the grammar to Kusto, whose verdict (12.4.1) each query below
//! has, but where the test says otherwise.

use opentide_kql::inspect::tree_kinds;

fn parses(query: &str) -> bool {
    !tree_kinds(query).0
}

fn all(prefix: &str, rest: &[&str], expected: bool) {
    for rest in rest {
        let query = format!("{prefix}{rest}");
        assert_eq!(parses(&query), expected, "{query}");
    }
}

#[test]
fn the_arrow_of_make_graph_is_one_of_two_and_its_tokens_touch() {
    let make = "T | make-graph ";
    all(make, &["a --> b", "a -- b", "['a'] --> ['b']"], true);
    all(
        make,
        &[
            "a - - b",
            "a - -> b",
            "a -- > b",
            "a <-- b",
            "a -> b",
            "where --> b",
            "--> b",
            "a -->",
        ],
        false,
    );
}

#[test]
fn a_table_of_nodes_is_a_table_and_its_key() {
    let make = "T | make-graph a --> b ";
    all(
        make,
        &[
            "with N on id",
            "with N on id, M on key",
            "with (N | where x) on id",
            "with datatable(a:int)[1] on a",
        ],
        true,
    );
    all(
        make,
        &[
            "with N",
            "with N on",
            "with N on id,",
            "with N | where x",
            "with T+1 on id",
            "with print x on id",
            "with union N on id",
        ],
        false,
    );
}

#[test]
fn with_node_id_takes_a_name_and_partitioned_by_a_sub_query() {
    let make = "T | make-graph a --> b ";
    all(
        make,
        &[
            "with_node_id=id",
            "with_node_id=['id']",
            "partitioned-by p (graph-match (x) project x.y)",
            "with_node_id=id partitioned-by p (count)",
        ],
        true,
    );
    all(
        make,
        &[
            "with_node_id=1",
            "with_node_id=\"x\"",
            "with_node_id=",
            "with_node_id=where",
            "partitioned-by p",
            "partitioned-by (count)",
            "partitioned - by p (count)",
        ],
        false,
    );
    let (error, kinds, tree) = tree_kinds("T | make-graph a --> b partitioned-by p (count)");
    assert!(!error && kinds.contains("make_graph_partition"), "{tree}");
}

#[test]
fn a_pattern_is_paths_of_nodes_and_edges() {
    let graph = "T | graph-match ";
    all(
        graph,
        &[
            "(a) project a",
            "() project 1",
            "(a)-[e]->(b) project a",
            "(a)<-[e]-(b) project a",
            "(a)-[e]-(b) project a",
            "(a)-[]->(b) project a",
            "(a)-[e*1..3]->(b) project a",
            "(a)-[*1..3]->(b) project a",
            "(a)-->(b) project a",
            "(a)<--(b) project a",
            "(a)--(b) project a",
            "(a), (b) project a",
        ],
        true,
    );
    all(
        graph,
        &[
            "project a",
            "a-[e]->b project a",
            "(a), project a",
            "(a b) project a",
            "(where) project a",
            "(a)-[e*..3]->(b) project a",
            "(a)-[e*1..]->(b) project a",
            "(a)-[e*1]->(b) project a",
            "(a)-[e]>(b) project a",
            "(a)-[e] ->(b) project a",
            "(a)-[e]- >(b) project a",
            "(a)- [e]->(b) project a",
            "(a)<-->(b) project a",
            "(a)< --(b) project a",
            "(a)->(b) project a",
        ],
        false,
    );
}

#[test]
fn where_and_project_follow_a_pattern_and_are_each_optional() {
    let graph = "T | graph-match (a)";
    all(
        graph,
        &["", " where true", " project a", " where a.x == 1 project a"],
        true,
    );
    all(graph, &[" project", " where", " project a,"], false);
}

#[test]
fn each_graph_match_takes_its_own_options() {
    all(
        "T | ",
        &[
            "graph-match cycles=all (a) project a",
            "graph-shortest-paths output=all (a)-[e*1..3]->(b) project a",
            "graph-shortest-paths output=all cycles=none (a) project a",
            "graph-mark-components",
            "graph-mark-components kind=weak with_component_id=c",
        ],
        true,
    );
    all("T | ", &["graph-match output=all (a) project a"], false);
}

#[test]
fn graph_to_table_makes_nodes_edges_or_both() {
    let table = "T | graph-to-table ";
    all(
        table,
        &[
            "nodes",
            "edges",
            "nodes as N, edges as E",
            "nodes with_node_id=id",
            "nodes with_node_id=1",
            "nodes kind=x",
            "edges with_source_id=s with_target_id=t",
            "edges as E kind=x",
        ],
        true,
    );
    all(
        table,
        &[
            "",
            "nodes,",
            "nodes as",
            "nodes as where",
            "vertices",
            "Nodes",
            "nodes with_source_id=s",
            "nodes with_target_id=t",
            "edges with_node_id=x",
        ],
        false,
    );
}

#[test]
fn a_table_of_nodes_is_no_source_operator() {
    let make = "T | make-graph a --> b with ";
    all(
        make,
        &[
            "range on id",
            "(range x from 1 to 2 step 1) on x",
            "toscalar(N) on id",
            "database(\"d\").N on id",
        ],
        true,
    );
    all(
        make,
        &[
            "range x from 1 to 2 step 1 on x",
            "search \"x\" on id",
            "find in (N) where true on id",
            "materialize(N) on id",
        ],
        false,
    );
}

#[test]
fn the_column_of_with_node_id_is_a_name_and_no_literal() {
    let make = "T | make-graph a --> b with_node_id=";
    all(make, &["['a']", "null", "step"], true);
    all(
        make,
        &[
            "true",
            "-1",
            "datetime(2020-01-01)",
            "kind",
            "a with_node_id=b",
        ],
        false,
    );
}

#[test]
fn a_path_need_not_alternate_and_an_edge_may_point_both_ways() {
    let graph = "T | graph-match ";
    all(
        graph,
        &[
            "(a)(b) project a",
            "-[e]-> project a",
            "(a)<-[e]->(b) project a",
            "(a)-[e*x..y]->(b) project a",
            "(a)-[e*-1..2]->(b) project a",
            "(a)-[ e ]-(b) project a",
        ],
        true,
    );
    all(
        graph,
        &[
            "(a)-[e*1+1..2]->(b) project a",
            "(a)-[e*1..*]->(b) project a",
            "(a)---(b) project a",
            "(a)-->>(b) project a",
            "(a) project a where true",
            "(a) where true where true",
        ],
        false,
    );
}

#[test]
fn graph_to_table_repeats_and_mark_components_takes_no_comma() {
    all(
        "T | ",
        &[
            "graph-to-table nodes, nodes",
            "graph-to-table edges, nodes, edges",
            "graph-to-table nodes as ['n']",
            "graph-match cycles=all cycles=none (a) project a",
        ],
        true,
    );
    all(
        "T | ",
        &[
            "graph-to-table nodes N",
            "graph-to-table nodes kind=a as N",
            "graph-mark-components kind=weak, with_component_id=c",
        ],
        false,
    );
    all(
        "T | ",
        &[
            "graph-mark-components kind=['weak']",
            "graph-mark-components with_component_id=['x']",
        ],
        true,
    );
    // Open differences (#5513): Kusto refuses a keyword as
    // `graph-mark-components`' option value.
    all(
        "T | ",
        &[
            "graph-mark-components kind=where",
            "graph-mark-components with_component_id=where",
        ],
        true,
    );
}

#[test]
fn every_name_of_a_graph_is_no_keyword_and_its_lists_go_on() {
    all(
        "T | ",
        &[
            "graph-match (a) project x=a, y=b.c",
            "graph-match (['a'])-[['e']]->(b) project a",
            "make-graph ['a'] --> b partitioned-by ['p'] (where x | count)",
        ],
        true,
    );
    all(
        "T | ",
        &[
            "graph-match (a)-[where]->(b) project a",
            "make-graph a --> where",
            "make-graph a --> b with N on where",
            "make-graph a --> b partitioned-by where (count)",
            "graph-to-table edges as where",
        ],
        false,
    );
}
