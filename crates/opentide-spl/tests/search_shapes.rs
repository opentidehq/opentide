//! What is said of a subsearch without a command, and of a comma after a command that has
//! terms and no `where`.

use opentide_spl::analyze;

fn messages(source: &str) -> Vec<String> {
    analyze(source)
        .diagnostics
        .into_iter()
        .map(|d| d.message)
        .collect()
}

#[test]
fn a_subsearch_is_told_the_command_splunk_reads_up_to_the_hyphen() {
    let found = messages("index=a [my-cmd x]");
    assert!(
        found
            .iter()
            .any(|m| m.contains("Splunk takes `my` for one")),
        "{found:?}"
    );
}

#[test]
fn the_terms_of_metasearch_are_no_where_clause() {
    let found = messages("index=a | metasearch b='x',c='y'");
    assert!(
        found.iter().any(|m| m.contains("a comma makes no list")),
        "{found:?}"
    );
}
