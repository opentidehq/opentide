//! ES|QL: the commands that are boxes, with the columns each sets and the rows each leaves,
//! and `RLIKE` of a pattern that no automaton tells.

use opentide_lower::esql::{Context, lower};

/// The module of a query that is lowered without giving up.
fn module(query: &str) -> String {
    let lowered = lower(query, Context::default()).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// What the box of the one such command of `query` says from its `rows` on: the rows, where
/// it stands and the columns it sets.
fn boxed(query: &str, name: &str) -> String {
    let made = module(query);
    let said = made
        .split_once(&format!(r#""box":"{name}""#))
        .and_then(|(_, after)| after.split_once(r#""rows":"#))
        .unwrap_or_else(|| panic!("{query}: {made}"))
        .1;
    let said = said.split('}').next().unwrap_or_default();
    format!(r#""rows":{said}"#)
}

/// The columns that the box of the one such command of `query` sets; `None` where it says none.
fn sets(query: &str, name: &str) -> Option<Vec<String>> {
    let said = boxed(query, name);
    let (_, list) = said.split_once(r#""sets":["#)?;
    let list = list.split(']').next().unwrap_or_default();
    Some(
        list.split(',')
            .filter(|one| !one.is_empty())
            .map(|one| one.trim_matches('"').to_owned())
            .collect(),
    )
}

fn under(target: &str, columns: &[&str]) -> Option<Vec<String>> {
    Some(columns.iter().map(|c| format!("{target}.{c}")).collect())
}

fn named(columns: &[&str]) -> Option<Vec<String>> {
    Some(columns.iter().map(|c| (*c).to_owned()).collect())
}

#[test]
fn a_command_without_options_sets_its_columns_under_its_target() {
    assert_eq!(
        sets("FROM i | IP_LOCATION g = ip", "IP_LOCATION"),
        under(
            "g",
            &[
                "country_iso_code",
                "country_name",
                "continent_name",
                "region_iso_code",
                "region_name",
                "city_name",
                "location",
            ]
        )
    );
    assert_eq!(
        sets("FROM i | URI_PARTS u = url", "URI_PARTS"),
        under(
            "u",
            &[
                "domain",
                "fragment",
                "path",
                "extension",
                "port",
                "query",
                "scheme",
                "user_info",
                "username",
                "password",
            ]
        )
    );
    assert_eq!(
        sets("FROM i | REGISTERED_DOMAIN d = fqdn", "REGISTERED_DOMAIN"),
        under(
            "d",
            &[
                "domain",
                "registered_domain",
                "top_level_domain",
                "subdomain"
            ]
        )
    );
    assert_eq!(
        sets("FROM i | USER_AGENT a = ua", "USER_AGENT"),
        under(
            "a",
            &[
                "name",
                "version",
                "os.name",
                "os.version",
                "os.full",
                "device.name"
            ]
        )
    );
}

#[test]
fn the_columns_of_a_command_with_options_are_not_said() {
    let location = r#"FROM i | IP_LOCATION g = ip WITH {"database_file": "a"}"#;
    assert_eq!(sets(location, "IP_LOCATION"), None);
    let agent = r#"FROM i | USER_AGENT a = ua WITH {"regex_file": "x"}"#;
    assert_eq!(sets(agent, "USER_AGENT"), None);
}

#[test]
fn a_completion_sets_the_column_it_is_assigned_to_or_its_own() {
    let own = r#"FROM i | COMPLETION "p" WITH {"inference_id": "m"}"#;
    assert_eq!(sets(own, "COMPLETION"), named(&["completion"]));
    let assigned = r#"FROM i | COMPLETION r = "p" WITH {"inference_id": "m"}"#;
    assert_eq!(sets(assigned, "COMPLETION"), named(&["r"]));
}

#[test]
fn enrich_and_dissect_set_the_columns_they_name() {
    assert_eq!(
        sets("FROM i | ENRICH p ON k WITH a, b", "ENRICH"),
        named(&["a", "b"])
    );
    assert_eq!(
        sets(r#"FROM i | DISSECT msg "%{c} %{d}""#, "DISSECT"),
        named(&["c", "d"])
    );
}

#[test]
fn a_change_point_without_as_sets_its_two_columns() {
    let plain = "FROM i | CHANGE_POINT v ON t";
    assert_eq!(sets(plain, "CHANGE_POINT"), named(&["type", "pvalue"]));
    let renamed = "FROM i | CHANGE_POINT v ON t AS ty, pv";
    assert_eq!(sets(renamed, "CHANGE_POINT"), None);
}

/// A sample adds no column, and keeps some of the rows.
#[test]
fn a_sample_sets_no_column_and_keeps_some_rows() {
    let query = "FROM i | SAMPLE 0.5";
    assert_eq!(sets(query, "SAMPLE"), Some(Vec::new()));
    let said = boxed(query, "SAMPLE");
    assert!(said.starts_with(r#""rows":"some""#), "{said}");
}

#[test]
fn the_parts_of_a_command_are_the_arguments_of_its_box() {
    let made = module("FROM i | URI_PARTS u = url");
    let args = r#""args":[{"const":"u"},{"field":"url","at":[23,26]}]"#;
    assert!(made.contains(args), "{made}");
}

/// A command that is not known may give any rows and any columns: the order and the cut
/// before it are gone, and a pattern after it may name more than what is known.
#[test]
fn after_a_command_that_is_not_known_the_columns_are_open() {
    let rerank = r#"RERANK "q" ON a WITH {"inference_id": "m"}"#;
    let said = boxed(&format!("FROM i | {rerank}"), "RERANK");
    assert!(said.starts_with(r#""rows":"any""#), "{said}");
    let open = module(&format!("FROM i | KEEP a | {rerank} | KEEP z*"));
    assert!(open.contains(r#""keep_like":["z*"]"#), "{open}");
    // A sample leaves the columns as they are.
    let closed = module("FROM i | KEEP a | SAMPLE 0.5 | KEEP z*");
    assert!(!closed.contains("keep_like"), "{closed}");
}

/// A named automaton is the engine's to read: the box holds the value and every pattern.
#[test]
fn an_rlike_that_no_automaton_tells_is_asked_with_every_pattern() {
    let made = module(r#"FROM i | WHERE a RLIKE ("y", "<digit>", "z")"#);
    let asked = concat!(
        r#""box":"RLIKE","args":[{"field":"a","at":[15,16]},"#,
        r#"{"const":"y"},{"const":"<digit>"},{"const":"z"}]"#
    );
    assert!(made.contains(asked), "{made}");
}
