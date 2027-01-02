//! CQL: what a function's arguments must be for the call to be lowered, and what it lowers to.
//! Each limit is held on both sides: the call that is lowered, and the one that is a box.

use opentide_lower::cql::{Definitions, lower};

/// The module of a query that is lowered without giving up.
fn module_with(query: &str, definitions: &Definitions) -> String {
    let lowered = lower(query, definitions).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

fn module(query: &str) -> String {
    module_with(query, &Definitions::default())
}

/// A module without where its parts are.
fn told(query: &str) -> String {
    let written = module(query);
    let mut parts = written.split("\"at\":[");
    let mut out = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        out.push_str(part.split_once(']').map_or("", |(_, after)| after));
    }
    out
}

fn boxed(query: &str, name: &str) -> bool {
    module(query).contains(&format!("\"box\":\"{name}\""))
}

#[track_caller]
fn all_boxed(queries: &[&str], name: &str) {
    for query in queries {
        assert!(boxed(query, name), "{query}");
    }
}

#[track_caller]
fn none_boxed(queries: &[&str], name: &str) {
    for query in queries {
        assert!(!boxed(query, name), "{query}");
    }
}

#[test]
fn parse_csv_takes_one_to_64_columns_with_names_of_their_own_and_one_character_between() {
    let columns = |n: usize| {
        let names: Vec<String> = (0..n).map(|i| format!("c{i}")).collect();
        format!("parseCsv(columns=[{}]) | table([c0])", names.join(","))
    };
    none_boxed(&[&columns(1), &columns(64)], "parseCsv");
    all_boxed(&[&columns(65)], "parseCsv");
    all_boxed(
        &[
            "parseCsv(columns=[]) | table([a])",
            "parseCsv(columns=[a], delimiter=\",,\") | table([a])",
            "parseCsv(columns=[a], delimiter=\"\") | table([a])",
            "parseCsv(columns=[a], delimiter=\"\\\"\") | table([a])",
            "parseCsv(columns=[a,a]) | table([a])",
            "parseCsv(columns=[\"a*\"]) | table([a])",
            "parseCsv(columns=[a], foo=1) | table([a])",
        ],
        "parseCsv",
    );
}

#[test]
fn kv_parse_takes_the_two_ways_with_a_repeated_key() {
    none_boxed(
        &[
            "kvParse() | table([a])",
            "kvParse(onDuplicate=keepLast) | table([a])",
            "kvParse(onDuplicate=keepFirst) | table([a])",
        ],
        "kvParse",
    );
    all_boxed(
        &[
            "kvParse(onDuplicate=?p) | table([a])",
            "kvParse(onDuplicate=other) | table([a])",
        ],
        "kvParse",
    );
    assert_ne!(
        told("kvParse(onDuplicate=keepLast) | table([a])"),
        told("kvParse(onDuplicate=keepFirst) | table([a])")
    );
}

#[test]
fn kv_parse_reads_no_column_whose_key_is_empty_or_has_a_separator() {
    none_boxed(&["kvParse(prefix=x) | table([\"x.k\"])"], "kvParse");
    all_boxed(
        &[
            "kvParse(prefix=x) | table([\"x.\"])",
            "kvParse() | table([\"a b\"])",
            "kvParse() | table([\"a=b\"])",
        ],
        "kvParse",
    );
}

#[test]
fn text_trim_takes_the_side_that_the_mode_names() {
    for (mode, side) in [("start", "start"), ("end", "end"), ("both", "both")] {
        let query = format!("x := text:trim(f, mode={mode})");
        assert!(
            told(&query).contains(&format!("\"side\":\"{side}\"")),
            "{mode}"
        );
    }
    all_boxed(&["x := text:trim(f, mode=middle)"], "text:trim");
}

#[test]
fn parse_int_reverses_bytes_in_base_16_only() {
    // A computed one leaves a text such as `0X1f` to the vendor, so it holds a box too:
    // what tells it from a box alone is the box that a sign is asked of.
    for (query, computed) in [
        ("parseInt(f, radix=16, endian=little)", true),
        ("parseInt(f, radix=10)", true),
        ("parseInt(f, radix=10, endian=little)", false),
        ("parseInt(f, radix=10, foo=1)", false),
    ] {
        assert_eq!(
            module(query).contains(r#""box":"parseInt()""#),
            computed,
            "{query}"
        );
        assert!(boxed(query, "parseInt"), "{query}");
    }
}

#[test]
fn each_flag_has_a_bit_and_a_name_of_its_own() {
    let query =
        |flags: &str| format!("x := bitfield:extractFlagsAsString(field=f, flagNames={flags})");
    let name = "bitfield:extractFlagsAsString";
    // The box of the rows that the expression does not take has the call's name too.
    let whole_call_boxed = |flags: &str| told(&query(flags)).contains("\"rows\":\"each\"");
    assert!(boxed(&query("[[0,A]]"), name));
    assert!(!whole_call_boxed("[[0,A],[63,B]]"));
    for flags in [
        "[[64,A]]",
        "[[0,\"\"]]",
        "[[0,A],[0,B]]",
        "[[0,A],[1,A]]",
        "[]",
    ] {
        assert!(whole_call_boxed(flags), "{flags}");
    }
}

#[test]
fn format_takes_a_percent_or_a_new_line_only_as_it_is_written_bare() {
    none_boxed(
        &[
            "x := format(\"%%\", field=[a])",
            "x := format(\"%n\", field=[a])",
        ],
        "format",
    );
    all_boxed(
        &[
            "x := format(\"%5%\", field=[a])",
            "x := format(\"%-%\", field=[a])",
            "x := format(\"%.1%\", field=[a])",
            "x := format(\"%l%\", field=[a])",
            "x := format(\"%5n\", field=[a])",
        ],
        "format",
    );
    // One part is that part, with nothing joined.
    assert!(
        told("x := format(\"%%%n\", field=[a])")
            .contains("\"set\":[[\"x\",{\"const\":\"%\\n\",}]]")
    );
    let two = told("x := format(\"%s-%s\", field=[a,b])");
    assert!(two.contains(
        "\"call\":\"concat\",\"args\":[{\"field\":\"a\",},{\"const\":\"-\",},{\"field\":\"b\",}]"
    ));
}

#[test]
fn format_takes_the_flags_and_widths_that_a_module_can_say() {
    let query = |spec: &str| format!("x := format(\"{spec}\", field=[a])");
    for spec in ["%s", "%.3s", "%d", "%,d", "%05d", "%x", "%05x", "%05X"] {
        // What a missing field writes is open only in a text that is computed. A number
        // has a box beside it, for a fraction or one beyond 64 bits.
        assert!(told(&query(spec)).contains("format_missing"), "{spec}");
    }
    for spec in [
        "%,s", "%5s", "%-s", "%5d", "%-d", "%.2d", "%,5d", "%5x", "%-x", "%.2x",
    ] {
        assert!(boxed(&query(spec), "format"), "{spec}");
        assert!(!told(&query(spec)).contains("format_missing"), "{spec}");
    }
    // The sign counts in the width, so a number below 0 has one digit less.
    let padded = told(&query("%05d"));
    assert!(padded.contains("\"width\":4"), "{padded}");
    assert!(padded.contains("\"width\":5"), "{padded}");
    assert!(!told(&query("%05x")).contains("\"width\":4"));
    assert!(told(&query("%x")).contains("\"case\":\"lower\""));
    assert!(told(&query("%X")).contains("\"case\":\"upper\""));
}

#[test]
fn a_match_as_an_array_needs_a_file_and_a_column_for_each_field() {
    let query = |rest: &str| {
        format!(
            "defineTable(name=\"t\", query={{*}}, include=[a,b]) | matchAsArray({rest}, asArray=\"m[]\", nrows=2)"
        )
    };
    let name = "matchAsArray";
    none_boxed(&[&query("file=\"t\", field=x, column=a")], name);
    all_boxed(
        &[
            &query("file=\"\", field=x, column=a, include=[b]"),
            &query("file=\"t\", field=[], column=[], include=[b]"),
            &query("file=\"t\", field=[x,y], column=[a], include=[b]"),
            &query("file=\"t\", field=x, column=a, foo=1"),
        ],
        name,
    );
}

#[test]
fn a_match_as_an_array_has_the_columns_it_includes_and_keeps_rows_where_it_is_not_strict() {
    let query = |rest: &str| {
        told(&format!(
            "defineTable(name=\"t\", query={{*}}, include=[a,b]) | matchAsArray(file=\"t\", field=x, column=a, asArray=\"m[]\", nrows=1{rest})"
        ))
    };
    // Without `include`, every column but the key's.
    for included in ["", ", include=[b]"] {
        let module = query(included);
        assert!(module.contains("\"name\":\"m[0].b\""), "{module}");
        assert!(!module.contains("\"name\":\"m[0].a\""), "{module}");
    }
    assert!(query("").contains("\"kind\":\"inner\""));
    assert!(query(", strict=false").contains("\"kind\":\"left\""));
}

/// Free text searches the event as it was sent. A stage that changes the rows before it
/// has to keep that event in a column of its own.
/// A file of the host is read with the key's columns and those it includes.
#[test]
fn a_match_as_an_array_reads_the_included_columns_of_a_file() {
    let module = told(
        "matchAsArray(file=\"t.csv\", field=x, column=a, include=[b], asArray=\"m[]\", nrows=1)",
    );
    assert!(module.contains("\"columns\":[\"a\",\"b\"]"), "{module}");
}

#[test]
fn free_text_needs_no_copy_of_the_event_after_a_stage_that_leaves_its_rows() {
    let definitions = Definitions {
        saved_searches: [("s".to_owned(), "x=1".to_owned())].into(),
    };
    for query in ["x=1 | \"foo\"", "$s() | \"foo\""] {
        let module = module_with(query, &definitions);
        assert!(!module.contains("$event"), "{query}: {module}");
    }
    assert!(module("y := 1 | \"foo\"").contains("$event"));
}

/// Each chain of one connective is one, however deep the reader nests it, and a list of
/// functions in an aggregation is no stage.
#[test]
fn a_chain_of_connectives_and_a_list_of_functions_are_kept_as_written() {
    for query in [
        "a=1 b=2",
        "a=1 b=2 c=3",
        "a=1 or b=2 or c=3",
        "(a=1 b=2) c=3",
        "a=1 b=2 or c=3 d=4",
        "not (a=1 or b=2 or c=3)",
        "groupBy(a, function=[count(), sum(b)])",
    ] {
        let _ = module(query);
    }
}

/// `LogScale` counts what a reader sees as one character. That is a `char` where the text is
/// ASCII with no Windows line end, and any other text is asked of the platform.
#[test]
fn text_length_counts_characters_and_asks_for_the_texts_where_they_differ() {
    let module = told("x := text:length(a)");
    let length =
        |unit| format!(r#"{{"call":"length","args":[{{"field":"a",}}],"unit":"{unit}",}}"#);
    let (bytes, chars) = (length("byte"), length("char"));
    for part in [
        format!(r#"{{"test":{bytes},"op":"le","values":[{chars}]"#),
        r#""op":"contains","values":[{"const":"\r\n",}],"case":"exact""#.to_owned(),
        r#"{"box":"text:length","#.to_owned(),
        format!(r#""else":{chars}"#),
    ] {
        assert!(module.contains(&part), "{part}: {module}");
    }
}

#[test]
fn a_lookup_by_several_fields_passes_each_one_and_tests_it_against_its_column() {
    let module = told("match(file=\"t.csv\", field=[x,y], column=[c,d], include=[b])");
    for said in [
        "\"key0\"",
        "\"key1\"",
        "\"param\":\"key0\"",
        "\"param\":\"key1\"",
    ] {
        assert!(module.contains(said), "{said} in {module}");
    }
    assert!(!module.contains("\"key2\""), "{module}");
}

#[test]
fn a_lookup_says_who_asked_for_its_one_row() {
    let stated = told("match(file=\"t.csv\", field=x, include=[b], nrows=1)");
    assert!(stated.contains("\"n\":1,"), "{stated}");
    let left_out = told("match(file=\"t.csv\", field=x, include=[b])");
    assert!(left_out.contains("\"n\":{\"value\":1,"), "{left_out}");
}

#[test]
fn a_filtering_lookup_by_several_fields_tests_each_against_its_column() {
    for query in [
        "match(file=\"t.csv\", field=[x,y], column=[c,d], include=[])",
        "!match(file=\"t.csv\", field=[x,y], column=[c,d])",
    ] {
        let module = told(query);
        for said in ["\"param\":\"key0\"", "\"param\":\"key1\""] {
            assert!(module.contains(said), "{said} in {module}");
        }
        assert!(!module.contains("\"key2\""), "{module}");
    }
}
