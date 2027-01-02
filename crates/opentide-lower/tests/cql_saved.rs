//! CQL's saved searches: `$name()` stands for the stages of a query that the context gives. How many
//! calls, how deep and how much text are written out, and what a call that is cut says.

use opentide_lower::cql::{Definitions, lower};

fn with(all: &[(&str, String)]) -> Definitions {
    let mut out = Definitions::default();
    for (name, text) in all {
        out.saved_searches.insert((*name).to_owned(), text.clone());
    }
    out
}

/// The module of a query, which is lowered without giving up.
fn module(query: &str, definitions: &Definitions) -> String {
    let lowered = lower(query, definitions).unwrap_or_else(|e| panic!("{query}: {e:?}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// How many calls of saved searches the module has as a box.
fn boxed(module: &str) -> usize {
    module.matches("\"box\":\"saved search\"").count()
}

const NAMES: [&str; 8] = ["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7"];

/// `s0` calls `s1`, which calls `s2`, down to a last that is a plain search: `links` of them.
fn chain(links: usize) -> Definitions {
    let calls: Vec<(&str, String)> = (0..links)
        .map(|n| match NAMES.get(n + 1).filter(|_| n + 1 < links) {
            Some(next) => (NAMES[n], format!("${next}()")),
            None => (NAMES[n], "b=2".to_owned()),
        })
        .collect();
    with(&calls)
}

/// A call inside `joins` joins, each of which is one level deeper.
fn inside(joins: usize) -> String {
    (0..joins).fold("$s0()".to_owned(), |inner, _| {
        format!("join(query={{{inner}}}, field=a)")
    })
}

/// Saved searches call each other six deep; a call past that is a box, and no call is a box before.
#[test]
fn a_saved_search_calls_another_six_deep_and_no_deeper() {
    let sixth = chain(6);
    assert_eq!(boxed(&module("$s0()", &sixth)), 0);
    let seventh = chain(7);
    assert_eq!(boxed(&module("$s0()", &seventh)), 1);
}

/// A call of 64 is written out and the next is a box: the count is of all, and not of those that
/// call each other.
#[test]
fn sixty_four_calls_are_written_out_and_each_after_them_is_a_box() {
    let definitions = with(&[("s", "a=1".to_owned())]);
    let calls = |n: usize| vec!["$s()"; n].join(" | ");
    assert_eq!(boxed(&module(&calls(64), &definitions)), 0);
    assert_eq!(boxed(&module(&calls(65), &definitions)), 1);
    assert_eq!(boxed(&module(&calls(67), &definitions)), 3);
}

/// What a call is inside of is a level, and a call that has returned is no level any more: calls
/// one after the other never nest.
#[test]
fn calls_one_after_the_other_are_not_nested() {
    let definitions = with(&[("s", "a=1".to_owned())]);
    let calls = vec!["$s()"; 20].join(" | ");
    assert_eq!(boxed(&module(&calls, &definitions)), 0);
}

/// A call stands eight levels deep at most, counting the levels it is in. Of two calls at the eighth
/// and the ninth, the one at the ninth is a box.
#[test]
fn a_call_that_stands_eight_levels_deep_is_written_and_one_deeper_is_a_box() {
    let calls = |links: usize, joins: usize| boxed(&module(&inside(joins), &chain(links)));
    // The call of `s4` stands at the depth of the joins and four calls.
    assert_eq!(calls(5, 3), 0);
    assert_eq!(calls(6, 3), 1);
    assert_eq!(calls(4, 4), 0);
    assert_eq!(calls(5, 4), 1);
}

/// What the calls write out, all of them, is at most 131 072 bytes.
#[test]
fn the_calls_are_written_out_to_131072_bytes_and_no_more() {
    let search = |len: usize| format!("a=\"{}\"", "x".repeat(len - 4));
    let calls = |n: usize| vec!["$s()"; n].join(" | ");
    // Sixteen of 8 192 bytes fill it to the byte; the seventeenth is a box.
    let whole = with(&[("s", search(8192))]);
    assert_eq!(boxed(&module(&calls(16), &whole)), 0);
    assert_eq!(boxed(&module(&calls(17), &whole)), 1);
    // Of 10 000 bytes, thirteen fit and the fourteenth and the fifteenth are boxes.
    let long = with(&[("s", search(10_000))]);
    assert_eq!(boxed(&module(&calls(13), &long)), 0);
    assert_eq!(boxed(&module(&calls(15), &long)), 2);
}

/// A text with its arguments in it that fills the room to the byte is written; one byte more is a
/// box.
#[test]
fn a_text_that_an_argument_makes_is_written_up_to_the_room_and_no_more() {
    let definitions = with(&[("s", "a=?x".to_owned())]);
    let call = |extra: usize| {
        let value = format!("\"{}\"", "y".repeat(131_072 - 2 - 2 + extra));
        module(&format!("$s(x={value})"), &definitions)
    };
    assert_eq!(boxed(&call(0)), 0);
    assert_eq!(boxed(&call(1)), 1);
}

/// A table that a saved search defines is read by the stages behind its call, also where the
/// search does nothing else. What no page decides stays a box: two tables of one name, a name
/// that is read before its table is made, and a saved search that reads a table of the query.
#[test]
fn a_table_of_a_called_saved_search_is_read_behind_the_call() {
    let table = r#"defineTable(query={t=def}, name="roles", include=[u, role])"#;
    let read = r#"match(file="roles", field=u, include=role)"#;
    let definitions = with(&[
        ("tables", table.to_owned()),
        ("twice", format!("{table} | {table}")),
        ("made", format!("{table} | t=*")),
        ("outer", "$tables() | t=use".to_owned()),
        ("use", read.to_owned()),
    ]);
    let is = |query: String| {
        let module = module(&query, &definitions);
        let (table, file) = ("\"plan\":\"table::roles\"", "\"reference\":\"roles\"");
        assert!(!module.contains(file), "{query}: {module}");
        (
            module.contains(table),
            module.matches("\"box\":\"match\"").count(),
        )
    };
    for call in ["$tables()", "$made()", "$outer()", "a=1 | $tables() | b=2"] {
        assert_eq!(is(format!("{call} | {read}")), (true, 0), "{call}");
    }
    // A table that nothing reads changes no answer.
    assert_eq!(is("$tables() | t=use".to_owned()), (false, 0));
    for query in [
        format!("$twice() | {read}"),
        format!("$tables() | $tables() | {read}"),
        format!("$tables() | {table} | {read}"),
        format!("{table} | $tables() | {read}"),
        format!("{read} | $tables()"),
        format!("{table} | $use()"),
        "$tables() | $use()".to_owned(),
    ] {
        assert_eq!(is(query.clone()), (false, 1), "{query}");
    }
}

/// A saved search that the context does not have may define a table of any name, so a name that
/// does not end as a file's is no file behind its call. Before no such call it is one.
#[test]
fn a_name_behind_a_saved_search_that_is_not_known_is_no_file() {
    let none = with(&[("outer", "$made() | t=use".to_owned())]);
    let read = |name: &str| format!("match(file=\"{name}\", field=u, include=role)");
    let is = |query: String, name: &str| {
        let module = module(&query, &none);
        (
            module.contains(&format!("\"node\":\"reference\",\"name\":\"{name}\"")),
            module.matches("\"box\":\"match\"").count(),
        )
    };
    for call in ["$made()", "$outer()"] {
        assert_eq!(
            is(format!("{call} | {}", read("roles")), "roles"),
            (false, 1),
            "{call}"
        );
        for file in ["roles.csv", "roles.json"] {
            assert_eq!(
                is(format!("{call} | {}", read(file)), file),
                (true, 0),
                "{call}"
            );
        }
    }
    assert_eq!(is(format!("a=1 | {}", read("roles")), "roles"), (true, 0));
}

/// A name that a saved search has, and the query has not, is the query's: `parseTimestamp()` also
/// writes `@error`, which is left out, so a query that names it gets the box, wherever it is.
/// Else the text is read as a time, with a box only for those that do not read as one.
#[test]
fn what_a_saved_search_names_is_what_the_query_names() {
    let boxed = |body: &str| {
        let module = module(
            "parseTimestamp(field=ts) | $s()",
            &with(&[("s", body.to_owned())]),
        );
        assert!(module.contains("\"box\":\"parseTimestamp\""), "{module}");
        !module.contains("\"to\":\"time\"")
    };
    assert!(boxed("y := @error"));
    assert!(!boxed("y=1"));
}
