//! The Kusto Query Language.

use std::collections::BTreeSet;

use opentide_kql::{Catalog, Dialect};
use opentide_lower::kql;
use opentide_lower::session::{Lowered, Refused};

use crate::common;

/// The table `D` that the measured cases read.
const TABLE: &str = include_str!("../cases/kql.table.kql");

fn lower(query: &str) -> Result<Lowered, Refused> {
    kql::lower(query, Dialect::Sentinel)
}

#[test]
fn cases() {
    common::cases(kql::profile().unwrap(), |case| {
        if case.with == "D" {
            lower(&format!("{TABLE}{}", case.query))
        } else {
            lower(&case.query)
        }
    });
}

#[test]
fn corpus() {
    // The queries, but those that do not parse and the control commands, of the parser's own corpus and of public rules.
    let mut queries = Vec::new();
    for folder in ["corpus/kql", "conformance/external/kql"] {
        let folder = common::root().join("crates/testdata").join(folder);
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let none = ["invalid", "broken", "control_command"];
            if path.extension().is_some_and(|e| e == "kql")
                && !none.iter().any(|n| name.contains(n))
            {
                queries.push((name, std::fs::read_to_string(&path).unwrap()));
            }
        }
    }
    queries.sort();
    common::corpus(kql::profile().unwrap(), &queries, lower);
}

#[test]
fn census() {
    let catalog = Catalog::for_workspace(Dialect::Sentinel, "");
    let named =
        |of: &'static str, names: BTreeSet<String>| names.into_iter().map(move |name| (of, name));
    // A function's row may be one for each count of its arguments.
    let profile = kql::profile().unwrap();
    let known = |name: &String| {
        ["function", "aggregate"].iter().any(|of| {
            profile.row(of, name).is_some()
                || (0..6).any(|n| profile.row(of, &format!("{name}::{n}")).is_some())
        })
    };
    let without: Vec<String> = catalog
        .function_names()
        .into_iter()
        .filter(|name| !known(name))
        .collect();
    assert!(without.is_empty(), "no row: {without:?}");
    let catalogue = named("stage", catalog.operator_names().into_iter().collect())
        .chain(named(
            "operator",
            catalog
                .scalar_operators
                .iter()
                .map(|o| o.name.clone())
                .collect(),
        ))
        .chain(named(
            "plugin",
            catalog.plugins.iter().map(|o| o.name.clone()).collect(),
        ));
    common::census(profile, catalogue, &[]);
}

/// What is too deep or too large for a module is a box of its own, and what
/// goes round is not followed: none of these overflows the stack or takes
/// longer than a real query.
#[test]
fn a_hostile_query_gives_a_module_or_a_reason() {
    let nested = |open: &str, close: &str, n: usize| {
        format!("T | extend x = {}a{}", open.repeat(n), close.repeat(n))
    };
    let mut doubles = "let f0 = (x: long) { x };\n".to_owned();
    for n in 1..40 {
        let last = n - 1;
        doubles += &format!("let f{n} = (x: long) {{ f{last}(x) + f{last}(x) }};\n");
    }
    let queries = [
        format!("T | extend x = a{}", " + a".repeat(5000)),
        format!("T | extend x = a{}", " * a".repeat(5000)),
        format!("T | extend x = 1{}", " + 1".repeat(5000)),
        format!("T | where a == 1{}", " and a == 1".repeat(1000)),
        format!("T{}", " | extend a = a + 1".repeat(1000)),
        nested("iff(b == 1, 1, ", ")", 150),
        nested("replace_string(", ", 'b', 'c')", 30),
        nested("strcat('x', ", ")", 100),
        nested("round(b, ", ")", 40),
        format!("{doubles}T | extend y = f39(a)"),
        format!("{}T{}", "(".repeat(100), " | where a == 1)".repeat(100)),
        "let f = (x: long) { f(x) }; T | extend y = f(a)".to_owned(),
        format!("T | where a > {}d", "9".repeat(38)),
        format!("print x = extract_json('${}', '1')", ".a".repeat(10_000)),
        format!("print x = extract_json('${}', '1')", "[0]".repeat(20_000)),
    ];
    for query in queries {
        let start: String = query.chars().take(60).collect();
        let lowered = lower(&query).unwrap_or_else(|e| panic!("{start}: {e}"));
        assert_eq!(lowered.gave_up, None, "{start}");
    }
    // The parser counts brackets, and not members.
    let members = format!("T | where a{} == 1", ".b".repeat(2000));
    assert!(lower(&members).is_err());
}

/// The flags that a module's pattern reads, alone or together, are no box; `x`, and the flags
/// that Kusto refuses, are one.
#[test]
fn the_flags_of_a_parse_that_are_not_read_are_a_box() {
    let module = |stage: &str| {
        let lowered = lower(&format!("print s='a=1' | {stage}")).unwrap();
        assert_eq!(lowered.gave_up, None, "{stage}");
        lowered.module.write()
    };
    for (flags, boxed) in [
        ("i", false),
        ("s", false),
        ("m", false),
        ("U", false),
        ("imsU", false),
        ("x", true),
        ("z", true),
        ("'i-s'", true),
    ] {
        let module = module(&format!("parse kind=regex flags={flags} s with 'a=' x"));
        assert_eq!(module.contains("\"box\""), boxed, "{flags}: {module}");
    }
    // Without `kind=regex` Kusto takes no flag.
    for stage in [
        "parse flags=i s with 'a=' x",
        "parse kind=relaxed flags=i s with 'a=' x",
    ] {
        assert!(module(stage).contains("\"box\":\"parse\""), "{stage}");
    }
}

#[test]
fn a_query_that_does_not_parse_is_refused_with_what_the_parser_says() {
    let refused = lower("T | where (").map(|_| ()).unwrap_err();
    assert_eq!(
        refused.to_string(),
        "the query does not parse: KQL syntax error: expected an expression"
    );
}

/// What the module does not have of the query, each with its text.
fn left_out(query: &str) -> Vec<String> {
    let lowered = lower(query).unwrap_or_else(|e| panic!("{query}: {e}"));
    let each = lowered.left_out.iter();
    each.map(|of| {
        let text = query.get(of.at.start..of.at.end).unwrap_or_default();
        format!("{text}: {}", of.because)
    })
    .collect()
}

#[test]
fn only_what_no_alert_reads_is_left_out() {
    assert_eq!(
        left_out("T | where a == 1; U"),
        ["T | where a == 1: a rule's rows are those of its last query"]
    );
    assert_eq!(left_out("let c = 5; T | where t > c"), Vec::<String>::new());
    assert_eq!(
        left_out("let c = 5; T"),
        ["let c = 5;: nothing uses this `let`"]
    );
    // Nothing here reads the order of the rows.
    assert_eq!(
        left_out("T | sort by a | where b == 1"),
        ["sort by a: the order of the rows changes no alert, and nothing after it reads it"]
    );
}

/// The grammar reads a call as a table, also one in brackets.
#[test]
fn a_let_of_a_value_reads_as_the_value_written_in_place() {
    let module = |query: &str| {
        let lowered = lower(query).unwrap();
        opentide_lower::explain::text(lowered.module.json())
    };
    for (bound, inline) in [
        ("let c = ago(1d); T | where t > c", "T | where t > ago(1d)"),
        (
            "let c = (ago(1d)); T | where t > c",
            "T | where t > ago(1d)",
        ),
    ] {
        assert_eq!(module(bound), module(inline), "{bound}");
    }
    // A call that gives a table stays one, made once for all that read it.
    let table = module("let f = () { T }; let c = f(); union c, c");
    assert_eq!(
        table.matches("rows of the plan let::c").count(),
        2,
        "{table}"
    );
}

/// The number of boxes in the module of a query.
fn boxes(query: &str) -> usize {
    let lowered = lower(query).unwrap_or_else(|e| panic!("{query}: {e}"));
    assert_eq!(lowered.gave_up, None);
    lowered.module.write().matches(r#""why":"#).count()
}

/// A text that is no guid in any way of writing one is read as the null guid
/// here, so that the module asks no box of it (#5243).
#[test]
fn a_divisor_that_is_a_zero_constant_is_asked_about() {
    for query in [
        "print x=1.0/0.0",
        "print x=1.0/-0.0",
        "print x=1.0/toreal(0)",
        "print x=1s/time(0s)",
    ] {
        assert!(boxes(query) > 0, "{query}");
    }
    for query in ["print x=1.0/2.0", "print x=1s/2s", "print x=1.0/toreal(2)"] {
        assert_eq!(boxes(query), 0, "{query}");
    }
}

/// Kusto gives a `long` for arithmetic of two `int`s, and for `-i` of a column:
/// `toint` of one asks whether it fits.
#[test]
fn arithmetic_of_ints_gives_a_long() {
    let of = |x: &str| boxes(&format!("datatable(i:int)[1] | project a=toint({x})"));
    for x in ["i+i", "i-i", "i*int(2)", "i/i", "i%i", "-i"] {
        assert!(of(x) > of("i"), "{x}");
    }
    assert_eq!(of("-int(5)"), of("i"));
}

#[test]
fn a_text_that_is_no_guid_is_no_box_beside_one() {
    for of in [
        r#"g == """#,
        r#"g != """#,
        r#"g == "a""#,
        r#"g in ("", "x")"#,
        r#"g !in ("a")"#,
        r#"g !in (dynamic(["a", null]))"#,
    ] {
        let query =
            format!("datatable(g:guid)[guid(74be27de-1e4e-49d9-b579-fe0b331d3642)] | where {of}");
        assert_eq!(boxes(&query), 0, "{of}");
    }
}

#[test]
fn round_is_a_box_only_where_its_digits_are_no_written_number() {
    for (digits, count) in [("2", 0), ("-2", 0), ("n", 1), ("n + 1", 1)] {
        let query = format!("datatable(x:real, n:long)[1.5, 2] | extend y = round(x, {digits})");
        assert_eq!(boxes(&query), count, "{digits}");
    }
    assert_eq!(boxes("datatable(x:real)[1.5] | extend y = round(x)"), 0);
}

#[test]
fn the_two_thousandth_use_of_a_let_is_a_box() {
    let uses = |n: usize| {
        let columns: Vec<String> = (0..n).map(|i| format!("x{i} = c")).collect();
        format!("let c = 1; T | extend {}", columns.join(", "))
    };
    assert_eq!(boxes(&uses(1999)), 0);
    // The use, and the `let` that it reads.
    assert_eq!(boxes(&uses(2000)), 2);
}

/// Kusto refuses the rows of an `as` where a value stands, so a name there is a
/// column that nobody knew of.
#[test]
fn a_value_is_never_the_rows_that_an_as_names() {
    for (query, reads) in [
        ("T_CL | as X | where X == 1", r#""field":"X""#),
        // The rows of `mv-apply` get the column from the row around them.
        (
            "T_CL | as X | mv-apply l on (summarize n = countif(X == 1))",
            r#"["param::row::X",{"field":"X"}]"#,
        ),
        // Those of one that reads an element at a time still have it.
        (
            "T_CL | as X | mv-apply l on (where X == 1)",
            r#""field":"X""#,
        ),
    ] {
        let lowered = lower(query).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(module.contains(reads), "{query}: {module}");
        assert!(!module.contains("scalar::"), "{query}: {module}");
    }
    // Nobody knows that `MyFunc` takes no table: its box has what the rows give.
    let module = lower("T_CL | as X | union MyFunc(X)").unwrap();
    let module = module.module.write();
    assert!(!module.contains(r#""field":"X""#), "{module}");
}

/// Nobody knows the columns of `T_CL`: one that `project-reorder` names is there, and first
/// (#6169).
#[test]
fn a_project_reorder_names_a_column_of_an_unknown_table() {
    let lowered = lower("print m = toscalar(T_CL | extend a = 1 | project-reorder b)").unwrap();
    let module = lowered.module.write();
    assert!(module.contains(r#""column":"b""#), "{module}");
    // A pattern is of the columns that are known.
    let lowered = lower("print m = toscalar(T_CL | extend a = 1 | project-reorder a*)").unwrap();
    let module = lowered.module.write();
    assert!(module.contains(r#""column":"a""#), "{module}");
}

/// A `toscalar` of one row reads no order, so a sort beside it is left out as before (#6164).
#[test]
fn a_sort_is_kept_only_where_a_toscalar_reads_its_order() {
    for (query, kept) in [
        ("T_CL | where n > toscalar(T_CL | count) | sort by n", false),
        ("T_CL | sort by n | where n > toscalar(T_CL | count)", false),
        ("print m = toscalar(T_CL | sort by n | project n)", true),
        ("let U = T_CL | top 5 by n; print m = toscalar(U)", true),
    ] {
        let lowered = lower(query).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert_eq!(module.contains("order::1"), kept, "{query}: {module}");
    }
}

/// `X` is known after the `mv-apply` that names it, and where its rows are not
/// made it is a box: never a table `X` of the workspace.
#[test]
fn the_rows_of_an_as_are_never_a_table_of_the_workspace() {
    for (query, reads) in [
        (
            "T | mv-apply a on (where a > 1 | as X) | union X",
            r#""plan":"as::X::1""#,
        ),
        ("T | mv-apply a limit 3 on (as X) | union X", r#""box":"X""#),
    ] {
        let lowered = lower(query).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(module.contains(reads), "{query}: {module}");
        assert!(!module.contains(r#""name":"X""#), "{query}: {module}");
    }
}

/// A `let` that nothing reads reads no parameter, so the argument is said to be
/// left out, and its connective is no part that the module has lost (#5492).
#[test]
fn an_argument_that_only_an_unread_let_names_is_left_out() {
    let left = |body: &str| {
        left_out(&format!(
            "let f = (p:bool) {{ {body} }}; T | where f(a or b)"
        ))
    };
    let because = "a or b: the function does not read this argument".to_owned();
    for (body, unread) in [
        ("let q = p; true", true),
        ("let q = p; let r = q; true", true),
        ("let q = () { p }; true", true),
        ("let q = p; q", false),
        ("let q = p; let r = q; r", false),
        ("let q = () { p }; q()", false),
    ] {
        let out = left(body);
        assert_eq!(out.contains(&because), unread, "{body}: {out:?}");
    }
}

/// A table that a function does not read is said with its parentheses.
#[test]
fn an_argument_that_an_as_names_is_left_out_whole() {
    let out = left_out(
        "let f = (T:(a:long)) { datatable(a:long)[1] }; datatable(a:long)[2] | as X | union f((X))",
    );
    assert!(
        out.contains(&"(X): the function does not read this argument".to_owned()),
        "{out:?}"
    );
}

/// An operator that makes the several columns of one function is a box, whose
/// columns a later filter may read (#5200). In parentheses the function makes
/// one column, which has a place.
#[test]
fn a_function_of_several_columns_is_a_box() {
    let written = |query: &str| lower(query).unwrap().module.write();
    for (operator, query) in [
        ("extend", "T | extend series_stats(l)"),
        ("serialize", "T | serialize series_stats(l)"),
        ("project", "T | project a = (series_fft(l))"),
        ("project", "T | project (a, b) = series_fft(l)"),
        ("distinct", "T | distinct series_fft(l)"),
        ("summarize", "T | summarize count() by a = series_fft(l)"),
        ("print", "print series_fft(dynamic([1])), 5"),
    ] {
        let module = written(&format!("{query} | where x > 1"));
        assert!(
            module.contains(&format!(r#""box":"{operator}""#)),
            "{query}: {module}"
        );
    }
    let module = written("T | extend (series_fft(l)) | where Column1 > 1");
    assert!(!module.contains(r#""box":"extend""#), "{module}");
    let module = written("T | summarize make_bag(p) by k");
    assert!(module.contains(r#"["bag_p","#), "{module}");
}

/// No column and no source of a module has a blank name. The stage that writes
/// one is a box, which holds its text; `events` is never read for it.
#[test]
fn a_blank_name_is_a_box() {
    for (of, query) in [
        ("extend", "T | extend ['']=1"),
        ("project", "T | project ['']"),
        ("summarize", "T | summarize count() by ['']"),
        ("kql", "[''] | where a == 1"),
    ] {
        let lowered = lower(query).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(
            module.contains(&format!(r#""box":"{of}""#)),
            "{query}: {module}"
        );
        assert!(!module.contains(r#""name":"events""#), "{query}: {module}");
    }
}

/// A renamed column takes the place of one that is renamed too, also where the
/// columns of the table are not known. One that stays may not be taken.
#[test]
fn a_rename_is_a_box_only_where_a_name_is_taken() {
    for (query, boxed) in [
        ("T_CL | project-rename a=b, b=a", false),
        ("T_CL | where c_s == a_s | project-rename c_s=a_s", false),
        ("T_CL | project-rename c=a, c=b", true),
        ("datatable(a:int, b:int)[1, 2] | project-rename a=b", true),
    ] {
        let lowered = lower(query).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert_eq!(
            module.contains(r#""box":"project-rename""#),
            boxed,
            "{query}: {module}"
        );
    }
}

/// Of two lists of one name Kusto calls the second `x1`.
#[test]
fn an_mv_apply_of_two_lists_of_one_name_reads_both() {
    for stages in ["extend n = 1", "summarize n = count()"] {
        let query = format!("T | mv-apply x = a, x = b on ({stages})");
        let module = lower(&query).unwrap().module.write();
        assert!(!module.contains(r#""box":"mv-apply""#), "{query}: {module}");
        assert!(module.contains(r#""x1""#), "{query}: {module}");
    }
}

/// A table that is not read keeps its text in the box.
#[test]
fn a_datatable_that_is_a_box_keeps_its_text() {
    let query = "datatable(a:int, a:int)[41, 42]";
    let module = lower(query).unwrap().module.write();
    assert!(module.contains(r#""box":"datatable""#), "{module}");
    assert!(module.contains("[41, 42]"), "{module}");
}

/// `parse_json` leaves a dynamic value as it is, and reads a text. What a box
/// gives is not known to be dynamic.
#[test]
fn a_box_is_not_taken_for_a_dynamic_value() {
    for (of, query) in [
        (".", "T | extend y = parse_json($left.x)"),
        ("toscalar", "T | extend y = parse_json(toscalar(U))"),
        ("-", "T | extend y = parse_json('a' - 1)"),
        ("count_of", "T | summarize y = parse_json(count_of(a))"),
    ] {
        let module = lower(query).unwrap().module.write();
        assert!(module.contains(&format!(r#""box":"{of}""#)), "{module}");
        assert!(module.contains(r#""call":"parse_json""#), "{module}");
    }
}

/// The columns of `U` are not known, so no plan reads its first one, and the
/// box says what it stands for.
#[test]
fn a_toscalar_that_is_a_box_keeps_its_text() {
    let module = lower("T | extend y = toscalar(U | where z == 41)");
    let module = module.unwrap().module.write();
    assert!(module.contains("U | where z == 41"), "{module}");
}

/// `dynamic([datetime(…)])` holds a value JSON has none for: it is a box, and
/// never a null. A `dynamic` within a `dynamic` is its value (#5288).
#[test]
fn a_typed_value_in_a_dynamic_is_no_null() {
    let written = |value: &str| {
        lower(&format!("print x = dynamic({value})"))
            .unwrap()
            .module
            .write()
    };
    for typed in ["datetime(2024-01-01)", "1d", "long(1)"] {
        let module = written(&format!("[{typed}, 'a']"));
        assert_ne!(module, written("[null, 'a']"), "{typed}");
        assert!(module.contains("\"box\""), "{typed}: {module}");
    }
    let nested = written("[dynamic({'a': 1})]");
    assert!(nested.contains(r#""const":[{"a":1}]"#), "{nested}");
}

#[test]
fn a_union_fills_the_texts_that_the_query_names() {
    // `LogonType` is a number in one table and a text in the other.
    let filled = |rest: &str| {
        let query = format!("union SecurityEvent, DeviceLogonEvents | where {rest}");
        let module = lower(&query).unwrap().module.write();
        module.matches(r#"["LogonType_string",{"call""#).count()
    };
    assert_eq!(filled(r#"Computer == "x""#), 0);
    assert_eq!(filled(r#"LogonType_string == "x""#), 1);
}
