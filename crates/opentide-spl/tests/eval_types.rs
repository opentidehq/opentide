//! The types of `eval` and `where` against Splunk's own answers (#5109).

use opentide_core::Severity;
use opentide_spl::analyze;

/// The codes and messages of the errors in `query`.
fn errors(query: &str) -> Vec<(String, String)> {
    analyze(query)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| (d.code, d.message))
        .collect()
}

fn call(function: &str, shape: &str) -> String {
    let arguments: Vec<_> = shape
        .chars()
        .filter_map(|c| match c {
            'f' => Some("a"),
            'n' => Some("1"),
            's' => Some("\"s\""),
            'b' => Some("isnull(a)"),
            _ => None,
        })
        .collect();
    format!("{function}({})", arguments.join(","))
}

/// Every function with every mix of arguments that was put to Splunk: what it takes, we take.
/// What it refuses, we refuse, but for the calls that are counted: they need a value, not a type
/// (`tostring(a, "s")` names no format, `mvrange(1, 1)` is empty).
#[test]
fn every_function_takes_what_splunk_takes() {
    let measured = include_str!("data/eval_functions.txt");
    let mut lines = measured.lines().filter(|l| !l.starts_with('#'));
    let shapes: Vec<&str> = lines
        .next()
        .expect("the shapes")
        .split(' ')
        .skip(1)
        .collect();
    let mut wrong = Vec::new();
    let (mut functions, mut refused, mut missed) = (0, 0, 0);
    for line in lines {
        let (function, taken) = line.split_once(' ').unwrap_or((line, ""));
        functions += 1;
        for shape in &shapes {
            let call = call(function, shape);
            let answer = taken
                .split(' ')
                .find_map(|t| t.split_once(':').filter(|(s, _)| s == shape));
            let Some((_, answers)) = answer else {
                refused += 1;
                missed += usize::from(errors(&format!("| eval x={call}")).is_empty());
                continue;
            };
            let forms = [call.clone(), format!("1={call}"), format!("\"s\"={call}")];
            for (form, answer) in forms.iter().zip(answers.chars()) {
                let found = errors(&format!("| where {form}"));
                match (answer, found.is_empty()) {
                    ('1', false) => wrong.push((form.clone(), found)),
                    ('0', empty) => {
                        refused += 1;
                        missed += usize::from(empty);
                    }
                    _ => {}
                }
            }
        }
    }
    assert!(wrong.is_empty(), "Splunk takes these: {wrong:#?}");
    assert_eq!((functions, refused, missed), (123, 15215, 561));
}

/// Each with the text its message holds.
#[test]
#[expect(clippy::too_many_lines, reason = "one row a rule")]
fn what_splunk_refuses_is_an_error() {
    let mismatch = "spl_type_mismatch";
    for (expression, code, says) in [
        (
            r#"strftime(_time,"%H")>5"#,
            mismatch,
            "`strftime(_time,\"%H\")` is a text and `5` is a number",
        ),
        (
            "substr(a,1,2)=10",
            mismatch,
            "`=` compares two values of one type",
        ),
        (
            "foo.bar > 5",
            mismatch,
            "write `'foo.bar'` for the field `foo.bar`",
        ),
        (
            "foo.bar*2 > 5",
            mismatch,
            "write `'foo.bar'` for the field `foo.bar`",
        ),
        ("(foo.bar)*2 > 5", mismatch, "`*` takes numbers"),
        ("a.b/2-1=1", mismatch, "`-` takes numbers"),
        ("1-a.b=1", mismatch, "is a text and `1` is a number"),
        ("-lower(a)=1", mismatch, "`-` takes a number"),
        ("\"x\"+1=1", mismatch, "`+` takes two numbers or two texts"),
        (
            "a+b+\"s\"-c=1",
            mismatch,
            "what is before it is a text and `c` is a value",
        ),
        (
            "isnull(a).\"x\"=\"1\"",
            mismatch,
            "`.` joins texts and numbers",
        ),
        (
            "a.isnull(b)=\"1\"",
            mismatch,
            "`isnull` returns a condition",
        ),
        ("a.len(5)=\"1\"", mismatch, "argument 1 of `len`"),
        ("round(a) LIKE \"1%\"", mismatch, "`LIKE` takes texts"),
        ("isnull(a)>isnull(b)", mismatch, "`>` compares"),
        ("isnull(a)=1", mismatch, "is a condition (true or false)"),
        ("a=null()", mismatch, "`null()` is null"),
        (
            "user",
            mismatch,
            "`where` needs a condition, and `user` is a value",
        ),
        (
            "json_extract(a,\"b\")",
            mismatch,
            "`where` needs a condition",
        ),
        (
            "a=1 AND user",
            mismatch,
            "`AND` takes conditions, and `user` is a value",
        ),
        (
            "user OR a=1",
            mismatch,
            "`OR` takes conditions, and `user` is a value",
        ),
        ("NOT user", mismatch, "`NOT` takes conditions"),
        (
            "if(user,1,2)=1",
            mismatch,
            "argument 1 of `if` must be a condition",
        ),
        ("if(a=1,1,2)=\"1\"", mismatch, "`if(a=1,1,2)` is a number"),
        (
            "case(a=1,\"x\",b=1,\"y\")=1",
            mismatch,
            "is a text and `1` is a number",
        ),
        ("abs(max(\"s\",\"t\"))=1", mismatch, "argument 1 of `abs`"),
        (
            "len(foo.bar*2)=len(5)",
            mismatch,
            "argument 1 of `len` must be a text",
        ),
        (
            "x IN (1, len(5))",
            mismatch,
            "argument 1 of `len` must be a text",
        ),
        (
            "like(a)",
            "spl_function_arguments",
            "`like` takes 2 arguments, and this call has 1",
        ),
        (
            "round()=1",
            "spl_function_arguments",
            "`round` takes 1 or 2 arguments",
        ),
        (
            "now(1)=1",
            "spl_function_arguments",
            "`now` takes no arguments",
        ),
        (
            "case(a=1)=1",
            "spl_function_arguments",
            "`case` takes arguments in pairs",
        ),
        (
            "coalesce(a)=1",
            "spl_function_arguments",
            "`coalesce` takes at least 2 arguments",
        ),
        ("lenn(a)=1", "spl_unknown_function", "did you mean `len`?"),
        (
            "values(a)=1",
            "spl_unknown_function",
            "an aggregate of `stats`",
        ),
        ("a > - 1", "spl_parse_error", "write `-1`"),
        (
            "NOT(a=1)",
            "spl_unknown_function",
            "put a space after `NOT` to negate",
        ),
        ("NOT a=1=2", "spl_parse_error", "unexpected"),
        ("NOT a IN (1) IN (2)", "spl_parse_error", "unexpected"),
        (
            "NOT NOT isnull(a)",
            "spl_parse_error",
            "no negation right after another",
        ),
        (
            "a = NOT isnull(b)",
            "spl_parse_error",
            "put it in parentheses, `(NOT isnull(b))`",
        ),
    ] {
        let found = errors(&format!("index=main | where {expression}"));
        assert!(
            matches!(found.as_slice(), [(c, m)] if c == code && m.contains(says)),
            "{expression}: {found:#?}"
        );
    }
    for (command, code, says) in [
        ("eval x=(a=1)", mismatch, "write `if((a=1), 1, 0)`"),
        ("eval x=len(5), y=len(6)", mismatch, "argument 1 of `len`"),
        (
            "append [ | makeresults | eval x=len(5) ]",
            mismatch,
            "argument 1 of `len`",
        ),
    ] {
        let found = errors(&format!("index=main | {command}"));
        assert!(
            found
                .first()
                .is_some_and(|(c, m)| c == code && m.contains(says)),
            "{command}: {found:#?}"
        );
    }
}

/// All taken by Splunk 10.6.1.
#[test]
fn what_splunk_takes_is_no_error() {
    for expression in [
        "a=1",
        "a=\"1\"",
        "'foo.bar' > 5",
        "foo.bar=\"x\"",
        "foo.bar=baz",
        "foo.bar*2=\"x\"",
        "1-foo.bar=\"x\"",
        "-foo.bar=\"x\"",
        "a.round(b)*2=\"s\"",
        "a+b=1",
        "a+b=\"s\"",
        "a+-b=1",
        "a= -1",
        "json_extract(a,\"b\")=1",
        "NOT json_extract(a,\"b\")",
        "json_extract(a,\"b\")=isnull(c)",
        "coalesce(isnull(a), isnull(b))",
        "NOT nullif(a, b)",
        "if(isnull(a),1,\"s\")=1",
        "if(isnull(a),null(),1)=1",
        "NOT (NOT isnull(a))",
        "isnull(a) = (NOT isnull(b))",
        "$a$ > 1",
        "len($a$)=1",
        "`m` > 1",
        "len(`m`)=1",
        "a.len(b)=\"s\"",
        "ISNULL(a)",
        "x IN (lower(a), \"b\".c, a=1, (1), -2.5, NOT isnull(a))",
        "x IN (y IN (1))",
        "x IN ()",
        "in(x, 1, \"s\")",
        "max(null(), 1)=1",
    ] {
        let found = errors(&format!("index=main | where {expression}"));
        assert!(found.is_empty(), "{expression}: {found:#?}");
    }
}

/// `IN` lists expressions between commas; a search's own `IN` is another list.
#[test]
fn an_in_list_of_an_expression_has_commas() {
    for list in ["1 2", "\"a\" \"b\"", "1,,2", "1,", ",1", "x*"] {
        assert!(
            !errors(&format!("| where a IN ({list})")).is_empty(),
            "{list}"
        );
    }
    assert!(errors("search a IN (x*, y z)").is_empty());
}

/// A function that opentide does not know is a warning: a later Splunk may have it.
#[test]
fn an_unknown_function_is_a_warning() {
    let found = analyze("index=main | eval x=frobnicate(a)").diagnostics;
    assert!(
        matches!(found.as_slice(), [d] if d.code == "spl_unknown_function" && d.severity == Severity::Warning),
        "{found:#?}"
    );
}

/// One pass over the tree: a long chain and a deep nest cost no more a node.
#[test]
fn long_and_deep_expressions_are_checked() {
    let chain = format!("| where a=1{}", " OR len(5)=1".repeat(5_000));
    assert_eq!(errors(&chain).len(), 5_000);
    let deep = format!("| eval x={}len(5){}", "abs(".repeat(60), ")".repeat(60));
    assert_eq!(errors(&deep).len(), 1);
}

/// An operator with no operand is one error, there: what follows it is still read.
#[test]
fn a_doubled_operator_is_one_error() {
    for (query, before) in [
        ("| where a=1 AND AND b=1", "AND"),
        ("| where (a=1 AND AND b=1)", "AND"),
        ("| eval x=if(a=1 AND AND b=1, 1, 2)", "AND"),
        ("| eval x=round(a * / b, 2)", "/"),
        ("| eval x=\"a\" . . \"b\"", "."),
    ] {
        let found = errors(query);
        let says = format!("expected an expression after the operator before '{before}'");
        assert!(
            matches!(found.as_slice(), [(c, m)] if c == "spl_parse_error" && m.contains(&says)),
            "{query}: {found:#?}"
        );
    }
}

/// Each of `queries` that is refused where it is not to be, or taken where it is.
fn misread<'q>(queries: &[&'q str], refused: bool) -> Vec<&'q str> {
    let wrong = |query: &&str| errors(query).is_empty() == refused;
    queries.iter().copied().filter(|q| wrong(q)).collect()
}

/// A `+` before a value changes nothing: it is what it was, a text and a condition too.
#[test]
fn a_plus_is_taken_before_anything() {
    let taken = [
        "| where a=+\"x\"",
        "| where +(a=1) AND b=1",
        "| where +isnull(a)",
        "| where +a.b=\"x\"",
        "| eval b=+upper(\"x\")",
        "| eval b=+null()",
        "| eval b=\"x\"++b",
        "| eval b=+b+\"x\"",
        "| eval b=\"y\".+\"x\"",
        "| eval b=upper(+a)",
        "| eval b=2*+a.b",
    ];
    assert_eq!(misread(&taken, false), Vec::<&str>::new());
    let refused = [
        "| where a=-\"x\"",
        "| where +a",
        "| where 1=+\"x\"",
        "| where +a.b=1",
        "| where -a LIKE \"x\"",
        "| eval b=+true()",
        "| eval b=1++\"x\"",
        "| eval b=+\"x\"*2",
        "| eval b=1*+upper(a)",
        "| eval b=+a.b*+\"x\"",
        "| eval b=\"x\"+-a.b",
        "| eval b=-a.b+-a.b",
        "| eval b=upper(+1)",
        "| eval b=abs(+\"x\")",
    ];
    assert_eq!(misread(&refused, true), Vec::<&str>::new());
}

/// In a reset's condition a text in quotes may be a number, as a field may. `eval` and `where`
/// refuse the same.
#[test]
fn a_reset_takes_a_text_for_a_number() {
    let reset = |condition: &str| format!("a | streamstats count reset_after=({condition})");
    let of = |conditions: &[&str], refused: bool| -> Vec<String> {
        let queries = conditions.iter().map(|c| reset(c));
        queries
            .filter(|q| errors(q).is_empty() == refused)
            .collect()
    };
    let taken = [
        "1=\"x\"",
        "\"x\"=1",
        "1<\"x\"",
        "a=1 AND 1=\"x\"",
        "1+\"x\"=2",
        "-\"x\"=1",
        "abs(\"x\")=1",
        "1=if(a=1,\"x\",\"y\")",
        "+upper(\"x\")=\"a\"",
    ];
    assert_eq!(of(&taken, false), Vec::<String>::new());
    assert!(errors("a | streamstats count reset_before=1=\"x\"").is_empty());
    let refused = [
        "\"x\"",
        "NOT \"x\"",
        "\"x\" OR a=1",
        "upper(\"x\")=1",
        "\"x\".\"y\"=1",
        "abs(upper(\"x\"))=1",
        "\"x\"=(a=1)",
        "1 LIKE \"x\"",
    ];
    assert_eq!(of(&refused, true), Vec::<String>::new());
    // Only there: not in a command after it, nor before.
    let beside = "| where 1=\"x\" | streamstats count reset_after=(1=\"x\")";
    assert_eq!(errors(beside).len(), 1);
    let beside = "a | streamstats count reset_after=(1=\"x\") | where 1=\"x\"";
    assert_eq!(errors(beside).len(), 1);
}
