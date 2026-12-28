//! The commands of fields and rows (`table`, `fields`, `rename`, `dedup`, `sort`, `head`, `tail`,
//! `rex`, `fillnull`, `mvexpand`, `makemv`): what is accepted, what is refused (code, message,
//! place), each with the verdict of Splunk 10.6.1, and the nodes that the grammar's proof does not
//! speak of. Some forms are refused on purpose although Splunk takes them: it reads them as
//! something else than they say.

#![expect(clippy::expect_used, reason = "a test: a query is small")]

use opentide_spl::analyze;
use opentide_spl::syntax::parse;

/// The errors of `query`: each code, its message, and the text it marks.
fn errors(query: &str) -> Vec<(String, String, String)> {
    analyze(query)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == opentide_core::Severity::Error)
        .map(|d| {
            let at = |c: u32| usize::try_from(c).expect("a small query");
            let marked = query
                .get(at(d.range.start.character)..at(d.range.end.character))
                .expect("a range of the query");
            (d.code.clone(), d.message.clone(), marked.to_owned())
        })
        .collect()
}

fn assert_clean(queries: &[&str]) {
    for query in queries {
        assert_eq!(errors(query), [], "{query}");
    }
}

/// One error each, or the first of them: its code, a part of its message, and what it marks.
fn assert_refused(cases: &[(&str, &str, &str, &str)]) {
    for (query, code, message, marked) in cases {
        let found = errors(query);
        let first = found.first();
        assert!(
            first.is_some_and(|(c, m, at)| c == code && m.contains(message) && at == marked),
            "{query}: {found:#?}"
        );
    }
}

const PARSE: &str = "spl_parse_error";
const ARGUMENTS: &str = "spl_command_arguments";

/// The nodes of the kind `kind` in `query`, which parses clean: the text of each.
fn texts(query: &str, kind: &str) -> Vec<String> {
    let (root, parsed) = parse(query);
    assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
    root.descendants()
        .filter(|n| format!("{:?}", n.kind()) == kind)
        .map(|n| n.text().to_string().trim().to_owned())
        .collect()
}

/// The tokens of the kind `kind` in `query`, which parses clean: the text of each.
fn tokens(query: &str, kind: &str) -> Vec<String> {
    let (root, parsed) = parse(query);
    assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
    root.descendants_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| format!("{:?}", t.kind()) == kind)
        .map(|t| t.text().to_owned())
        .collect()
}

#[test]
fn a_name_goes_to_the_next_blank_or_comma() {
    assert_clean(&[
        "| table sum(b)",
        "| table a>b",
        "| table count(eval(a=1))",
        "| table a, , b*, \"c\",",
        "| table sum(b) a-b a.b",
        "| fields a>b",
        "| fields - sum(a), b*",
        "| fields + a",
        "| fields",
        "| rename sum(*) as *",
        "| dedup sum(a) b>c",
        "| sort sum(a)",
        "| fillnull sum(a)",
        "| mvexpand a>b",
        "| makemv sum(a)",
    ]);
}

#[test]
fn what_is_no_name() {
    assert_refused(&[
        ("| table", PARSE, "expected a field", ""),
        ("| table ,", PARSE, "expected a field", ""),
        ("| table =a", PARSE, "unexpected '='", "="),
        ("| table a=b", PARSE, "unexpected '='", "="),
        ("| fields a=", PARSE, "unexpected '='", "="),
        // Splunk takes these three: a name that starts with `(`, `>`, and one that a blank or a
        // comma cuts inside its parentheses.
        ("| table (a)", PARSE, "unexpected '('", "("),
        ("| table >a", PARSE, "unexpected '>'", ">"),
        ("| table sum(a b)", PARSE, "write it in double quotes", "b"),
        ("| table sum(a,b)", PARSE, "write it in double quotes", ","),
        ("| sort num (a)", PARSE, "unexpected '('", "("),
        ("| sort x*", PARSE, "unexpected 'x*'", "x*"),
        ("| mvexpand x*", PARSE, "unexpected 'x*'", "x*"),
        ("| mvexpand a b", PARSE, "unexpected 'b'", "b"),
        (
            "| mvexpand ( a )",
            PARSE,
            "write no blank between the parentheses",
            ")",
        ),
        (
            "| mvexpand ( a)",
            PARSE,
            "write no blank between the parentheses",
            ")",
        ),
        (
            "| mvexpand (a )",
            PARSE,
            "write no blank between the parentheses",
            ")",
        ),
        ("| makemv", PARSE, "expected a field", ""),
    ]);
}

#[test]
fn rename_takes_as_to_and_an_arrow_as_words_of_their_own() {
    assert_clean(&[
        "| rename a to b",
        "| rename a TO b",
        "| rename a To b",
        "| rename a -> b",
        "| rename a->b as c",
        "| rename \"a\" as c",
        "| rename \"Processes\".* as *",
        "| rename a, as, b",
        "| rename a as b c as d",
        "| rename dst= as b",
        "| rename a=b as c",
    ]);
    assert_refused(&[
        ("| rename a", PARSE, "expected `as`", ""),
        ("| rename a->b", PARSE, "expected `as`", ""),
        ("| rename a ->b", PARSE, "expected `as`", "-"),
        ("| rename a-> b", PARSE, "expected `as`", "b"),
        ("| rename a as", PARSE, "expected a new name after `as`", ""),
        ("| rename a as\"b\"", PARSE, "expected `as`", "as"),
        ("| rename \"a\"as c", PARSE, "expected `as`", "c"),
    ]);
}

#[test]
fn rex_takes_a_pattern_without_quotes() {
    assert_clean(&[
        "| rex x(?<n>b)y",
        "| rex field=a (?<user>\\w+)",
        "| rex (?<n>a) field=b",
        "| rex \"(?<n>a)\" max_match=2",
        "| rex user=\"(?<name>.*)\"",
        "| rex offset_field=o (?<n>.)",
        "| rex mode=sed s/a/b/",
    ]);
    assert_refused(&[
        ("| rex field=a", PARSE, "expected a regular expression", ""),
        ("| rex x(?<n>b c)y", PARSE, "unexpected 'c'", "c"),
        (
            "| rex field=a \"(?<x>.)\" \"(?<y>.)\"",
            PARSE,
            "unexpected",
            "\"(?<y>.)\"",
        ),
    ]);
}

#[test]
fn dedup_and_sort_take_options_among_the_fields() {
    assert_clean(&[
        "| dedup 2 a",
        "| dedup , 2 a",
        "| dedup consecutive=t , 2 a",
        "| dedup a consecutive=t 2",
        "| dedup keepempty=t a",
        "| dedup a sortby -b +c",
        "| dedup a A",
        "| sort 0 -a",
        "| sort , 5 a",
        "| sort limit=3 , 5 a",
        "| sort 5 a limit=3",
        "| sort limit=3 5 a",
        "| sort a limit=2",
        "| sort num(a) - str(b) auto(c) ip(d)",
        "| sort NUM(a)",
        "| sort a desc",
        "| sort a d",
        "| sort a desc limit=1",
        // `desc` and `d` before any key are fields.
        "| sort desc",
        "| sort d",
    ]);
    assert_refused(&[
        ("| dedup a sortby", PARSE, "expected a sort key", ""),
        (
            "| dedup sortby a",
            PARSE,
            "expected a field before 'sortby'",
            "sortby",
        ),
        // Splunk takes these four.
        ("| sort a desc b", PARSE, "unexpected 'b'", "b"),
        ("| sort a -", PARSE, "expected a field after the sign", ""),
        ("| dedup -", PARSE, "unexpected '-'", "-"),
        ("| dedup keepevents a", PARSE, "expected `=`", "a"),
    ]);
}

#[test]
fn the_small_commands() {
    assert_clean(&[
        "| head 5",
        "| head limit=5",
        "| head (a>1) limit=5",
        "| head foo=1",
        "| tail 5",
        "| tail , limit=5 ,",
        "| fillnull",
        "| fillnull value=0",
        "| fillnull value=\"x y\" a b",
        "| fillnull a value=0",
        "| mvexpand a",
        "| mvexpand(a)",
        "| mvexpand (\"a b\")",
        "| mvexpand limit=2 a",
        "| mvexpand a limit=0",
        "| mvexpand a,",
        "| mvexpand \"a b\"",
        "| mvexpand 'ab'",
        "| makemv a",
        "| makemv delim=\",\" a",
        "| makemv DELIM=\",\" a",
        "| makemv a delim=\",\" allowempty=t setsv=f",
        "| makemv tokenizer=\"(\\w+)\" a",
    ]);
    assert_refused(&[
        ("| tail a", PARSE, "unexpected 'a'", "a"),
        ("| makemv delim a", PARSE, "expected `=`", "a"),
        // Splunk takes `value=` with no value.
        (
            "| fillnull value=",
            PARSE,
            "missing the value of the option",
            "",
        ),
    ]);
}

#[test]
fn an_option_is_one_of_the_command() {
    assert_refused(&[
        (
            "| fillnull foo=1 a",
            ARGUMENTS,
            "`fillnull` takes no option `foo`",
            "foo=1",
        ),
        (
            "| mvexpand foo=1 a",
            ARGUMENTS,
            "`mvexpand` takes no option `foo`",
            "foo=1",
        ),
        (
            "| makemv foo=1 a",
            ARGUMENTS,
            "`makemv` takes no option `foo`",
            "foo=1",
        ),
    ]);
    // A name that a `$token$` gives may be any option.
    assert_clean(&["| fillnull $k$=1", "| makemv $k$=1 a"]);
}

#[test]
fn an_option_is_written_once() {
    assert_refused(&[
        (
            "| sort limit=1 limit=2 a",
            ARGUMENTS,
            "write the option `limit` once",
            "limit=2",
        ),
        (
            "| dedup keepevents=t KEEPEVENTS=f a",
            ARGUMENTS,
            "write the option `keepevents` once",
            "KEEPEVENTS=f",
        ),
        (
            "| dedup a sortby b keepempty=t keepempty=f",
            ARGUMENTS,
            "write the option `keepempty` once",
            "keepempty=f",
        ),
        (
            "| fillnull value=a value=b",
            ARGUMENTS,
            "write the option `value` once",
            "value=b",
        ),
        (
            "| mvexpand a limit=1 limit=2",
            ARGUMENTS,
            "write the option `limit` once",
            "limit=2",
        ),
        (
            "| makemv delim=\",\" a delim=\";\"",
            ARGUMENTS,
            "write the option `delim` once",
            "delim=\";\"",
        ),
        (
            "| head limit=1 limit=2",
            ARGUMENTS,
            "write the option `limit` once",
            "limit=2",
        ),
        (
            "| head null=t null=f 5",
            ARGUMENTS,
            "write the option `null` once",
            "null=f",
        ),
        (
            "| rex field=a field=b \"(?<x>.)\"",
            ARGUMENTS,
            "write the option `field` once",
            "field=b",
        ),
    ]);
}

#[test]
fn no_blank_stands_beside_the_equals_of_an_option() {
    let cases = [
        // Splunk takes these two, and reads `limit` as a field.
        ("| sort limit = 1 a", "limit", "limit = 1"),
        ("| sort limit =1 a", "limit", "limit =1"),
        ("| dedup keepevents = t a", "keepevents", "keepevents = t"),
        ("| fillnull value = 0", "value", "value = 0"),
        ("| mvexpand limit= 1 a", "limit", "limit= 1"),
        ("| makemv delim = \",\" a", "delim", "delim = \",\""),
        ("| head limit = 1", "limit", "limit = 1"),
        ("| tail limit =2", "limit", "limit =2"),
        ("| rex field = a \"(?<x>.)\"", "field", "field = a"),
    ];
    for (query, option, marked) in cases {
        assert_refused(&[(
            query,
            ARGUMENTS,
            &format!("leave no blank beside the `=` of `{option}`"),
            marked,
        )]);
    }
}

#[test]
fn a_field_is_named_once_and_a_count_keeps_something() {
    assert_refused(&[
        (
            "| dedup a a",
            ARGUMENTS,
            "`dedup` has the field `a` twice",
            "a",
        ),
        (
            "| dedup a \"a\"",
            ARGUMENTS,
            "`dedup` has the field `a` twice",
            "\"a\"",
        ),
        (
            "| fillnull a a",
            ARGUMENTS,
            "`fillnull` has the field `a` twice",
            "a",
        ),
        ("| dedup 0 a", ARGUMENTS, "`dedup 0` keeps nothing", "0"),
        (
            "| dedup , 1.5 a",
            ARGUMENTS,
            "`dedup 1.5` keeps nothing",
            "1.5",
        ),
    ]);
}

#[test]
fn the_values_of_the_options() {
    assert_refused(&[
        (
            "| dedup keepevents=x a",
            ARGUMENTS,
            "`keepevents` must be true or false, not `x`",
            "keepevents=x",
        ),
        (
            "| sort limit=x a",
            ARGUMENTS,
            "`limit` must be a whole number from 0, not `x`",
            "limit=x",
        ),
        (
            "| mvexpand a limit=x",
            ARGUMENTS,
            "`limit` must be a whole number from 0, not `x`",
            "limit=x",
        ),
        (
            "| makemv allowempty=x a",
            ARGUMENTS,
            "`allowempty` must be true or false, not `x`",
            "allowempty=x",
        ),
        (
            "| makemv setsv=maybe a",
            ARGUMENTS,
            "`setsv` must be true or false, not `maybe`",
            "setsv=maybe",
        ),
        (
            "| makemv delim=\",\" tokenizer=\"(.)\" a",
            ARGUMENTS,
            "not by both",
            "tokenizer=\"(.)\"",
        ),
        (
            "| makemv tokenizer=\"(.)\" delim=\",\" a",
            ARGUMENTS,
            "not by both",
            "tokenizer=\"(.)\"",
        ),
        (
            "| mvexpand 'a b'",
            ARGUMENTS,
            "`mvexpand` reads `'a b'` as several names",
            "'a b'",
        ),
        (
            "| rex max_match=x \"(?<x>.)\"",
            ARGUMENTS,
            "`max_match` must be a whole number from 0, not `x`",
            "max_match=x",
        ),
        (
            "| rex mode=sed offset_field=o \"s/a/b/\"",
            ARGUMENTS,
            "`rex mode=sed` takes no `offset_field`",
            "offset_field=o",
        ),
    ]);
}

#[test]
fn a_type_of_a_sort_key_has_one_field_and_no_blank() {
    let one = "needs one field in its parentheses";
    assert_refused(&[
        ("| sort num() a", ARGUMENTS, one, "num()"),
        // Splunk takes these three.
        ("| sort num( a)", ARGUMENTS, one, "num( a)"),
        ("| sort str(a )", ARGUMENTS, one, "str(a )"),
        ("| sort ip(a, b)", ARGUMENTS, one, "ip(a, b)"),
        ("| sort num(a,b)", ARGUMENTS, one, "num(a,b)"),
    ]);
    // `sum(` is no type: `sum()` is a field's name.
    assert_clean(&["| sort sum()"]);
}

#[test]
fn a_pattern_without_quotes_names_the_fields_too() {
    assert_refused(&[
        ("| rex abc", ARGUMENTS, "`rex` sets the fields", "abc"),
        // The `=` in a pattern compares nothing.
        (
            "| rex (a=\"\")",
            ARGUMENTS,
            "`rex` sets the fields",
            "(a=\"\")",
        ),
    ]);
}

#[test]
fn a_macro_in_a_name_of_rename_hides_its_wildcards() {
    // Splunk expands the macro first: what it gives is not known here.
    assert_clean(&["| rename `old` as *", "| rename * as `new`"]);
}

#[test]
fn a_name_of_several_tokens_is_one_node() {
    assert_eq!(
        texts("| table sum(b) a>b, c", "IDENTIFIER"),
        ["sum(b)", "a>b", "c"]
    );
    assert_eq!(
        texts("| table count(eval(a=1))", "IDENTIFIER"),
        ["count(eval(a=1))"]
    );
    assert_eq!(texts("| table count(eval(a=1))", "FUNCTION_CALL").len(), 0);
    assert_eq!(texts("| fields sum(*) a*b c", "GLOB"), ["sum(*)", "a*b"]);
    assert_eq!(texts("| fields sum(*) a*b c", "IDENTIFIER"), ["c"]);
    // What is glued to a quoted name of `rename` is a node of its own.
    let query = "| rename \"Processes\".* as *";
    assert_eq!(texts(query, "STR"), ["\"Processes\""]);
    assert_eq!(texts(query, "GLOB"), [".*", "*"]);
}

#[test]
fn to_and_the_arrow_are_the_keyword_as() {
    assert_eq!(tokens("| rename a TO b", "AS_KW"), ["TO"]);
    assert_eq!(tokens("| rename a -> b", "AS_KW"), ["-", ">"]);
    assert_eq!(tokens("| rename a to b c as d", "AS_KW"), ["to", "as"]);
    // Glued to a name, the arrow is a part of it.
    assert_eq!(texts("| rename a->b as c", "IDENTIFIER"), ["a->b", "c"]);
}

#[test]
fn a_pattern_without_quotes_is_a_search_word() {
    assert_eq!(texts("| rex x(?<n>b)y", "SEARCH_WORD"), ["x(?<n>b)y"]);
    assert_eq!(texts("| rex \"(?<n>b)\"", "STR"), ["\"(?<n>b)\""]);
    assert_eq!(texts("| rex \"(?<n>b)\"", "SEARCH_WORD").len(), 0);
    // A string with more glued to it is no string: the pattern is all of it.
    let glued = "| rex \"(?<n>b)\"x";
    assert_eq!(texts(glued, "SEARCH_WORD"), ["\"(?<n>b)\"x"]);
    assert_eq!(texts(glued, "STR").len(), 0);
}

/// Splunk 10.6.1 takes all of these. The last is refused here: after `sortby` a key comes first.
#[test]
fn a_word_ends_where_splunk_ends_it() {
    assert_clean(&[
        "| rename a as`m`",
        "| dedup KEEPEMPTY a",
        "| sort -, a",
        "| rex field=a* \"(?<x>.)\"",
        "| dedup a\"a\"",
        "| fillnull \"a\"a",
    ]);
    assert_refused(&[(
        "| dedup a sortby keepempty=t b",
        PARSE,
        "unexpected '='",
        "=",
    )]);
}

#[test]
fn a_macro_alone_in_rename_is_no_item() {
    let query = "| rename `m` a as b";
    assert_eq!(texts(query, "MACRO_CALL"), ["`m`"]);
    assert_eq!(texts(query, "RENAME_ITEM"), ["a as b"]);
}

/// The counts of the command in `query`: the numbers that are its own nodes, not an option's value.
fn counts(query: &str) -> Vec<String> {
    let (root, parsed) = parse(query);
    assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
    root.descendants()
        .filter(|n| format!("{:?}", n.kind()).ends_with("_COMMAND"))
        .flat_map(|command| command.children())
        .filter(|n| format!("{:?}", n.kind()) == "NUMBER")
        .map(|n| n.text().to_string())
        .collect()
}

#[test]
fn the_count_is_the_first_number_before_any_field() {
    for (query, count) in [
        ("| dedup 2 a", "2"),
        ("| dedup , 2 a", "2"),
        ("| dedup consecutive=t , 2 a", "2"),
        ("| sort 0 -a", "0"),
        ("| sort limit=3 , 5 a", "5"),
        ("| tail , 4", "4"),
    ] {
        assert_eq!(counts(query), [count], "{query}");
    }
    // After a field, and after the count, a number is a field's name.
    for (query, numbers) in [
        ("| dedup a 2", 0),
        ("| sort a 2", 0),
        ("| dedup 2 3 a", 1),
        ("| sort 2 3", 1),
    ] {
        assert_eq!(counts(query).len(), numbers, "{query}");
    }
}

#[test]
fn desc_and_d_turn_the_order() {
    assert_eq!(tokens("| sort a desc", "DESC_KW"), ["desc"]);
    assert_eq!(tokens("| sort a D", "D_KW"), ["D"]);
    assert_eq!(tokens("| sort d", "D_KW").len(), 0);
}
