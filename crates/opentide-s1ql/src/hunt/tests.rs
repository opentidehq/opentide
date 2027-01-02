use opentide_parse::ast::AstNode;

use super::seen_to::seen_to;
use super::*;
use crate::reading::{Against, Held, Literal, Part, Says, What};

fn hunt(query: &str) -> Hunt {
    let (root, error) = crate::tree(query, true);
    assert!(error.is_none(), "{query}: {error:?}");
    read(&crate::ast::Query::cast(root).unwrap()).unwrap()
}

/// A part, written short: a column is `~name:what`, with a `!` where it is a copy.
fn say(of: &Part) -> String {
    let all = |of: &[Part]| {
        let parts: Vec<String> = of.iter().map(|of| format!(" {}", say(of))).collect();
        parts.concat()
    };
    match &of.says {
        Says::All(of) => format!("(and{})", all(of)),
        Says::Any(of) => format!("(or{})", all(of)),
        Says::Not(of) => format!("(not {})", say(of)),
        Says::Minus(of) => format!("(- {})", say(of)),
        Says::Math(a, op, b) => format!("({op:?} {} {})", say(a), say(b)),
        Says::Compare(of, sign, Against::Part(with)) => {
            format!("({sign:?} {} {})", say(of), say(with))
        }
        Says::Compare(of, sign, Against::List(with)) => {
            let with: Vec<_> = with.iter().map(|(of, _)| literal_of(of)).collect();
            format!("({sign:?} {} [{}])", say(of), with.join(" "))
        }
        Says::Each(every, of) => format!("({}{})", if *every { "all" } else { "any" }, all(of)),
        Says::Call(f, _, of) => format!("({f:?}{})", all(of)),
        Says::Field(name) => name.clone(),
        Says::Column(name, Held { what, own }) => {
            let what = what.map_or(String::new(), |what: What| format!(":{what:?}"));
            format!("~{name}{what}{}", if *own { "!" } else { "" })
        }
        Says::Element(name) => format!("@{name}"),
        Says::Either(_, a, b) => format!("(either {} {})", say(a), say(b)),
        Says::Choose(when, a, b) => format!("(if {} {} {})", say(when), say(a), say(b)),
        Says::Over(over, list, name, asked) => {
            format!("({over:?} {} {name} {})", say(list), say(asked))
        }
        Says::Found(n) => format!("#{n}"),
        Says::Literal(of) => literal_of(of),
        says => format!("{says:?}"),
    }
}

fn literal_of(of: &Literal) -> String {
    match of {
        Literal::Text(text) => format!("'{text}'"),
        Literal::Number(digits) => digits.clone(),
        Literal::Bool(is) => is.to_string(),
        Literal::Null => "null".to_owned(),
    }
}

fn sets(of: &[Set]) -> String {
    of.iter()
        .map(|set| format!("{}={}", set.name, say(&set.value)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The command at a place of a query.
fn stage_of(query: &str, n: usize) -> Stage {
    hunt(query).stages.swap_remove(n)
}

/// What the filter that ends a query says.
fn last(query: &str) -> String {
    let hunt = hunt(query);
    match &hunt.stages.last().unwrap().does {
        Does::Filter(part) => say(part),
        does => panic!("{query}: {does:?}"),
    }
}

/// The values a `let` that ends a query sets.
fn lets(query: &str) -> String {
    let hunt = hunt(query);
    match &hunt.stages.last().unwrap().does {
        Does::Let(set, _) => sets(set),
        does => panic!("{query}: {does:?}"),
    }
}

fn events(query: &str) -> String {
    match hunt(query).start {
        Start::Events(Some(filter), _) => say(&filter),
        start => panic!("{query}: {start:?}"),
    }
}

fn check(of: fn(&str) -> String, cases: &[(&str, &str)]) {
    for (query, says) in cases {
        assert_eq!(&of(query), says, "{query}");
    }
}

#[test]
fn a_name_is_a_field_until_a_command_makes_a_column_of_it() {
    check(
        last,
        &[
            (
                "| filter src.process.name = 'x'",
                "(Eq src.process.name 'x')",
            ),
            // A `let` that copies a field keeps what is converted for it.
            (
                "| let a = src.process.name | filter a = 'x'",
                "(Eq ~a:Text! 'x')",
            ),
            (
                "| let a = src.process.name | let b = a | filter b = 'x'",
                "(Eq ~b:Text! 'x')",
            ),
            // Not of a name that the same `let` has set, nor after a `columns`.
            (
                "| let src.process.name = 1, b = src.process.name | filter b = 'x'",
                "(Eq ~b 'x')",
            ),
            (
                "| let a = src.process.name | columns a = message | filter a = 'x'",
                "(Eq ~a:Text 'x')",
            ),
            ("| let a = 1 | filter a = b", "(Eq ~a:Number b)"),
            (
                "| let src.process.name = 1 | filter src.process.name = 1",
                "(Eq ~src.process.name:Number 1)",
            ),
            ("| filter timestamp > 1", "(Gt timestamp 1)"),
            // After a `group` no name is a field of the event.
            (
                "| group c = count() by endpoint.name | filter endpoint.name = c and timestamp > 1",
                "(and (Eq ~endpoint.name:Text ~c:Number) (Gt ~timestamp 1))",
            ),
            (
                "| columns t = timestamp | filter t > 1 and x = 1",
                "(and (Gt ~t:Time 1) (Eq ~x 1))",
            ),
            // What is compared with a column stands after it.
            ("| let a = 1 | filter 5 < a", "(Gt ~a:Number 5)"),
        ],
    );
}

#[test]
fn inside_an_aggregate_a_field_is_a_column_that_nothing_is_converted_for() {
    let agg = |query: &str| {
        let Some(Does::Group(group)) = hunt(query).stages.pop().map(|stage| stage.does) else {
            panic!("{query}");
        };
        let when: Vec<String> = group.aggs[0].when.iter().map(say).collect();
        match &group.aggs[0].gives {
            Gives::Count => when.join(" "),
            Gives::Sum(of) | Gives::Min(of) => say(of),
            gives => format!("{gives:?}"),
        }
    };
    check(
        agg,
        &[
            ("| group a = sum(tgt.file.size)", "~tgt.file.size:Number"),
            ("| group a = min(timestamp)", "~$time:Time"),
            (
                "| group a = count(src.process.name)",
                "~src.process.name:Text",
            ),
            (
                "| group a = count(tgt.file.size = '1')",
                "(Eq ~tgt.file.size:Number '1')",
            ),
            (
                "| let a = tgt.file.size | group n = count(a = '1')",
                "(Eq ~a:Number '1')",
            ),
            // But in the list of an `in` it is.
            (
                "| group a = count(tgt.file.size in ('1'))",
                "(In(true) tgt.file.size ['1'])",
            ),
        ],
    );
}

#[test]
fn a_null_is_asked_for_where_sentinelone_accepts_it() {
    check(
        last,
        &[
            ("| filter a == null", "(Eq a null)"),
            ("| filter not (a = null)", "(not (Eq a null))"),
            ("| limit | filter a == null", "(not (Ne a null))"),
            (
                "| group c = count() by a | filter a = null or c = 1",
                "(or (not (Ne ~a null)) (Eq ~c:Number 1))",
            ),
            (
                "| filter any(a, b) == null",
                "(or (not (Ne a null)) (not (Ne b null)))",
            ),
            (
                "| filter all(a, b) == null",
                "(and (not (Ne a null)) (not (Ne b null)))",
            ),
        ],
    );
    // In a value it is accepted anywhere.
    assert_eq!(lets("| let x = a == null"), "x=(not (Ne a null))");
    assert_eq!(events("a = null"), "(Eq a null)");
    let value = last("| filter (a == null ? 1 : 2) = 1");
    assert_eq!(value, "(Eq (if (not (Ne a null)) 1 2) 1)");
}

#[test]
fn a_shortcut_of_the_initial_filter_is_its_fields() {
    let md5 = events("#md5 = 'x'");
    assert!(
        md5.starts_with("(Eq (any ") && md5.ends_with(" Shortcut) 'x')"),
        "{md5}"
    );
    assert!(md5.contains("tgt.file.md5"), "{md5}");
    // After a pipe it is none of them.
    assert_eq!(last("| filter #md5 = 'x'"), "(Eq Shortcut 'x')");
    assert_eq!(last("a = 1 | filter #md5 = 'x'"), "(Eq Shortcut 'x')");
    assert_eq!(events("#nothing = 'x'"), "(Eq Shortcut 'x')");
}

#[test]
fn a_let_may_read_what_it_has_just_assigned() {
    check(
        lets,
        &[
            ("| let a = 1, b = a", "a=1, b=(either a 1)"),
            (
                "| let a = 1 | let a = 'x', b = a + 'y'",
                "a='x', b=(Plus (either ~a:Number 'x') 'y')",
            ),
        ],
    );
    // What one reads of another does not grow without end.
    let chain: Vec<String> = (1..30)
        .map(|n| format!("a{n} = a{} + a{}", n - 1, n - 1))
        .collect();
    let query = format!("| let a0 = 1, {}", chain.join(", "));
    let made = lets(&query);
    assert!(made.contains("a4=(Plus Other(Deep) Other(Deep))"), "{made}");
    assert!(made.len() < 20_000, "{}", made.len());
}

/// A `let` that reads what is of the whole table, which is assigned beside it, is said (#6135).
#[test]
fn a_let_may_read_what_it_assigns_of_the_whole_table() {
    for query in [
        "| let a = overall_avg(x), d = x - a",
        "| let p = percent_of_total(x), d = p > 5",
        "| let p = running_percent(x), d = p > 5",
        "| let p = percent_of_total(x * y), d = p > 5",
        "| let a = overall_avg(x), d = (x - a) / a * 100",
    ] {
        let made = lets(query);
        assert!(!made.contains("Other"), "{made}");
    }
    // One more level around it is too many, and is said in a `let` of its own.
    let deep = "| let a = overall_avg(x), d = abs((x - a) / 2)";
    assert!(lets(deep).contains("Other(Deep)"), "{}", lets(deep));
    let apart = "| let a = overall_avg(x) | let d = abs((x - a) / 2)";
    assert!(!lets(apart).contains("Other"), "{}", lets(apart));
}

/// The columns of the whole table that a command reads.
fn windows(stage: &Stage) -> Vec<String> {
    stage
        .windows
        .iter()
        .map(|w| {
            let of = w.of.as_ref().map_or(String::new(), say);
            format!("{} {:?} {of} {}", w.column, w.gives, w.so_far)
        })
        .collect()
}

#[test]
fn what_is_of_the_whole_table_is_a_column_of_its_own() {
    let stage = stage_of(
        "| group n = count() by x | let a = percent_of_total(n), b = running_percent(n), \
         c = overall_count(), d = overall_sum(n)",
        1,
    );
    let Does::Let(set, _) = &stage.does else {
        panic!("{stage:?}");
    };
    // No page says what a part of a total of 0 is: null, or what `/` gives.
    assert_eq!(
        sets(set),
        "a=(if (Eq ~$table0:Number 0) (either (Abs null) (Over ~n:Number ~$table0:Number)) \
         (Percent ~n:Number ~$table0:Number)), \
         b=(if (Eq ~$table2:Number 0) (either (Abs null) (Over ~$table1:Number ~$table2:Number)) \
         (Percent ~$table1:Number ~$table2:Number)), \
         c=~$table3:Number, d=~$table4:Number"
    );
    assert_eq!(
        windows(&stage),
        [
            "$table0 Sum ~n:Number false",
            "$table1 Sum ~n:Number true",
            "$table2 Sum ~n:Number false",
            "$table3 Count  false",
            "$table4 Sum ~n:Number false",
        ]
    );
    // A `group` takes none.
    let grouped = stage_of("| group a = count() by b = overall_count()", 0);
    assert!(grouped.windows.is_empty(), "{grouped:?}");
}

/// No page says what an aggregate over the table makes of a text among its values, nor of no
/// value at all (#6135).
#[test]
fn what_no_page_says_of_the_whole_table_is_open() {
    let of_x = "(if (IsText x) 1 0)";
    let reads = "(if (Eq (either 0 ~$table1:Number) 0)";
    let nothing = "(if (not (Ne ~$table0";
    for (query, value, columns) in [
        (
            "| let a = overall_sum(x)",
            format!("{reads} ~$table0:Number (Number 'NaN'))"),
            vec![
                "$table0 Sum x false".to_owned(),
                format!("$table1 Sum {of_x} false"),
            ],
        ),
        (
            "| let a = running_sum(x)",
            format!("{reads} ~$table0:Number (Number 'NaN'))"),
            vec![
                "$table0 Sum x true".to_owned(),
                format!("$table1 Sum {of_x} true"),
            ],
        ),
        (
            "| let a = overall_avg(x)",
            format!(
                "{reads} {nothing}:Number null)) (either (Abs null) (Number 'NaN')) \
                 ~$table0:Number) (Number 'NaN'))"
            ),
            vec![
                "$table0 Mean x false".to_owned(),
                format!("$table1 Sum {of_x} false"),
            ],
        ),
        (
            "| let a = overall_max(x)",
            format!(
                "{reads} {nothing} null)) (either (Abs null) (Number 'NaN')) ~$table0) \
                 (Number 'NaN'))"
            ),
            vec![
                "$table0 Max x false".to_owned(),
                format!("$table1 Sum {of_x} false"),
            ],
        ),
        (
            "| let a = overall_min(tgt.file.size)",
            format!("{nothing}:Number null)) (either (Abs null) (Number 'NaN')) ~$table0:Number)"),
            vec!["$table0 Min tgt.file.size false".to_owned()],
        ),
    ] {
        assert_eq!(lets(query), format!("a={value}"), "{query}");
        assert_eq!(windows(&stage_of(query, 0)), columns, "{query}");
    }
}

/// How often a command asks whether a text is among the values of its windows.
fn texts_asked(stage: &Stage) -> usize {
    let windows = windows(stage);
    windows.iter().filter(|w| w.contains("IsText")).count()
}

/// `NaN` is a text among the values, and what surely holds none is not asked for one (#6135).
#[test]
fn a_text_is_asked_for_where_one_may_be() {
    let asked = |query: &str| {
        let stages = hunt(query).stages;
        let stage = stages.last().unwrap();
        assert!(!matches!(stage.does, Does::Unread(_)), "{query}");
        // A `running_min` or a `running_max` is what the lowering is not proved for.
        for window in &stage.windows {
            let extreme = matches!(window.gives, Whole::Min | Whole::Max);
            assert!(!(extreme && window.so_far), "{query}: {window:?}");
        }
        texts_asked(stage)
    };
    for one in [
        "| let a = overall_sum(x)",
        "| let a = running_sum(x)",
        "| let a = percent_of_total(x)",
        "| let a = running_percent(x)",
        "| let a = overall_sum(src.process.name)",
        "| let a = overall_sum(number(x))",
        "| let a = overall_max(tgt.file.size / 2)",
        "| let n = number(x) | let a = overall_sum(n)",
        "| let n = -tgt.file.size | let a = overall_sum(n)",
        "| let n = min(tgt.file.size, number(x)) | let a = overall_sum(n)",
        "| let n = a ? 1 : number(x) | let a = overall_sum(n)",
        "| group n = sum(x) by k | let a = overall_sum(n)",
        "| group n = avg(tgt.file.size) by k | let a = overall_sum(n)",
        "| group n = max(tgt.file.size) by k | let a = overall_sum(n)",
        "| top 5 n = min(tgt.file.size) by k | let a = overall_sum(n)",
        "| let n = overall_sum(x) | let a = overall_sum(n)",
        "| union (| let n = 1), (| let n = number(x)) | let a = overall_sum(n)",
    ] {
        assert_eq!(asked(one), 1, "{one}");
    }
    for none in [
        "| let a = overall_count()",
        "| let a = overall_sum(tgt.file.size)",
        "| let a = overall_max(timestamp)",
        "| let a = overall_sum(x == y ? 1 : -1)",
        "| let a = overall_sum(min(tgt.file.size, 5))",
        "| let a = overall_max(running_sum(tgt.file.size))",
        "| let n = tgt.file.size | let a = overall_sum(n)",
        "| group n = count() by k | let a = percent_of_total(n)",
        "| group n = estimate_distinct(x) by k | let a = percent_of_total(n)",
        "| group n = sum(tgt.file.size) by k | let a = running_percent(n)",
        "| let n = overall_sum(tgt.file.size) | let a = overall_sum(n)",
        "| group n = any(tgt.file.size) by k | let a = overall_sum(n)",
        "| top 5 count() by k | let a = overall_sum(rank)",
        "| union (| let n = 1), (| let n = 2) | let a = overall_sum(n)",
    ] {
        assert_eq!(asked(none), 0, "{none}");
    }
}

/// The reference calls comparing a number and a text undefined: which of them a `sort` has
/// first is open, and a null stays where the key itself puts it (#6135).
#[test]
fn a_sort_of_numbers_and_texts_is_open() {
    let keys = |query: &str| {
        let hunt = hunt(query);
        let Does::Sort(keys) = &hunt.stages.last().unwrap().does else {
            panic!("{query}");
        };
        keys.iter()
            .map(|(key, descends)| format!("{}{}", if *descends { "-" } else { "" }, say(key)))
            .collect::<Vec<_>>()
    };
    let first = "(either 0 (if (IsText a) 0 (if (not (Ne a null)) (Abs null) 1)))";
    assert_eq!(keys("| sort a"), [first, "a"]);
    assert_eq!(
        keys("| sort -a, tgt.file.size"),
        [
            format!("-{first}"),
            "-a".to_owned(),
            "tgt.file.size".to_owned()
        ]
    );
    for one in [
        "| sort src.process.name",
        "| group n = count() by a | sort -n",
        "| sort lower(a)",
        "| sort timestamp",
    ] {
        assert_eq!(keys(one).len(), 1, "{one}");
    }
    // The same is asked of the `NaN` that a calculation may give (#6157).
    for (query, why) in [
        ("| sort a", "order-of-texts"),
        ("| sort -number(a)", "order-of-nan"),
        ("| sort tgt.file.size / a", "order-of-nan"),
        (
            "| group n = count() by a | let p = percent_of_total(n) | sort -p",
            "order-of-nan",
        ),
        ("| let r = running_sum(x) | sort -r", "order-of-nan"),
    ] {
        let hunt = hunt(query);
        let Does::Sort(keys) = &hunt.stages.last().unwrap().does else {
            panic!("{query}");
        };
        let asked: Vec<_> = keys.iter().map(|(key, _)| &key.says).collect();
        assert!(
            matches!(asked[..], [Says::Either(name, ..), _] if *name == why),
            "{query}"
        );
    }
    let wide = (0..6).fold("a".to_owned(), |of, _| format!("(a ? {of} : {of})"));
    let long = format!("| sort {wide}");
    assert_eq!(keys(&long)[0], "Other(Deep)");
}

/// No page says how the elements of two arrays are paired (#6135).
#[test]
fn two_expands_in_one_let_are_not_said() {
    let query = "| let a = split(x, ',').expand(), b = split(y, ',').expand()";
    let Does::Unread(of) = stage_of(query, 0).does else {
        panic!("{query}");
    };
    assert_eq!((of.name, of.closed), ("expand", false));
    let query = "| let a = split(x, ',').expand() | let b = split(y, ',').expand()";
    for n in [0, 1] {
        assert!(matches!(stage_of(query, n).does, Does::Let(_, expand) if expand.len() == 1));
    }
}

#[test]
fn a_group_reads_its_aggregates_from_columns() {
    let query = "| group n = count(), s = abs(sum(x)) + 1, p = p999(y), q = pct(95, y), \
                 l = array_agg_distinct(z, 3), m = count(a = 1 where b = 2) by h = endpoint.name";
    let Does::Group(group) = stage_of(query, 0).does else {
        panic!("{query}");
    };
    assert_eq!(sets(&group.by), "h=endpoint.name");
    assert_eq!(sets(&group.after), "s=(Plus (Abs ~$agg1:Number) 1)");
    assert_eq!(group.names, ["h", "n", "s", "p", "q", "l", "m"]);
    let aggs: Vec<(&str, String)> = group
        .aggs
        .iter()
        .map(|agg| {
            let gives = match &agg.gives {
                Gives::Count => "count".to_owned(),
                Gives::Sum(of) => format!("sum {}", say(of)),
                Gives::Percentile(of, p) => format!("p{p} {}", say(of)),
                Gives::Set(of, most) => format!("set {} {most:?}", say(of)),
                gives => format!("{gives:?}"),
            };
            let when: Vec<String> = agg.when.iter().map(|w| format!(" {}", say(w))).collect();
            (agg.column.as_str(), gives + &when.concat())
        })
        .collect();
    assert_eq!(
        aggs,
        [
            ("n", "count".to_owned()),
            ("$agg1", "sum ~x".to_owned()),
            ("p", "p99.9 ~y".to_owned()),
            ("q", "p95 ~y".to_owned()),
            ("l", "set ~z Some(3)".to_owned()),
            ("m", "count (Eq ~a 1) (Eq ~b 2)".to_owned()),
        ]
    );
    // A list stays one after the `group`.
    assert_eq!(
        last("| group l = array_agg(x) | filter len(l) > 1"),
        "(Gt (Size ~l) 1)"
    );
    // One that picks a value holds what it picks.
    assert_eq!(
        last("| group m = max(timestamp) | filter m > 1"),
        "(Gt ~m:Time 1)"
    );
}

#[test]
fn a_hunt_has_arrays_and_functions_of_their_elements() {
    check(
        last,
        &[
            (
                "| filter len(split(a, ',')) > 1",
                "(Gt (Size (Split(false) a ',')) 1)",
            ),
            ("| filter len(a) > 1", "(Gt (Len a) 1)"),
            ("| filter array_len(a) > 1", "(Gt (Size a) 1)"),
            ("| filter min(a) > 1", "(Gt (ListMin a) 1)"),
            ("| filter min(a, 2) > 1", "(Gt (Min a 2) 1)"),
            ("| filter querystart('s') > 1", "(Gt (Start 's') 1)"),
            (
                "| filter a.array_match_any(func(x) -> x = 'y')",
                "(Any a x (Eq @x 'y'))",
            ),
            (
                "| filter len(array_map(func(x) -> lower(x), a)) > 1",
                "(Gt (Size (Map a x (Lower @x))) 1)",
            ),
            // SentinelOne takes no function inside another.
            (
                "| filter match_all(a, func(x) -> match_any(x, func(y) -> y = 1))",
                "(All a x (Computed @x Other(Lambda)))",
            ),
        ],
    );
    let Does::Let(set, expanded) = stage_of("| let a = split(x, ','), b = a.expand()", 0).does
    else {
        panic!("no let");
    };
    assert_eq!(expanded, ["b"]);
    assert_eq!(say(&set[1].value), "(either a (Split(false) x ','))");
}

#[test]
fn a_subquery_is_read_with_the_command_it_is_of() {
    let query = "src.process.name in (event.type = 'x' | group count() by src.process.name)";
    let Start::Events(Some(filter), within) = hunt(query).start else {
        panic!("{query}");
    };
    assert_eq!(say(&filter), "(In(true) src.process.name #0)");
    assert_eq!(within.len(), 1);
    assert_eq!(within[0].column, "src.process.name");
    // What a module does not say.
    for query in [
        // The query does not give the column.
        "| filter a in (| columns b = 1)",
        // Only a field of the event is compared with what is found.
        "| limit | filter a in (| columns a = 1)",
        "| columns a | filter a in (| columns a = 1)",
        "| let a = 1 | columns a | filter a in (| columns a = 1)",
        // SentinelOne refuses it, also of a field that `let` created.
        "| let a = 1 | filter a in (| columns b = 1)",
    ] {
        assert!(last(query).contains("Other(Subquery)"), "{query}");
        assert!(hunt(query).stages.last().unwrap().within.is_empty());
    }
    // "On a field created by `let` it matches nothing", a copy of a field too.
    for value in ["1", "src.process.name"] {
        let query = format!("| let a = {value} | filter a in (| columns a = 1)");
        assert!(last(&query).ends_with(" [])"), "{query}: {}", last(&query));
        assert!(hunt(&query).stages.last().unwrap().within.is_empty());
    }
}

/// On a field that a `let` overwrites, a subquery tests the stored value, which the table no
/// longer has (#6135): it is not said. It matches nothing only where the `let` created it.
#[test]
fn a_subquery_on_a_field_that_let_overwrote_is_not_said() {
    let overwritten = [
        // The catalogue has the field.
        "| let src.process.name = 'x' | filter src.process.name in (a = 1 | columns src.process.name = b)",
        "| columns a | let src.process.name = 'x' | filter src.process.name in (| columns src.process.name = 1)",
        "| let message = 'x' | filter !(message in (| columns message = 1))",
        // The query reads it before the `let`, in it, or in the subquery.
        "user = 'x' | let user = 'y' | filter user in (| columns user = 1)",
        "| let user = lower(user) | filter user in (| columns user = 1)",
        "| let user = lower(user) | let user = 'x' | filter user in (| columns user = 1)",
        "| let user = 'x' | filter user in (a = 1 | columns user)",
        "| let user = 'x' | filter user in (| union (user = 'a' | columns user), (b = 1 | columns user = b))",
        "| let user = 'x' | filter user in (| join (user = 'a' | columns user), (b = 1 | columns user = b) on user)",
        // Another command made it, and no page says whether the events have it.
        "| parse '$user$ x' from message | let user = 'x' | filter user in (| columns user = 1)",
        "| columns user = 1 | let user = 'x' | filter user in (| columns user = 1)",
        // Another command set it since.
        "| let user = 'x' | parse '$user$ x' | filter user in (| columns user = 1)",
        "| let user = 'x' | lookup user = b from t by a | filter user in (| columns user = 1)",
    ];
    for query in overwritten {
        assert!(
            last(query).contains("Other(Subquery)"),
            "{query}: {}",
            last(query)
        );
        assert!(hunt(query).stages.last().unwrap().within.is_empty());
    }
    let created = [
        "| let user = 'x' | filter user in (| columns user = 1)",
        "| let user = 'x' | let user = lower(user) | filter user in (| columns user = 1)",
        "| columns a | let user = lower(a) | filter user in (| columns user = 1)",
        // What the second assignment reads may be the first's.
        "| let user = 'x', b = user | filter user in (| columns user = 1)",
        "| let user = 'x' | filter b in (| columns b = 1) | filter user in (| columns user = 1)",
    ];
    for query in created {
        assert!(last(query).ends_with(" [])"), "{query}: {}", last(query));
    }
}

/// The times that a subquery gives are told, whatever made the column.
#[test]
fn a_subquery_of_times_is_told() {
    for (inner, counted) in [
        ("| columns timestamp", true),
        ("| group count() by timestamp", true),
        ("| limit 3 | columns timestamp", true),
        ("| group timestamp = max(timestamp) by a", true),
        ("| columns timestamp = 1", false),
        ("| columns timestamp = number(timestamp)", false),
    ] {
        let query = format!("| filter timestamp in ({inner})");
        let within = &hunt(&query).stages[0].within;
        let told: Vec<bool> = within.iter().map(|one| one.counted).collect();
        assert_eq!(told, [counted], "{query}");
    }
}

/// `len` of a list counts its elements, and what may be a list or a text is a box.
#[test]
fn the_length_of_one_of_two_lists_counts_elements() {
    let lists = "| let l = array(1, 2), m = array(3) | let n = ";
    for (value, function) in [
        ("len(a ? l : m)", "Size"),
        ("len(a ? l : null)", "Size"),
        ("len(l || m)", "Size"),
        ("len(a ? l : 'x')", "Computed"),
        ("len(l || 'x')", "Computed"),
        ("len(a ? 'x' : 'yz')", "Len"),
    ] {
        let said = lets(&format!("{lists}{value}"));
        assert!(said.starts_with(&format!("n=({function} ")), "{said}");
    }
    let query = format!("{lists}(a ? l : 'x') | let k = len(n)");
    assert!(lets(&query).starts_with("k=(Computed "), "{query}");
    let query = format!("{lists}(a ? l : m) | let k = len(n)");
    assert!(lets(&query).starts_with("k=(Size "), "{query}");
}

/// `nolimit` raises the limits wherever it stands, also in a command that is not read.
#[test]
fn a_nolimit_is_told_wherever_it_stands() {
    for (query, unlimited) in [
        ("a = 1 | limit 5", false),
        ("a = 1 | nolimit", true),
        ("a = 1 | filter b in (c = 1 | nolimit | columns b)", true),
        ("b in (c = 1 | nolimit | columns b)", true),
        (
            "| join (s = 'a' | nolimit), (s = 'b' | columns k) on k",
            true,
        ),
        (
            "| join (s = 'a' | columns k), (s = 'b' | columns k) on k",
            false,
        ),
    ] {
        assert_eq!(hunt(query).unlimited, unlimited, "{query}");
    }
}

/// A rank that would be written over a key is not said.
#[test]
fn a_top_by_a_column_named_rank_is_unread() {
    for (query, unread) in [
        ("| top 3 count() by rank", true),
        ("| top 3 count() by a", false),
    ] {
        let does = stage_of(query, 0).does;
        assert_eq!(matches!(does, Does::Unread(_)), unread, "{query}: {does:?}");
    }
}

fn columns(of: &Branch) -> String {
    of.columns
        .iter()
        .map(|c| {
            let counted = if c.counted { "#" } else { "" };
            format!("{}>{}{counted}", c.from, c.name)
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[test]
fn a_join_names_the_columns_of_its_queries() {
    let query = "| inner join a = (| columns k = 1, t = timestamp, v = 2), \
                 b = (| columns k = 1, t = 'x') on a.k = b.k, t";
    let Start::Join(join) = hunt(query).start else {
        panic!("{query}");
    };
    assert_eq!((join.keeps, join.every), (Keeps::None, false));
    assert_eq!(join.on, [["k", "t"], ["k", "t"]]);
    assert_eq!(columns(&join.queries[0]), "k>k t>t# v>v");
    assert_eq!(columns(&join.queries[1]), "k>k t>t");

    let query = "| sql left join a = (| columns k = 1, v = 2), b = (| columns k = 1, v = 3) on k \
                 | filter a.v = b.v and k = 1";
    let made = hunt(query);
    let Start::Join(join) = made.start else {
        panic!("{query}");
    };
    assert_eq!((join.keeps, join.every), (Keeps::Left, true));
    assert_eq!(columns(&join.queries[0]), "k>k v>a.v");
    assert_eq!(columns(&join.queries[1]), "k>k v>b.v");
    assert_eq!(
        last(query),
        "(and (Eq ~a.v:Number ~b.v:Number) (Eq ~k:Number 1))"
    );
}

#[test]
fn a_union_of_events_gives_their_time_message_and_what_was_defined() {
    let query = "| union (a = 1 | let x = 2), (| columns timestamp = 3) | filter timestamp > x";
    let Start::Union(_, queries) = hunt(query).start else {
        panic!("{query}");
    };
    assert_eq!(columns(&queries[0]), "x>x $time>timestamp# message>message");
    assert_eq!(columns(&queries[1]), "timestamp>timestamp");
    assert_eq!(last(query), "(Gt ~timestamp:Number ~x:Number)");

    // What was defined keeps the order of its definition.
    let query = "| union (a = 1 | let z = 2, b = 3 | let y = 4, z = 5), (| columns timestamp = 3)";
    let Start::Union(_, queries) = hunt(query).start else {
        panic!("{query}");
    };
    assert_eq!(
        columns(&queries[0]),
        "z>z b>b y>y $time>timestamp# message>message"
    );
}

#[test]
fn each_command_is_read() {
    let does = |query: &str| stage_of(query, 0).does;
    assert!(matches!(does("| columns a, b = c"), Does::Columns(set) if set.len() == 2));
    assert!(matches!(
        does("| sort lower(a), -lower(b)"),
        Does::Sort(keys) if keys.iter().map(|key| key.1).eq([false, true])
    ));
    assert_eq!(does("| limit 1_000"), Does::Limit(Some(1000)));
    assert_eq!(does("| limit"), Does::Limit(None));
    assert_eq!(does("| nolimit"), Does::Unlimited);
    assert_eq!(does("| savelookup 'x'"), Does::Save("x".to_owned()));
    let Does::Top(top) = does("| top 5 sum(x) by y") else {
        panic!("no top");
    };
    assert_eq!((top.n, top.estimated), (5, true));
    assert_eq!(top.names, ["y", "sum(x) (estimated)", "rank"]);
    assert_eq!(top.score.column, "sum(x) (estimated)");
    let Does::Parse(from, pieces) = does("| parse \"a $b=digits$ $c{regex=x{2}}$ $$\"") else {
        panic!("no parse");
    };
    assert_eq!(say(&from), "message");
    assert_eq!(
        pieces,
        [
            Piece::Text("a ".to_owned()),
            Piece::Column("b".to_owned(), Flag::Digits),
            Piece::Text(" ".to_owned()),
            Piece::Column("c".to_owned(), Flag::Regex("x{2}".to_owned())),
            Piece::Text(" $".to_owned()),
        ]
    );
    let query = "| lookup n=name, level from t by id =:anycase src.process.user, key";
    let Does::Lookup(lookup) = does(query) else {
        panic!("{query}");
    };
    assert_eq!(lookup.table, "t");
    assert_eq!(
        lookup.taken,
        [
            ("name".to_owned(), "n".to_owned()),
            ("level".to_owned(), "level".to_owned())
        ]
    );
    let by: Vec<_> = lookup
        .by
        .iter()
        .map(|key| (key.column.as_str(), key.how, say(&key.value)))
        .collect();
    assert_eq!(
        by,
        [
            ("id", How::Anycase, "src.process.user".to_owned()),
            ("key", How::Exact, "key".to_owned())
        ]
    );
    let Start::Table(name, _, columns) = hunt("| dataset 'd' | filter a = 1 | columns b").start
    else {
        panic!("no dataset");
    };
    assert_eq!((name.as_str(), columns.len()), ("d", 2));
}

#[test]
fn what_a_module_does_not_say_is_unread() {
    for (query, name, closed) in [
        ("| sort a desc", "sort", true),
        ("| columns a, a", "columns", false),
        ("| let a = 1, a = 2", "let", false),
        ("| group a = 1, a = 2", "group", false),
        ("| limit 99999999999", "limit", false),
        ("| top 3 avg(x) by y", "top", true),
        ("| top 3 count(), sum(x) by y", "top", false),
        ("| parse 'no field'", "parse", true),
        ("| parse '$a$ $a$'", "parse", true),
        ("| transpose a", "transpose", false),
        ("| compare a = 1", "compare", false),
        ("a = 1 | dataset 'x'", "dataset", true),
        ("a = 1 | union (b = 1)", "union", true),
        ("| zzz a b", "command", true),
    ] {
        let does = hunt(query).stages.pop().unwrap().does;
        assert_eq!(does, Does::Unread(Unread { name, closed }), "{query}");
    }
    for (query, name, closed) in [
        ("| datasource alerts from sentinelone", "datasource", true),
        ("| join (a = 1), (b = 1) on x", "join", false),
        (
            "| union (a = 1 | columns x), (| dataset 'd')",
            "union",
            false,
        ),
    ] {
        let start = hunt(query).start;
        let Start::Unread(unread, _) = start else {
            panic!("{query}: {start:?}");
        };
        assert_eq!(unread, Unread { name, closed }, "{query}");
    }
    // After one, the columns are not known to be anything.
    assert_eq!(
        last("| transpose a | filter timestamp == null"),
        "(Eq ~timestamp null)"
    );
    assert_eq!(last("| zzz | filter a == null"), "(not (Ne ~a null))");
}

#[test]
fn the_limits_hold() {
    let queries = |n: usize| vec!["(| columns a = 1)"; n].join(", ");
    let union = |n: usize| hunt(&format!("| union {}", queries(n))).start;
    assert!(matches!(union(10), Start::Union(..)));
    assert!(matches!(union(11), Start::Unread(..)));

    let fields = |n: usize| {
        let format: Vec<String> = (0..n).map(|n| format!("$f{n}$ ")).collect();
        let format = format.concat();
        stage_of(&format!("| parse '{format}'"), 0).does
    };
    assert!(matches!(fields(32), Does::Parse(..)));
    assert!(matches!(fields(33), Does::Unread(_)));

    // Four pipelines inside one another are read, and no fifth.
    let nested = |n: usize| {
        let mut query = "| columns a = 1".to_owned();
        for _ in 1..n {
            query = format!("| union ({query})");
        }
        format!("{:?}", hunt(&query)).contains("nesting")
    };
    assert!(!nested(4));
    assert!(nested(5));
}

/// A part says what is too deep as a box, and reading it takes little stack.
#[test]
fn deep_hunts_survive_a_small_stack() {
    let around = |open: &str, close: &str, n: usize| {
        format!("| filter {}a{}", open.repeat(n), close.repeat(n))
    };
    let queries = [
        around("overall_sum(", ")", 100),
        around("len(", ")", 100),
        around("array_map(", ", func(x) -> x)", 100),
        around("(b + ", ")", 100),
        format!("| group c = {}a{}", "sum(".repeat(100), ")".repeat(100)),
        format!(
            "{}x = 1{}",
            "a in (| columns a = ".repeat(20),
            ")".repeat(20)
        ),
        format!(
            "{}| columns a = 1{}",
            "| union (".repeat(30),
            ")".repeat(30)
        ),
    ];
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            for query in queries {
                let (root, _) = crate::tree(&query, true);
                if let Some(parsed) = crate::ast::Query::cast(root) {
                    drop(read(&parsed));
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_function_of_an_array_that_no_module_computes_keeps_its_name() {
    let does = |query: &str| format!("{:?}", stage_of(query, 0).does);
    for (query, name) in [
        ("| let a = array_map(tags, func() -> 0)", "array_map"),
        ("| let a = array_filter(tags)", "array_filter"),
        ("| let a = tags.reduce(func(x, y) -> x + y, 0)", "reduce"),
        ("| let a = array_sort_desc(tags)", "array_sort_desc"),
        ("| filter tags.expand() = 1", "expand"),
    ] {
        let said = does(query);
        let call = format!("Call(Computed, \"{name}\"");
        assert!(said.contains(&call), "{query}: {said}");
    }
}

#[test]
fn an_aggregate_that_is_not_given_what_it_takes_is_unread_under_its_name() {
    for (query, name) in [
        ("| group a = x.sum() by y", "sum"),
        ("| group a = x.min() by y", "min"),
        ("| group a = count(x, z) by y", "count"),
        ("| group a = sum() by y", "sum"),
        ("| group a = pct(200, x) by y", "pct"),
        ("| group a = array_agg(x, 0) by y", "array_agg"),
        ("| group a = hacklist(x) by y", "hacklist"),
    ] {
        let Does::Group(group) = stage_of(query, 0).does else {
            panic!("{query}");
        };
        let [agg] = group.aggs.as_slice() else {
            panic!("{query}: {:?}", group.aggs);
        };
        assert_eq!(agg.gives, Gives::Unread(name.to_owned()), "{query}");
        assert_eq!((agg.column.as_str(), agg.when.len()), ("a", 0), "{query}");
        assert_eq!(group.after, [], "{query}");
    }
    assert!(matches!(
        stage_of("| top 5 sum(x, z) by y", 0).does,
        Does::Unread(Unread { name: "top", .. })
    ));
}

/// What a `union` that starts a query says of the columns of its first branch.
fn first_branch_columns(query: &str) -> String {
    let start = hunt(query).start;
    let Start::Union(_, queries) = start else {
        panic!("{query}: {start:?}");
    };
    columns(&queries[0])
}

fn join_of(query: &str) -> Join {
    let start = hunt(query).start;
    let Start::Join(join) = start else {
        panic!("{query}: {start:?}");
    };
    join
}

fn start_unread(query: &str) -> Unread {
    let start = hunt(query).start;
    let Start::Unread(unread, _) = start else {
        panic!("{query}: {start:?}");
    };
    unread
}

/// `on k` names a column that each query has, whatever else the query gives.
#[test]
fn a_join_key_must_be_a_column_of_every_query() {
    // One column each: a column that is not the key must not stand for it.
    let join = join_of("| join (| columns k = 1), (| columns k = 2) on k");
    assert_eq!(join.on, [["k"], ["k"]]);
    let join = join_of("| join a = (| columns k = 1), b = (| columns j = 2) on a.k = b.j");
    assert_eq!(join.on, [["k"], ["j"]]);
    // One query does not have it.
    let unread = Unread {
        name: "join",
        closed: false,
    };
    assert_eq!(
        start_unread("| join (| columns k = 1), (| columns j = 2) on k"),
        unread
    );
    assert_eq!(
        start_unread("| join a = (| columns k = 1), b = (| columns j = 2) on a.k = b.k"),
        unread
    );
}

/// A key that every query has as a time is a time; one that another query has as a number
/// makes the others' a number.
#[test]
fn a_join_key_that_every_query_has_as_a_time_stays_a_time() {
    let join =
        join_of("| join (| columns v = 1, t = timestamp), (| columns w = 2, t = timestamp) on t");
    assert_eq!(columns(&join.queries[0]), "v>v t>t");
    assert_eq!(columns(&join.queries[1]), "w>w t>t");
    let join = join_of("| join (| columns v = 1, t = timestamp), (| columns w = 2, t = 'x') on t");
    assert_eq!(columns(&join.queries[0]), "v>v t>t#");
    assert_eq!(columns(&join.queries[1]), "w>w t>t");
}

#[test]
fn an_outer_join_keeps_the_rows_of_both() {
    let join = join_of("| outer join (| columns k = 1), (| columns k = 2) on k");
    assert_eq!((join.keeps, join.every), (Keeps::Both, false));
    let join = join_of("| sql outer join (| columns k = 1), (| columns k = 2) on k");
    assert_eq!((join.keeps, join.every), (Keeps::Both, true));
    assert_eq!(
        start_unread("| outer left join (| columns k = 1), (| columns k = 2) on k"),
        Unread {
            name: "join",
            closed: false
        }
    );
}

/// A `join` is of two to ten queries, a `union` of up to ten, and each is read.
#[test]
fn a_join_has_two_to_ten_queries_and_each_is_read() {
    let queries = |n: usize| {
        let queries: Vec<String> = (0..n).map(|n| format!("(| columns c{n} = 1)")).collect();
        queries.join(", ")
    };
    let closed = Unread {
        name: "join",
        closed: true,
    };
    assert_eq!(start_unread(&format!("| join {}", queries(1))), closed);
    assert_eq!(start_unread(&format!("| join {}", queries(11))), closed);
    for n in [2, 3, 9, 10] {
        let join = join_of(&format!("| join {}", queries(n)));
        assert_eq!(join.queries.len(), n);
    }
    // Four pipelines inside one another are read: the branches of one are not inside
    // each other, so every one of ten is.
    for query in [
        format!("| join {}", queries(10)),
        format!("| union {}", queries(10)),
    ] {
        let branches = match hunt(&query).start {
            Start::Join(join) => join.queries,
            Start::Union(_, queries) => queries,
            start => panic!("{query}: {start:?}"),
        };
        assert_eq!(branches.len(), 10);
        for (n, branch) in branches.iter().enumerate() {
            assert!(
                matches!(branch.hunt.start, Start::Events(None, _)),
                "{query}: {n}: {:?}",
                branch.hunt.start
            );
            assert_eq!(branch.hunt.stages.len(), 1, "{query}: {n}");
        }
    }
}

/// The names that a `join` gives its query that stands first are each of its queries'
/// once.
#[test]
fn the_columns_of_a_join_are_those_of_its_queries_each_once() {
    let query = "| union (| join (| columns k = 1, v = 2), (| columns k = 1, w = 3) on k), \
                 (| columns q = 1)";
    assert_eq!(first_branch_columns(query), "k>k v>v w>w");
}

/// A column that a command defines is added to the names the rows have, once.
#[test]
fn a_defined_column_joins_the_columns_a_query_has_once() {
    let union =
        |inner: &str| first_branch_columns(&format!("| union ({inner}), (| columns z = 1)"));
    // `lookup`.
    assert_eq!(
        union("| columns a, b | lookup a = x, c = y from t by k"),
        "a>a b>b c>c"
    );
    // `let`.
    assert_eq!(union("| columns a, b | let a = 1, c = 2"), "a>a b>b c>c");
    // `parse` replaces the column it sets.
    assert_eq!(
        union("| columns a, b | parse '$a$ $c$' from x"),
        "b>b a>a c>c"
    );
}

#[test]
fn a_lookup_key_is_compared_as_it_is_written() {
    let lookup = |query: &str| match stage_of(query, 0).does {
        Does::Lookup(lookup) => lookup
            .by
            .iter()
            .map(|key| (key.column.clone(), key.how, say(&key.value)))
            .collect::<Vec<_>>(),
        does => panic!("{query}: {does:?}"),
    };
    assert_eq!(
        lookup("| lookup c from t by a =:wildcard x"),
        [("a".to_owned(), How::Wildcard, "x".to_owned())]
    );
    assert_eq!(
        lookup("| lookup c from t by a =:cidr x, b = y"),
        [
            ("a".to_owned(), How::Cidr, "x".to_owned()),
            ("b".to_owned(), How::Exact, "y".to_owned()),
        ]
    );
    assert_eq!(
        lookup("| lookup c from t by a =:ANYCASE x"),
        [("a".to_owned(), How::Anycase, "x".to_owned())]
    );
    // What is not read: no key, two ranges, no name for a column, a mode that is not one.
    for query in [
        "| lookup c from t",
        "| lookup c from t by a =:cidr x, b =:cidr y",
        "| lookup c from t by '' = x",
        "| lookup c from t by a =:cidr x, '' = y",
        "| lookup c from t by a =:zzz x",
    ] {
        assert_eq!(
            stage_of(query, 0).does,
            Does::Unread(Unread {
                name: "lookup",
                closed: false
            }),
            "{query}"
        );
    }
}

/// `{regex=…}` ends at the brace that no backslash escapes and no `{` opened.
#[test]
fn a_parse_pattern_ends_at_the_brace_that_nothing_escapes() {
    let pieces = |format: &str| match stage_of(&format!("| parse \"{format}\""), 0).does {
        Does::Parse(_, pieces) => pieces,
        does => panic!("{format}: {does:?}"),
    };
    let regex =
        |name: &str, pattern: &str| Piece::Column(name.to_owned(), Flag::Regex(pattern.to_owned()));
    assert_eq!(pieces(r"$c{regex=a\\}b}$"), [regex("c", r"a\}b")]);
    assert_eq!(pieces(r"$c{regex=a\\\\}$"), [regex("c", r"a\\")]);
    assert_eq!(
        pieces(r"$c{regex=a{2}}$ $d{regex=b}$"),
        [
            regex("c", "a{2}"),
            Piece::Text(" ".to_owned()),
            regex("d", "b"),
        ]
    );
}

/// A `top` is of at least one group.
#[test]
fn a_top_of_no_group_is_unread() {
    assert!(matches!(
        stage_of("| top 1 count() by a", 0).does,
        Does::Top(Top { n: 1, .. })
    ));
    assert_eq!(
        stage_of("| top 0 count() by a", 0).does,
        Does::Unread(Unread {
            name: "top",
            closed: false
        })
    );
}

#[test]
fn a_name_that_begins_with_a_dollar_is_no_column() {
    // An escape writes it, and a module has columns of its own with such names.
    check(
        last,
        &[
            (r"| filter \$sort0 = 1", "(Eq Refused 1)"),
            (
                r"| group c = count() | filter \$table0 > c",
                "(Gt Refused ~c:Number)",
            ),
            (r"| filter \$time = 1", "(Eq Refused 1)"),
        ],
    );
    let boxed = |query: &str, n: usize| match stage_of(query, n).does {
        Does::Unread(of) => of.name,
        does => panic!("{query}: {does:?}"),
    };
    assert_eq!(boxed(r"| let \$sort0 = 1", 0), "let");
    assert_eq!(boxed(r"| columns \$table1 = a", 0), "columns");
    assert_eq!(
        boxed(r"| group \$agg1 = count(), b = count() + 1 by c", 0),
        "group"
    );
    assert_eq!(boxed(r"| group a = count() by \$met0 = c", 0), "group");
    assert_eq!(boxed(r"| lookup \$lookup0 = a from t by b", 0), "lookup");
    // Its rows are then a table of which nothing is known.
    assert_eq!(last(r"| let \$sort0 = 1 | filter a = 1"), "(Eq ~a 1)");
}

#[test]
fn a_group_keeps_a_column_that_it_names_without_an_aggregate() {
    let Does::Group(group) = stage_of("| let x = 1 | group x, c = count() by y", 1).does else {
        panic!("no group")
    };
    assert_eq!(group.names, ["y", "x", "c"]);
    // It is read of the new table, where what was known of the old one's `x` is not.
    assert_eq!(sets(&group.after), "x=~x");
    assert_eq!(group.aggs.len(), 1);
}

/// "timestamp" in an aggregate is the event's time, and beside one the key.
#[test]
fn a_group_reads_its_keys_beside_its_aggregates() {
    let of = |query| match stage_of(query, 0).does {
        Does::Group(group) => group,
        _ => panic!("no group"),
    };
    let group = of("| group late = timestamp - min(timestamp) by timestamp");
    assert!(
        sets(&group.after).contains("~timestamp"),
        "{}",
        sets(&group.after)
    );
    assert!(
        !sets(&group.after).contains("$time"),
        "{}",
        sets(&group.after)
    );
    assert!(format!("{:?}", group.aggs[0].gives).contains("$time"));
    let group = of("| group s = max(status) by status = timestamp");
    assert!(!format!("{:?}", group.aggs[0].gives).contains("Time"));
}

/// "If not set, each row in the first query joins with the first row in the remaining queries".
#[test]
fn a_join_without_keys_takes_the_first_row() {
    for (on, every) in [("", false), (" on k", true)] {
        let query = format!("| sql join a = (s = 'a' | columns k), b = (s = 'b' | columns k){on}");
        let Start::Join(join) = hunt(&query).start else {
            panic!("no join")
        };
        assert_eq!(join.every, every, "{query}");
    }
}

#[test]
fn a_width_of_timebucket_is_told_from_what_is_none() {
    for unit in ["1h", "h", " 5 minutes ", "30sec", "2 d", "9223372036s"] {
        assert!(super::context::is_width(unit), "{unit}");
    }
    let none = [
        "",
        "5",
        "0s",
        "1w",
        "-1h",
        "1.5h",
        "h1",
        // The number, the seconds and the nanoseconds each past an `i64`.
        "99999999999999999999s",
        "9223372036854775807d",
        "9223372037s",
    ];
    for unit in none {
        assert!(!super::context::is_width(unit), "{unit}");
    }
}

#[test]
fn a_name_of_a_function_that_gives_a_list_is_told() {
    for name in [
        "array",
        "array_from_json",
        "array_agg",
        "split",
        "array_split",
        "sort",
        "map",
    ] {
        assert!(super::calls::gives_list(name), "{name}");
    }
    for name in ["array_len", "array_get", "count", "from_json", "agg", "len"] {
        assert!(!super::calls::gives_list(name), "{name}");
    }
}

#[test]
fn a_name_of_an_aggregate_of_a_group_is_told() {
    for name in [
        "count",
        "sum",
        "avg",
        "pct",
        "p999",
        "array_agg",
        "min_by",
        "hacklist",
    ] {
        assert!(super::calls::is_aggregate(name), "{name}");
    }
    for name in ["len", "array_sum", "overall_sum", "p75"] {
        assert!(!super::calls::is_aggregate(name), "{name}");
    }
}

/// Whether `read` gave the hunt it read, and not the one it gives of a hunt it does not see to.
fn is_seen_to(of: &Hunt) -> bool {
    let refused = matches!(&of.start, Start::Unread(unread, _) if unread.name == "query");
    !refused && seen_to(of)
}

#[test]
fn every_hunt_that_is_read_is_seen_to() {
    for query in [
        "| filter src.process.name = 'x'",
        "a = 1 | filter #md5 = 'x'",
        "| let a = src.process.name | let b = a | filter b = 'x'",
        "| let a = 1, b = a",
        "| filter a == null",
        "| filter len(array_map(func(x) -> lower(x), a)) > 1",
        "| filter match_all(a, func(x) -> match_any(x, func(y) -> y = 1))",
        "| let a = split(x, ','), b = a.expand()",
        "| let a = percent_of_total(x), b = running_percent(x), c = overall_count()",
        "| let x = overall_sum(overall_max(a) + timestamp)",
        "| filter overall_min(a) < overall_avg(a)",
        "| group a = count() by b = overall_count()",
        "| group a = sum(tgt.file.size), b = min(timestamp) by c, d",
        "| group c = count() + 1, d = max(x) - min(x) by a",
        "| group x = count(tgt.file.size = '1'), y = array_agg_distinct(a, 5) by b",
        "| group count() by timestamp",
        "| group timestamp = max(timestamp) by a",
        "| let x = 1 | group x, c = count() by y",
        "| top 3 count() by a",
        "| top 3 count() by rank",
        "| top 5 sum(x) by y",
        "| top 5 max(x) by y, z",
        "| sort a, -b | limit 5",
        "| parse '$a$ $c=digits$' from x",
        "| lookup n=name, level from t by id =:anycase src.process.user, key",
        "| columns a, b = c | savelookup 'x'",
        "| dataset 'd' | filter a = 1 | columns b",
        "| join (s = 'a' | columns k), (s = 'b' | columns k) on k",
        "| join a = (| columns k = 1), b = (| columns j = 2) on a.k = b.j",
        "| sql outer join (| columns k = 1), (| group n = count() by k) on k",
        "| union (a = 1 | let x = 2), (| columns timestamp = 3) | filter timestamp > x",
        "a in (| group c = count() by a | sort -c | columns a)",
        "| filter a in (| union (| columns b = 1), (| top 1 count() by b | columns b))",
        "a = 1 | filter b in (c = 1 | nolimit | columns b)",
        r"| filter \$sort0 = 1 | let \$table0 = 1",
        "| transpose a | filter timestamp == null",
    ] {
        assert!(is_seen_to(&hunt(query)), "{query}");
    }
}

#[test]
fn a_hunt_that_the_reader_does_not_make_is_not_seen_to() {
    let changed = |query: &str, change: fn(&mut Does, &mut Vec<Window>)| {
        let mut made = hunt(query);
        assert!(is_seen_to(&made), "{query}");
        let stage = &mut made.stages[0];
        change(&mut stage.does, &mut stage.windows);
        assert!(!seen_to(&made), "{query}");
    };
    // A window that stands after the one that reads it.
    changed("| let x = overall_sum(overall_max(a))", |_, windows| {
        windows.reverse();
    });
    changed("| sort a", |does, _| {
        let Does::Sort(keys) = does else {
            panic!("{does:?}")
        };
        keys[0].0.says = Says::Field("$sort0".to_owned());
    });
    changed("| group c = count() + 1 by a", |does, _| {
        let Does::Group(group) = does else {
            panic!("{does:?}")
        };
        group.after.clear();
    });
    changed("| group c = count() by a", |does, _| {
        let Does::Group(group) = does else {
            panic!("{does:?}")
        };
        group.aggs.push(group.aggs[0].clone());
    });
    for query in ["| top 3 count() by a", "| top 3 min(x) by a"] {
        changed(query, |does, _| {
            let Does::Top(top) = does else {
                panic!("{does:?}")
            };
            top.estimated = !top.estimated;
        });
    }
}

#[test]
fn a_join_that_links_two_columns_of_a_query_is_refused() {
    let joined = |on: &str| {
        let query = format!("| join a = (| columns t, u), b = (| columns t, u) on {on}");
        match hunt(&query).start {
            Start::Join(_) => true,
            Start::Unread(of, _) => {
                assert_eq!((of.name, of.closed), ("join", true), "{query}");
                false
            }
            start => panic!("{query}: {start:?}"),
        }
    };
    assert!(!joined("a.t = b.u, a.t = b.t"));
    assert!(!joined("a.t = b.u, b.u = a.u"));
    assert!(!joined("t, a.t = b.u"));
    assert!(joined("a.t = b.u, a.u = b.t"));
    assert!(joined("t, u"));
    assert!(joined("t, a.t = b.t"));
}

#[test]
fn a_join_whose_columns_get_one_name_is_refused() {
    let refused = |query: &str| match hunt(query).start {
        Start::Join(_) => false,
        Start::Unread(of, _) => {
            assert_eq!((of.name, of.closed), ("join", true), "{query}");
            true
        }
        start => panic!("{query}: {start:?}"),
    };
    // `x` of `a` becomes `a.x`, which `a` has, or the other query.
    assert!(refused(
        "| join a = (| columns k, x = 1, a.x = 2), b = (| columns k, x = 3) on k"
    ));
    assert!(refused(
        "| join a = (| columns k, x = 1), b = (| columns k, x = 3, a.x = 2) on k"
    ));
    assert!(!refused(
        "| join a = (| columns k, a.x = 1), b = (| columns k, x = 3) on k"
    ));
}
