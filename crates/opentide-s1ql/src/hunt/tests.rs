use opentide_parse::ast::AstNode;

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
    assert!(value.contains("Not("), "{value}");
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
    assert!(made.contains("a3=(Plus Other(Deep) Other(Deep))"), "{made}");
    assert!(made.len() < 20_000, "{}", made.len());
}

#[test]
fn what_is_of_the_whole_table_is_a_column_of_its_own() {
    let stage = stage_of(
        "| let a = percent_of_total(x), b = running_percent(x), c = overall_count()",
        0,
    );
    let Does::Let(set, _) = &stage.does else {
        panic!("{stage:?}");
    };
    assert_eq!(
        sets(set),
        "a=(Percent x ~$table0), b=(Percent ~$table1 ~$table2), c=~$table3:Number"
    );
    let windows: Vec<String> = stage
        .windows
        .iter()
        .map(|w| {
            let of = w.of.as_ref().map_or(String::new(), say);
            format!("{} {:?} {of} {}", w.column, w.gives, w.so_far)
        })
        .collect();
    assert_eq!(
        windows,
        [
            "$table0 Sum x false",
            "$table1 Sum x true",
            "$table2 Sum x false",
            "$table3 Count  false",
        ]
    );
    // A `group` takes none.
    let grouped = stage_of("| group a = count() by b = overall_count()", 0);
    assert!(grouped.windows.is_empty(), "{grouped:?}");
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
        does("| sort a, -b"),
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
