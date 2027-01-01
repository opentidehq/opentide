//! The plan of a hunt made by hand, beside what `lower_search` makes of the same
//! query: the same module, but for the places and the names of the columns that
//! are the module's own.

use opentide_core::ByteSpan;
use opentide_s1ql::hunt::{
    Agg, Branch, Does, Flag, Given, Gives, Group, How, Hunt, Join, Keeps, Key, Lookup, Piece, Set,
    Stage, Start, Top, Whole, Window, Within,
};
use opentide_s1ql::reading::{Against, Held, Literal, Part, Says, Sign, What};
use serde_json::{Map, Value};

use crate::s1ql::{lower_search, search_profile};
use crate::session::{Lowered, Session};

/// Where a text is first written in a query.
fn span(query: &str, text: &str) -> ByteSpan {
    let start = query
        .find(text)
        .unwrap_or_else(|| panic!("{text} in {query}"));
    ByteSpan::new(start, start + text.len())
}

fn part(query: &str, text: &str, says: Says) -> Part {
    Part {
        at: span(query, text),
        says,
    }
}

fn field(query: &str, name: &str) -> Part {
    part(query, name, Says::Field(name.to_owned()))
}

/// A column of which the commands say nothing.
fn column(query: &str, name: &str) -> Part {
    let held = Held {
        what: None,
        own: false,
    };
    part(query, name, Says::Column(name.to_owned(), held))
}

/// What a command reads of the whole table, which is a number.
fn window_column(name: &str) -> Says {
    let held = Held {
        what: Some(What::Number),
        own: false,
    };
    Says::Column(name.to_owned(), held)
}

fn set(name: &str, value: Part) -> Set {
    Set {
        name: name.to_owned(),
        value,
    }
}

fn stage(query: &str, text: &str, does: Does) -> Stage {
    Stage {
        at: span(query, text),
        windows: Vec::new(),
        within: Vec::new(),
        does,
    }
}

fn events(query: &str, stages: Vec<Stage>) -> Hunt {
    Hunt {
        at: ByteSpan::new(0, query.len()),
        start: Start::Events(None, Vec::new()),
        unlimited: false,
        stages,
    }
}

fn made(query: &str, hunt: &Hunt) -> Lowered {
    let mut session = Session::new(search_profile().unwrap(), query);
    let plan = super::plan(&mut session, query, hunt);
    let lowered = session.finish_boxing(plan.0).unwrap();
    assert_eq!(lowered.gave_up, None, "{query}");
    assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
    assert!(lowered.as_drafted, "{query}");
    lowered
}

/// The name of a column that is the module's own, by when it is first met.
fn own(name: &str, names: &mut Vec<String>) -> String {
    if !name.starts_with('$') || name == "$time" {
        return name.to_owned();
    }
    let at = names.iter().position(|n| n == name).unwrap_or_else(|| {
        names.push(name.to_owned());
        names.len() - 1
    });
    format!("$h{at}")
}

/// A module without its places, its own columns named in the order met.
fn bare(of: &Value, names: &mut Vec<String>) -> Value {
    match of {
        Value::String(text) => Value::String(own(text, names)),
        Value::Array(items) => Value::Array(items.iter().map(|v| bare(v, names)).collect()),
        Value::Object(members) => {
            let mut out = Map::new();
            for (key, value) in members {
                if key != "at" {
                    let key = own(key, names);
                    out.insert(key, bare(value, names));
                }
            }
            Value::Object(out)
        }
        other => other.clone(),
    }
}

fn plans(of: &Lowered) -> Value {
    let all: Value = serde_json::from_str(&of.module.write()).unwrap();
    bare(&all["plans"], &mut Vec::new())
}

/// The plan of the hunt is the module's that the query's tree is lowered to.
fn same(query: &str, hunt: &Hunt) {
    let old = lower_search(query).unwrap();
    let new = made(query, hunt);
    let (new, old) = (plans(&new), plans(&old));
    assert_eq!(new, old, "{query}");
}

#[test]
fn columns_are_the_ones_named() {
    let q = "| columns src.process.name, b = x";
    let sets = vec![
        set("src.process.name", field(q, "src.process.name")),
        set("b", field(q, "x")),
    ];
    let stages = vec![stage(
        q,
        "columns src.process.name, b = x",
        Does::Columns(sets),
    )];
    same(q, &events(q, stages));
}

#[test]
fn a_sort_is_over_columns_that_columns_keeps() {
    let q = "| sort src.process.name, -tgt.file.size | columns b = x | limit 5";
    let sort = vec![
        (field(q, "src.process.name"), false),
        (field(q, "tgt.file.size"), true),
    ];
    let stages = vec![
        stage(q, "sort src.process.name, -tgt.file.size", Does::Sort(sort)),
        stage(
            q,
            "columns b = x",
            Does::Columns(vec![set("b", field(q, "x"))]),
        ),
        stage(q, "limit 5", Does::Limit(Some(5))),
    ];
    same(q, &events(q, stages));
}

#[test]
fn a_limit_with_no_number_and_a_large_one() {
    let q = "| limit";
    same(q, &events(q, vec![stage(q, "limit", Does::Limit(None))]));
    let q = "| limit 200000";
    let stages = vec![stage(q, "limit 200000", Does::Limit(Some(200_000)))];
    same(q, &events(q, stages));
}

#[test]
fn a_let_sets_columns_beside_the_others() {
    let q = "| let a = x, b = src.process.name";
    let sets = vec![
        set("a", field(q, "x")),
        set("b", field(q, "src.process.name")),
    ];
    let stages = vec![stage(
        q,
        "let a = x, b = src.process.name",
        Does::Let(sets, Vec::new()),
    )];
    same(q, &events(q, stages));
}

fn agg(query: &str, text: &str, name: &str, gives: Gives) -> Agg {
    Agg {
        at: span(query, text),
        column: name.to_owned(),
        gives,
        when: Vec::new(),
    }
}

fn group(by: Vec<Set>, aggs: Vec<Agg>) -> Does {
    let mut names: Vec<String> = by.iter().map(|k| k.name.clone()).collect();
    names.extend(aggs.iter().map(|a| a.column.clone()));
    Does::Group(Group {
        by,
        aggs,
        after: Vec::new(),
        names,
    })
}

#[test]
fn a_group_has_a_row_of_each_key() {
    let q = "| group n = count() by src.process.name";
    let does = group(
        vec![set("src.process.name", field(q, "src.process.name"))],
        vec![agg(q, "count()", "n", Gives::Count)],
    );
    let stages = vec![stage(q, "group n = count() by src.process.name", does)];
    same(q, &events(q, stages));
}

#[test]
fn the_order_of_a_group_is_written_where_a_limit_needs_it() {
    let q = "| group n = count() by src.process.name, zz | limit 3";
    let does = group(
        vec![
            set("src.process.name", field(q, "src.process.name")),
            set("zz", field(q, "zz")),
        ],
        vec![agg(q, "count()", "n", Gives::Count)],
    );
    let stages = vec![
        stage(q, "group n = count() by src.process.name, zz", does),
        stage(q, "limit 3", Does::Limit(Some(3))),
    ];
    made(q, &events(q, stages));
}

#[test]
fn an_aggregate_of_each_kind_validates() {
    let q = "| sort zz | group a = sum(x), b = avg(x), c = min(x), d = pct(95, x), e = stddev(x), \
             f = estimate_distinct(x), g = array_agg(x, 3), h = array_agg_distinct(x), i = any(x), \
             j = any_true(x), k = all_true(x), l = first(x), m = last(x), n = oldest(x), \
             o = newest(x), p = min_by(x, y), r = max_by(x, y) by key";
    let x = || column(q, "x");
    let y = || column(q, "y");
    let gives = [
        ("a", "sum(x)", Gives::Sum(x())),
        ("b", "avg(x)", Gives::Mean(x())),
        ("c", "min(x)", Gives::Min(x())),
        ("d", "pct(95, x)", Gives::Percentile(x(), "95".to_owned())),
        ("e", "stddev(x)", Gives::Deviation(x())),
        ("f", "estimate_distinct(x)", Gives::Distinct(x())),
        ("g", "array_agg(x, 3)", Gives::List(x(), Some(3))),
        ("h", "array_agg_distinct(x)", Gives::Set(x(), None)),
        ("i", "any(x)", Gives::Any(x())),
        ("j", "any_true(x)", Gives::AnyTrue(x())),
        ("k", "all_true(x)", Gives::AllTrue(x())),
        ("l", "first(x)", Gives::First(x())),
        ("m", "last(x)", Gives::Last(x())),
        ("n", "oldest(x)", Gives::Oldest(x())),
        ("o", "newest(x)", Gives::Newest(x())),
        ("p", "min_by(x, y)", Gives::MinBy(x(), y())),
        ("r", "max_by(x, y)", Gives::MaxBy(x(), y())),
    ];
    let aggs = gives
        .into_iter()
        .map(|(name, text, gives)| agg(q, text, name, gives))
        .collect();
    let does = group(vec![set("key", field(q, "key"))], aggs);
    let sort = Does::Sort(vec![(field(q, "zz"), false)]);
    let stages = vec![
        stage(q, "sort zz", sort),
        stage(q, "group a = sum(x)", does),
    ];
    made(q, &events(q, stages));
}

#[test]
fn a_top_ranks_the_groups() {
    let q = "| top 5 count() by src.process.name";
    let name = "count() (estimated)";
    let does = Does::Top(Top {
        n: 5,
        by: vec![set("src.process.name", field(q, "src.process.name"))],
        score: agg(q, "count()", name, Gives::Count),
        estimated: true,
        names: vec![
            "src.process.name".to_owned(),
            name.to_owned(),
            "rank".to_owned(),
        ],
    });
    let stages = vec![stage(q, "top 5 count() by src.process.name", does)];
    same(q, &events(q, stages));
}

#[test]
fn a_parse_takes_the_columns_of_a_format() {
    let q = r#"| parse "user=$u$ id=$id=digits$" from message"#;
    let pieces = vec![
        Piece::Text("user=".to_owned()),
        Piece::Column("u".to_owned(), Flag::Unsaid),
        Piece::Text(" id=".to_owned()),
        Piece::Column("id".to_owned(), Flag::Digits),
    ];
    let does = Does::Parse(field(q, "message"), pieces);
    let text = r#"parse "user=$u$ id=$id=digits$" from message"#;
    same(q, &events(q, vec![stage(q, text, does)]));
}

#[test]
fn what_a_module_does_not_say_is_a_box() {
    let q = "| savelookup 'kept'";
    let stages = vec![stage(q, q, Does::Save("kept".to_owned()))];
    same(q, &events(q, stages));
    let q = "| transpose x";
    let does = Does::Unread(opentide_s1ql::hunt::Unread {
        name: "transpose",
        closed: false,
    });
    same(q, &events(q, vec![stage(q, q, does)]));
}

#[test]
fn a_lookup_takes_the_columns_of_a_row() {
    let q = "| lookup owner = name from assets by ip = src.ip.address";
    let does = Does::Lookup(Lookup {
        table: "assets".to_owned(),
        taken: vec![("name".to_owned(), "owner".to_owned())],
        by: vec![Key {
            column: "ip".to_owned(),
            how: How::Exact,
            value: field(q, "src.ip.address"),
        }],
    });
    let text = "lookup owner = name from assets by ip = src.ip.address";
    same(q, &events(q, vec![stage(q, text, does)]));
}

#[test]
fn a_dataset_is_a_table_of_the_tenant() {
    let q = "| dataset 'config://assets' | columns a";
    let sets = vec![set("a", column(q, "a"))];
    let hunt = Hunt {
        at: ByteSpan::new(0, q.len()),
        start: Start::Table(
            "config://assets".to_owned(),
            span(q, "dataset 'config://assets'"),
            vec!["a".to_owned()],
        ),
        unlimited: false,
        stages: vec![stage(q, "columns a", Does::Columns(sets))],
    };
    same(q, &hunt);
}

/// A query of events that names one column.
fn branch(q: &str, text: &str, name: &str) -> Branch {
    let sets = vec![set(name, field(q, name))];
    let columns = text.split_once("| ").unwrap().1;
    Branch {
        hunt: Hunt {
            at: span(q, text),
            start: Start::Events(None, Vec::new()),
            unlimited: false,
            stages: vec![stage(q, columns, Does::Columns(sets))],
        },
        columns: vec![Given {
            from: name.to_owned(),
            name: name.to_owned(),
            counted: false,
        }],
    }
}

#[test]
fn a_union_has_the_rows_of_each_query() {
    let q = "| union (| columns a), (| columns b)";
    let hunt = Hunt {
        at: ByteSpan::new(0, q.len()),
        start: Start::Union(
            span(q, "union (| columns a), (| columns b)"),
            vec![branch(q, "| columns a", "a"), branch(q, "| columns b", "b")],
        ),
        unlimited: false,
        stages: Vec::new(),
    };
    same(q, &hunt);
}

#[test]
fn a_join_puts_queries_together_on_their_keys() {
    for (word, keeps, every) in [
        ("join", Keeps::None, false),
        ("left join", Keeps::Left, false),
        ("outer join", Keeps::Both, false),
        ("sql outer join", Keeps::Both, true),
    ] {
        let q = format!("| {word} (| columns a), (| columns  a) on a");
        let q = q.as_str();
        let hunt = Hunt {
            at: ByteSpan::new(0, q.len()),
            start: Start::Join(Join {
                at: span(q, q.trim_start_matches("| ")),
                keeps,
                every,
                queries: vec![
                    branch(q, "| columns a", "a"),
                    branch(q, "| columns  a", "a"),
                ],
                on: vec![vec!["a".to_owned()], vec!["a".to_owned()]],
            }),
            unlimited: false,
            stages: Vec::new(),
        };
        same(q, &hunt);
    }
}

#[test]
fn a_window_is_below_the_command_that_reads_it() {
    let q = "| sort src.process.name | let a = running_sum(tgt.file.size), b = overall_count()";
    let mut let_stage = stage(
        q,
        "let a = running_sum(tgt.file.size), b = overall_count()",
        Does::Let(
            vec![
                set(
                    "a",
                    part(q, "running_sum(tgt.file.size)", window_column("$table0")),
                ),
                set("b", part(q, "overall_count()", window_column("$table1"))),
            ],
            Vec::new(),
        ),
    );
    let_stage.windows = vec![
        Window {
            column: "$table0".to_owned(),
            name: "running_sum".to_owned(),
            gives: Whole::Sum,
            of: Some(field(q, "tgt.file.size")),
            so_far: true,
        },
        Window {
            column: "$table1".to_owned(),
            name: "overall_count".to_owned(),
            gives: Whole::Count,
            of: None,
            so_far: false,
        },
    ];
    let sort = Does::Sort(vec![(field(q, "src.process.name"), false)]);
    let stages = vec![stage(q, "sort src.process.name", sort), let_stage];
    same(q, &events(q, stages));
}

#[test]
fn a_subquery_gives_the_values_of_a_column() {
    let q = "| filter src.ip.address in (dst.port.number = 1 | columns src.ip.address)";
    let inner = "dst.port.number = 1 | columns src.ip.address";
    let equal = part(
        q,
        "dst.port.number = 1",
        Says::Compare(
            Box::new(field(q, "dst.port.number")),
            Sign::Eq,
            Against::Part(Box::new(part(
                q,
                "1",
                Says::Literal(Literal::Number("1".to_owned())),
            ))),
        ),
    );
    let columns = vec![set(
        "src.ip.address",
        part(
            q,
            "src.ip.address",
            Says::Field("src.ip.address".to_owned()),
        ),
    )];
    let within = Within {
        hunt: Hunt {
            at: span(q, inner),
            start: Start::Events(Some(equal), Vec::new()),
            unlimited: false,
            stages: vec![stage(q, "columns src.ip.address", Does::Columns(columns))],
        },
        column: "src.ip.address".to_owned(),
        counted: false,
    };
    let found = Says::Compare(
        Box::new(field(q, "src.ip.address")),
        Sign::In(false),
        Against::Part(Box::new(part(q, inner, Says::Found(0)))),
    );
    let text = q.strip_prefix("| ").unwrap();
    let mut filter = stage(q, text, Does::Filter(part(q, text, found)));
    filter.within = vec![within];
    made(q, &events(q, vec![filter]));
}

/// The plans of a query that is lowered as it was drafted, as text.
fn lowered(query: &str) -> String {
    let lowered = lower_search(query).unwrap();
    assert_eq!(lowered.gave_up, None, "{query}");
    assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
    assert!(lowered.as_drafted, "{query}");
    plans(&lowered).to_string()
}

/// The names of the boxes of a query.
fn boxes(query: &str) -> Vec<String> {
    let said = lowered(query);
    let mut names: Vec<String> = said
        .split("\"box\":\"")
        .skip(1)
        .map(|rest| rest.split('"').next().unwrap().to_owned())
        .collect();
    names.dedup();
    names
}

#[test]
fn an_aggregate_that_is_not_read_is_a_box_under_its_name() {
    for (query, name) in [
        ("| group n = x.sum() by y", "sum"),
        ("| group n = count(x, z) by y", "count"),
    ] {
        assert_eq!(boxes(query), [name], "{query}");
    }
}

/// A value too large to be written twice is a column of its own before the command: no
/// box, and the value once. The key of a `sort` is a column already, and what it reads
/// stays in place: a list of one text is not ordered as that text.
#[test]
fn a_large_value_is_a_column_that_a_command_reads() {
    let large = "a + b + c";
    for (query, columns) in [
        (format!("| group n = average({large}) by y"), 1),
        (format!("| group n = sum({large}), m = max({large})"), 2),
        (format!("| top 3 max({large}) by y"), 1),
        (format!("| sort {large}"), 0),
        (format!("| let n = overall_mean({large})"), 0),
        ("| group n = sum(a), m = max(b) by y".to_owned(), 0),
        ("| sort a, -b".to_owned(), 0),
    ] {
        let mut names = Vec::new();
        let mut session = Session::new(search_profile().unwrap(), &query);
        let (root, _) = opentide_s1ql::tree(&query, true);
        let parsed = opentide_parse::ast::AstNode::cast(root).unwrap();
        let hunt = opentide_s1ql::hunt::read(&parsed).unwrap();
        let plan = super::plan(&mut session, &query, &hunt);
        let made = session.finish_boxing(plan.0).unwrap().module.write();
        for n in 0..4 {
            if made.contains(&format!("\"$value{n}\"")) {
                names.push(n);
            }
        }
        assert_eq!(names.len(), columns, "{query}: {made}");
        assert!(!made.contains("\"box\":\"sort\""), "{query}: {made}");
        assert!(!made.contains("\"box\":\"average\""), "{query}: {made}");
    }
}

/// A name that begins with `$` is the module's own: a command that gives one to a column
/// is a box, which writes over no column of the order.
#[test]
fn a_name_of_the_modules_own_is_a_box() {
    assert_eq!(boxes("| sort a | let \"$sort0\" = b | limit 5"), ["let"]);
}

/// An order by `a.b` is kept also where a command sets `a`, under which `a.b` is read.
#[test]
fn an_order_is_kept_where_a_command_sets_what_it_is_read_under() {
    let made = lowered("| group n = count() by a.b = x | let a = 1 | limit 5");
    assert!(made.contains("\"order\":[{\"by\":{\"field\":\"$"), "{made}");
}

/// So is a `top` whose columns are not told apart, also from the `rank` that it gives.
#[test]
fn a_top_with_two_columns_of_one_name_is_a_box() {
    for query in [
        "| top 3 count() by rank = a",
        "| top 3 count() by k = a, k = b",
        "| top 3 count() by \"$k\" = a",
    ] {
        assert_eq!(boxes(query), ["top"], "{query}");
    }
    assert!(boxes("| top 3 count() by k = a").is_empty());
}

/// So is a `lookup` that gives two columns one name, or one of no name.
#[test]
fn a_lookup_with_two_columns_of_one_name_is_a_box() {
    for query in [
        "| lookup a = x, a = y from t by k",
        "| lookup \"$a\" = x from t by k",
    ] {
        assert_eq!(boxes(query), ["lookup"], "{query}");
    }
    assert!(boxes("| lookup a = x, b = y from t by k").is_empty());
}

/// Of a `top`, only the score is an estimate: whether there is a text among its values
/// is counted exactly.
#[test]
fn only_the_score_of_a_top_is_an_estimate() {
    let made = lowered("| top 3 sum(x) by y");
    assert!(made.contains("\"call\":\"type_of\""), "{made}");
    assert_eq!(made.matches("\"estimate\"").count(), 1, "{made}");
}

/// `nolimit` raises the default limits also from inside a command that is a box.
#[test]
fn a_nolimit_in_a_box_raises_the_limits() {
    let limit = "1000";
    let query = "| join (s = 'a' | nolimit), (s = 'b' | columns k) on k";
    assert!(!lowered(query).contains(limit), "{query}");
    let query = "| join (s = 'a' | limit 5), (s = 'b' | columns k) on k";
    assert!(lowered(query).contains(limit), "{query}");
}

/// Only the rows of the whole query are cut where it says no limit, not a subquery's.
#[test]
fn a_subquery_has_no_default_limit() {
    let query = "x in (a = 1 | columns x) | limit 5";
    assert!(!lowered(query).contains("1000"), "{query}");
}

/// What SentinelOne makes of an element that the function gives null for, no page says.
#[test]
fn a_map_that_gives_null_is_a_box_there() {
    let query = "| let a = array(1, 0) | columns m = a.map(func(x) -> x > 0 ? x : null)";
    assert_eq!(boxes(query), ["array_map"]);
}

/// `nolimit` lifts the most rows and groups that SentinelOne gives.
#[test]
fn a_nolimit_lifts_the_most_rows_and_groups() {
    for (query, limit) in [
        ("| limit 200000", "100000"),
        ("| group count() by k", "100000"),
    ] {
        assert!(lowered(query).contains(limit), "{query}");
        let query = format!("| nolimit {query}");
        assert!(!lowered(&query).contains(limit), "{query}");
    }
}

/// "PowerQuery results are limited to 100,000 rows", also those that an `expand` makes of fewer.
#[test]
fn an_expand_after_a_limit_gives_no_more_than_the_most_rows() {
    let spread = "let e = array_expand(t)";
    let most = |query: &str| lowered(query).contains("100000");
    assert!(most(&format!("| limit 5 | {spread}")));
    assert!(!most(&format!("| nolimit | limit 5 | {spread}")));
    // One before the `limit` is within it, and one without a `limit` gives the first 1,000.
    assert!(!most(&format!("| {spread} | limit 5")));
    assert!(!most(&format!("| {spread}")));
    assert!(lowered(&format!("| {spread}")).contains("1000"));
}

/// `oldest` and `newest` read the time of an event, which these tables no longer have.
#[test]
fn an_oldest_of_a_table_without_the_time_is_a_box() {
    for before in [
        "| columns timestamp, n",
        "| columns n",
        "| limit 5",
        "| union (s = 'a'), (s = 'b')",
    ] {
        let query = format!("{before} | group o = oldest(n), y = newest(n)");
        assert_eq!(boxes(&query), ["oldest", "newest"], "{query}");
    }
    assert!(boxes("| let m = n | group o = oldest(n)").is_empty());
}

/// The page's patterns have no escape and the definition's glob reads one, so each `\` of a
/// `=:wildcard` key's pattern is doubled; what is no text is left as it is.
#[test]
fn a_backslash_of_a_lookup_pattern_is_itself() {
    let made = lowered("| lookup c from t by a =:wildcard x");
    for part in [
        r#""call":"type_of""#,
        r#""call":"split""#,
        r#""call":"join""#,
        r#""const":"\\\\""#,
        r#""call":"coalesce""#,
    ] {
        assert!(made.contains(part), "{part}: {made}");
    }
}

/// A `lookup` writes the columns it takes in columns of its own first, which keep what they
/// hold where a row finds none: they start as null, so that a second one does not read the
/// values of the first.
#[test]
fn a_second_lookup_does_not_keep_the_values_of_the_first() {
    let made = lowered("| lookup c from t by a = x | lookup d from u by b = y");
    assert_eq!(made.matches(r#""const":null"#).count(), 2, "{made}");
}

/// A table that `savelookup` saved holds numbers, so an `=` key asks whether a number matches
/// the text of its digits also where the event's value is known to be a text.
#[test]
fn an_equals_key_of_a_text_has_the_open_test() {
    let made = lowered("| lookup c from t by a = lower(x)");
    for part in ["lookup-key-type", r#""as":"string""#] {
        assert!(made.contains(part), "{part}: {made}");
    }
}

/// A query of a `join` or a `union` gives the columns that its list says and no others, also of
/// a table that a command made.
#[test]
fn a_query_of_a_union_gives_only_its_columns() {
    let q = "| union (| columns a), (| columns b)";
    let mut first = branch(q, "| columns a", "a");
    let Does::Columns(sets) = &mut first.hunt.stages[0].does else {
        panic!("a `columns`");
    };
    sets.push(set("more", field(q, "b")));
    let hunt = Hunt {
        at: ByteSpan::new(0, q.len()),
        start: Start::Union(
            span(q, "union (| columns a), (| columns b)"),
            vec![first, branch(q, "| columns b", "b")],
        ),
        unlimited: true,
        stages: Vec::new(),
    };
    let plans = plans(&made(q, &hunt));
    let union = &plans["main"];
    assert_eq!(union["node"], "union", "{plans}");
    let one = &union["inputs"][0];
    assert_eq!(one["keep"], serde_json::json!([]), "{plans}");
    assert_eq!(one["set"].as_array().map(Vec::len), Some(1), "{plans}");
    assert_eq!(one["set"][0][0], "a", "{plans}");
}

/// No page says what a `join` does with a key that a query does not give, with more keys for
/// one query than for another, or with a column without a name.
#[test]
fn a_join_whose_queries_do_not_give_its_keys_is_a_box() {
    let q = "| join (| columns a), (| columns  a) on a";
    for (keys, name, boxed) in [
        (vec!["a"], "c", false),
        (vec!["z"], "c", true),
        (vec!["a", "a"], "c", true),
        (vec!["a"], "$a", true),
        (vec!["a"], "", true),
    ] {
        let mut second = branch(q, "| columns  a", "a");
        second.columns.push(Given {
            from: "a".to_owned(),
            name: name.to_owned(),
            counted: false,
        });
        let hunt = Hunt {
            at: ByteSpan::new(0, q.len()),
            start: Start::Join(Join {
                at: span(q, q.trim_start_matches("| ")),
                keeps: Keeps::None,
                every: false,
                queries: vec![branch(q, "| columns a", "a"), second],
                on: vec![
                    vec!["a".to_owned()],
                    keys.iter().map(|key| (*key).to_owned()).collect(),
                ],
            }),
            unlimited: false,
            stages: Vec::new(),
        };
        let plans = plans(&made(q, &hunt)).to_string();
        assert_eq!(
            plans.contains(r#""box":"#),
            boxed,
            "{keys:?} {name}: {plans}"
        );
    }
}
