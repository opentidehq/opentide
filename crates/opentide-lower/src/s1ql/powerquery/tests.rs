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
        stages,
    }
}

fn made(query: &str, hunt: &Hunt) -> Lowered {
    let mut session = Session::new(search_profile().unwrap(), query);
    let plan = super::plan(&mut session, query, hunt);
    let lowered = session.finish_boxing(plan).unwrap();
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
    let q = "| sort src.process.name, -zz | columns b = x | limit 5";
    let sort = vec![
        (field(q, "src.process.name"), false),
        (field(q, "zz"), true),
    ];
    let stages = vec![
        stage(q, "sort src.process.name, -zz", Does::Sort(sort)),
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
            stages: Vec::new(),
        };
        same(q, &hunt);
    }
}

#[test]
fn a_window_is_below_the_command_that_reads_it() {
    let q = "| sort zz | let a = running_sum(x), b = overall_count()";
    let mut let_stage = stage(
        q,
        "let a = running_sum(x), b = overall_count()",
        Does::Let(
            vec![
                set("a", part(q, "running_sum(x)", window_column("$table0"))),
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
            of: Some(field(q, "x")),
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
    let sort = Does::Sort(vec![(field(q, "zz"), false)]);
    let stages = vec![stage(q, "sort zz", sort), let_stage];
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
            stages: vec![stage(q, "columns src.ip.address", Does::Columns(columns))],
        },
        column: "src.ip.address".to_owned(),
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

#[test]
fn what_is_unread_or_too_large_is_a_box_under_its_name() {
    let large = "a + b + c";
    for (query, name) in [
        ("| group n = x.sum() by y".to_owned(), "sum"),
        ("| group n = count(x, z) by y".to_owned(), "count"),
        (format!("| group n = average({large}) by y"), "average"),
        (format!("| let n = overall_mean({large})"), "overall_mean"),
        (format!("| sort {large}"), "sort"),
    ] {
        let said = lowered(&query);
        let boxed = format!("\"box\":\"{name}\"");
        assert!(said.contains(&boxed), "{query}: {said}");
    }
}

/// A `sort` that is a box gives any rows, and no order is claimed of them.
#[test]
fn what_follows_a_sort_that_is_too_large_reads_a_new_table() {
    let large = "a + b + c";
    for query in [
        format!("| sort {large} | filter timestamp > 0 | limit 5"),
        format!("| sort {large} | group n = first(x) by y"),
        format!("| union (| sort {large}), (x = 1)"),
    ] {
        let said = lowered(&query);
        assert!(said.contains("\"box\":\"sort\""), "{query}: {said}");
        assert!(!said.contains("$sort"), "{query}: {said}");
    }
}
