//! PowerQuery as a hunt writes it: `src/s1ql/`.

use opentide_lower::profile::{Lowers, Row};
use opentide_lower::s1ql::{lower, lower_search, profile, search_profile};
use opentide_lower::session::Lowered;
use opentide_mir::{Json, Kind};
use opentide_s1ql::catalog::{Catalog, FunctionKind};

use crate::common;

#[test]
fn census() {
    let catalog = Catalog::cached();
    let operators = catalog
        .operators
        .iter()
        .map(|o| ("operator", o.name.clone()));
    let functions = catalog.functions.iter().map(|f| {
        let of = match f.kind {
            FunctionKind::Scalar => "scalar",
            FunctionKind::Aggregate => "aggregate",
            FunctionKind::Window => "window",
            FunctionKind::Array => "array",
        };
        (of, f.name.clone())
    });
    let shortcuts = catalog
        .shortcuts
        .iter()
        .map(|s| ("shortcut", s.name.clone()));
    let commands = catalog.commands.iter().map(|c| ("command", c.name.clone()));
    common::census(
        search_profile().unwrap(),
        operators.chain(functions).chain(shortcuts).chain(commands),
        &[],
    );
}

#[test]
fn cases() {
    common::cases(search_profile().unwrap(), |case| lower_search(&case.query));
}

#[test]
fn corpus() {
    let queries = crate::queries("corpus/s1ql-search", |name| {
        name.strip_suffix(".powerquery")
            .is_some_and(|stem| stem.ends_with("__valid"))
    });
    common::corpus(search_profile().unwrap(), &queries, lower_search);
}

/// The two profiles share the rows of the initial filter's expressions.
#[test]
fn shared_rows_agree_with_the_rule_body() {
    let hunt = search_profile().unwrap();
    for (of, name, row) in profile().unwrap().rows() {
        if of == "shortcut" {
            continue;
        }
        let theirs = hunt.row(of, name).expect(name);
        assert_eq!(
            described(row).replace("s1ql:", "powerquery:"),
            described(theirs),
            "{of}::{name}"
        );
    }
}

/// The two lowerings read one filter alike: every case of a rule body gives a
/// hunt the same filter. Only a key in quotes is read otherwise, by the parser.
#[test]
fn a_hunt_reads_a_rule_body_as_the_rule_does() {
    let path = common::root().join("crates/opentide-lower/tests/cases/s1ql.json");
    let cases: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    for case in cases.as_array().unwrap() {
        let (name, query) = (&case["name"], case["query"].as_str().unwrap());
        if name == "key-in-quotes-is-no-search" {
            continue;
        }
        let filter = |lowered: Lowered| {
            let module: serde_json::Value = serde_json::from_str(&lowered.module.write()).unwrap();
            let main = &module["plans"]["main"];
            let filter = if main["node"] == "keep" {
                &main["input"]
            } else {
                main
            };
            filter.to_string().replace("\"s1ql:", "\"powerquery:")
        };
        assert_eq!(
            filter(lower(query).unwrap()),
            filter(lower_search(query).unwrap()),
            "{name}: {query}"
        );
    }
}

fn text(of: &Json) -> String {
    match &of.kind {
        Kind::Null => "null".to_owned(),
        Kind::Bool(b) => b.to_string(),
        Kind::Int(n) => n.to_string(),
        Kind::Huge(minus, digits) => format!("{minus}{digits}"),
        Kind::Real(bits) => format!("r{bits}"),
        Kind::Str(s) => format!("{s:?}"),
        Kind::List(of) => format!("[{}]", of.iter().map(text).collect::<Vec<_>>().join(",")),
        Kind::Object(members) => format!(
            "{{{}}}",
            members
                .iter()
                .map(|(key, value)| format!("{key:?}:{}", text(value)))
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}

/// What a row says, as text.
fn described(row: &Row) -> String {
    let lowers = match &row.lowers {
        Lowers::Term(json) => format!("term {}", text(json.as_json())),
        Lowers::Test(json) => format!("test {}", text(json.as_json())),
        Lowers::Code(says) => format!("code {says}"),
        Lowers::Box(signature) => format!("box {signature:?}"),
        Lowers::Nothing(says) => format!("nothing {says}"),
    };
    format!(
        "{lowers} {:?} {:?} {:?} {:?} {}",
        row.takes, row.gives, row.absent, row.status, row.source
    )
}

/// The parser allows 1,000 levels and any number of stages, and a thread may
/// have 1 MB of stack.
#[test]
fn deep_queries_survive_a_small_stack() {
    let nested = |open: &str, inner: &str, close: &str, levels: usize| {
        format!("{}{inner}{}", open.repeat(levels), close.repeat(levels))
    };
    let queries = [
        "a = 1".to_owned() + &" | filter b = 2".repeat(400),
        "a = 1".to_owned() + &" | let c = c + 1".repeat(300),
        "a = 1".to_owned() + &" | sort b | limit 5".repeat(100),
        "a = 1".to_owned() + &" | group n = count() by a".repeat(200),
        "a = 1".to_owned() + &" | columns a, b".repeat(300),
        nested("| union (", "a = 1", "), (b = 2)", 200),
        nested(
            "| join (",
            "a = 1 | columns a",
            "), (b = 2 | columns b)",
            100,
        ),
        nested("x in (", "y = 1 | columns x", " | columns x)", 100),
        nested("a in (a = 1 and ", "b", " | columns a)", 100),
        format!("| let z = {}y{}", "array(".repeat(400), ")".repeat(400)),
        "| let z = x.len()".to_owned() + &".len()".repeat(500),
        format!(
            "| filter {}",
            nested("(a = 1 and (b = 2 or ", "c", "))", 400)
        ),
        // Stages that are read and then left in a box.
        format!("k in (a = 1{})", " | filter b = 2".repeat(40)),
        format!("| join (a = 1{}), (b = 2)", " | filter b = 2".repeat(40)),
    ];
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || {
            for query in &queries {
                let lowered = lower_search(query).unwrap();
                assert_eq!(lowered.gave_up, None, "{query}");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
