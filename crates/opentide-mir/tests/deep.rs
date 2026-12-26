//! A module that nests to the limit fits a small stack, whatever nests.

#![expect(
    clippy::unwrap_used,
    reason = "a module that is not read fails the test"
)]

use opentide_mir::{
    Checked, DEEPEST, MOST_NESTED, Part, Value, all_parts, check, decides, lineage,
    missing_in_place, position, provenance, read, read_text, reads, same_key, stand,
};

/// The smallest stack a host gives. The frames of an unoptimised build are
/// larger.
const STACK: usize = if cfg!(debug_assertions) {
    4 << 20
} else {
    1 << 20
};

const SOURCE: &str = r#"{"node":"source","name":"e"}"#;
const TRUE: &str = r#"{"lit":true}"#;

/// What nests: the text before the nested part, the text after it, the
/// innermost part, and what holds the outermost.
const NESTED: [(&str, &str, &str, Holder); 13] = [
    (r#"{"not":"#, "}", TRUE, Holder::Where),
    (r#"{"all":["#, "]}", TRUE, Holder::Where),
    (
        r#"{"open":[{"lit":true},"#,
        r#"],"id":"a","reason":"r"}"#,
        TRUE,
        Holder::Where,
    ),
    (
        r#"{"call":"list","args":["#,
        "]}",
        r#"{"field":"x"}"#,
        Holder::Truth,
    ),
    ("[", "]", "1", Holder::Constant),
    (r#"{"a":"#, "}", "1", Holder::Constant),
    (
        r#"{"node":"filter","where":{"lit":true},"input":"#,
        "}",
        SOURCE,
        Holder::Main,
    ),
    (r#"{"node":"union","inputs":["#, "]}", SOURCE, Holder::Main),
    (
        r#"{"node":"group","keys":[],"on_empty":"row","aggs":[{"name":"x","agg":"count"}],"input":"#,
        "}",
        SOURCE,
        Holder::Main,
    ),
    (
        r#"{"node":"apply","input":{"node":"source","name":"e"},"params":[],"kind":"inner","plan":"#,
        "}",
        SOURCE,
        Holder::Main,
    ),
    (
        r#"{"node":"map","set":[["x",{"field":"y"}]],"input":"#,
        "}",
        SOURCE,
        Holder::Main,
    ),
    (
        r#"{"node":"sequence","order":[{"by":{"field":"$time"},"dir":"asc","missing":"last"}],"ties":"apart","within":null,"pick":"every","steps":[{"name":"s","by":[],"input":"#,
        "}]}",
        SOURCE,
        Holder::Main,
    ),
    (
        r#"{"node":"filter","input":{"node":"source","name":"e"},"where":{"truth":{"scalar":"#,
        r#","column":"x"}}}"#,
        SOURCE,
        Holder::Main,
    ),
];

#[derive(Clone, Copy)]
enum Holder {
    Main,
    Where,
    Truth,
    Constant,
}

fn module(of: (&str, &str, &str, Holder), times: usize) -> String {
    let (before, after, inner, holder) = of;
    let nested = format!("{}{inner}{}", before.repeat(times), after.repeat(times));
    let plan = match holder {
        Holder::Main => nested,
        Holder::Where => format!(r#"{{"node":"filter","input":{SOURCE},"where":{nested}}}"#),
        Holder::Truth => {
            format!(r#"{{"node":"filter","input":{SOURCE},"where":{{"truth":{nested}}}}}"#)
        }
        Holder::Constant => format!(
            r#"{{"node":"filter","input":{SOURCE},"where":{{"truth":{{"const":{nested}}}}}}}"#
        ),
    };
    format!(
        r#"{{"mir":"1.0","language":"t","profile":"t/1","plans":{{"main":{plan}}},"alert":null}}"#
    )
}

/// How many levels a text nests; no text here has a bracket in a string.
fn levels(text: &str) -> usize {
    let mut open = 0usize;
    let mut most = 0;
    for c in text.chars() {
        match c {
            '[' | '{' => open += 1,
            ']' | '}' => open -= 1,
            _ => {}
        }
        most = most.max(open);
    }
    most
}

/// Everything that walks a module, and its drop.
fn walk(of: &Checked) {
    assert!(read(&of.write()).is_ok());
    assert!(read_text(&of.canonical_text()).is_ok());
    assert!(check(of.module()).is_ok());
    let main = Part::Plan(&of.module().plans[0].1);
    let parts = all_parts(main);
    let deepest = parts.iter().max_by_key(|p| p.way.len()).unwrap();
    let _ = position(of, "main", &deepest.way);
    let _ = provenance(of, "main", &deepest.way);
    let _ = missing_in_place(of, "main", &deepest.way);
    let _ = (reads(of), decides(of), lineage(of, "x"));
}

#[test]
fn whatever_nests_to_the_limit_fits_a_small_stack() {
    for of in NESTED {
        // The number or word inside is a level of its own.
        let fits = (1..=DEEPEST)
            .take_while(|&times| levels(&module(of, times)) < DEEPEST)
            .last()
            .unwrap();
        let (at_most, past) = (module(of, fits), module(of, DEEPEST + 1));
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let read_back = read(&at_most);
                assert!(read_back.is_ok(), "{at_most}");
                walk(&read_back.ok().unwrap());
                assert!(read(&past).is_err());
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

/// The limit that `Value` states, which nothing checks: at it, what goes down a
/// value fits the stack.
#[test]
fn a_value_of_the_stated_depth_fits_a_small_stack() {
    let nested =
        || (0..MOST_NESTED).fold(Value::Int(1), |of, _| Value::List(vec![of, Value::Missing]));
    let run = move || {
        let (a, b) = (nested(), nested());
        assert!(stand(&a, &b).is_eq() && same_key(&a, &b));
        assert!(format!("{a:?}").contains("Int(1)"));
    };
    let small = std::thread::Builder::new().stack_size(STACK);
    small.spawn(run).unwrap().join().unwrap();
}

/// What is read can be printed, down to the bottom, for a test that fails.
#[test]
fn a_module_and_its_json_can_be_printed() {
    let of = read(&module((r#"{"not":"#, "}", TRUE, Holder::Where), 2)).unwrap();
    for printed in [
        format!("{of:?}"),
        format!("{:?}", of.module()),
        format!("{:?}", of.json()),
    ] {
        assert!(printed.contains("main"), "{printed}");
    }
    assert!(format!("{:?}", of.module()).contains("Not(Not(Lit(True)))"));
}
