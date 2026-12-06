//! The n-sweep the work budgets (`oracles::budgets`) are measured over (#2792): 1 byte to 64 KiB
//! by powers of two, over the worst shapes the language crates' linearity guards use, and the
//! replay's inputs. A counter over its budget fails, and so does a budget more than twice the
//! sweep's worst case: the constants stay what the sweep shows, not an estimate.
//!
//! `cargo test -p opentide-fuzz --test budgets print_sweep -- --ignored --nocapture` prints the
//! table (`language, shape, bytes, work, work a byte`) of what the tests sweep.

#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::cast_precision_loss,
    reason = "a test: a panic is a failure, and the ratio printed is for a reader"
)]

use opentide_analysis::LanguageId;
use opentide_fuzz::oracles::{Budget, budgets};
use opentide_fuzz::saved;
use opentide_fuzz::targets::lang::measured_work;

/// A shape's name, how to build it from a repeat count, and the largest size the test sweeps it
/// to, as a power of two: 8 KiB, and 64 KiB for the shape that costs most (`print_sweep` takes
/// all to 64 KiB).
type Shape = (&'static str, Box<dyn Fn(usize) -> String>, u32);

fn eql_shapes() -> Vec<Shape> {
    let mut v: Vec<Shape> = Vec::new();
    macro_rules! s {
        ($n:expr, $f:expr) => {
            v.push(($n, Box::new($f), 13));
        };
    }
    macro_rules! l {
        ($n:expr, $f:expr) => {
            v.push(($n, Box::new($f), 16));
        };
    }
    s!("and chain", |k| format!(
        "any where {}true",
        "\"a\" and ".repeat(k)
    ));
    s!("index and", |k| format!(
        "any where {}true",
        "a[1] and ".repeat(k)
    ));
    s!("pipes", |k| format!("any where true {}", "| a ".repeat(k)));
    s!("lines", |k| format!(
        "any where true\n{}",
        "and \"a\"\n".repeat(k)
    ));
    s!("ecs", |k| format!(
        "any where {}true",
        "process.nmae == 1 and ".repeat(k)
    ));
    s!("in list", |k| {
        let items: Vec<String> = (0..k).map(|i| format!("f{i}")).collect();
        format!("process where a in ({})", items.join(" , "))
    });
    s!("comments", |k| format!(
        "process where a == 1 and {}b == 2",
        "/* c */ ".repeat(k)
    ));
    s!("or run", |k| format!(
        "process where {} or true",
        vec!["a == b"; k].join(" or ")
    ));
    l!("empty args", |k| format!(
        "process where foo({}a)",
        ", ".repeat(k)
    ));
    s!("doubled or", |k| format!(
        "process where {}",
        vec!["a == b or or c == d"; k].join(" or ")
    ));
    s!("nested arithmetic", |k| format!(
        "process where {}1{} == 1",
        "(".repeat(k),
        " + 1)".repeat(k)
    ));
    s!("chained not", |k| format!(
        "process where {}a == 1",
        "not ".repeat(k)
    ));
    s!("unclosed ( over run", |k| format!(
        "process where {}{}",
        "(".repeat(k / 100),
        vec!["a == 1"; k].join(" or ")
    ));
    s!("unclosed f( over run", |k| format!(
        "process where {}{}",
        "f(".repeat(k / 100),
        vec!["a == 1"; k].join(" or ")
    ));
    s!("not, no operand", |k| format!(
        "process where {}",
        "not ".repeat(k)
    ));
    s!("minus chain", |k| format!(
        "process where {}1 == 1",
        "- ".repeat(k)
    ));
    s!("not over or run", |k| format!(
        "process where {}{}",
        "not ".repeat(k / 50),
        vec!["a == 1"; k].join(" or ")
    ));
    s!("deep parens", |k| format!(
        "process where {}a == 1",
        "(".repeat(k)
    ));
    s!("deep closed parens", |k| format!(
        "process where {}a == 1{}",
        "(".repeat(k),
        ")".repeat(k)
    ));
    s!("deep calls", |k| format!(
        "process where {}a{}",
        "f(".repeat(k),
        ")".repeat(k)
    ));
    s!("deep brackets", |k| format!(
        "process where a[{}1{}]",
        "[".repeat(k),
        "]".repeat(k)
    ));
    v
}

fn spl_shapes() -> Vec<Shape> {
    let mut v: Vec<Shape> = Vec::new();
    macro_rules! s {
        ($n:expr, $f:expr) => {
            v.push(($n, Box::new($f), 13));
        };
    }
    macro_rules! l {
        ($n:expr, $f:expr) => {
            v.push(($n, Box::new($f), 16));
        };
    }
    let nest = |open: &'static str, inner: &'static str, k: usize| {
        format!("{}{inner}{}", open.repeat(k), "]".repeat(k))
    };
    s!("subsearch", move |k| format!(
        "index=x {}",
        nest("[", "a", k)
    ));
    s!("join", move |k| format!(
        "index=x | join a {}",
        nest("[search index=y | join a ", "b", k)
    ));
    s!("tstats", move |k| format!(
        "| tstats count from datamodel=Network_Traffic where {}",
        nest(
            "[| tstats count from datamodel=Authentication.Authentication where ",
            "Authentication.user=a",
            k
        )
    ));
    s!("search ops", move |k| format!(
        "index=x a == b {}",
        nest("[search a == b NOT ", "c", k)
    ));
    l!("unclosed [search", |k| format!(
        "index=x {}a",
        "[search ".repeat(k)
    ));
    s!("nocmd", |k| format!("index=x{}", " | nocmd".repeat(k)));
    s!("nocmd3", |k| format!(
        "index=x{}",
        " | nocmd | othercmd | thirdcmd".repeat(k)
    ));
    s!("lines", |k| format!("index=x\n{}", "a == b\n".repeat(k)));
    s!("unclosed quotes", |k| "a=\"b ".repeat(k));
    s!("escaped quotes", |k| format!("a=\"{}", "\\\"".repeat(k)));
    s!("stray closers", |k| "a ) ".repeat(k));
    s!("stray brackets", |k| "a ] ".repeat(k));
    s!("open groups", |k| "(a ".repeat(k));
    s!("open subsearches", |k| "a [ search ".repeat(k));
    s!("dangling ops", |k| "a AND OR ".repeat(k));
    s!("fields no value", |k| "a= ".repeat(k));
    s!("broken stages", |k| "| ( ".repeat(k));
    s!("broken exprs", |k| "| eval x=f(1, ".repeat(k));
    s!("loose ops", |k| "a==b c<>d ".repeat(k));
    s!("terms", |k| "index=main a ".repeat(k));
    s!("in list", |k| format!("a IN ({})", vec!["x"; k].join(", ")));
    s!("where stages", |k| format!(
        "index=main{}",
        " | where x>1".repeat(k)
    ));
    s!("eval sum", |k| format!(
        "index=main | eval x={}",
        vec!["a"; k].join(" + ")
    ));
    s!("table", |k| format!(
        "index=main | table {}",
        vec!["a"; k].join(", ")
    ));
    s!("sub list", |k| format!(
        "index=main{}",
        " [ search index=a | fields x ]".repeat(k)
    ));
    s!("macros", |k| "`m(a)` ".repeat(k));
    s!("comments", |k| "a ```c``` ".repeat(k));
    v
}

/// `(shape, bytes, work)` for each shape at each size of the sweep: 1 byte to
/// 64 KiB by powers of two (the first repeat count that reaches it), each shape to its own
/// largest size unless `full`. (A measurement is ten analyses of the text, each a parse, and a
/// 64 KiB text takes about ten seconds.)
fn sweep(language: LanguageId, shapes: &[Shape], full: bool) -> Vec<(&'static str, usize, u64)> {
    let mut rows = Vec::new();
    for (name, make, max_power) in shapes {
        for power in 0..=if full { 16 } else { *max_power } {
            let n = 1usize << power;
            // The smallest repeat count that reaches `n` bytes: doubled to pass it, then
            // searched (the length is not linear in the count for a shape whose depth or digits
            // grow with it).
            let mut high = 1;
            while make(high).len() < n && high < 1 << 20 {
                high *= 2;
            }
            let mut low = high / 2;
            while low + 1 < high {
                let middle = usize::midpoint(low, high);
                if make(middle).len() < n {
                    low = middle;
                } else {
                    high = middle;
                }
            }
            let text = make(high);
            let work = measured_work(language, &text).expect("a budgeted language");
            rows.push((*name, text.len(), work));
        }
    }
    rows
}

/// Deep nests need a stack the tests' threads do not have.
fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

/// `(what, bytes, work)` for the sweep and for each replay input of `target`.
fn measurements(
    language: LanguageId,
    target: &'static str,
    shapes: fn() -> Vec<Shape>,
    full: bool,
) -> Vec<(String, usize, u64)> {
    on_big_stack(move || {
        let mut rows: Vec<(String, usize, u64)> = sweep(language, &shapes(), full)
            .into_iter()
            .map(|(name, n, work)| (name.to_owned(), n, work))
            .collect();
        for input in saved::inputs(
            target,
            saved::corpus_from_environment().as_deref(),
            &saved::known(),
        ) {
            let text = opentide_fuzz::input::valid_prefix(&input.bytes);
            let work = measured_work(language, text).expect("a budgeted language");
            rows.push((input.path.display().to_string(), text.len(), work));
        }
        rows
    })
}

/// Shapes whose work is n·log n by design: each problem's token is found by a binary search.
const LOG_LINEAR: [&str; 4] = [
    "empty args",
    "doubled or",
    "unclosed ( over run",
    "unclosed f( over run",
];

/// Every measurement is within the budget, the budget is at most twice the worst case, and no
/// shape's work grows faster than its size from 4 KiB up: doubling the bytes at most 2.5 times
/// the work (a quadratic of any constant fails that, which the budget's room for the worst
/// shape would let through below its line; the shapes in [`LOG_LINEAR`] are left out).
fn hold(language: &str, budget: Budget, rows: &[(String, usize, u64)]) {
    for (what, n, work) in rows {
        assert!(
            *work <= budget.allowed(*n),
            "{language}: {what}: {work} steps on {n} bytes, over the {} the budget allows",
            budget.allowed(*n)
        );
    }
    let (what, n, work) = rows.iter().max_by_key(|row| row.2).unwrap();
    assert!(
        budget.allowed(*n) <= 2 * work,
        "{language}: the budget allows {} on {n} bytes, over twice the worst case, {work} on {what}",
        budget.allowed(*n)
    );
    let mut by_shape: std::collections::BTreeMap<&str, Vec<(usize, u64)>> =
        std::collections::BTreeMap::default();
    for (what, n, work) in rows {
        by_shape.entry(what).or_default().push((*n, *work));
    }
    for (shape, points) in by_shape {
        if LOG_LINEAR.contains(&shape) {
            continue;
        }
        for pair in points.windows(2) {
            let ((small_n, small), (large_n, large)) = (pair[0], pair[1]);
            // Twice the bytes, at most 2.5 times the work: a ratio of 1.25 over linear.
            if small_n >= 4096 && small >= 1000 && large_n <= 3 * small_n {
                assert!(
                    (large as f64) * (small_n as f64) <= 1.25 * (small as f64) * (large_n as f64),
                    "{language}: {shape}: {small} steps on {small_n} bytes, {large} on {large_n}: not linear"
                );
            }
        }
    }
}

#[test]
fn eql_steps_are_within_the_budget_over_the_sweep() {
    hold(
        "EQL",
        budgets::EQL_STEPS,
        &measurements(LanguageId::Eql, "eql", eql_shapes, false),
    );
}

#[cfg(debug_assertions)]
#[test]
fn spl_nested_scans_are_within_the_budget_over_the_sweep() {
    hold(
        "SPL",
        budgets::SPL_NESTED,
        &measurements(LanguageId::Spl, "spl", spl_shapes, false),
    );
}

#[test]
#[ignore = "prints the sweep; OPENTIDE_SWEEP_FULL=1 takes every shape to 64 KiB (slow)"]
fn print_sweep() {
    for (language, target, shapes) in [
        (LanguageId::Eql, "eql", eql_shapes as fn() -> Vec<Shape>),
        (LanguageId::Spl, "spl", spl_shapes),
    ] {
        let full = std::env::var_os("OPENTIDE_SWEEP_FULL").is_some();
        for (what, n, work) in measurements(language, target, shapes, full) {
            println!(
                "{language:?}\t{what}\t{n}\t{work}\t{:.3}",
                work as f64 / n.max(1) as f64
            );
        }
    }
}
