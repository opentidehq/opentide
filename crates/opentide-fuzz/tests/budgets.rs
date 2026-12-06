//! The n-sweep the work budgets (`oracles::budgets`) come from (#2792).

use opentide_analysis::LanguageId;
use opentide_fuzz::targets::lang::measured_work;

type Shape = (&'static str, Box<dyn Fn(usize) -> String>);

fn eql_shapes() -> Vec<Shape> {
    let mut v: Vec<Shape> = Vec::new();
    macro_rules! s {
        ($n:expr, $f:expr) => {
            v.push(($n, Box::new($f)));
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
    s!("empty args", |k| format!(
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
            v.push(($n, Box::new($f)));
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
    s!("unclosed [search", |k| format!(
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
/// 64 KiB by powers of two (the first repeat count that reaches it).
fn sweep(language: LanguageId, shapes: &[Shape]) -> Vec<(&'static str, usize, u64)> {
    let mut rows = Vec::new();
    for (name, make) in shapes {
        let (base, one) = (make(0).len(), make(1).len());
        let unit = (one - base).max(1);
        for power in 0..=16 {
            let n = 1usize << power;
            let k = (n.saturating_sub(base)).div_ceil(unit).max(1);
            let text = make(k);
            let work = measured_work(language, &text).expect("a budgeted language");
            rows.push((*name, text.len(), work));
        }
    }
    rows
}

fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap()
}

#[test]
#[ignore = "prints the sweep"]
fn print_sweep() {
    for (language, shapes) in [
        (LanguageId::Eql, eql_shapes as fn() -> Vec<Shape>),
        (LanguageId::Spl, spl_shapes),
    ] {
        let rows = on_big_stack(move || sweep(language, &shapes()));
        for (name, n, work) in rows {
            println!(
                "{language:?}\t{name}\t{n}\t{work}\t{:.3}",
                work as f64 / n as f64
            );
        }
    }
}
