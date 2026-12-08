//! KQL queries (#2769): `let` statements, then a source and tabular operators:
//! `where`, `extend`, `project`, `summarize` with aggregates of 0 to 3 arguments
//! and `by`, `join`, `mv-expand`, `sort`, `top` and the rest, over scalar
//! expressions that call the catalog's functions.
//!
//! About one query in eight has a [`Flaw`]: a call with no arguments, a name the
//! catalog does not have, an empty list. Nearly all of these still parse (an
//! engine's checks, not its parser, find what is wrong), and those are the
//! queries that reach an engine's recovery paths.

use arbitrary::Unstructured;

use super::catalog::{self, Function};
use super::combine::{Depth, Flaw, Flaws, length, weighted};
use crate::generate::Draw;

/// How many queries in a hundred have a flaw.
const FLAW_PERCENT: u8 = 12;

/// Columns the queries read, most of them in the Sentinel and Defender catalogs.
const COLUMNS: &[&str] = &[
    "TimeGenerated",
    "Timestamp",
    "Computer",
    "Account",
    "ProcessName",
    "CommandLine",
    "FileName",
    "DeviceName",
    "EventID",
    "UserPrincipalName",
    "IPAddress",
    "Activity",
    "ResultType",
    "SourceIP",
    "InitiatingProcessFileName",
];

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    Kql {
        d: draw,
        depth: Depth::new(3),
        flaws,
        scalars: Vec::new(),
        tabulars: Vec::new(),
        cat: catalog::kql(),
    }
    .query()
}

struct Kql<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    /// Names the `let` statements bound to scalars, which later columns may be.
    scalars: Vec<String>,
    /// Names bound to tables, which a source or a `join` may be.
    tabulars: Vec<String>,
    cat: &'static catalog::Kql,
}

impl Kql<'_, '_> {
    fn query(&mut self) -> String {
        let mut out = String::new();
        let lets = *weighted(&mut self.d, &[(6, 0usize), (3, 1), (1, 2)]);
        for index in 0..lets {
            out.push_str(&self.let_statement(index));
            out.push('\n');
        }
        out.push_str(&self.tabular());
        out
    }

    fn word(&mut self) -> &'static str {
        self.d.word()
    }

    fn column(&mut self) -> String {
        if !self.scalars.is_empty() && self.d.chance(1, 4) {
            return self.d.pick_ref(&self.scalars.clone()).clone();
        }
        if self.d.chance(1, 5) {
            return self.word().to_owned();
        }
        (*self.d.pick_ref(COLUMNS)).to_owned()
    }

    fn columns(&mut self, min: usize, max: usize) -> Vec<String> {
        let count = length(&mut self.d, min, max);
        (0..count).map(|_| self.column()).collect()
    }

    fn table(&mut self) -> String {
        if self.flaws.take(Flaw::UnknownName) {
            return format!("No{}Such{}", self.word(), self.d.below(100));
        }
        let at = self.d.below(self.cat.tables.len());
        self.cat.tables.get(at).cloned().unwrap_or_default()
    }

    fn string(&mut self) -> String {
        let word = self.word();
        match *weighted(
            &mut self.d,
            &[(5, 0), (3, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
        ) {
            0 => format!("\"{word}\""),
            1 => format!("'{word}'"),
            2 => format!("\"{word} {word}\""),
            3 => format!("@\"C:\\Users\\{word}\\{word}.exe\""),
            4 => "\"\u{e9}\u{1F600}\"".to_owned(),
            5 => format!("\"{word}\\\"{word}\""),
            _ => format!("h\"{word}\""),
        }
    }

    fn literal(&mut self) -> String {
        match *weighted(
            &mut self.d,
            &[
                (6, 0),
                (6, 1),
                (1, 2),
                (1, 3),
                (2, 4),
                (1, 5),
                (1, 6),
                (1, 7),
            ],
        ) {
            0 => self.d.below(10_000).to_string(),
            1 => self.string(),
            2 => (*self.d.pick_ref(&["true", "false"])).to_owned(),
            3 => format!("{}.{}", self.d.below(100), self.d.below(100)),
            4 => format!(
                "{}{}",
                self.d.below(90) + 1,
                self.d.pick_ref(&["s", "m", "h", "d"])
            ),
            5 => format!(
                "datetime(2024-0{}-1{})",
                self.d.below(9) + 1,
                self.d.below(9)
            ),
            6 => format!("dynamic([{}, {}])", self.d.below(9), self.string()),
            _ => "dynamic(null)".to_owned(),
        }
    }

    /// An expression: a leaf past the depth bound, else any of the forms.
    fn expr(&mut self) -> String {
        if !self.depth.enter() {
            return self.leaf();
        }
        let text = match *weighted(
            &mut self.d,
            &[
                (5, 0),
                (4, 1),
                (5, 2),
                (5, 3),
                (1, 4),
                (2, 5),
                (1, 6),
                (1, 7),
            ],
        ) {
            0 => self.leaf(),
            1 => self.column(),
            2 => self.call(false),
            3 => self.binary(),
            4 => format!("not({})", self.expr()),
            5 => self.in_list(),
            6 => format!(
                "{} between ({} .. {})",
                self.column(),
                self.d.below(100),
                self.d.below(100) + 100
            ),
            _ => format!("({})", self.expr()),
        };
        self.depth.leave();
        text
    }

    fn leaf(&mut self) -> String {
        if self.d.flip() {
            self.column()
        } else {
            self.literal()
        }
    }

    /// `(a op b)`, with the operands parenthesised by [`Kql::expr`] where they nest.
    fn binary(&mut self) -> String {
        let operators = &self.cat.scalar_operators;
        let at = self.d.below(operators.len());
        let operator = operators.get(at).cloned().unwrap_or_else(|| "==".into());
        let (left, right) = (self.expr(), self.expr());
        // The operators of one word or two (`has_any`, `in~`) take a list.
        match operator.as_str() {
            "in" | "!in" | "in~" | "!in~" | "has_any" | "has_all" => {
                format!(
                    "({} {operator} ({}))",
                    self.column(),
                    self.list_of_literals()
                )
            }
            "between" | "!between" => format!("({left} {operator} (1 .. 2))"),
            _ => format!("({left} {operator} {right})"),
        }
    }

    fn list_of_literals(&mut self) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return String::new();
        }
        let count = length(&mut self.d, 1, 4);
        (0..count)
            .map(|_| self.literal())
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn in_list(&mut self) -> String {
        let column = self.column();
        let operator = *self.d.pick_ref(&["in", "!in", "in~", "has_any"]);
        format!("{column} {operator} ({})", self.list_of_literals())
    }

    /// A call of one of the catalog's functions, with 0 to 3 arguments.
    fn call(&mut self, aggregate: bool) -> String {
        let functions: &'static [Function] = if aggregate {
            &self.cat.aggregates
        } else {
            &self.cat.scalars
        };
        let at = self.d.below(functions.len());
        let Some(function) = functions.get(at) else {
            return "now()".to_owned();
        };
        let name = if self.flaws.take(Flaw::UnknownName) {
            format!("{}_nosuch", function.name)
        } else {
            function.name.clone()
        };
        // An aggregate takes 0 to 3 arguments, whatever the catalog requires: a
        // call written without its arguments is the slightly wrong query that
        // reaches an engine's recovery paths. A scalar function takes what it
        // requires, up to three, and none when the flaw says so.
        let mut arguments = if aggregate {
            self.d.below(4)
        } else {
            function.arity(|n| self.d.below(n))
        };
        if self.flaws.take(Flaw::MissingArgument) {
            arguments = 0;
        }
        let list: Vec<String> = (0..arguments).map(|_| self.expr()).collect();
        format!("{name}({})", list.join(", "))
    }

    /// An aggregate of `summarize`, now and then named, now and then the
    /// `arg_max` / `arg_min` forms, which take `*` or columns. That form, one
    /// aggregate in four, is hand-written: the shape of #2272 (a call with no
    /// arguments), kept as one draw among many rather than tuned to it.
    fn aggregate(&mut self) -> String {
        let name = if self.d.flip() {
            let name = self.column();
            format!("{name} = ")
        } else {
            String::new()
        };
        let body = if self.d.chance(1, 4) {
            let function = *self.d.pick_ref(&["arg_max", "arg_min", "argmax", "argmin"]);
            let ordering = self.column();
            // None, `*` or columns: the first is what an author who has not
            // yet chosen what to return writes.
            let form = self.d.below(4);
            if self.flaws.take(Flaw::MissingArgument) || form == 0 {
                format!("{function}()")
            } else if form == 1 {
                format!("{function}({ordering}, *)")
            } else {
                let columns = self.columns(1, 3).join(", ");
                format!("{function}({ordering}, {columns})")
            }
        } else {
            self.call(true)
        };
        format!("{name}{body}")
    }

    fn assignments(&mut self, max: usize) -> String {
        let count = length(&mut self.d, 1, max);
        (0..count)
            .map(|_| {
                let name = self.column();
                format!("{name} = {}", self.expr())
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// A table, a bound table, a custom table, or a made-up source.
    fn source(&mut self) -> String {
        match *weighted(
            &mut self.d,
            &[(8, 0), (2, 1), (1, 2), (1, 3), (1, 4), (1, 5), (3, 6)],
        ) {
            0 => self.table(),
            1 if !self.tabulars.is_empty() => self.d.pick_ref(&self.tabulars.clone()).clone(),
            2 => format!(
                "datatable({}:string, {}:long) [{}, {}]",
                self.word(),
                self.word(),
                self.string(),
                self.d.below(100)
            ),
            3 => format!("print {} = {}", self.word(), self.literal()),
            4 => format!(
                "range {} from 1 to {} step 1",
                self.word(),
                self.d.below(50) + 2
            ),
            5 => format!("union {}, {}", self.table(), self.table()),
            // A custom log table of a workspace (`Name_CL`): one the catalog
            // cannot know, as most real queries have.
            6 => format!("{}_CL", self.word()),
            _ => self.table(),
        }
    }

    /// A source and its operators, one to a line or on one.
    fn tabular(&mut self) -> String {
        let mut out = self.source();
        let separator = if self.d.flip() { "\n| " } else { " | " };
        let stages = length(&mut self.d, 0, 4);
        for _ in 0..stages {
            out.push_str(separator);
            out.push_str(&self.stage());
        }
        out
    }

    /// A subquery in parentheses, a table alone past the depth bound.
    fn subquery(&mut self) -> String {
        if self.depth.enter() {
            let text = self.tabular();
            self.depth.leave();
            format!("({text})")
        } else {
            format!("({})", self.table())
        }
    }

    fn stage(&mut self) -> String {
        match *weighted(
            &mut self.d,
            &[
                (6, 0),
                (3, 1),
                (3, 2),
                (6, 3),
                (1, 4),
                (1, 5),
                (2, 6),
                (2, 7),
                (1, 8),
                (1, 9),
                (1, 10),
                (1, 11),
                (1, 12),
                (1, 13),
                (1, 14),
                (1, 15),
            ],
        ) {
            0 => format!("where {}", self.expr()),
            1 => format!("extend {}", self.assignments(2)),
            2 => self.project(),
            3 => self.summarize(),
            4 => {
                let kind = *self
                    .d
                    .pick_ref(&["inner", "leftouter", "rightanti", "fullouter"]);
                let right = self.subquery();
                let on = self.columns(1, 2).join(", ");
                format!("join kind={kind} {right} on {on}")
            }
            5 => format!(
                "{} {}",
                self.d.pick_ref(&["mv-expand", "mvexpand"]),
                self.column()
            ),
            6 => format!(
                "{} {}",
                self.d.pick_ref(&["take", "limit"]),
                self.d.below(1000) + 1
            ),
            7 => {
                let keyword = *self.d.pick_ref(&["sort", "order"]);
                let keys: Vec<String> = (0..length(&mut self.d, 1, 2))
                    .map(|_| {
                        let order = *self.d.pick_ref(&["", " asc", " desc"]);
                        format!("{}{order}", self.column())
                    })
                    .collect();
                format!("{keyword} by {}", keys.join(", "))
            }
            8 => format!("distinct {}", self.columns(1, 3).join(", ")),
            9 => format!("top {} by {} desc", self.d.below(50) + 1, self.column()),
            10 => "count".to_owned(),
            11 => self.project_list("project-away"),
            12 => format!("project-rename {} = {}", self.column(), self.column()),
            13 => {
                let (column, pattern, name) = (self.column(), self.word(), self.word());
                format!("parse {column} with \"{pattern}=\" {name}")
            }
            14 => {
                let table = self.table();
                format!("lookup kind=leftouter ({table}) on {}", self.column())
            }
            _ => format!("union {}", self.table()),
        }
    }

    fn project(&mut self) -> String {
        if self.d.chance(1, 4) {
            let named = self.assignments(2);
            return format!("project {named}");
        }
        self.project_list("project")
    }

    fn project_list(&mut self, keyword: &str) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return keyword.to_owned();
        }
        format!("{keyword} {}", self.columns(1, 4).join(", "))
    }

    /// `summarize` with 0 to 3 aggregates, and `by` with 0 to 3 columns: one of
    /// the two at least.
    fn summarize(&mut self) -> String {
        let aggregates = length(&mut self.d, 0, 3);
        let mut list: Vec<String> = (0..aggregates).map(|_| self.aggregate()).collect();
        let has_by = self.d.chance(3, 5);
        let by: Vec<String> = if has_by {
            let count = length(&mut self.d, 1, 3);
            (0..count)
                .map(|_| match self.d.below(4) {
                    0 => format!("bin({}, {}h)", self.column(), self.d.below(24) + 1),
                    1 => format!("{} = {}", self.column(), self.column()),
                    _ => self.column(),
                })
                .collect()
        } else {
            Vec::new()
        };
        if list.is_empty() && by.is_empty() {
            list.push("count()".to_owned());
        }
        let mut out = format!("summarize {}", list.join(", "));
        if has_by {
            if self.flaws.take(Flaw::EmptyList) {
                out.push_str(" by");
            } else {
                out.push_str(&format!(" by {}", by.join(", ")));
            }
        }
        out
    }

    /// `let`: a scalar, a table, or a function of two arguments.
    fn let_statement(&mut self, index: usize) -> String {
        let name = format!("{}_{index}", self.word());
        let text = match *weighted(&mut self.d, &[(4, 0), (3, 1), (1, 2)]) {
            0 => format!("let {name} = {};", self.expr()),
            1 => {
                let table = self.subquery();
                self.tabulars.push(name.clone());
                return format!("let {name} = {table};");
            }
            _ => format!(
                "let {name} = ({}:string, {}:long) {{ {} }};",
                self.word(),
                self.word(),
                self.expr()
            ),
        };
        self.scalars.push(name);
        text
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::query::tests::buffers;

    /// What `f` writes over a range of draws, with no flaw and one bound table.
    fn draws(f: impl Fn(&mut Kql<'_, '_>) -> String) -> Vec<String> {
        buffers(400, 0x3164_0000_0002)
            .iter()
            .map(|bytes| {
                let mut u = Unstructured::new(bytes);
                let mut d = Draw::new(&mut u);
                let flaws = Flaws::draw(&mut d, 0);
                f(&mut Kql {
                    d,
                    depth: Depth::new(3),
                    flaws,
                    scalars: Vec::new(),
                    tabulars: vec!["bound_0".to_owned()],
                    cat: catalog::kql(),
                })
            })
            .collect()
    }

    /// A named shape a draw may have.
    type Shape<'a> = (&'a str, &'a dyn Fn(&str) -> bool);

    /// Every draw is one of the `shapes`, and each shape is seen.
    fn each_shape(texts: &[String], shapes: &[Shape<'_>]) {
        for text in texts {
            assert!(
                shapes.iter().any(|(_, is)| is(text)),
                "{text} is none of the shapes"
            );
        }
        for (name, is) in shapes {
            assert!(texts.iter().any(|t| is(t)), "no draw is a {name}");
        }
    }

    #[test]
    fn a_string_is_one_of_the_seven_forms() {
        let texts = draws(|k| k.string());
        let word = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_lowercase());
        each_shape(
            &texts,
            &[
                ("double-quoted word", &|t| {
                    t.strip_prefix('"')
                        .and_then(|r| r.strip_suffix('"'))
                        .is_some_and(word)
                }),
                ("single-quoted word", &|t| {
                    t.strip_prefix('\'')
                        .and_then(|r| r.strip_suffix('\''))
                        .is_some_and(word)
                }),
                ("two words", &|t| {
                    t.strip_prefix('"')
                        .and_then(|r| r.strip_suffix('"'))
                        .and_then(|r| r.split_once(' '))
                        .is_some_and(|(a, b)| a == b)
                }),
                ("verbatim path", &|t| t.starts_with("@\"C:\\Users\\")),
                ("unicode", &|t| t == "\"\u{e9}\u{1F600}\""),
                ("escaped quote", &|t| t.contains("\\\"")),
                ("hex string", &|t| t.starts_with("h\"")),
            ],
        );
    }

    #[test]
    fn a_source_is_one_of_its_seven_forms() {
        let texts = draws(|k| k.source());
        let tables = &catalog::kql().tables;
        each_shape(
            &texts,
            &[
                ("table", &|t| tables.iter().any(|n| n == t)),
                ("bound table", &|t| t == "bound_0"),
                ("datatable", &|t| t.starts_with("datatable(")),
                ("print", &|t| t.starts_with("print ")),
                ("range", &|t| t.starts_with("range ")),
                ("union", &|t| t.starts_with("union ")),
                ("custom table", &|t| {
                    t.ends_with("_CL") && !tables.iter().any(|n| n == t)
                }),
            ],
        );
    }

    #[test]
    fn a_stage_is_the_operator_its_arm_names() {
        let texts = draws(|k| k.stage());
        let starts = |p: &'static str| move |t: &str| t.starts_with(p);
        let (wh, ex, pr, su, jo, di, to) = (
            starts("where "),
            starts("extend "),
            starts("project"),
            starts("summarize"),
            starts("join kind="),
            starts("distinct "),
            starts("top "),
        );
        each_shape(
            &texts,
            &[
                ("where", &wh),
                ("extend", &ex),
                ("project", &|t| pr(t) && !t.starts_with("project-")),
                ("summarize", &su),
                ("join", &jo),
                ("mv-expand", &|t| {
                    t.starts_with("mv-expand ") || t.starts_with("mvexpand ")
                }),
                ("take", &|t| {
                    t.starts_with("take ") || t.starts_with("limit ")
                }),
                ("sort", &|t| {
                    t.starts_with("sort by ") || t.starts_with("order by ")
                }),
                ("distinct", &di),
                ("top", &to),
                ("count", &|t| t == "count"),
                ("project-away", &starts("project-away ")),
                ("project-rename", &starts("project-rename ")),
                ("parse", &starts("parse ")),
                ("lookup", &starts("lookup kind=leftouter (")),
                ("union", &starts("union ")),
            ],
        );
    }
}
