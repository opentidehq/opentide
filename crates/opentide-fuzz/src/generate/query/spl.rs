//! SPL queries (#2769): a search or a generating command, then pipeline commands
//! with their arguments (`stats` with its aggregates and `by`, `eval`, `where`,
//! `table`, `fields`, `sort`, `rex`, `top`, `timechart`, `lookup`, `join` and
//! `append` with subsearches, and more), over fields, values and the catalog's
//! functions.
//!
//! About one query in eight has a [`Flaw`], as for KQL: an aggregate or a call
//! with no argument, a command or function the catalog does not have, an empty
//! list.

use arbitrary::Unstructured;

use super::catalog::{self, Function};
use super::combine::{Depth, Flaw, Flaws, length, weighted};
use crate::generate::Draw;

/// How many queries in a hundred have a flaw.
const FLAW_PERCENT: u8 = 12;

/// Fields the queries read, with the ones of the catalog besides.
const FIELDS: &[&str] = &[
    "host",
    "source",
    "sourcetype",
    "user",
    "src_ip",
    "dest_ip",
    "action",
    "status",
    "process",
    "CommandLine",
    "EventCode",
    "_time",
    "count",
    "bytes",
];

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    Spl {
        d: draw,
        depth: Depth::new(2),
        flaws,
        cat: catalog::spl(),
    }
    .query()
}

struct Spl<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    cat: &'static catalog::Spl,
}

impl Spl<'_, '_> {
    fn query(&mut self) -> String {
        let mut out = self.start();
        let commands = length(&mut self.d, 0, 4);
        for _ in 0..commands {
            out.push_str(" | ");
            out.push_str(&self.command());
        }
        out
    }

    fn word(&mut self) -> &'static str {
        self.d.word()
    }

    fn field(&mut self) -> String {
        if self.d.chance(1, 6) && !self.cat.fields.is_empty() {
            let at = self.d.below(self.cat.fields.len());
            if let Some(field) = self.cat.fields.get(at) {
                return field.clone();
            }
        }
        (*self.d.pick_ref(FIELDS)).to_owned()
    }

    fn fields(&mut self, min: usize, max: usize) -> Vec<String> {
        let count = length(&mut self.d, min, max);
        (0..count).map(|_| self.field()).collect()
    }

    fn value(&mut self) -> String {
        match *weighted(&mut self.d, &[(4, 0), (3, 1), (2, 2), (2, 3), (1, 4)]) {
            0 => self.word().to_owned(),
            1 => format!("\"{}\"", self.word()),
            2 => self.d.below(1000).to_string(),
            3 => format!("{}*", self.word()),
            _ => format!("\"{} {}\"", self.word(), self.word()),
        }
    }

    /// The search that starts a query, or a generating command.
    fn start(&mut self) -> String {
        if self.d.chance(1, 5) {
            return self.generating();
        }
        let terms = length(&mut self.d, 1, 4);
        let mut out = String::new();
        for index in 0..terms {
            if index > 0 {
                out.push(' ');
            }
            out.push_str(&self.term());
        }
        out
    }

    fn generating(&mut self) -> String {
        match self.d.below(5) {
            0 => format!(
                "| tstats count where index={} by {}",
                self.word(),
                self.field()
            ),
            1 => format!("| inputlookup {}.csv", self.word()),
            2 => format!("| makeresults count={}", self.d.below(20) + 1),
            3 => format!("| rest /services/{}/info", self.word()),
            _ => format!(
                "| metadata type={}",
                self.d.pick_ref(&["hosts", "sources", "sourcetypes"])
            ),
        }
    }

    /// One term of a search.
    fn term(&mut self) -> String {
        match *weighted(
            &mut self.d,
            &[
                (6, 0),
                (3, 1),
                (2, 2),
                (1, 3),
                (1, 4),
                (1, 5),
                (1, 6),
                (1, 7),
            ],
        ) {
            0 => format!("{}={}", self.field(), self.value()),
            1 => self.word().to_owned(),
            2 => format!("\"{} {}\"", self.word(), self.word()),
            3 => format!("{}!={}", self.field(), self.value()),
            4 => format!("NOT {}={}", self.field(), self.value()),
            5 => format!(
                "({}={} OR {}={})",
                self.field(),
                self.value(),
                self.field(),
                self.value()
            ),
            6 => format!(
                "earliest=-{}{}",
                self.d.below(30) + 1,
                self.d.pick_ref(&["h", "d", "m"])
            ),
            _ => {
                let field = self.field();
                format!("{field} IN ({}, {})", self.value(), self.value())
            }
        }
    }

    /// A subsearch in brackets: a search and a command or two. A bare search
    /// past the depth bound.
    fn subsearch(&mut self) -> String {
        if self.depth.enter() {
            let mut text = format!("search {}", self.term());
            if self.d.flip() {
                text.push_str(" | ");
                text.push_str(&self.command());
            }
            self.depth.leave();
            format!("[{text}]")
        } else {
            format!("[search {}]", self.term())
        }
    }

    fn call(&mut self, aggregate: bool) -> String {
        let functions: &'static [Function] = if aggregate {
            &self.cat.aggregates
        } else {
            &self.cat.evals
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
        let mut arguments = function.arity(|n| self.d.below(n));
        if self.flaws.take(Flaw::MissingArgument) {
            arguments = 0;
        }
        let list: Vec<String> = (0..arguments)
            .map(|_| if aggregate { self.field() } else { self.expr() })
            .collect();
        format!("{name}({})", list.join(", "))
    }

    /// An eval expression: past the depth bound a field or a literal.
    fn expr(&mut self) -> String {
        if !self.depth.enter() {
            return if self.d.flip() {
                self.field()
            } else {
                self.value()
            };
        }
        let text = match *weighted(
            &mut self.d,
            &[(4, 0), (3, 1), (4, 2), (3, 3), (1, 4), (1, 5)],
        ) {
            0 => self.field(),
            1 => self.value(),
            2 => self.call(false),
            3 => {
                let op = *self.d.pick_ref(&["+", "-", "*", "/", "%", "."]);
                format!("{} {op} {}", self.field(), self.expr())
            }
            4 => format!("if({}, {}, {})", self.condition(), self.expr(), self.expr()),
            _ => format!("({})", self.expr()),
        };
        self.depth.leave();
        text
    }

    /// A boolean expression, for `where` and `if`.
    fn condition(&mut self) -> String {
        match self.d.below(5) {
            0 => format!("{} > {}", self.field(), self.d.below(1000)),
            1 => format!("{}=\"{}\"", self.field(), self.word()),
            2 => format!("like({}, \"%{}%\")", self.field(), self.word()),
            3 => format!("isnotnull({})", self.field()),
            _ => format!(
                "{}!={} AND {} < {}",
                self.field(),
                self.value(),
                self.field(),
                self.d.below(100)
            ),
        }
    }

    /// An aggregate of `stats`: a catalog function over a field, now and then
    /// named.
    fn aggregate(&mut self) -> String {
        let body = if self.d.chance(1, 3) {
            "count".to_owned()
        } else {
            self.call(true)
        };
        if self.d.flip() {
            let keyword = *self.d.pick_ref(&["as", "AS"]);
            format!("{body} {keyword} {}", self.word())
        } else {
            body
        }
    }

    fn aggregates(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        (0..count)
            .map(|_| self.aggregate())
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// `by` and its fields now and then.
    fn by(&mut self) -> String {
        if !self.d.flip() {
            return String::new();
        }
        if self.flaws.take(Flaw::EmptyList) {
            return " by".to_owned();
        }
        format!(" by {}", self.fields(1, 3).join(", "))
    }

    fn command(&mut self) -> String {
        let choice = *weighted(
            &mut self.d,
            &[
                (6, 0),
                (4, 1),
                (4, 2),
                (3, 3),
                (3, 4),
                (2, 5),
                (2, 6),
                (2, 7),
                (2, 8),
                (2, 9),
                (2, 10),
                (2, 11),
                (2, 12),
                (1, 13),
                (1, 14),
                (1, 15),
                (1, 16),
                (1, 17),
                (1, 18),
                (3, 19),
            ],
        );
        if choice < 10 {
            self.command_a(choice)
        } else {
            self.command_b(choice)
        }
    }

    /// The first ten commands of [`Spl::command`]'s table.
    fn command_a(&mut self, choice: u8) -> String {
        match choice {
            0 => {
                let keyword = *self.d.pick_ref(&["stats", "eventstats", "streamstats"]);
                format!("{keyword} {}{}", self.aggregates(), self.by())
            }
            1 => {
                let count = length(&mut self.d, 1, 2);
                let assignments: Vec<String> = (0..count)
                    .map(|_| format!("{} = {}", self.field(), self.expr()))
                    .collect();
                format!("eval {}", assignments.join(", "))
            }
            2 => format!("where {}", self.condition()),
            3 => self.list_command("table", " "),
            4 => {
                let sign = *self.d.pick_ref(&["", "+ ", "- "]);
                if self.flaws.take(Flaw::EmptyList) {
                    return "fields".to_owned();
                }
                format!("fields {sign}{}", self.fields(1, 3).join(", "))
            }
            5 => {
                let keys: Vec<String> = (0..length(&mut self.d, 1, 2))
                    .map(|_| {
                        let sign = *self.d.pick_ref(&["", "-", "+"]);
                        format!("{sign}{}", self.field())
                    })
                    .collect();
                format!("sort {}", keys.join(", "))
            }
            6 => format!(
                "{} {}",
                self.d.pick_ref(&["head", "tail"]),
                self.d.below(100) + 1
            ),
            7 => self.list_command("dedup", " "),
            8 => {
                let keyword = *self.d.pick_ref(&["as", "AS"]);
                format!("rename {} {keyword} {}", self.field(), self.word())
            }
            9 => format!("rex field={} \"(?<{}>[a-z]+)\"", self.field(), self.word()),
            _ => self.catalog_command(),
        }
    }

    /// The rest of [`Spl::command`]'s table.
    fn command_b(&mut self, choice: u8) -> String {
        match choice {
            10 => format!(
                "{} limit={} {}{}",
                self.d.pick_ref(&["top", "rare"]),
                self.d.below(20) + 1,
                self.field(),
                self.by()
            ),
            11 => format!(
                "timechart span={}{} {}{}",
                self.d.below(12) + 1,
                self.d.pick_ref(&["m", "h", "d"]),
                self.aggregate_for_chart(),
                self.by()
            ),
            12 => format!(
                "lookup {}.csv {} OUTPUT {}",
                self.word(),
                self.field(),
                self.field()
            ),
            13 => {
                let sub = self.subsearch();
                format!("join type=inner {} {sub}", self.field())
            }
            14 => format!(
                "{} {}",
                self.d.pick_ref(&["append", "appendcols"]),
                self.subsearch()
            ),
            15 => format!(
                "fillnull value={} {}",
                self.d.below(10),
                self.fields(1, 2).join(" ")
            ),
            16 => format!("mvexpand {}", self.field()),
            17 => format!("bin {} span={}h", self.field(), self.d.below(12) + 1),
            18 => format!(
                "spath input={} path={}.{} output={}",
                self.field(),
                self.word(),
                self.word(),
                self.word()
            ),
            _ => self.catalog_command(),
        }
    }

    fn aggregate_for_chart(&mut self) -> String {
        if self.d.flip() {
            "count".to_owned()
        } else {
            self.call(true)
        }
    }

    fn list_command(&mut self, keyword: &str, separator: &str) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return keyword.to_owned();
        }
        format!("{keyword} {}", self.fields(1, 3).join(separator))
    }

    /// A command of the catalog by its name alone, or one it does not have.
    fn catalog_command(&mut self) -> String {
        if self.flaws.take(Flaw::UnknownName) {
            return format!("no_such_{}", self.word());
        }
        let at = self.d.below(self.cat.commands.len());
        match self.cat.commands.get(at) {
            Some(command) if command.kind != "generating" => command.name.clone(),
            _ => "reverse".to_owned(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::query::tests::buffers;

    /// What `f` writes over a range of draws, with no flaw.
    fn draws(f: impl Fn(&mut Spl<'_, '_>) -> String) -> Vec<String> {
        buffers(300, 0x3164_0000_0001)
            .iter()
            .map(|bytes| {
                let mut u = Unstructured::new(bytes);
                let mut d = Draw::new(&mut u);
                let flaws = Flaws::draw(&mut d, 0);
                f(&mut Spl {
                    d,
                    depth: Depth::new(2),
                    flaws,
                    cat: catalog::spl(),
                })
            })
            .collect()
    }

    /// Every draw of `f` starts with one of `prefixes`, and each prefix is seen.
    fn each_prefix(f: impl Fn(&mut Spl<'_, '_>) -> String, prefixes: &[&str]) {
        let texts = draws(f);
        for text in &texts {
            assert!(
                prefixes.iter().any(|p| text.starts_with(p)),
                "{text} starts with none of {prefixes:?}"
            );
        }
        for prefix in prefixes {
            assert!(
                texts.iter().any(|t| t.starts_with(prefix)),
                "no draw starts with {prefix}"
            );
        }
    }

    #[test]
    fn a_command_of_the_first_table_is_the_one_its_number_names() {
        let table: [(u8, &[&str]); 10] = [
            (0, &["stats ", "eventstats ", "streamstats "]),
            (1, &["eval "]),
            (2, &["where "]),
            (3, &["table "]),
            (4, &["fields "]),
            (5, &["sort "]),
            (6, &["head ", "tail "]),
            (7, &["dedup "]),
            (8, &["rename "]),
            (9, &["rex field="]),
        ];
        for (choice, prefixes) in table {
            each_prefix(|s: &mut Spl<'_, '_>| s.command_a(choice), prefixes);
        }
    }

    #[test]
    fn a_command_of_the_second_table_is_the_one_its_number_names() {
        let table: [(u8, &[&str]); 9] = [
            (10, &["top ", "rare "]),
            (11, &["timechart span="]),
            (12, &["lookup "]),
            (13, &["join type=inner "]),
            (14, &["append ", "appendcols "]),
            (15, &["fillnull value="]),
            (16, &["mvexpand "]),
            (17, &["bin "]),
            (18, &["spath input="]),
        ];
        for (choice, prefixes) in table {
            each_prefix(|s: &mut Spl<'_, '_>| s.command_b(choice), prefixes);
        }
    }

    #[test]
    fn a_term_is_the_form_its_arm_writes() {
        let texts = draws(|s: &mut Spl<'_, '_>| s.term());
        let has = |f: &dyn Fn(&str) -> bool| texts.iter().any(|t| f(t));
        assert!(has(&|t| t.starts_with("NOT ")), "NOT");
        assert!(has(&|t| t.contains("!=") && !t.starts_with("NOT ")), "!=");
        assert!(has(&|t| t.starts_with('(') && t.contains(" OR ")), "OR");
        assert!(has(&|t| t.starts_with("earliest=-")), "earliest");
        assert!(has(&|t| t.contains(" IN (")), "IN");
        assert!(has(&|t| t.starts_with('"') && t.contains(' ')), "phrase");
    }

    #[test]
    fn a_condition_is_the_form_its_arm_writes() {
        let texts = draws(|s: &mut Spl<'_, '_>| s.condition());
        let has = |f: &dyn Fn(&str) -> bool| texts.iter().any(|t| f(t));
        assert!(has(&|t| t.contains(" > ")), ">");
        assert!(has(&|t| t.contains("=\"") && !t.contains("!=")), "=");
        assert!(has(&|t| t.starts_with("like(")), "like");
        assert!(has(&|t| t.starts_with("isnotnull(")), "isnotnull");
        assert!(has(&|t| t.contains("!=") && t.contains(" AND ")), "AND");
    }
}
