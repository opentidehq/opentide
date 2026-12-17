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
use super::combine::{Depth, Flaw, Flaws, length};
use crate::choose;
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
    drawn(u).0
}

/// A query drawn from `u`, and whether it was drawn something wrong: a flaw, or what
/// Splunk's grammar refuses and the generator writes all the same (a catalog command
/// by its name alone, a wildcard value in an `eval` expression). One drawn neither
/// parses, and the `spl` target holds it to that.
pub fn drawn(u: &mut Unstructured<'_>) -> (String, bool) {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    let flawed = flaws.pending();
    let mut spl = Spl {
        d: draw,
        depth: Depth::new(2),
        flaws,
        wrong: false,
        cat: catalog::spl(),
    };
    let text = spl.query();
    (text, flawed || spl.wrong)
}

struct Spl<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    /// Whether something Splunk's grammar refuses was written.
    wrong: bool,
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
        choose!(self.d;
            4 => self.word().to_owned(),
            3 => format!("\"{}\"", self.word()),
            2 => self.d.below(1000).to_string(),
            2 => format!("{}*", self.word()),
            else 1 => format!("\"{} {}\"", self.word(), self.word()),
        )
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
        choose!(self.d;
            1 => format!(
                "| tstats count where index={} by {}",
                self.word(),
                self.field()
            ),
            1 => format!("| inputlookup {}.csv", self.word()),
            1 => format!("| makeresults count={}", self.d.below(20) + 1),
            1 => format!("| rest /services/{}/info", self.word()),
            else 1 => format!(
                "| metadata type={}",
                self.d.pick_ref(&["hosts", "sources", "sourcetypes"])
            ),
        )
    }

    /// One term of a search.
    fn term(&mut self) -> String {
        choose!(self.d;
            6 => format!("{}={}", self.field(), self.value()),
            3 => self.word().to_owned(),
            2 => format!("\"{} {}\"", self.word(), self.word()),
            1 => format!("{}!={}", self.field(), self.value()),
            1 => format!("NOT {}={}", self.field(), self.value()),
            1 => format!(
                "({}={} OR {}={})",
                self.field(),
                self.value(),
                self.field(),
                self.value()
            ),
            1 => format!(
                "earliest=-{}{}",
                self.d.below(30) + 1,
                self.d.pick_ref(&["h", "d", "m"])
            ),
            else 1 => self.in_term(),
        )
    }

    /// `field IN (a, b)`.
    fn in_term(&mut self) -> String {
        let field = self.field();
        format!("{field} IN ({}, {})", self.value(), self.value())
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
                self.expr_value()
            };
        }
        let text = choose!(self.d;
            4 => self.field(),
            3 => self.expr_value(),
            4 => self.call(false),
            3 => self.operation(),
            1 => format!("if({}, {}, {})", self.condition(), self.expr(), self.expr()),
            else 1 => format!("({})", self.expr()),
        );
        self.depth.leave();
        text
    }

    /// A value in an expression: a wildcard (`a*`) is no value there.
    fn expr_value(&mut self) -> String {
        let value = self.value();
        self.wrong |= value.ends_with('*');
        value
    }

    /// `field <operator> expression`, the operator drawn first.
    fn operation(&mut self) -> String {
        let op = *self.d.pick_ref(&["+", "-", "*", "/", "%", "."]);
        format!("{} {op} {}", self.field(), self.expr())
    }

    /// A boolean expression, for `where` and `if`.
    fn condition(&mut self) -> String {
        choose!(self.d;
            1 => format!("{} > {}", self.field(), self.d.below(1000)),
            1 => format!("{}=\"{}\"", self.field(), self.word()),
            1 => format!("like({}, \"%{}%\")", self.field(), self.word()),
            1 => format!("isnotnull({})", self.field()),
            else 1 => format!(
                "{}!={} AND {} < {}",
                self.field(),
                self.expr_value(),
                self.field(),
                self.d.below(100)
            ),
        )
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

    /// A command: the first of the table is the likeliest.
    fn command(&mut self) -> String {
        choose!(self.d;
            6 => self.stats(),
            4 => self.eval(),
            4 => format!("where {}", self.condition()),
            3 => self.list_command("table", " "),
            3 => self.fields_command(),
            2 => self.sort(),
            2 => format!(
                "{} {}",
                self.d.pick_ref(&["head", "tail"]),
                self.d.below(100) + 1
            ),
            2 => self.list_command("dedup", " "),
            2 => self.rename(),
            2 => format!("rex field={} \"(?<{}>[a-z]+)\"", self.field(), self.word()),
            2 => format!(
                "{} limit={} {}{}",
                self.d.pick_ref(&["top", "rare"]),
                self.d.below(20) + 1,
                self.field(),
                self.by()
            ),
            2 => format!(
                "timechart span={}{} {}{}",
                self.d.below(12) + 1,
                self.d.pick_ref(&["m", "h", "d"]),
                self.aggregate_for_chart(),
                self.by()
            ),
            2 => format!(
                "lookup {}.csv {} OUTPUT {}",
                self.word(),
                self.field(),
                self.field()
            ),
            1 => self.join(),
            1 => format!(
                "{} {}",
                self.d.pick_ref(&["append", "appendcols"]),
                self.subsearch()
            ),
            1 => format!(
                "fillnull value={} {}",
                self.d.below(10),
                self.fields(1, 2).join(" ")
            ),
            1 => format!("mvexpand {}", self.field()),
            1 => format!("bin {} span={}h", self.field(), self.d.below(12) + 1),
            1 => format!(
                "spath input={} path={}.{} output={}",
                self.field(),
                self.word(),
                self.word(),
                self.word()
            ),
            else 3 => self.catalog_command(),
        )
    }

    /// `stats`, `eventstats` or `streamstats`, with aggregates and `by`.
    fn stats(&mut self) -> String {
        let keyword = *self.d.pick_ref(&["stats", "eventstats", "streamstats"]);
        format!("{keyword} {}{}", self.aggregates(), self.by())
    }

    /// `eval` with one or two assignments.
    fn eval(&mut self) -> String {
        let count = length(&mut self.d, 1, 2);
        let assignments: Vec<String> = (0..count)
            .map(|_| format!("{} = {}", self.field(), self.expr()))
            .collect();
        format!("eval {}", assignments.join(", "))
    }

    /// `fields`, with a sign, and its list (none on the flaw).
    fn fields_command(&mut self) -> String {
        let sign = *self.d.pick_ref(&["", "+ ", "- "]);
        if self.flaws.take(Flaw::EmptyList) {
            return "fields".to_owned();
        }
        format!("fields {sign}{}", self.fields(1, 3).join(", "))
    }

    /// `sort` with one or two signed keys.
    fn sort(&mut self) -> String {
        let keys: Vec<String> = (0..length(&mut self.d, 1, 2))
            .map(|_| {
                let sign = *self.d.pick_ref(&["", "-", "+"]);
                format!("{sign}{}", self.field())
            })
            .collect();
        format!("sort {}", keys.join(", "))
    }

    /// `rename field as name`.
    fn rename(&mut self) -> String {
        let keyword = *self.d.pick_ref(&["as", "AS"]);
        format!("rename {} {keyword} {}", self.field(), self.word())
    }

    /// `join type=inner field [subsearch]`.
    fn join(&mut self) -> String {
        let sub = self.subsearch();
        format!("join type=inner {} {sub}", self.field())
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
        // By its name alone: many need arguments.
        self.wrong = true;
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
                    wrong: false,
                    cat: catalog::spl(),
                })
            })
            .collect()
    }

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("spl.rs"),
            0x3029_c5ee_f9fd_c8b1,
            |written| {
                for bytes in buffers(1_500, 0x3164_0000_0003) {
                    written.add(&super::query(&mut Unstructured::new(&bytes)));
                }
            },
        );
    }

    #[test]
    fn a_command_of_the_table_is_written_as_its_name_says() {
        let prefixes = [
            "stats ",
            "eventstats ",
            "streamstats ",
            "eval ",
            "where ",
            "table ",
            "fields ",
            "sort ",
            "head ",
            "tail ",
            "dedup ",
            "rename ",
            "rex field=",
            "top ",
            "rare ",
            "timechart span=",
            "lookup ",
            "join type=inner ",
            "append ",
            "appendcols ",
            "fillnull value=",
            "mvexpand ",
            "bin ",
            "spath input=",
        ];
        let texts = draws(|s: &mut Spl<'_, '_>| s.command());
        for prefix in prefixes {
            assert!(
                texts.iter().any(|t| t.starts_with(prefix)),
                "no command starts with {prefix}"
            );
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
        assert!(has(&|t| t.chars().all(|c| c.is_ascii_alphabetic())), "word");
        assert!(texts.iter().all(|t| !t.is_empty() && t != "xyzzy"));
    }

    #[test]
    fn an_in_term_is_a_field_and_two_values() {
        for text in draws(|s: &mut Spl<'_, '_>| s.in_term()) {
            let (field, list) = text.split_once(" IN (").expect(&text);
            assert!(!field.is_empty() && !field.contains(' '), "{text}");
            assert!(list.ends_with(')') && list.contains(", "), "{text}");
        }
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
        assert!(texts.iter().all(|t| t.len() > 8));
    }

    #[test]
    fn a_value_is_a_word_a_quoted_word_a_number_a_prefix_or_a_phrase() {
        let texts = draws(|s: &mut Spl<'_, '_>| s.value());
        let has = |f: &dyn Fn(&str) -> bool| texts.iter().any(|t| f(t));
        assert!(has(&|t| t.chars().all(|c| c.is_ascii_alphabetic())), "word");
        assert!(has(&|t| t.chars().all(|c| c.is_ascii_digit())), "number");
        assert!(has(&|t| t.starts_with('"') && !t.contains(' ')), "quoted");
        assert!(has(&|t| t.ends_with('*') && !t.starts_with('"')), "prefix");
        assert!(has(&|t| t.starts_with('"') && t.contains(' ')), "phrase");
        assert!(texts.iter().all(|t| !t.is_empty() && t != "xyzzy"));
    }

    #[test]
    fn a_generating_command_starts_with_a_pipe_and_names_one_of_five() {
        let texts = draws(|s: &mut Spl<'_, '_>| s.generating());
        for prefix in [
            "| tstats count where index=",
            "| inputlookup ",
            "| makeresults count=",
            "| rest /services/",
            "| metadata type=",
        ] {
            assert!(texts.iter().any(|t| t.starts_with(prefix)), "{prefix}");
        }
        assert!(texts.iter().all(|t| t.starts_with("| ")));
    }

    #[test]
    fn an_eval_expression_is_a_name_a_value_a_call_an_operation_an_if_or_parentheses() {
        let texts = draws(|s: &mut Spl<'_, '_>| s.expr());
        let has = |f: &dyn Fn(&str) -> bool| texts.iter().any(|t| f(t));
        assert!(has(&|t| t.starts_with("if(") && t.ends_with(')')), "if");
        assert!(has(&|t| t.starts_with('(') && t.ends_with(')')), "parens");
        assert!(
            has(&|t| t.contains('(') && !t.starts_with(['(', 'i'])),
            "call"
        );
        assert!(has(&|t| t.chars().all(|c| c.is_ascii_digit())), "number");
        assert!(texts.iter().all(|t| !t.is_empty() && t != "xyzzy"));
    }

    #[test]
    fn an_operation_is_a_field_an_operator_and_an_expression() {
        let texts = draws(|s: &mut Spl<'_, '_>| s.operation());
        for op in ["+", "-", "*", "/", "%", "."] {
            let spaced = format!(" {op} ");
            assert!(texts.iter().any(|t| t.contains(&spaced)), "{op}");
        }
        assert!(texts.iter().all(|t| t.matches(' ').count() >= 2));
    }
}
