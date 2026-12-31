//! ES|QL queries (#2770): a source command and processing commands, over
//! expressions that call the catalog's functions.
//!
//! Every command of the grammar is written (`where`, `eval`, `keep`, `drop`,
//! `rename`, `sort`, `limit`, `stats`, `inline stats`, `dissect`, `grok`,
//! `enrich`, `mv_expand`, the joins, `change_point`, `completion`, `sample`,
//! `fork`, `rerank`, `fuse`, `uri_parts`, `registered_domain`, `user_agent`,
//! `ip_location`, `metrics_info`, `ts_info`, `ts_collapse`, `dedup`, `mmr`,
//! `highlight`, `dense_vector`, `fillnull`, and a command the catalog does not
//! have), with the source commands (`from` with subqueries, `ts`, `row`, `show`,
//! `explain`, `promql`) and the `set` directive.
//!
//! **The stack.** Which commands and functions an Elastic release accepts is the
//! catalog's (`opentide_esql::Catalog`: each row's lines), and the stack a
//! target draws (#2768's setting) picks the lines: on `9.2`, a query writes the
//! commands and functions the catalog gives that line. With no stack, or one
//! that does not parse (`"nine"`), a query draws from the whole range, so a name
//! one release lacks is written too.
//!
//! About one query in eight has a [`Flaw`]: a call with no arguments, a command
//! or a function or an index the catalog does not have, a list with nothing in
//! it. These nearly all still parse: the engine's checks, not its parser, find
//! what is wrong.

use arbitrary::Unstructured;
use opentide_esql::StackTarget;

use super::catalog::{self, Gated};
use super::combine::{Depth, Flaw, Flaws, length, weighted};
use super::embedded;
use crate::generate::Draw;
use crate::{choose, dispatch};

/// How many queries in a hundred have a flaw.
const FLAW_PERCENT: u8 = 12;

/// Fields the queries read.
const FIELDS: &[&str] = &[
    "@timestamp",
    "host.name",
    "user.name",
    "process.name",
    "process.command_line",
    "process.parent.name",
    "source.ip",
    "destination.ip",
    "event.code",
    "event.action",
    "event.category",
    "file.path",
    "message",
    "bytes",
    "duration",
];

/// Index names, as one `source_text` token.
const INDICES: &[&str] = &[
    "logs-*",
    "winlogbeat-*",
    ".ds-logs-endpoint.events.process-default",
    "metrics-system.cpu-default",
    "filebeat-8.19.0",
    "my_index",
    "alpha",
    "audit-*",
];

/// Units of an interval: `1 hour`, `5 minutes`.
const UNITS: &[&str] = &[
    "millisecond",
    "second",
    "seconds",
    "minute",
    "minutes",
    "hour",
    "hours",
    "day",
    "days",
    "week",
    "month",
    "year",
];

/// Comparison operators.
const COMPARISONS: &[&str] = &["==", "!=", "<", "<=", ">", ">="];

/// A query drawn from `u`, for a target on `stack` (a `Setting.stack`: `"8.19"`,
/// `"9.5"`, `"serverless"`, or one that does not parse, or none).
pub fn query(u: &mut Unstructured<'_>, stack: Option<&str>) -> String {
    drawn(u, stack).0
}

/// A query drawn from `u` for `stack`, and whether it was drawn something wrong: a
/// flaw, a command the catalog does not have (Elasticsearch's grammar has no rule
/// for one, so what follows its name is the engine's recovery), or a `KQL("…")` or
/// `QSTR("…")` whose query or string is wrong. One drawn none of them is a query the
/// grammar accepts, and the `esql` target holds it to that.
pub fn drawn(u: &mut Unstructured<'_>, stack: Option<&str>) -> (String, bool) {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    let flawed = flaws.pending();
    let style = *weighted(
        &mut draw,
        &[(5, Style::Upper), (4, Style::Lower), (1, Style::Mixed)],
    );
    let mut esql = Esql {
        d: draw,
        depth: Depth::new(3),
        flaws,
        unknown: false,
        setting: false,
        stack: stack.and_then(StackTarget::parse),
        style,
        cat: catalog::esql(),
    };
    let text = esql.query();
    (text, flawed || esql.unknown)
}

/// How the keywords of a query are cased (ES|QL's are case-insensitive).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Style {
    Upper,
    Lower,
    Mixed,
}

struct Esql<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    /// Whether a command the catalog does not have was written, or a query wrong
    /// inside its string.
    unknown: bool,
    /// Whether a setting's value is being written: its numbers have no sign.
    setting: bool,
    stack: Option<StackTarget>,
    style: Style,
    cat: &'static catalog::Esql,
}

impl Esql<'_, '_> {
    fn query(&mut self) -> String {
        let mut out = String::new();
        if self.d.chance(1, 12) {
            out.push_str(&self.set_directive());
        }
        out.push_str(&self.pipeline(0, 5));
        out
    }

    /// A keyword, cased by the query's style.
    fn kw(&mut self, word: &str) -> String {
        match self.style {
            Style::Upper => word.to_uppercase(),
            Style::Lower => word.to_owned(),
            Style::Mixed => {
                if self.d.flip() {
                    word.to_uppercase()
                } else {
                    word.to_owned()
                }
            }
        }
    }

    fn word(&mut self) -> &'static str {
        self.d.word()
    }

    /// Whether the command is one the stack accepts. A name the catalog does
    /// not list is not gated.
    fn command_ok(&self, name: &str) -> bool {
        self.cat
            .commands
            .iter()
            .find(|c| c.function.name == name)
            .is_none_or(|c| c.on(self.stack))
    }

    // ---- names, constants ---------------------------------------------------

    fn field(&mut self) -> String {
        choose!(self.d;
            12 => (*self.d.pick_ref(FIELDS)).to_owned(),
            2 => self.word().to_owned(),
            1 => format!("`{} {}`", self.word(), self.word()),
            1 => format!("`{}``{}`", self.word(), self.word()),
            else 1 => self.parameter(),
        )
    }

    fn parameter(&mut self) -> String {
        choose!(self.d;
            1 => "?".to_owned(),
            1 => format!("?{}", self.d.below(4)),
            1 => format!("?{}", self.word()),
            else 1 => format!("??{}", self.word()),
        )
    }

    /// A pattern a `keep`, `drop` or `rename` takes: a field, or one with a wildcard.
    fn pattern(&mut self) -> String {
        choose!(self.d;
            1 => "*".to_owned(),
            1 => format!("{}.*", self.word()),
            1 => format!("*{}", self.word()),
            else 3 => self.field(),
        )
    }

    fn patterns(&mut self, min: usize, max: usize) -> String {
        let count = length(&mut self.d, min, max);
        (0..count)
            .map(|_| self.pattern())
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn fields(&mut self, min: usize, max: usize) -> String {
        let count = length(&mut self.d, min, max);
        (0..count)
            .map(|_| self.field())
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn string(&mut self) -> String {
        let word = self.word();
        choose!(self.d;
            8 => format!("\"{word}\""),
            2 => "\"\"".to_owned(),
            1 => format!("\"{word}\\\"{word}\""),
            1 => "\"\u{e9}\u{1F600}\"".to_owned(),
            1 => format!("\"\"\"{word} \"quoted\" {word}\"\"\""),
            1 => format!("\"C:\\\\Users\\\\{word}.exe\""),
            1 => format!("\"{word}\\n\\t{word}\""),
            else 1 => format!("\"{word}*\""),
        )
    }

    fn number(&mut self) -> String {
        choose!(self.d;
            1 => format!("{}.{}", self.d.below(100), self.d.below(100)),
            1 => format!("{}e{}", self.d.below(10) + 1, self.d.below(5)),
            1 => format!("0x{:X}", self.d.below(4096)),
            else 2 => self.d.below(10_000).to_string(),
        )
    }

    fn constant(&mut self) -> String {
        choose!(self.d;
            8 => self.number(),
            8 => self.string(),
            1 => "null".to_owned(),
            1 => (*self.d.pick_ref(&["true", "false"])).to_owned(),
            2 => format!("{} {}", self.d.below(90) + 1, self.d.pick_ref(UNITS)),
            // `??p` stands for a name, never for a value.
            1 => self.parameter().replacen("??", "?", 1),
            else 1 => self.array(),
        )
    }

    /// `[1, 2]`, `["a", "b"]`, `[true]`: one kind, with signs on the numbers outside a setting.
    fn array(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        let kind = self.d.below(3);
        let items: Vec<String> = (0..count)
            .map(|_| match kind {
                0 => {
                    let mut sign = *self.d.pick_ref(&["", "-", "+"]);
                    if self.setting {
                        sign = "";
                    }
                    format!("{sign}{}", self.d.below(100))
                }
                1 => self.string(),
                _ => (*self.d.pick_ref(&["true", "false"])).to_owned(),
            })
            .collect();
        format!("[{}]", items.join(", "))
    }

    // ---- expressions --------------------------------------------------------

    /// A boolean expression: a leaf past the depth bound, else any of the forms.
    fn boolean(&mut self) -> String {
        if !self.depth.enter() {
            return self.value();
        }
        let text = choose!(self.d;
            6 => self.value(),
            2 => format!("{} {}", self.kw("not"), self.boolean()),
            3 => self.and(),
            2 => self.or(),
            3 => self.in_expression(),
            2 => self.is_null(),
            2 => self.like(),
            1 => format!("{} : {}", self.field(), self.string()),
            1 => self.full_text(),
            1 => self.in_subquery(),
            else 1 => self.tuple_in_subquery(),
        );
        self.depth.leave();
        text
    }

    /// Two or, now and then, three conditions joined by `and`.
    fn and(&mut self) -> String {
        let (a, b) = (self.boolean(), self.boolean());
        let and = self.kw("and");
        if self.d.chance(1, 4) {
            format!("{a} {and} {b} {and} {}", self.boolean())
        } else {
            format!("{a} {and} {b}")
        }
    }

    fn or(&mut self) -> String {
        let (a, b) = (self.boolean(), self.boolean());
        format!("{a} {} {b}", self.kw("or"))
    }

    /// `field is null` or `field is not null`.
    fn is_null(&mut self) -> String {
        let field = self.field();
        let negated = if self.d.flip() {
            format!("{} ", self.kw("not"))
        } else {
            String::new()
        };
        format!("{field} {} {negated}{}", self.kw("is"), self.kw("null"))
    }

    /// `KQL("…")` or `QSTR("…")`, a query of its own in the string.
    fn full_text(&mut self) -> String {
        let name = *self.d.pick_ref(&["kql", "qstr"]);
        let name = self.kw(name);
        self.query_call(&name)
    }

    /// A call of `name` with a query in its string ([`embedded::call`]).
    fn query_call(&mut self, name: &str) -> String {
        let (text, wrong) = embedded::call(&mut self.d, name);
        self.unknown |= wrong;
        text
    }

    /// `field in (<subquery>)`.
    fn in_subquery(&mut self) -> String {
        let field = self.field();
        let in_ = self.kw("in");
        format!("{field} {in_} ({})", self.subquery_source())
    }

    /// `(a, b) in (<subquery>)`: a tuple compares only against a subquery.
    fn tuple_in_subquery(&mut self) -> String {
        let (a, b) = (self.value(), self.value());
        let in_ = self.kw("in");
        format!("({a}, {b}) {in_} ({})", self.subquery_source())
    }

    fn in_expression(&mut self) -> String {
        let field = self.field();
        let not = if self.d.flip() {
            format!("{} ", self.kw("not"))
        } else {
            String::new()
        };
        let count = length(&mut self.d, 1, 4);
        let values: Vec<String> = (0..count).map(|_| self.constant()).collect();
        format!("{field} {not}{} ({})", self.kw("in"), values.join(", "))
    }

    fn like(&mut self) -> String {
        let field = self.field();
        let not = if self.d.chance(1, 3) {
            format!("{} ", self.kw("not"))
        } else {
            String::new()
        };
        let operator = if self.d.flip() {
            self.kw("like")
        } else {
            self.kw("rlike")
        };
        let patterns = if self.d.chance(1, 3) {
            let count = length(&mut self.d, 1, 3);
            let list: Vec<String> = (0..count).map(|_| self.string()).collect();
            format!("({})", list.join(", "))
        } else {
            self.string()
        };
        format!("{field} {not}{operator} {patterns}")
    }

    /// A comparison, or an operator expression.
    fn value(&mut self) -> String {
        if self.d.chance(2, 5) {
            let (left, right) = (self.operand(), self.operand());
            let operator = *self.d.pick_ref(COMPARISONS);
            format!("{left} {operator} {right}")
        } else {
            self.operand()
        }
    }

    /// Arithmetic, a unary sign, or a primary.
    fn operand(&mut self) -> String {
        if !self.depth.enter() {
            return self.primary_leaf();
        }
        let text = choose!(self.d;
            6 => self.primary(),
            1 => format!("{}{}", self.d.pick_ref(&["-", "+"]), self.primary()),
            3 => self.arithmetic(),
            else 1 => format!("{} {}", self.primary(), self.interval_term()),
        );
        self.depth.leave();
        text
    }

    /// Two or three primaries joined by arithmetic operators.
    fn arithmetic(&mut self) -> String {
        let count = length(&mut self.d, 2, 3);
        let mut out = self.primary();
        for _ in 1..count {
            let operator = *self.d.pick_ref(&["+", "-", "*", "/", "%"]);
            out = format!("{out} {operator} {}", self.primary());
        }
        out
    }

    fn interval_term(&mut self) -> String {
        format!(
            "{} {} {}",
            self.d.pick_ref(&["+", "-"]),
            self.d.below(90) + 1,
            self.d.pick_ref(UNITS)
        )
    }

    fn primary_leaf(&mut self) -> String {
        if self.d.flip() {
            self.field()
        } else {
            self.constant()
        }
    }

    /// A constant, a name, a call, a parenthesised expression or a cast.
    fn primary(&mut self) -> String {
        choose!(self.d;
            5 => self.constant(),
            5 => self.field(),
            6 => self.scalar_call(),
            1 => format!("({})", self.boolean()),
            else 2 => self.cast(),
        )
    }

    fn scalar_call(&mut self) -> String {
        let cat = self.cat;
        self.call(&cat.scalars)
    }

    /// `<leaf>::<type>`, a type the catalog casts to.
    fn cast(&mut self) -> String {
        let casts = &self.cat.casts;
        let ty = casts
            .get(self.d.below(casts.len().max(1)))
            .cloned()
            .unwrap_or_else(|| "string".to_owned());
        format!("{}::{ty}", self.primary_leaf())
    }

    /// A call of one of `functions` the stack accepts, with 0 to 3 arguments,
    /// now and then a map as the last.
    fn call(&mut self, functions: &[Gated]) -> String {
        let allowed: Vec<&Gated> = functions.iter().filter(|f| f.on(self.stack)).collect();
        let Some(function) = allowed.get(self.d.below(allowed.len().max(1))) else {
            return "now()".to_owned();
        };
        let name = if self.flaws.take(Flaw::UnknownName) {
            format!("{}_nosuch", function.function.name)
        } else if self.style == Style::Upper && self.d.chance(1, 3) {
            function.function.name.to_uppercase()
        } else {
            function.function.name.clone()
        };
        let mut arguments = function.function.arity(|n| self.d.below(n));
        if self.flaws.take(Flaw::MissingArgument) {
            arguments = 0;
        }
        if arguments > 0 && embedded::takes_a_query(&name) {
            return self.query_call(&name);
        }
        let mut list: Vec<String> = (0..arguments).map(|_| self.boolean()).collect();
        if arguments > 0 && self.d.chance(1, 14) {
            list.push(self.map());
        }
        if arguments == 1 && self.d.chance(1, 10) {
            return format!("{name}(*)");
        }
        format!("{name}({})", list.join(", "))
    }

    /// `{ "key": value, ... }`, with a nested map now and then; empty on the flaw.
    fn map(&mut self) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return "{}".to_owned();
        }
        let count = length(&mut self.d, 1, 3);
        let nested = self.depth.enter();
        let entries: Vec<String> = (0..count)
            .map(|_| {
                let key = self.word();
                let value = if nested && self.d.chance(1, 5) {
                    self.map()
                } else {
                    self.constant()
                };
                format!("\"{key}\": {value}")
            })
            .collect();
        if nested {
            self.depth.leave();
        }
        format!("{{ {} }}", entries.join(", "))
    }

    // ---- sources ------------------------------------------------------------

    fn index_pattern(&mut self) -> String {
        if self.flaws.take(Flaw::UnknownName) {
            return format!("no-such-{}", self.d.below(100));
        }
        // A quoted name takes neither a cluster nor a selector.
        if self.d.chance(1, 6) {
            return format!("\"{}\"", self.d.pick_ref(INDICES));
        }
        let name = (*self.d.pick_ref(INDICES)).to_owned();
        let cluster = if self.d.chance(1, 8) {
            format!("{}:", self.word())
        } else {
            String::new()
        };
        let selector = if self.d.chance(1, 8) {
            format!("::{}", self.d.pick_ref(&["data", "failures"]))
        } else {
            String::new()
        };
        format!("{cluster}{name}{selector}")
    }

    /// The text of a `from` or a `ts` over one to three sources, some of them
    /// subqueries, with a `metadata` clause now and then.
    fn source_list(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        let sources: Vec<String> = (0..count)
            .map(|_| {
                if self.d.chance(1, 10) && self.depth.enter() {
                    let text = format!("({})", self.subquery_source());
                    self.depth.leave();
                    text
                } else {
                    self.index_pattern()
                }
            })
            .collect();
        let mut out = sources.join(", ");
        if self.d.chance(1, 5) {
            let fields = *self
                .d
                .pick_ref(&["_id", "_index", "_version", "_id, _index"]);
            let metadata = self.kw("metadata");
            if self.d.chance(1, 4) {
                out.push_str(&format!(" [{metadata} {fields}]"));
            } else {
                out.push_str(&format!(" {metadata} {fields}"));
            }
        }
        out
    }

    /// A `from`, a `ts` or a `row`, then processing commands: a subquery's text.
    fn subquery_source(&mut self) -> String {
        let source = choose!(self.d;
            1 if self.command_ok("ts") => format!("{} {}", self.kw("ts"), self.source_list()),
            1 => format!("{} {}", self.kw("row"), self.assignments(1, 2)),
            else 4 => format!("{} {}", self.kw("from"), self.source_list()),
        );
        let mut out = source;
        let count = length(&mut self.d, 0, 2);
        for _ in 0..count {
            let command = self.simple_command();
            out.push_str(" | ");
            out.push_str(&command);
        }
        out
    }

    fn source_command(&mut self) -> String {
        // `from` is both the first alternative and where a false guard falls.
        choose!(self.d;
            14 => format!("{} {}", self.kw("from"), self.source_list()),
            2 if self.command_ok("ts") => format!("{} {}", self.kw("ts"), self.source_list()),
            3 => format!("{} {}", self.kw("row"), self.assignments(1, 3)),
            1 => format!("{} {}", self.kw("show"), self.kw("info")),
            1 if self.depth.enter() => self.explain(),
            1 if self.command_ok("promql") => self.promql(),
            else 0 => format!("{} {}", self.kw("from"), self.source_list()),
        )
    }

    /// `explain (<pipeline>)`, a level of the depth already entered.
    fn explain(&mut self) -> String {
        let inner = self.pipeline(0, 2);
        self.depth.leave();
        format!("{} ({inner})", self.kw("explain"))
    }

    /// `promql` with one to three of a step, a string, a call and a word.
    fn promql(&mut self) -> String {
        let words = length(&mut self.d, 1, 3);
        let list: Vec<String> = (0..words)
            .map(|_| {
                choose!(self.d;
                    1 => format!("step={}", self.d.below(9) + 1),
                    1 => self.string(),
                    1 => self.promql_call(),
                    else 1 => self.word().to_owned(),
                )
            })
            .collect();
        format!("{} {}", self.kw("promql"), list.join(" "))
    }

    /// A PromQL call, `rate(word)`: the parentheses the command reads balanced.
    fn promql_call(&mut self) -> String {
        let name = self.word();
        format!("{name}({})", self.word())
    }

    /// `SET name = value;`, once or twice: each setting is a statement of its own.
    fn set_directive(&mut self) -> String {
        let count = length(&mut self.d, 1, 2);
        let mut out = String::new();
        for _ in 0..count {
            self.setting = true;
            let value = if self.d.chance(1, 5) {
                self.map()
            } else {
                self.constant()
            };
            self.setting = false;
            let set = self.kw("set");
            out.push_str(&format!("{set} {} = {value};\n", self.word()));
        }
        out
    }

    /// A source command and `min` to `max` processing commands.
    fn pipeline(&mut self, min: usize, max: usize) -> String {
        let mut out = self.source_command();
        let count = length(&mut self.d, min, max);
        for _ in 0..count {
            let command = self.processing();
            if self.d.chance(3, 4) {
                out.push_str("\n| ");
            } else {
                out.push_str(" | ");
            }
            out.push_str(&command);
        }
        out
    }

    // ---- processing commands ------------------------------------------------

    fn assignments(&mut self, min: usize, max: usize) -> String {
        let count = length(&mut self.d, min, max);
        (0..count)
            .map(|_| {
                if self.d.chance(3, 4) {
                    format!("{} = {}", self.field(), self.boolean())
                } else {
                    self.boolean()
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// A command a subquery or a `fork` branch holds: the simple ones.
    fn simple_command(&mut self) -> String {
        choose!(self.d;
            1 => format!("{} {}", self.kw("where"), self.boolean()),
            1 => format!("{} {}", self.kw("eval"), self.assignments(1, 2)),
            1 => format!("{} {}", self.kw("keep"), self.patterns(1, 3)),
            1 => format!("{} {}", self.kw("limit"), self.d.below(100) + 1),
            else 1 => format!("{} {}", self.kw("sort"), self.order(1, 2)),
        )
    }

    fn order(&mut self, min: usize, max: usize) -> String {
        let count = length(&mut self.d, min, max);
        (0..count)
            .map(|_| {
                let mut out = self.boolean();
                if self.d.flip() {
                    out.push(' ');
                    let direction = if self.d.flip() { "asc" } else { "desc" };
                    out.push_str(&self.kw(direction));
                }
                if self.d.chance(1, 3) {
                    let nulls = self.kw("nulls");
                    let end = if self.d.flip() { "first" } else { "last" };
                    let which = self.kw(end);
                    out.push_str(&format!(" {nulls} {which}"));
                }
                out
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn stats_fields(&mut self) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return String::new();
        }
        let count = length(&mut self.d, 1, 3);
        let fields: Vec<String> = (0..count).map(|_| self.aggregate()).collect();
        fields.join(", ")
    }

    /// `[name =] aggregate [WHERE filter]`.
    fn aggregate(&mut self) -> String {
        let mut out = String::new();
        if self.d.flip() {
            out.push_str(&format!("{} = ", self.field()));
        }
        let cat = self.cat;
        let list = if self.d.chance(1, 8) {
            &cat.time_series
        } else {
            &cat.aggregates
        };
        if self.d.chance(1, 5) {
            out.push_str(&format!("{}(*)", self.d.pick_ref(&["count", "COUNT"])));
        } else {
            out.push_str(&self.call(list));
        }
        if self.d.chance(1, 5) {
            out.push_str(&format!(" {} {}", self.kw("where"), self.boolean()));
        }
        out
    }

    /// A `by` clause's keys: fields, assignments, now and then a grouping function.
    fn group_keys(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        (0..count)
            .map(|_| {
                choose!(self.d;
                    1 => format!("{} = {}", self.field(), self.grouping_call()),
                    1 => self.grouping_call(),
                    else 2 => self.field(),
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn grouping_call(&mut self) -> String {
        let cat = self.cat;
        self.call(&cat.groupings)
    }

    fn options(&mut self) -> String {
        let count = length(&mut self.d, 1, 2);
        let options: Vec<String> = (0..count)
            .map(|_| {
                let name = *self.d.pick_ref(&["append_separator", "mode", "order"]);
                format!("{name}={}", self.string())
            })
            .collect();
        options.join(", ")
    }

    /// `WITH { ... }` for the commands that take named parameters.
    fn named_parameters(&mut self) -> String {
        if self.d.chance(2, 3) {
            format!(" {} {}", self.kw("with"), self.map())
        } else {
            String::new()
        }
    }

    /// A processing command; the stack's accepted ones.
    fn processing(&mut self) -> String {
        let pick = *weighted(
            &mut self.d,
            &[
                (10, "where"),
                (8, "eval"),
                (4, "keep"),
                (3, "drop"),
                (3, "rename"),
                (5, "sort"),
                (4, "limit"),
                (12, "stats"),
                (2, "inline stats"),
                (2, "dissect"),
                (2, "grok"),
                (2, "enrich"),
                (2, "mv_expand"),
                (3, "join"),
                (1, "change_point"),
                (1, "completion"),
                (1, "sample"),
                (2, "fork"),
                (1, "rerank"),
                (1, "fuse"),
                (1, "uri_parts"),
                (1, "registered_domain"),
                (1, "user_agent"),
                (1, "ip_location"),
                (1, "metrics_info"),
                (1, "ts_info"),
                (1, "ts_collapse"),
                (1, "dedup"),
                (1, "mmr"),
                (1, "highlight"),
                (1, "dense_vector"),
                (1, "fillnull"),
                (1, "unknown"),
            ],
        );
        // A command the stack does not accept is a `where`; an unknown one is
        // the flaw's, and otherwise a rare draw.
        let name = pick.split(' ').next().unwrap_or(pick);
        let gated = pick != "unknown" && !self.command_ok(name);
        let pick = if gated { "where" } else { pick };
        dispatch!(pick;
            "eval" => format!("{} {}", self.kw("eval"), self.assignments(1, 3)),
            "keep" => format!("{} {}", self.kw("keep"), self.patterns(1, 3)),
            "drop" => format!("{} {}", self.kw("drop"), self.patterns(1, 3)),
            "rename" => self.rename(),
            "sort" => format!("{} {}", self.kw("sort"), self.order(1, 3)),
            "limit" => self.limit(),
            "stats" => self.stats(),
            "inline stats" => self.inline_stats(),
            "dissect" => self.dissect(),
            "grok" => format!(
                "{} {} \"%{{IP:{}}} %{{WORD:{}}}\"",
                self.kw("grok"),
                self.field(),
                self.word(),
                self.word()
            ),
            "enrich" => self.enrich(),
            "mv_expand" => format!("{} {}", self.kw("mv_expand"), self.qualified()),
            "join" => self.join(),
            "change_point" => self.change_point(),
            "completion" => self.completion(),
            "sample" => format!("{} 0.{}", self.kw("sample"), self.d.below(99) + 1),
            "fork" => self.fork(),
            "rerank" => self.rerank(),
            "fuse" => self.fuse(),
            "uri_parts" | "registered_domain" => format!(
                "{} {} = {}",
                self.kw(pick),
                self.qualified(),
                self.primary_leaf()
            ),
            "user_agent" | "ip_location" => format!(
                "{} {} = {}{}",
                self.kw(pick),
                self.qualified(),
                self.primary_leaf(),
                self.named_parameters()
            ),
            "metrics_info" | "ts_info" | "ts_collapse" | "dedup" => self.kw(pick),
            "mmr" => self.mmr(),
            "highlight" => self.highlight(),
            "dense_vector" => self.dense_vector(),
            "fillnull" => self.fill_null(),
            "unknown" => self.unknown_command(),
            else => format!("{} {}", self.kw("where"), self.boolean()),
        )
    }

    /// `fillnull value on names`.
    fn fill_null(&mut self) -> String {
        format!(
            "{} {} {} {}",
            self.kw("fillnull"),
            self.fill_value(),
            self.kw("on"),
            self.patterns(1, 2)
        )
    }

    /// What `FILLNULL` fills with, Elasticsearch's `fillNullValue`: a decimal number
    /// with a sign or none, a string, a boolean, `null`, `default` or a value
    /// parameter. Its lexer reads no hexadecimal there, and its grammar takes no
    /// unit and no array, which a constant elsewhere may have.
    fn fill_value(&mut self) -> String {
        let sign = *self.d.pick_ref(&["", "", "-", "+"]);
        choose!(self.d;
            4 => format!("{sign}{}", self.d.below(10_000)),
            1 => format!("{sign}{}.{}", self.d.below(100), self.d.below(100)),
            1 => format!("{sign}{}e{}", self.d.below(10) + 1, self.d.below(5)),
            4 => self.string(),
            1 => "null".to_owned(),
            1 => self.kw("default"),
            1 => (*self.d.pick_ref(&["true", "false"])).to_owned(),
            else 1 => self.parameter().replacen("??", "?", 1),
        )
    }

    /// `rename` with one or two clauses, `old as new` or `new = old`.
    fn rename(&mut self) -> String {
        let count = length(&mut self.d, 1, 2);
        let clauses: Vec<String> = (0..count)
            .map(|_| {
                let (old, new) = (self.pattern(), self.pattern());
                if self.d.flip() {
                    format!("{old} {} {new}", self.kw("as"))
                } else {
                    format!("{new} = {old}")
                }
            })
            .collect();
        format!("{} {}", self.kw("rename"), clauses.join(", "))
    }

    /// `limit n`, now and then `by` fields.
    fn limit(&mut self) -> String {
        let mut out = format!("{} {}", self.kw("limit"), self.d.below(1000) + 1);
        if self.d.chance(1, 5) {
            out.push_str(&format!(" {} {}", self.kw("by"), self.fields(1, 2)));
        }
        out
    }

    /// `stats`, usually with `by` keys.
    fn stats(&mut self) -> String {
        let mut out = format!("{} {}", self.kw("stats"), self.stats_fields());
        if self.d.chance(2, 3) {
            out.push_str(&format!(" {} {}", self.kw("by"), self.group_keys()));
        }
        out
    }

    /// `inline stats` (or the older `inlinestats`), half the time with `by` keys.
    fn inline_stats(&mut self) -> String {
        let head = choose!(self.d;
            1 => format!("{} {}", self.kw("inline"), self.kw("stats")),
            else 2 => self.kw("inlinestats"),
        );
        let mut out = format!("{head} {}", self.stats_fields_nonempty());
        if self.d.chance(1, 2) {
            out.push_str(&format!(" {} {}", self.kw("by"), self.group_keys()));
        }
        out
    }

    /// `dissect field "%{a} %{b}"`, now and then with options.
    fn dissect(&mut self) -> String {
        let mut out = format!(
            "{} {} \"%{{{}}} %{{{}}}\"",
            self.kw("dissect"),
            self.field(),
            self.word(),
            self.word()
        );
        if self.d.chance(1, 3) {
            out.push(' ');
            out.push_str(&self.options());
        }
        out
    }

    /// `change_point value`, with `on` a key and `as` two names, each half the time.
    fn change_point(&mut self) -> String {
        let mut out = format!("{} {}", self.kw("change_point"), self.qualified());
        if self.d.flip() {
            out.push_str(&format!(" {} {}", self.kw("on"), self.qualified()));
        }
        if self.d.flip() {
            out.push_str(&format!(
                " {} {}, {}",
                self.kw("as"),
                self.word(),
                self.word()
            ));
        }
        out
    }

    /// `completion [target =] "prompt" with {map}`.
    fn completion(&mut self) -> String {
        let target = if self.d.flip() {
            format!("{} = ", self.field())
        } else {
            String::new()
        };
        format!(
            "{} {target}{} {} {}",
            self.kw("completion"),
            self.string(),
            self.kw("with"),
            self.map()
        )
    }

    /// `rerank [target =] "query" on fields`, with named parameters.
    fn rerank(&mut self) -> String {
        let target = if self.d.flip() {
            format!("{} = ", self.qualified())
        } else {
            String::new()
        };
        format!(
            "{} {target}{} {} {}{}",
            self.kw("rerank"),
            self.string(),
            self.kw("on"),
            self.assignments(1, 2),
            self.named_parameters()
        )
    }

    /// `mmr [query] on field limit n`, with named parameters.
    fn mmr(&mut self) -> String {
        let mut out = self.kw("mmr");
        if self.d.flip() {
            out.push_str(&format!(" {}", self.primary_leaf()));
        }
        out.push_str(&format!(
            " {} {} {} {}",
            self.kw("on"),
            self.field(),
            self.kw("limit"),
            self.d.below(9) + 1
        ));
        out.push_str(&self.named_parameters());
        out
    }

    /// `highlight [query] [on patterns]`, with named parameters.
    fn highlight(&mut self) -> String {
        let mut out = self.kw("highlight");
        if self.d.flip() {
            out.push_str(&format!(" {}", self.boolean()));
        }
        if self.d.flip() {
            out.push_str(&format!(" {} {}", self.kw("on"), self.patterns(1, 2)));
        }
        out.push_str(&self.named_parameters());
        out
    }

    /// `dense_vector [text | fields]`, with named parameters.
    fn dense_vector(&mut self) -> String {
        let mut out = self.kw("dense_vector");
        if self.d.flip() {
            let input = if self.d.flip() {
                self.string()
            } else {
                self.fields(1, 2)
            };
            out.push_str(&format!(" {input}"));
        }
        out.push_str(&self.named_parameters());
        out
    }

    fn stats_fields_nonempty(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        (0..count)
            .map(|_| self.aggregate())
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// A dotted name: `a.b.c`.
    fn qualified(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        (0..count)
            .map(|_| {
                if self.d.chance(1, 8) {
                    format!("`{}`", self.word())
                } else {
                    self.word().to_owned()
                }
            })
            .collect::<Vec<_>>()
            .join(".")
    }

    fn enrich(&mut self) -> String {
        let policy = choose!(self.d;
            1 => format!("\"{}\"", self.word()),
            1 => format!(
                "{}:{}",
                self.d.pick_ref(&["_any", "_coordinator", "_remote"]),
                self.word()
            ),
            else 2 => self.word().to_owned(),
        );
        let mut out = format!("{} {policy}", self.kw("enrich"));
        if self.d.flip() {
            out.push_str(&format!(" {} {}", self.kw("on"), self.pattern()));
        }
        if self.d.flip() {
            let count = length(&mut self.d, 1, 2);
            let clauses: Vec<String> = (0..count)
                .map(|_| {
                    if self.d.flip() {
                        format!("{} = {}", self.pattern(), self.pattern())
                    } else {
                        self.pattern()
                    }
                })
                .collect();
            out.push_str(&format!(" {} {}", self.kw("with"), clauses.join(", ")));
        }
        out
    }

    fn join(&mut self) -> String {
        let kind = *self.d.pick_ref(&["lookup", "left", "right", "full"]);
        let qualifier = if self.d.chance(1, 3) {
            let word = self.word();
            if self.d.flip() {
                format!(" {} {word}", self.kw("as"))
            } else {
                format!(" {word}")
            }
        } else {
            String::new()
        };
        // A join's index takes no selector.
        let mut index = self.index_pattern();
        if let Some(at) = index.find("::") {
            index.truncate(at);
        }
        let count = length(&mut self.d, 1, 2);
        let conditions: Vec<String> = (0..count)
            .map(|_| {
                let (a, b) = (self.field(), self.field());
                format!("{a} == {b}")
            })
            .collect();
        format!(
            "{} {} {}{qualifier} {} {}",
            self.kw(kind),
            self.kw("join"),
            index,
            self.kw("on"),
            conditions.join(", ")
        )
    }

    fn fork(&mut self) -> String {
        let mut out = self.kw("fork");
        let branches = if self.flaws.take(Flaw::EmptyList) {
            0
        } else {
            length(&mut self.d, 1, 3)
        };
        for _ in 0..branches {
            let count = length(&mut self.d, 1, 2);
            let commands: Vec<String> = (0..count).map(|_| self.simple_command()).collect();
            out.push_str(&format!(" ({})", commands.join(" | ")));
        }
        out
    }

    fn fuse(&mut self) -> String {
        let mut out = self.kw("fuse");
        if self.d.flip() {
            out.push(' ');
            out.push_str(self.d.pick_ref(&["rrf", "linear"]));
        }
        for key in ["score", "key", "group"] {
            if self.d.chance(1, 4) {
                out.push_str(&format!(
                    " {} {} {}",
                    self.kw(key),
                    self.kw("by"),
                    self.qualified()
                ));
            }
        }
        out.push_str(&self.named_parameters());
        out
    }

    /// A command the catalog does not have, with strings and bare words: the
    /// parser reads any name there as a command of unknown kind. The flaw names
    /// one; it is also a rare draw.
    fn unknown_command(&mut self) -> String {
        let name = format!("no_such_{}", self.word());
        let count = length(&mut self.d, 0, 3);
        let args: Vec<String> = (0..count)
            .map(|_| {
                if self.d.flip() {
                    self.string()
                } else {
                    self.word().to_owned()
                }
            })
            .collect();
        let _ = self.flaws.take(Flaw::UnknownName);
        self.unknown = true;
        format!("{name} {}", args.join(" "))
    }
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;
    use opentide_esql::StackTarget;

    use super::{Depth, Esql, Flaws, Style, catalog};
    use crate::generate::Draw;
    use crate::generate::query::tests::buffers;

    const SEED: u64 = 0x3167_0000_0001;

    /// What `write` makes of each of `n` buffers, from a generator on `stack` with
    /// `depth` levels, upper case, no flaw.
    fn draws(
        n: usize,
        stack: Option<&str>,
        depth: u8,
        mut write: impl FnMut(&mut Esql<'_, '_>) -> String,
    ) -> Vec<String> {
        buffers(n, SEED)
            .iter()
            .map(|bytes| {
                let mut u = Unstructured::new(bytes);
                let mut esql = Esql {
                    d: Draw::new(&mut u),
                    depth: Depth::new(depth),
                    flaws: Flaws::none(),
                    unknown: false,
                    setting: false,
                    stack: stack.and_then(StackTarget::parse),
                    style: Style::Lower,
                    cat: catalog::esql(),
                };
                write(&mut esql)
            })
            .collect()
    }

    /// Every alternative of every `choose!` and `dispatch!` of this file is
    /// written, over every stack and none (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("esql.rs"),
            0xe5d8_665e_fe1e_7e48,
            |written| {
                let stacks = [
                    None,
                    Some("8.19"),
                    Some("9.2"),
                    Some("9.5"),
                    Some("serverless"),
                ];
                // A buffer of one byte draws the same alternative again and again:
                // `explain` nests until the depth guard fails.
                let repeated = (0..=255u8).map(|byte| vec![byte; 512]);
                let all: Vec<Vec<u8>> = buffers(1_500, SEED).into_iter().chain(repeated).collect();
                for stack in stacks {
                    for bytes in &all {
                        written.add(&super::query(&mut Unstructured::new(bytes), stack));
                    }
                }
            },
        );
    }

    /// A call's arguments are booleans, a map only after them: a call with no
    /// argument (one of no arity, or `MissingArgument`'s) never takes a map
    /// alone, so no call opens on `({`.
    #[test]
    fn a_call_without_arguments_takes_no_map() {
        let cat = catalog::esql();
        let mut empty = 0;
        for text in draws(3_000, None, 3, |e| e.call(&cat.scalars)) {
            assert!(!text.contains("({"), "{text}");
            empty += usize::from(text.ends_with("()"));
        }
        assert!(empty > 0, "no call without arguments was drawn");
    }

    #[test]
    fn an_index_pattern_is_never_empty() {
        for text in draws(500, None, 3, |e| e.index_pattern()) {
            assert!(!text.is_empty());
        }
    }

    #[test]
    fn a_source_command_names_ts_and_promql_exactly_on_the_stacks_that_have_them() {
        for stack in [
            "8.19",
            "9.0",
            "9.1",
            "9.2",
            "9.3",
            "9.4",
            "9.5",
            "serverless",
        ] {
            let texts = draws(3_000, Some(stack), 3, |e| e.source_command());
            for name in ["ts", "promql"] {
                let has = texts.iter().any(|t| t.starts_with(&format!("{name} ")));
                let expected = catalog::esql()
                    .commands
                    .iter()
                    .find(|c| c.function.name == name)
                    .is_none_or(|c| c.on(StackTarget::parse(stack)));
                assert_eq!(has, expected, "{name} on {stack}");
            }
        }
    }

    #[test]
    fn explain_is_written_only_where_a_level_is_left() {
        let none_left = draws(3_000, None, 0, |e| e.source_command());
        assert!(
            !none_left.iter().any(|t| t.starts_with("explain")),
            "an explain with no level left"
        );
        let some_left = draws(3_000, None, 3, |e| e.source_command());
        assert!(
            some_left.iter().any(|t| t.starts_with("explain (")),
            "an explain with levels left"
        );
    }

    /// A draw says whether it was drawn wrong: a flaw (about one in eight) or a command
    /// the catalog does not have; every draw that does not parse is one, and the clean
    /// ones parse (`targets::lang::clean`).
    #[test]
    fn a_draw_says_whether_it_was_drawn_wrong() {
        let (mut wrong, mut unknown) = (0usize, 0usize);
        for bytes in buffers(3_000, 0x3604_0000_0003) {
            let (text, flawed) = super::drawn(&mut Unstructured::new(&bytes), Some("9.5"));
            assert_eq!(
                text,
                super::query(&mut Unstructured::new(&bytes), Some("9.5"))
            );
            let parses = !opentide_esql::analyze_with(&text, StackTarget::parse("9.5"))
                .diagnostics
                .iter()
                .any(|d| d.code.ends_with("_parse_error"));
            assert!(flawed || parses, "a clean draw that does not parse: {text}");
            wrong += usize::from(flawed);
            unknown += usize::from(text.contains("no_such_"));
        }
        assert!((300..=900).contains(&wrong), "{wrong} of 3,000 drawn wrong");
        assert!(unknown > 0, "an unknown command is drawn");
    }

    /// #5587: `FILLNULL` takes fewer forms of value than a constant: no hexadecimal,
    /// no unit and no array.
    #[test]
    fn every_fillnull_drawn_parses() {
        for command in draws(2_000, None, 3, |e| e.fill_null()) {
            let text = format!("from a | {command}");
            let errors: Vec<_> = opentide_esql::analyze(&text)
                .diagnostics
                .into_iter()
                .filter(|d| d.code.ends_with("_parse_error"))
                .collect();
            assert!(errors.is_empty(), "{text}: {errors:?}");
        }
    }

    #[test]
    fn explain_gives_back_the_level_it_takes() {
        for bytes in buffers(500, SEED) {
            let mut u = Unstructured::new(&bytes);
            let mut esql = Esql {
                d: Draw::new(&mut u),
                depth: Depth::new(3),
                flaws: Flaws::none(),
                unknown: false,
                setting: false,
                stack: None,
                style: Style::Lower,
                cat: catalog::esql(),
            };
            let _ = esql.source_command();
            assert_eq!(esql.depth.left(), 3);
        }
    }

    #[test]
    fn promql_takes_a_step_a_string_a_call_and_a_word() {
        let texts = draws(6_000, None, 3, |e| e.source_command());
        let promql: Vec<&String> = texts.iter().filter(|t| t.starts_with("promql ")).collect();
        assert!(
            promql
                .iter()
                .any(|t| t.contains(" step=") || t.starts_with("promql step=")),
            "a step"
        );
        assert!(promql.iter().any(|t| t.contains('"')), "a string");
        assert!(
            promql.iter().any(|t| t.contains('(') && t.ends_with(')')),
            "a call"
        );
        assert!(
            promql.iter().any(|t| {
                t.split(' ').skip(1).any(|w| {
                    !w.is_empty()
                        && w.chars()
                            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
                })
            }),
            "a bare word"
        );
    }
}
