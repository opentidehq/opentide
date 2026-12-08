//! CrowdStrike CQL queries (#2772): a pipeline of stages joined by `|`: filters on
//! fields and tags (`#event_simpleName=ProcessRollup2`, `ImageFileName=/\\cmd\.exe$/i`,
//! `NOT`, `AND`, `OR`), assignments (`x := lower(y)`), calls of the catalog's
//! functions with positional and named arguments (`groupBy(field, function=count())`),
//! `case { ... }` blocks, and, when the profile asks for a rule, `correlate(...)`
//! with its named subqueries and `<=>` links.
//!
//! About one query in nine has a [`Flaw`]: a call with no arguments, a function the
//! catalog does not have, an empty array. The parser takes nearly all of them.

use std::sync::OnceLock;

use arbitrary::Unstructured;
use opentide_cql::catalog::Catalog;

use super::combine::{Depth, Flaw, Flaws, length, weighted};
use crate::generate::Draw;

/// How many queries in a hundred have a flaw.
const FLAW_PERCENT: u8 = 11;

/// What the generator reads of the catalog, once.
struct Names {
    /// The functions a call can name: no alias with a namespace, none removed.
    functions: Vec<String>,
    /// The aggregates among them.
    aggregates: Vec<String>,
    /// Field names, as written (`@timestamp`, `#repo`, `Vendor.id`).
    fields: Vec<String>,
    /// `event_simpleName` values.
    events: Vec<String>,
    platforms: Vec<String>,
}

fn plain(name: &str) -> bool {
    let body = name.trim_start_matches(['@', '#']);
    body.chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && body
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.'))
        && !body.ends_with('.')
}

fn names() -> &'static Names {
    static NAMES: OnceLock<Names> = OnceLock::new();
    NAMES.get_or_init(|| {
        let catalog = Catalog::cached();
        let callable = |f: &&opentide_cql::catalog::Function| {
            !f.removed && plain(&f.name) && !f.name.contains('.')
        };
        Names {
            functions: catalog
                .functions
                .iter()
                .filter(callable)
                .map(|f| f.name.clone())
                .collect(),
            aggregates: catalog
                .functions
                .iter()
                .filter(callable)
                .filter(|f| f.aggregate)
                .map(|f| f.name.clone())
                .collect(),
            fields: catalog
                .fields
                .iter()
                .map(|f| f.name.clone())
                .filter(|n| plain(n))
                .collect(),
            events: catalog
                .events
                .iter()
                .map(|e| e.name.clone())
                .filter(|n| plain(n))
                .collect(),
            platforms: catalog.platforms.clone(),
        }
    })
}

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    Cql {
        d: draw,
        depth: Depth::new(2),
        flaws,
        cat: names(),
    }
    .query()
}

struct Cql<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    cat: &'static Names,
}

/// Argument names the functions of the catalog take.
pub(super) const ARGUMENTS: &[&str] = &[
    "field", "function", "limit", "as", "order", "span", "values", "include", "key", "by",
];

impl Cql<'_, '_> {
    fn query(&mut self) -> String {
        if self.d.chance(1, 10) {
            return self.correlation();
        }
        self.pipeline()
    }

    fn word(&mut self) -> String {
        self.d.word().to_owned()
    }

    fn field(&mut self) -> String {
        if self.d.chance(1, 6) {
            return self.word();
        }
        let at = self.d.below(self.cat.fields.len());
        self.cat
            .fields
            .get(at)
            .cloned()
            .unwrap_or_else(|| "aid".to_owned())
    }

    fn pipeline(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(3, 1usize), (4, 2), (3, 3), (2, 4), (1, 6)]);
        let mut stages = vec![self.filter_stage()];
        stages.extend((1..count).map(|_| self.stage()));
        stages.join("\n| ")
    }

    fn stage(&mut self) -> String {
        let stage = match *weighted(
            &mut self.d,
            &[
                (4, 0),
                (3, 1),
                (3, 2),
                (1, 3),
                (1, 4),
                (1, 5),
                (1, 6),
                (1, 7),
            ],
        ) {
            0 => self.filter_stage(),
            1 => self.call_stage(),
            2 => self.assignment(),
            3 => self.case(),
            4 => self.shorthand(),
            5 => self.saved_query(),
            6 => self.field_shorthand(),
            _ => self.matching(),
        };
        // A comment after the stage, or a block comment before it.
        match self.d.below(12) {
            0 => format!("{stage} // {}", self.word()),
            1 => format!("/* {} */ {stage}", self.word()),
            _ => stage,
        }
    }

    /// Filters side by side (an implicit `AND`) and with `OR` and `NOT`.
    fn filter_stage(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(5, 1usize), (3, 2), (2, 3)]);
        let mut out = self.filter();
        for _ in 1..count {
            let connector = *weighted(&mut self.d, &[(5, " "), (2, " AND "), (2, " OR ")]);
            out.push_str(connector);
            out.push_str(&self.filter());
        }
        out
    }

    fn filter(&mut self) -> String {
        if self.d.chance(1, 8) {
            return format!("NOT {}", self.atom());
        }
        if self.depth.left() > 0 && self.d.chance(1, 10) {
            let mut inner = String::new();
            if self.depth.enter() {
                inner = self.filter_stage();
                self.depth.leave();
            }
            return format!("({inner})");
        }
        self.atom()
    }

    fn atom(&mut self) -> String {
        match *weighted(&mut self.d, &[(7, 0), (2, 1), (1, 2), (1, 3), (1, 4)]) {
            0 => self.field_filter(),
            1 => self.tag_filter(),
            2 => self.regex(),
            3 => self.string(),
            _ => {
                let word = self.word();
                format!("{word}*")
            }
        }
    }

    fn field_filter(&mut self) -> String {
        let field = self.field();
        let operator = *weighted(
            &mut self.d,
            &[
                (8, "="),
                (3, "!="),
                (1, "<"),
                (1, "<="),
                (1, ">"),
                (1, ">="),
            ],
        );
        // An ordering takes a number or a string.
        let value = if operator.contains(['<', '>']) {
            if self.d.flip() {
                self.d.below(100_000).to_string()
            } else {
                self.string()
            }
        } else {
            self.value()
        };
        format!("{field}{operator}{value}")
    }

    fn tag_filter(&mut self) -> String {
        match *weighted(&mut self.d, &[(4, 0), (2, 1), (1, 2)]) {
            0 => {
                let at = self.d.below(self.cat.events.len().max(1));
                let event = self
                    .cat
                    .events
                    .get(at)
                    .cloned()
                    .unwrap_or_else(|| "ProcessRollup2".to_owned());
                format!("#event_simpleName={event}")
            }
            1 => {
                let at = self.d.below(self.cat.platforms.len().max(1));
                let platform = self
                    .cat
                    .platforms
                    .get(at)
                    .cloned()
                    .unwrap_or_else(|| "Win".to_owned());
                format!("event_platform={platform}")
            }
            _ => {
                let word = self.word();
                format!("#repo={word}")
            }
        }
    }

    fn regex(&mut self) -> String {
        let word = self.word();
        let flags = *self.d.pick_ref(&["", "i", "g", "iF"]);
        match self.d.below(3) {
            0 => format!("/{word}/{flags}"),
            1 => format!("/\\\\{word}\\.exe$/{flags}"),
            _ => format!("/(?<{word}>\\S+)/{flags}"),
        }
    }

    fn string(&mut self) -> String {
        let word = self.word();
        match *weighted(&mut self.d, &[(5, 0), (1, 1), (1, 2), (1, 3), (1, 4)]) {
            0 => format!("\"{word}\""),
            1 => format!("\"{word} {word}\""),
            2 => format!("\"{word}\\\"{word}\""),
            3 => "\"\u{e9}\u{1F600}\"".to_owned(),
            _ => "\"\"".to_owned(),
        }
    }

    fn value(&mut self) -> String {
        match *weighted(
            &mut self.d,
            &[(5, 0), (4, 1), (2, 2), (2, 3), (1, 4), (1, 5), (1, 6)],
        ) {
            0 => self.word(),
            1 => self.string(),
            2 => self.d.below(100_000).to_string(),
            3 => format!("*{}*", self.word()),
            4 => self.regex(),
            5 => format!("?{}", self.word()),
            _ => format!("?{{{}={}}}", self.word(), self.string()),
        }
    }

    fn array(&mut self) -> String {
        if self.flaws.take(Flaw::EmptyList) {
            return "[]".to_owned();
        }
        let count = length(&mut self.d, 1, 4);
        let items: Vec<String> = (0..count)
            .map(|_| {
                if self.d.flip() {
                    self.string()
                } else {
                    self.field()
                }
            })
            .collect();
        format!("[{}]", items.join(", "))
    }

    fn function_name(&mut self, aggregate: bool) -> String {
        if self.flaws.take(Flaw::UnknownName) {
            return format!("no_such_{}", self.word());
        }
        let pool = if aggregate {
            &self.cat.aggregates
        } else {
            &self.cat.functions
        };
        let at = self.d.below(pool.len());
        pool.get(at)
            .cloned()
            .unwrap_or_else(|| (if aggregate { "count" } else { "head" }).to_owned())
    }

    fn argument(&mut self) -> String {
        let value = match *weighted(
            &mut self.d,
            &[(4, 0), (3, 1), (2, 2), (2, 3), (1, 4), (1, 5), (1, 6)],
        ) {
            0 => self.field(),
            1 => self.string(),
            2 => self.d.below(1_000).to_string(),
            3 => self.array(),
            4 => self.aggregate_call(),
            5 => format!("!{}", self.field()),
            _ => self.subquery(),
        };
        if self.d.chance(1, 2) {
            let name = *self.d.pick_ref(ARGUMENTS);
            format!("{name}={value}")
        } else {
            value
        }
    }

    fn call(&mut self, aggregate: bool) -> String {
        let name = self.function_name(aggregate);
        let count = if self.flaws.take(Flaw::MissingArgument) {
            0
        } else {
            *weighted(&mut self.d, &[(3, 0usize), (4, 1), (3, 2), (1, 3)])
        };
        let args: Vec<String> = (0..count).map(|_| self.argument()).collect();
        format!("{name}({})", args.join(", "))
    }

    fn aggregate_call(&mut self) -> String {
        if self.d.chance(1, 3) {
            return "count()".to_owned();
        }
        self.call(true)
    }

    fn call_stage(&mut self) -> String {
        let negated = if self.d.chance(1, 12) { "!" } else { "" };
        format!("{negated}{}", self.call(false))
    }

    fn subquery(&mut self) -> String {
        let inner = if self.depth.enter() {
            let inner = self.pipeline();
            self.depth.leave();
            inner
        } else {
            self.filter_stage()
        };
        format!("{{ {inner} }}")
    }

    fn expression(&mut self) -> String {
        match *weighted(
            &mut self.d,
            &[(4, 0), (2, 1), (2, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
        ) {
            0 => self.field(),
            1 => self.string(),
            2 => self.d.below(1_000).to_string(),
            3 => {
                let (a, b) = (self.field(), self.field());
                let operator = *self.d.pick_ref(&["+", "-", "*", "/", "%"]);
                format!("{a} {operator} {b}")
            }
            4 => format!("-{} + 1", self.field()),
            5 => {
                let (a, b) = (self.field(), self.field());
                format!("({a} + {b}) * 2")
            }
            _ => self.call(false),
        }
    }

    fn assignment(&mut self) -> String {
        let target = self.field();
        let value = self.expression();
        format!("{target} := {value}")
    }

    fn shorthand(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        let items: Vec<String> = (0..count).map(|_| self.aggregate_call()).collect();
        format!("[{}]", items.join(", "))
    }

    /// `field =~ function(...)`: a field shorthand.
    fn field_shorthand(&mut self) -> String {
        let field = self.field();
        let negated = if self.d.chance(1, 4) { "!" } else { "" };
        let call = self.call(false);
        format!("{field} =~ {negated}{call}")
    }

    /// `field match { pattern => stage ; * => * }`.
    fn matching(&mut self) -> String {
        let field = self.field();
        let count = length(&mut self.d, 1, 3);
        let mut branches: Vec<String> = (0..count)
            .map(|_| {
                let pattern = if self.d.flip() {
                    self.string()
                } else {
                    self.regex()
                };
                let then = self.assignment();
                format!("{pattern} => {then} ;")
            })
            .collect();
        branches.push("* => * ;".to_owned());
        format!("{field} match {{ {} }}", branches.join(" "))
    }

    fn saved_query(&mut self) -> String {
        let word = self.word();
        if self.d.flip() {
            format!("${word}()")
        } else {
            let (name, value) = (self.word(), self.value());
            format!("${word}({name}={value})")
        }
    }

    fn case(&mut self) -> String {
        let count = length(&mut self.d, 1, 3);
        let mut branches: Vec<String> = (0..count)
            .map(|_| {
                let (when, then) = (self.filter_stage(), self.assignment());
                format!("{when} | {then};")
            })
            .collect();
        branches.push("* ;".to_owned());
        format!("case {{ {} }}", branches.join(" "))
    }

    /// `correlate(...)`: named subqueries, a link between them (and what to
    /// include), an aggregation with `after:` and `before:`, and the options.
    fn correlation(&mut self) -> String {
        let first = self.filter_stage();
        let second = self.filter_stage();
        let key = self.field();
        let within = *self.d.pick_ref(&["5m", "15m", "1h", "1d"]);
        let sequence = *self.d.pick_ref(&["true", "false"]);
        let include = if self.d.flip() {
            format!(" include: [{key}, {}]", self.field())
        } else {
            String::new()
        };
        let aggregation = if self.d.chance(1, 3) {
            let (name, filter) = (self.word(), self.filter_stage());
            format!(
                ", aggregation = [ {name}: {{ {filter} | {key} <=> First.{key} | count() }} after: \"First\" before: \"Second\" ]"
            )
        } else {
            String::new()
        };
        format!(
            "correlate(First: {{ {first} }}, Second: {{ {second} | {key} <=> First.{key} }}{include}{aggregation}, sequence={sequence}, within={within})"
        )
    }
}
