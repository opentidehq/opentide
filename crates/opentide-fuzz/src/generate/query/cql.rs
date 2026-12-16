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
use crate::choose;
use crate::generate::Draw;

/// How many queries in a hundred have a flaw.
const FLAW_PERCENT: u8 = 11;

/// What the generator reads of the catalog, once.
struct Names {
    /// The functions a call can name: no alias with a namespace, none removed.
    functions: Vec<String>,
    /// The aggregates among them.
    aggregates: Vec<String>,
    /// The functions, and the aggregates, that need an argument
    /// ([`needs_an_argument`]): where a missing one is a flaw.
    needing: (Vec<String>, Vec<String>),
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

/// Whether a call of `function` with no argument lacks one: a parameter it
/// requires, with no default, that is not deprecated (the catalog's reading of
/// CrowdStrike's tables).
fn needs_an_argument(function: &opentide_cql::catalog::Function) -> bool {
    function
        .parameters
        .iter()
        .any(|p| p.required && p.default.is_none() && !p.deprecated)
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
            needing: catalog
                .functions
                .iter()
                .filter(callable)
                .filter(|f| needs_an_argument(f))
                .map(|f| (f.name.clone(), f.aggregate))
                .fold(
                    (Vec::new(), Vec::new()),
                    |(mut all, mut aggregates), (name, aggregate)| {
                        if aggregate {
                            aggregates.push(name.clone());
                        }
                        all.push(name);
                        (all, aggregates)
                    },
                ),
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
    drawn(u).0
}

/// [`query`], and its [`Flaw`] when the flaw drawn found a place.
pub fn drawn(u: &mut Unstructured<'_>) -> (String, Option<Flaw>) {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    let flaw = flaws.flaw();
    let mut cql = Cql {
        d: draw,
        depth: Depth::new(2),
        flaws,
        cat: names(),
    };
    let text = cql.query();
    (text, flaw.filter(|_| !cql.flaws.pending()))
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
        let stage = choose!(self.d;
            4 => self.filter_stage(),
            3 => self.call_stage(),
            3 => self.assignment(),
            1 => self.case(),
            1 => self.shorthand(),
            1 => self.saved_query(),
            1 => self.field_shorthand(),
            else 1 => self.matching(),
        );
        // A comment after the stage, or a block comment before it.
        choose!(self.d;
            1 => format!("{stage} // {}", self.word()),
            1 => format!("/* {} */ {stage}", self.word()),
            else 10 => stage,
        )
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
        choose!(self.d;
            7 => self.field_filter(),
            2 => self.tag_filter(),
            1 => self.regex(),
            1 => self.string(),
            else 1 => self.prefix(),
        )
    }

    /// `word*`.
    fn prefix(&mut self) -> String {
        let word = self.word();
        format!("{word}*")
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
        choose!(self.d;
            4 => self.event_tag(),
            2 => self.platform_tag(),
            else 1 => self.repo_tag(),
        )
    }

    /// `#event_simpleName=<an event of the catalog>`.
    fn event_tag(&mut self) -> String {
        let at = self.d.below(self.cat.events.len().max(1));
        let event = self
            .cat
            .events
            .get(at)
            .cloned()
            .unwrap_or_else(|| "ProcessRollup2".to_owned());
        format!("#event_simpleName={event}")
    }

    /// `event_platform=<a platform of the catalog>`.
    fn platform_tag(&mut self) -> String {
        let at = self.d.below(self.cat.platforms.len().max(1));
        let platform = self
            .cat
            .platforms
            .get(at)
            .cloned()
            .unwrap_or_else(|| "Win".to_owned());
        format!("event_platform={platform}")
    }

    /// `#repo=word`.
    fn repo_tag(&mut self) -> String {
        let word = self.word();
        format!("#repo={word}")
    }

    fn regex(&mut self) -> String {
        let word = self.word();
        let flags = *self.d.pick_ref(&["", "i", "g", "iF"]);
        choose!(self.d;
            1 => format!("/{word}/{flags}"),
            1 => format!("/\\\\{word}\\.exe$/{flags}"),
            else 1 => format!("/(?<{word}>\\S+)/{flags}"),
        )
    }

    fn string(&mut self) -> String {
        let word = self.word();
        choose!(self.d;
            5 => format!("\"{word}\""),
            1 => format!("\"{word} {word}\""),
            1 => format!("\"{word}\\\"{word}\""),
            1 => "\"\u{e9}\u{1F600}\"".to_owned(),
            else 1 => "\"\"".to_owned(),
        )
    }

    fn value(&mut self) -> String {
        choose!(self.d;
            5 => self.word(),
            4 => self.string(),
            2 => self.d.below(100_000).to_string(),
            2 => format!("*{}*", self.word()),
            1 => self.regex(),
            1 => format!("?{}", self.word()),
            1 => format!("?{{{}={}}}", self.word(), self.word()),
            else 1 => format!("?{{{}={}}}", self.word(), self.string()),
        )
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

    /// A function (an aggregate) that needs an argument: a call of it with
    /// none is the flaw `cql_missing_parameter` names.
    fn needing(&mut self, aggregate: bool) -> String {
        let pool = if aggregate {
            &self.cat.needing.1
        } else {
            &self.cat.needing.0
        };
        let at = self.d.below(pool.len());
        pool.get(at)
            .cloned()
            .unwrap_or_else(|| (if aggregate { "percentile" } else { "groupBy" }).to_owned())
    }

    fn argument(&mut self) -> String {
        let value = choose!(self.d;
            4 => self.field(),
            3 => self.string(),
            2 => self.d.below(1_000).to_string(),
            2 => self.array(),
            1 => self.aggregate_call(),
            1 => format!("!{}", self.field()),
            else 1 => self.subquery(),
        );
        if self.d.chance(1, 2) {
            let name = *self.d.pick_ref(ARGUMENTS);
            format!("{name}={value}")
        } else {
            value
        }
    }

    fn call(&mut self, aggregate: bool) -> String {
        self.call_of(aggregate, true)
    }

    /// A call; `flawable`: where a call with no argument lacks one (not after
    /// `field =~`, whose field is the call's).
    fn call_of(&mut self, aggregate: bool, flawable: bool) -> String {
        if flawable && self.flaws.take(Flaw::MissingArgument) {
            return format!("{}()", self.needing(aggregate));
        }
        let name = self.function_name(aggregate);
        let count = *weighted(&mut self.d, &[(3, 0usize), (4, 1), (3, 2), (1, 3)]);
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
        // On a line of its own: a stage's `// comment` would hold it.
        format!("{{ {inner}\n}}")
    }

    fn expression(&mut self) -> String {
        choose!(self.d;
            4 => self.field(),
            2 => self.string(),
            2 => self.d.below(1_000).to_string(),
            1 => self.binary(),
            1 => format!("-{} + 1", self.field()),
            1 => self.doubled_sum(),
            else 1 => self.call(false),
        )
    }

    /// `a <operator> b`, over two fields.
    fn binary(&mut self) -> String {
        let (a, b) = (self.field(), self.field());
        let operator = *self.d.pick_ref(&["+", "-", "*", "/", "%"]);
        format!("{a} {operator} {b}")
    }

    /// `(a + b) * 2`, over two fields.
    fn doubled_sum(&mut self) -> String {
        let (a, b) = (self.field(), self.field());
        format!("({a} + {b}) * 2")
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
        let call = self.call_of(false, false);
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

    /// What a saved query's argument takes: a word, a string or a number (no
    /// regex, no parameter).
    fn saved_value(&mut self) -> String {
        choose!(self.d;
            2 => self.word(),
            2 => self.string(),
            else 1 => self.d.below(100_000).to_string(),
        )
    }

    fn saved_query(&mut self) -> String {
        let word = self.word();
        if self.d.flip() {
            format!("${word}()")
        } else {
            let (name, value) = (self.word(), self.saved_value());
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

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;

    use crate::generate::query::tests::buffers;

    /// Every alternative of every `choose!` of this file is written
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("cql.rs"),
            0xaa8f_7d44_eeaa_43f8,
            |written| {
                for bytes in buffers(1_500, 0x3164_0000_0005) {
                    written.add(&super::query(&mut Unstructured::new(&bytes)));
                }
            },
        );
    }

    use opentide_cql::catalog::{Catalog, Parameter};

    use super::{Cql, Depth, Flaws, names, plain};
    use crate::generate::Draw;

    /// A name the generator may write: the catalog holds no name that starts with `_` or a digit,
    /// or ends in a `.`, so the census does not tell these apart.
    #[test]
    fn a_plain_name_starts_with_a_letter_or_underscore_after_its_sigil() {
        for name in [
            "aid",
            "_x",
            "@timestamp",
            "#_repo",
            "Vendor.id",
            "a1",
            "a_b.c",
        ] {
            assert!(plain(name), "{name}");
        }
        for name in ["", "1a", "@1", "#", "-a", "a-b", "a.", "a b", "é"] {
            assert!(!plain(name), "{name}");
        }
    }

    /// A parameter with the three facts [`super::needs_an_argument`] reads.
    fn parameter(required: bool, default: Option<&str>, deprecated: bool) -> Parameter {
        Parameter {
            name: "p".to_owned(),
            ty: "string".to_owned(),
            required,
            unnamed: false,
            multi: false,
            query: false,
            default: default.map(str::to_owned),
            values: Vec::new(),
            values_open: false,
            deprecated_values: Vec::new(),
            min: None,
            max: None,
            aliases: Vec::new(),
            deprecated,
            deprecated_since: None,
        }
    }

    /// Whether a call with no argument of a function with `parameters` lacks
    /// one. The catalog has no required, deprecated parameter without a
    /// default, so the census cannot tell `!p.deprecated` from its absence:
    /// each fact is pinned both ways here, on crafted parameters.
    #[test]
    fn a_function_needs_an_argument_for_a_required_live_parameter_with_no_default() {
        let needs = |parameters: Vec<Parameter>| {
            let mut function = Catalog::cached().functions[0].clone();
            function.parameters = parameters;
            super::needs_an_argument(&function)
        };
        assert!(needs(vec![parameter(true, None, false)]));
        // Each fact turned the other way.
        assert!(!needs(vec![parameter(false, None, false)]));
        assert!(!needs(vec![parameter(true, Some("1"), false)]));
        assert!(!needs(vec![parameter(true, None, true)]));
        assert!(!needs(Vec::new()));
        // Any one parameter that needs it is enough, wherever it is.
        assert!(needs(vec![
            parameter(true, None, true),
            parameter(false, None, false),
            parameter(true, None, false),
        ]));
        assert!(!needs(vec![
            parameter(true, None, true),
            parameter(false, None, false),
            parameter(true, Some("x"), false),
        ]));
    }

    /// What `f` writes over a range of draws, with no flaw.
    fn draws(f: impl Fn(&mut Cql<'_, '_>) -> String) -> Vec<String> {
        buffers(400, 0x3164_0000_0008)
            .iter()
            .map(|bytes| {
                let mut u = Unstructured::new(bytes);
                let mut d = Draw::new(&mut u);
                let flaws = Flaws::draw(&mut d, 0);
                f(&mut Cql {
                    d,
                    depth: Depth::new(2),
                    flaws,
                    cat: names(),
                })
            })
            .collect()
    }

    #[test]
    fn a_binary_expression_is_two_fields_and_an_arithmetic_operator() {
        let texts = draws(|c| c.binary());
        for operator in ["+", "-", "*", "/", "%"] {
            let spaced = format!(" {operator} ");
            assert!(texts.iter().any(|t| t.contains(&spaced)), "{operator}");
        }
        for text in &texts {
            assert_eq!(text.split(' ').count(), 3, "{text}");
        }
    }
}
