//! EQL queries (#2770): an event query (`category where condition`), a
//! `sequence`, a `sample` or a `join` of subqueries, then pipes, over
//! conditions that call the catalog's functions.
//!
//! A sequence takes `by` keys, `with maxspan=`, terms that each take `by` and
//! `with runs=`, missing events (`![ ... ]`) and an `until` term; conditions take
//! `and`, `or`, `not`, comparisons, arithmetic, the pattern operators (`in`,
//! `in~`, `:`, `like`, `like~`, `regex`, `regex~`, with `not`), lineage
//! (`descendant of [...]`), the catalog's functions (and their `name~` forms),
//! optional fields (`?a.b`) and indexed ones (`a[0]`). The pipes are the
//! catalog's (`head`, `tail`) and one the catalog does not have.
//!
//! About one query in eight has a [`Flaw`]: a call with no arguments, a function
//! or a pipe the catalog does not have, a sequence with no terms. These nearly
//! all still parse: the engine's checks, not its parser, find what is wrong.

use arbitrary::Unstructured;

use super::catalog::{self, EqlFunction};
use super::combine::{Depth, Flaw, Flaws, length, weighted};
use crate::generate::Draw;

/// How many queries in a hundred have a flaw.
const FLAW_PERCENT: u8 = 12;

/// Fields the conditions read.
const FIELDS: &[&str] = &[
    "process.name",
    "process.executable",
    "process.command_line",
    "process.parent.name",
    "process.pid",
    "event.category",
    "event.action",
    "event.code",
    "file.path",
    "file.name",
    "user.name",
    "host.name",
    "host.id",
    "source.ip",
    "destination.port",
    "registry.path",
    "dns.question.name",
];

/// Event categories.
const CATEGORIES: &[&str] = &[
    "process",
    "file",
    "network",
    "registry",
    "dns",
    "authentication",
    "library",
    "driver",
    "image_load",
];

/// Units of a `maxspan`.
const UNITS: &[&str] = &["ms", "s", "m", "h", "d"];

/// A query drawn from `u`.
pub fn query(u: &mut Unstructured<'_>) -> String {
    let mut draw = Draw::new(u);
    let flaws = Flaws::draw(&mut draw, FLAW_PERCENT);
    Eql {
        d: draw,
        depth: Depth::new(2),
        flaws,
        cat: catalog::eql(),
    }
    .query()
}

struct Eql<'u, 'a> {
    d: Draw<'u, 'a>,
    depth: Depth,
    flaws: Flaws,
    cat: &'static catalog::Eql,
}

impl Eql<'_, '_> {
    fn query(&mut self) -> String {
        let mut out = match *weighted(&mut self.d, &[(10, 0), (5, 1), (2, 2), (2, 3)]) {
            1 => self.sequence(),
            2 => self.sample(),
            3 => self.join(),
            _ => self.event_query(),
        };
        let pipes = *weighted(&mut self.d, &[(7, 0usize), (3, 1), (1, 2)]);
        for _ in 0..pipes {
            out.push_str(&self.pipe());
        }
        out
    }

    fn word(&mut self) -> &'static str {
        self.d.word()
    }

    // ---- names and constants ------------------------------------------------

    fn field(&mut self) -> String {
        let mut out = String::new();
        if self.d.chance(1, 10) {
            out.push('?');
        }
        out.push_str(
            &match *weighted(&mut self.d, &[(12, 0), (2, 1), (1, 2), (1, 3)]) {
                0 => (*self.d.pick_ref(FIELDS)).to_owned(),
                1 => self.word().to_owned(),
                2 => format!("`{} {}`", self.word(), self.word()),
                _ => format!("{}.{}", self.word(), self.word()),
            },
        );
        if self.d.chance(1, 12) {
            out.push_str(&format!("[{}]", self.d.below(4)));
            if self.d.flip() {
                out.push_str(&format!(".{}", self.word()));
            }
        }
        out
    }

    fn string(&mut self) -> String {
        let word = self.word();
        match *weighted(
            &mut self.d,
            &[
                (8, 0),
                (2, 1),
                (1, 2),
                (1, 3),
                (1, 4),
                (1, 5),
                (1, 6),
                (1, 7),
            ],
        ) {
            0 => format!("\"{word}\""),
            1 => "\"\"".to_owned(),
            2 => format!("\"{word}\\\"{word}\""),
            3 => "\"\u{e9}\u{1F600}\"".to_owned(),
            4 => format!("\"\"\"{word} \"quoted\" {word}\"\"\""),
            5 => format!("\"C:\\\\Users\\\\{word}.exe\""),
            6 => format!("\"{word}\\n\\t{word}\""),
            _ => format!("\"{word}*\""),
        }
    }

    fn number(&mut self) -> String {
        match self.d.below(4) {
            0 => format!("{}.{}", self.d.below(100), self.d.below(100)),
            1 => format!("{}e{}", self.d.below(10) + 1, self.d.below(5)),
            _ => self.d.below(10_000).to_string(),
        }
    }

    fn constant(&mut self) -> String {
        match *weighted(&mut self.d, &[(8, 0), (8, 1), (1, 2), (1, 3)]) {
            0 => self.number(),
            1 => self.string(),
            2 => "null".to_owned(),
            _ => (*self.d.pick_ref(&["true", "false"])).to_owned(),
        }
    }

    fn leaf(&mut self) -> String {
        if self.d.flip() {
            self.field()
        } else {
            self.constant()
        }
    }

    // ---- expressions --------------------------------------------------------
    //
    // The levels the grammar has, loosest first (`or`, `and`, `not`, a
    // comparison or a predicate, `+ -`, `* / %`, a sign, a primary): an operand
    // is always of the next level, so that `a <= not b` is never written, and the
    // parentheses, the arguments of a call and a subquery's condition start again
    // at the top.

    /// A condition: `or` of `and` of `not` of a comparison.
    fn expr(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(12, 1usize), (3, 2), (1, 3)]);
        let parts: Vec<String> = (0..count).map(|_| self.and_chain()).collect();
        parts.join(" or ")
    }

    fn and_chain(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(8, 1usize), (3, 2), (1, 3)]);
        let parts: Vec<String> = (0..count).map(|_| self.not_expr()).collect();
        parts.join(" and ")
    }

    fn not_expr(&mut self) -> String {
        if self.d.chance(1, 6) && self.depth.enter() {
            let inner = self.not_expr();
            self.depth.leave();
            return format!("not {inner}");
        }
        self.comparison()
    }

    /// A comparison, a predicate, lineage, or an arithmetic expression alone.
    fn comparison(&mut self) -> String {
        match *weighted(&mut self.d, &[(8, 0), (5, 1), (1, 2), (3, 3)]) {
            0 => {
                let (a, b) = (self.arithmetic(), self.arithmetic());
                format!(
                    "{a} {} {b}",
                    self.d.pick_ref(&["==", "!=", "<", "<=", ">", ">="])
                )
            }
            1 => self.predicate(),
            2 if self.depth.enter() => {
                let relation = *self.d.pick_ref(&["descendant", "child", "event"]);
                let subquery = self.subquery(false);
                self.depth.leave();
                format!("{relation} of {subquery}")
            }
            _ => self.arithmetic(),
        }
    }

    /// `field [not] operator value` or `operator (v, v)`; `not` takes `in` only.
    fn predicate(&mut self) -> String {
        let subject = self.arithmetic();
        let operator = *self.d.pick_ref(&[
            "in", "in~", ":", "like", "like~", "regex", "regex~", "in", "like",
        ]);
        let not = if operator.starts_with("in") && self.d.chance(1, 4) {
            "not "
        } else {
            ""
        };
        let list = operator.starts_with("in") || self.d.chance(1, 3);
        if list {
            let count = length(&mut self.d, 1, 4);
            let values: Vec<String> = (0..count).map(|_| self.string()).collect();
            format!("{subject} {not}{operator} ({})", values.join(", "))
        } else {
            format!("{subject} {not}{operator} {}", self.string())
        }
    }

    /// `+ -` of `* / %` of a signed primary.
    fn arithmetic(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(14, 1usize), (3, 2), (1, 3)]);
        let mut out = self.term();
        for _ in 1..count {
            let operator = *self.d.pick_ref(&["+", "-"]);
            out = format!("{out} {operator} {}", self.term());
        }
        out
    }

    fn term(&mut self) -> String {
        let count = *weighted(&mut self.d, &[(14, 1usize), (2, 2)]);
        let mut out = self.signed();
        for _ in 1..count {
            let operator = *self.d.pick_ref(&["*", "/", "%"]);
            out = format!("{out} {operator} {}", self.signed());
        }
        out
    }

    fn signed(&mut self) -> String {
        if self.d.chance(1, 10) {
            format!("{}{}", self.d.pick_ref(&["-", "+"]), self.primary())
        } else {
            self.primary()
        }
    }

    /// A field or a constant, a call, or a parenthesised condition.
    fn primary(&mut self) -> String {
        match *weighted(&mut self.d, &[(12, 0), (3, 1), (1, 2)]) {
            1 if self.depth.enter() => {
                let text = self.call();
                self.depth.leave();
                text
            }
            2 if self.depth.enter() => {
                let inner = self.expr();
                self.depth.leave();
                format!("({inner})")
            }
            _ => self.leaf(),
        }
    }

    /// A call of one of the catalog's functions, with the argument counts its
    /// registry accepts (0 on the flaw), and its `~` form now and then.
    fn call(&mut self) -> String {
        let functions: &'static [EqlFunction] = &self.cat.functions;
        let Some(function) = functions.get(self.d.below(functions.len().max(1))) else {
            return "length(user.name)".to_owned();
        };
        let mut name = if self.flaws.take(Flaw::UnknownName) {
            format!("{}_nosuch", function.name)
        } else {
            function.name.clone()
        };
        if function.case_insensitive && self.d.chance(1, 3) {
            name.push('~');
        }
        let mut arguments = function.min + self.d.below(function.max - function.min + 1);
        if self.flaws.take(Flaw::MissingArgument) {
            arguments = 0;
        }
        let list: Vec<String> = (0..arguments).map(|_| self.expr()).collect();
        format!("{name}({})", list.join(", "))
    }

    // ---- queries ------------------------------------------------------------

    fn category(&mut self) -> String {
        match *weighted(&mut self.d, &[(12, 0), (2, 1), (1, 2)]) {
            0 => (*self.d.pick_ref(CATEGORIES)).to_owned(),
            1 => "any".to_owned(),
            _ => format!("\"{} {}\"", self.word(), self.word()),
        }
    }

    fn event_query(&mut self) -> String {
        format!("{} where {}", self.category(), self.expr())
    }

    /// `[ category where condition ]`, or `![ ... ]`, a missing event (only
    /// between the terms of a sequence).
    fn subquery(&mut self, missing: bool) -> String {
        let open = if missing { "![" } else { "[" };
        format!("{open} {} ]", self.event_query())
    }

    /// `by` and `count` keys: the terms of one query take as many each.
    fn keys(&mut self, count: usize) -> String {
        let keys: Vec<String> = (0..count).map(|_| self.field()).collect();
        format!("by {}", keys.join(", "))
    }

    fn maxspan(&mut self) -> String {
        format!(
            "with maxspan={}{}",
            self.d.below(90) + 1,
            self.d.pick_ref(UNITS)
        )
    }

    /// How the keys of a query with `terms` terms are written: none, shared
    /// (`sequence by k`), or on each term, each the same number: the builder
    /// rejects a mix, and terms with different counts.
    fn key_plan(&mut self) -> KeyPlan {
        let count = length(&mut self.d, 1, 2);
        match *weighted(&mut self.d, &[(4, 0), (3, 1), (3, 2)]) {
            1 => KeyPlan::Shared(count),
            2 => KeyPlan::PerTerm(count),
            _ => KeyPlan::None,
        }
    }

    /// The terms of a sequence, a sample or a join: two to four of them, with
    /// the keys of the plan, `with runs=` now and then (sequences), and a missing
    /// event between the first and the last (sequences).
    fn terms(&mut self, plan: KeyPlan, sequence: bool) -> (String, bool) {
        let mut any_missing = false;
        let count = if self.flaws.take(Flaw::EmptyList) {
            0
        } else {
            length(&mut self.d, 2, 3)
        };
        let mut out = String::new();
        for at in 0..count {
            let missing = sequence && at > 0 && at + 1 < count && self.d.chance(1, 5);
            any_missing |= missing;
            let mut term = self.subquery(missing);
            if let KeyPlan::PerTerm(keys) = plan {
                term.push(' ');
                term.push_str(&self.keys(keys));
            }
            if sequence && !missing && self.d.chance(1, 6) {
                term.push_str(&format!(" with runs={}", self.d.below(4) + 2));
            }
            out.push_str("\n  ");
            out.push_str(&term);
        }
        (out, any_missing)
    }

    fn until(&mut self, plan: KeyPlan) -> String {
        if !self.d.chance(1, 5) {
            return String::new();
        }
        let mut term = self.subquery(false);
        if let KeyPlan::PerTerm(keys) = plan {
            term.push(' ');
            term.push_str(&self.keys(keys));
        }
        format!("\nuntil {term}")
    }

    /// A sequence: the terms are drawn first, because a missing event needs a
    /// `maxspan`. `with maxspan` before `by` is the builder's mistake, written
    /// now and then.
    fn sequence(&mut self) -> String {
        let plan = self.key_plan();
        let (terms, missing) = self.terms(plan, true);
        let mut head = Vec::new();
        if let KeyPlan::Shared(keys) = plan {
            head.push(self.keys(keys));
        }
        if missing || self.d.chance(1, 3) {
            head.push(self.maxspan());
        }
        if self.d.chance(1, 25) {
            head.reverse();
        }
        let mut out = "sequence".to_owned();
        for part in head {
            out.push(' ');
            out.push_str(&part);
        }
        out.push_str(&terms);
        out.push_str(&self.until(plan));
        out
    }

    /// A sample takes join keys, shared or on each term.
    fn sample(&mut self) -> String {
        let plan = match self.key_plan() {
            KeyPlan::None => KeyPlan::Shared(1),
            plan => plan,
        };
        let mut out = "sample".to_owned();
        if let KeyPlan::Shared(keys) = plan {
            out.push(' ');
            out.push_str(&self.keys(keys));
        }
        out.push_str(&self.terms(plan, false).0);
        out
    }

    fn join(&mut self) -> String {
        let plan = self.key_plan();
        let mut out = "join".to_owned();
        if let KeyPlan::Shared(keys) = plan {
            out.push(' ');
            out.push_str(&self.keys(keys));
        }
        out.push_str(&self.terms(plan, false).0);
        out.push_str(&self.until(plan));
        out
    }

    /// `| head 5`: a pipe of the catalog, with the positive integer it takes; or
    /// (the flaw) one it does not have, with fields.
    fn pipe(&mut self) -> String {
        if self.flaws.take(Flaw::UnknownName) {
            let count = length(&mut self.d, 1, 2);
            let list: Vec<String> = (0..count).map(|_| self.field()).collect();
            return format!("\n| no_such_{} {}", self.word(), list.join(", "));
        }
        let pipes = &self.cat.pipes;
        let name = pipes
            .get(self.d.below(pipes.len().max(1)))
            .cloned()
            .unwrap_or_else(|| "head".to_owned());
        format!("\n| {name} {}", self.d.below(100) + 1)
    }
}

/// Where the join keys of a query are written.
#[derive(Debug, Clone, Copy)]
enum KeyPlan {
    /// Nowhere.
    None,
    /// After the keyword, once, this many.
    Shared(usize),
    /// After each term, this many each.
    PerTerm(usize),
}
