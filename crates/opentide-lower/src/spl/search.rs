//! The terms of `search`: tests of fields, words of the event, subsearches.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree; `crate::seal` checks what it
//! makes

use opentide_spl::SyntaxKind as K;
use opentide_spl::SyntaxNode as Node;

use super::Lowering;
use super::expression::{Grammar, is, macro_name};
use super::stages::MOST_OF_A_SUBSEARCH;
use super::table::{Kind, Table, own, whole};
use super::tree::{self, child, quoted, text};
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, From as Who, Keys, Limit, Op, Order, Plan, Predicate,
    Reach, Term, Why,
};
use crate::words::{As, Case, Elements, OnEmpty, Truth, Wildcards, WordPart};

/// What cuts an event into words, and those words into smaller ones
/// (`segmenters.conf`).
const MAJOR: &str = r#"\s\[\]<>(){}|!;,'"*&?+"#;
const MINOR: &str = r"/:=@.$#%\\_-";

/// Whether a character is a major breaker, but for the two wildcards.
// unproved(pending #5237)
fn breaks(c: char) -> bool {
    c.is_whitespace() || r#"[]<>(){}|!;,'"&+"#.contains(c)
}

/// Whether a word is a string and what is glued to it, `"f"()`: Splunk takes it, and what it finds is
/// not known here.
// unproved(pending #5237)
fn joined(word: &Node) -> bool {
    word.kind() == K::SEARCH_WORD
        && word
            .children_with_tokens()
            .any(|e| e.kind() == K::STRING_TOKEN)
}

/// A value of a search, as Splunk reads it.
enum Value {
    /// A number without quotes: compared as one with what reads as one.
    Number(Term),
    /// A text.
    Text(String),
    /// A text with `*`, as the module writes one: `\` before what is no
    /// wildcard.
    Glob(String),
    /// A network.
    Network(String),
}

/// A word of a search: a backslash takes itself, a quote and nothing else, and
/// no `*` can be escaped.
fn value(written: &str) -> Value {
    let (inside, bare) = match quoted(written) {
        Some((inside, '"')) => (inside, false),
        _ => (written, true),
    };
    let mut plain = String::new();
    let mut glob = String::new();
    let mut wild = false;
    let mut rest = inside.chars().peekable();
    while let Some(c) = rest.next() {
        if c == '*' {
            wild = true;
            glob.push('*');
            continue;
        }
        let c = match (c, rest.peek().copied()) {
            ('\\', Some(next @ ('\\' | '"'))) => {
                rest.next();
                next
            }
            ('\\', _) => continue,
            _ => c,
        };
        plain.push(c);
        if c == '\\' {
            glob.push('\\');
        }
        glob.push(c);
    }
    if wild {
        return Value::Glob(glob);
    }
    if bare {
        let of = super::expression::constant(&plain);
        if of.kind == Kind::Num {
            return Value::Number(of.term);
        }
    }
    if is_network(&plain) {
        return Value::Network(plain);
    }
    Value::Text(plain)
}

/// `10.0.0.0/8`, `fe80::/10`.
fn is_network(of: &str) -> bool {
    of.split_once('/').is_some_and(|(address, length)| {
        address.parse::<std::net::IpAddr>().is_ok_and(|a| {
            length
                .parse::<u8>()
                .is_ok_and(|n| n <= if a.is_ipv4() { 32 } else { 128 })
        })
    })
}

fn any_case() -> Choice<Case> {
    Choice::of(Case::Ascii)
}

/// A field that matches a value with wildcards.
fn glob(of: Term, value: Term) -> Predicate {
    is(of, Op::Glob(any_case(), Wildcards::Star), value)
}

/// A field that equals a value of a search.
fn equal(of: Term, value: &Value) -> Predicate {
    match value {
        Value::Number(n) => is(of, Op::Eq(Some(any_case())), n.again()).converted(As::Auto),
        Value::Text(t) => is(of, Op::Eq(Some(any_case())), Term::text(t)).converted(As::Str),
        Value::Glob(g) if g == "*" => Predicate::present(of),
        Value::Glob(g) => glob(of, Term::text(g)),
        Value::Network(net) => Predicate::some_of(vec![
            is(of.again(), Op::Cidr, Term::text(net)),
            is(of, Op::Eq(Some(any_case())), Term::text(net)).converted(As::Str),
        ]),
    }
}

/// A field no value of which equals one of a search, and which has one.
fn unequal(of: Term, value: &Value) -> Predicate {
    match value {
        Value::Glob(g) if g == "*" => glob(of, Term::text(g)).negated(),
        Value::Network(_) => Predicate::all(vec![
            Predicate::present(of.again()),
            Predicate::not(Predicate::settle(equal(of, value))),
        ]),
        _ => equal(of, value).negated(),
    }
}

impl Lowering<'_> {
    /// What a search keeps, or nothing where it asks for nothing. The terms
    /// that set its window are given apart.
    pub(super) fn searched(
        &mut self,
        of: &Node,
        table: &Table,
        generates: bool,
    ) -> (Option<Predicate>, Vec<Node>) {
        let (cond, times) = tree::search(of, generates);
        let made = cond.map(|c| self.cond(&c, table, Grammar::Search));
        (made, times)
    }

    /// The source, with the window that `earliest=` and `latest=` set.
    pub(super) fn window(&mut self, plan: Plan, times: &[Node]) -> Plan {
        let mut from = None;
        let mut to = None;
        let mut arrived = false;
        for time in times {
            let Some((name, value)) = tree::when(time) else {
                continue;
            };
            arrived |= name.starts_with("_index");
            let at = self.moment(&value).unwrap_or_else(|| {
                let args = vec![Argument::Of(Term::text(&value))];
                let mut of = Boxed::new(&name, Why::Unsupported, args);
                of.same_answer = Some(crate::words::Repeats::Run);
                Term::boxed(of)
            });
            let (span, via) = self.place(time);
            let at = at.at(span, &via);
            if matches!(name.as_str(), "latest" | "_index_latest" | "endtimeu") {
                to = Some(at);
            } else {
                from = Some(at);
            }
        }
        if from.is_none() && to.is_none() {
            return plan;
        }
        let from = from.unwrap_or_else(|| Term::edge(true));
        let plan = plan.window_of(Reach::Between(from, to.unwrap_or_else(Term::now)));
        if arrived {
            plan.clock(crate::words::Clock::Arrived)
        } else {
            plan
        }
    }

    // unproved(pending #5237)
    pub(super) fn search_test(&mut self, of: &Node, table: &Table) -> Predicate {
        match of.kind() {
            K::FIELD_VALUE => self.compared(of, table),
            K::IN_CLAUSE => self.among(of, table),
            K::MACRO_CALL => self.unsure(Boxed::new(
                &macro_name(of),
                Why::Unresolved,
                vec![Argument::Row],
            )),
            K::SUBSEARCH => self.subsearch(of, table),
            K::TERM_CLAUSE | K::CASE_CLAUSE => self.directive(of, table),
            _ if joined(of) => self.unread(of),
            _ => {
                let written = text(of);
                if matches!(written.as_str(), "TERM()" | "CASE()") {
                    // As `TERM( )` and `""`, it asks nothing (measured).
                    return Predicate::literal(Truth::True);
                }
                let word = quoted(&written).map_or(written.as_str(), |(inside, _)| inside);
                let word = word.replace("\\\"", "\"").replace("\\\\", "\\");
                self.words(&word, table, false, Case::Ascii)
            }
        }
    }

    /// `TERM(x)` and `CASE(x)`.
    // unproved(pending #5237)
    fn directive(&mut self, of: &Node, table: &Table) -> Predicate {
        let whole = of.kind() == K::TERM_CLAUSE;
        match Self::inside(of) {
            // No word of an event has a major breaker in it, so Splunk finds nothing; `NOT TERM(a b)`
            // drops what has the phrase all the same (measured). Neither is a test of a word.
            Some(inside) if !(whole && inside.contains(breaks)) => {
                let small = whole && inside.contains(|c: char| "/:=@.$#%\\_-".contains(c));
                let case = if whole { Case::Ascii } else { Case::Exact };
                self.words(&inside, table, small, case)
            }
            _ => self.unread(of),
        }
    }

    /// A test this lowering does not know, with every search nested in it.
    // unproved(pending #5237)
    fn unread(&mut self, of: &Node) -> Predicate {
        let args = vec![Argument::Of(Term::text(&text(of))), Argument::Row];
        let (span, via) = self.place(of);
        let boxed = Term::boxed(Boxed::new("search", Why::Unsupported, args));
        Predicate::truth(boxed.at(span, &via))
    }

    /// The text of a directive, without the quotes around it; `None` where a macro, a search, a
    /// quoted part or a backslash, which Splunk drops, makes it one that is not known here.
    // unproved(pending #5237)
    fn inside(of: &Node) -> Option<String> {
        let mut parts = of.children();
        let Some(first) = parts.next() else {
            return Some(String::new());
        };
        let comment = first.children_with_tokens().any(|e| e.kind() == K::COMMENT);
        if parts.next().is_some() || first.kind() != K::TERM_TEXT || comment {
            return None;
        }
        let written = text(&first);
        let bare = written
            .strip_prefix('"')
            .and_then(|rest| rest.strip_suffix('"'))
            .unwrap_or(&written);
        (!bare.contains(['"', '\\', '`'])).then(|| bare.to_owned())
    }

    /// Words of the event's text.
    fn words(&mut self, of: &str, table: &Table, large: bool, case: Case) -> Predicate {
        if of.chars().all(|c| c == '*') {
            return Predicate::literal(Truth::True);
        }
        let start = of.starts_with('*');
        let end = of.ends_with('*');
        let inner = of.trim_matches('*');
        // Splunk writes these two as others in its index, and a `*` between two
        // letters crosses words nobody lists.
        if inner.contains('*') || (start && end) && inner.chars().any(char::is_whitespace) {
            let mut name = Boxed::new(
                "search",
                Why::Unsupported,
                vec![
                    Argument::Of(table.read("_raw")),
                    Argument::Of(Term::text(of)),
                ],
            );
            name.reads = Some(crate::words::Depends::Args);
            name.same_answer = Some(crate::words::Repeats::Always);
            return self.unsure(name);
        }
        // White space alone is no word, and is looked for as it is (measured).
        if start && end || inner.chars().all(char::is_whitespace) {
            return is(
                table.read("_raw"),
                Op::Contains(Choice::of(case)),
                Term::text(inner),
            );
        }
        let part = match (start, end) {
            (true, _) => WordPart::Suffix,
            (_, true) => WordPart::Prefix,
            _ => WordPart::Whole,
        };
        let name = if large {
            self.session.tokenizer("spl::term", &format!("[^{MAJOR}]+"));
            "spl::term"
        } else {
            self.session
                .tokenizer("spl::word", &format!("[^{MAJOR}{MINOR}]+"));
            "spl::word"
        };
        is(
            table.read("_raw"),
            Op::Word(Choice::of(case), Choice::of(name), part),
            Term::text(inner),
        )
    }

    /// The field of a comparison, as a term that a search compares. `None` for a name with a
    /// wildcard, which is any field it matches.
    fn compared_field(&self, of: &Node, table: &Table) -> Option<Term> {
        let name = tree::name(&child(of, K::FIELD_REF)?);
        if name.contains('*') {
            return None;
        }
        Some(self.field(&name, table).plain())
    }

    // unproved(pending #5237)
    fn compared(&mut self, of: &Node, table: &Table) -> Predicate {
        let refused = |this: &Self| {
            this.unsure(Boxed::new(
                "search",
                Why::Unsupported,
                vec![Argument::Of(Term::text(&text(of))), Argument::Row],
            ))
        };
        let (Some(field), Some(written)) = (
            self.compared_field(of, table),
            child(of, K::FIELD_VALUE_RHS),
        ) else {
            return refused(self);
        };
        if tree::when(of).is_some() {
            return refused(self);
        }
        let inner = written.children().next();
        match inner.as_ref().map(Node::kind) {
            Some(K::TERM_CLAUSE | K::CASE_CLAUSE | K::SUBSEARCH) => return self.unread(of),
            Some(K::MACRO_CALL | K::VALUE_LIST) | None => return refused(self),
            Some(_) if inner.as_ref().is_some_and(joined) => return self.unread(of),
            _ => {}
        }
        let value = value(&text(&written));
        let op = tree::tokens(of).first().copied();
        let negated = self.negated;
        let order = |op: Op| {
            let (of, to) = match &value {
                Value::Number(n) => (As::Auto, n.again()),
                Value::Text(t) | Value::Glob(t) | Value::Network(t) => (As::Str, Term::text(t)),
            };
            let test = is(field.again(), op, to)
                .converted(of)
                .with("case", Case::Ascii)
                .elements(Elements::Single);
            if negated {
                // Splunk turns `NOT n<3` into `n>=3`, which a row without `n`
                // fails too. One with several values fails `n<3` and passes
                // this.
                let missing = Predicate::not(Predicate::present(field.again()));
                Predicate::some_of(vec![test, missing])
            } else {
                test
            }
        };
        match op {
            Some(K::EQ) => equal(field, &value).written("="),
            Some(K::NE) => unequal(field, &value).written("!="),
            Some(K::LT) => order(Op::Lt),
            Some(K::LE) => order(Op::Le),
            Some(K::GT) => order(Op::Gt),
            Some(K::GE) => order(Op::Ge),
            _ => refused(self),
        }
    }

    /// `field IN (a, b*)`.
    // unproved(pending #5237)
    fn among(&mut self, of: &Node, table: &Table) -> Predicate {
        let list = child(of, K::VALUE_LIST);
        let (Some(field), Some(list)) = (self.compared_field(of, table), list) else {
            return self.unsure(Boxed::new("IN", Why::Unresolved, vec![Argument::Row]));
        };
        let mut texts = Vec::new();
        let mut numbers = Vec::new();
        let mut globs = Vec::new();
        let mut rest = Vec::new();
        for one in list.children() {
            if one.kind() == K::MACRO_CALL {
                rest.push(self.unsure(Boxed::new(
                    &macro_name(&one),
                    Why::Unresolved,
                    vec![Argument::Row],
                )));
                continue;
            }
            if matches!(one.kind(), K::TERM_CLAUSE | K::CASE_CLAUSE | K::SUBSEARCH) || joined(&one)
            {
                rest.push(self.unread(&one));
                continue;
            }
            match value(&text(&one)) {
                Value::Number(n) => numbers.push(n),
                Value::Text(t) => texts.push(Term::text(&t)),
                Value::Glob(g) if g != "*" => globs.push(Term::text(&g)),
                other => rest.push(equal(field.again(), &other)),
            }
        }
        let mut all = Vec::new();
        if !texts.is_empty() {
            let op = Op::Eq(Some(any_case()));
            all.push(Predicate::test(field.again(), op, texts, Truth::False).converted(As::Str));
        }
        if !numbers.is_empty() {
            let op = Op::Eq(Some(any_case()));
            all.push(Predicate::test(field.again(), op, numbers, Truth::False).converted(As::Auto));
        }
        if !globs.is_empty() {
            let op = Op::Glob(any_case(), Wildcards::Star);
            all.push(Predicate::test(field, op, globs, Truth::False).converted(As::Str));
        }
        all.extend(rest);
        match all.pop() {
            Some(one) if all.is_empty() => one,
            Some(one) => {
                all.push(one);
                Predicate::some_of(all)
            }
            None => Predicate::literal(Truth::False),
        }
    }

    /// `[ … | fields a, b ]`: the rows a subsearch gives are the condition, one
    /// `or` the other, each with all its fields.
    fn subsearch(&mut self, of: &Node, table: &Table) -> Predicate {
        let Some(pipeline) = child(of, K::PIPELINE) else {
            return Predicate::literal(Truth::False);
        };
        let inner = self.pipeline(&pipeline);
        let names: Vec<String> = inner
            .columns
            .keys()
            .filter(|n| !n.starts_with('_'))
            .cloned()
            .collect();
        let text = inner
            .columns
            .keys()
            .any(|n| matches!(n.as_str(), "search" | "query"));
        if !inner.closed || text || names.is_empty() {
            // Its fields are the condition's, and the search does not say them.
            let mut unknown = Boxed::new(
                "subsearch",
                Why::Dynamic,
                vec![Argument::Of(Term::text(&tree::text(of))), Argument::Row],
            );
            unknown.same_answer = Some(crate::words::Repeats::Run);
            let (span, via) = self.place(of);
            return Predicate::truth(Term::boxed(unknown).at(span, &via));
        }
        let limit = Limit::by(Who::Default, MOST_OF_A_SUBSEARCH);
        let order = inner.running(self.session.profile);
        let most = inner.plan.keep(limit, Keys::None, order);
        self.slow();
        let name = self.fresh("subsearch");
        let rows = self.session.plan(&name, most, true);

        let mut fields = Vec::new();
        let mut params = Vec::new();
        for (i, name) in names.iter().enumerate() {
            let param = format!("p{i}");
            let there = self.field(name, table);
            let column = inner.columns.get(name).copied();
            let mut here = Term::field(&own(name), None);
            if column.is_some_and(|c| c.kind == Kind::Time) {
                here = super::table::seconds(here);
            }
            // The value is written into the search in quotes, where a `*` is
            // still a wildcard and an address with a length still a network.
            let safe = Term::call(
                "replace",
                vec![here.again(), Term::text("\\"), Term::text("\\\\")],
            )
            .with("case", Case::Exact)
            .with("lists", "each");
            let value = || Term::param(&param);
            let hit = Predicate::some_of(vec![
                Predicate::not(Predicate::present(here.again())),
                glob(value(), safe),
                Predicate::all(vec![
                    is(
                        here.again(),
                        Op::Contains(Choice::of(Case::Exact)),
                        Term::text("/"),
                    ),
                    is(value(), Op::Cidr, here),
                ]),
            ]);
            fields.push(hit);
            params.push((param, there.plain()));
        }
        let some = names
            .iter()
            .map(|n| Predicate::present(Term::field(&own(n), None)))
            .collect();
        fields.insert(0, Predicate::some_of(some));
        let hits = rows.filter(Predicate::all(fields)).group(
            Keys::None,
            vec![Aggregate::new("hits", Agg::Rows)],
            OnEmpty::Row,
        );
        let params = params
            .into_iter()
            .map(|(name, term)| {
                crate::form::list(vec![
                    crate::form::text(&name),
                    crate::form::Value::json(term),
                ])
            })
            .collect();
        let hits = Term::scalar(hits, "hits").with("params", crate::form::list(params));
        is(hits, Op::Gt, whole(0))
    }

    /// A subsearch stops after a minute, and its caller reads what it had.
    pub(super) fn slow(&mut self) {
        self.note(
            "seconds of a subsearch",
            60,
            "A subsearch that runs longer is stopped, and the search goes on with the rows it had \
             (limits.conf, maxtime).",
        );
    }

    /// The rows of a `where` that a generating command takes, over a table.
    pub(super) fn kept(&mut self, table: Table, terms: Option<Node>) -> Table {
        let Some(terms) = terms else { return table };
        match self.searched(&terms, &table, false).0 {
            Some(test) => table.with(|plan| plan.filter(test)),
            None => table,
        }
    }
}

/// No order: whoever reads it takes any.
pub(super) fn any_order() -> Choice<Order> {
    Choice::of(Order::default())
}
