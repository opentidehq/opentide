//! What puts two queries together: `join`, `union`, `lookup` and a subquery.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::{SyntaxKind, SyntaxToken, ast};

use crate::form::{
    Agg, Aggregate, Choice, From, Keys, Limit, Op, Order, Plan, Predicate, Term, Why,
};
use crate::words::{
    As, Case, Dir, JoinKind, ListKey, MissingKey, OnEmpty, Place, Truth, Wildcards,
};

use super::compare::{Cmp, Subject};
use super::expr::{Kind, Lower, Scope, field_name, spanned, strip};
use super::literal::{unescape, unquote};
use super::pipeline::{Table, source_text};

/// The most queries a `join` or a `union` takes.
const MOST_QUERIES: usize = 10;

/// The different values a subquery gives before SentinelOne tests them with a
/// Bloom filter.
const MOST_VALUES: u32 = 5_000;

/// How a key of a `lookup` is compared with the event's value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Match {
    Exact,
    Anycase,
    Wildcard,
    Cidr,
}

/// One query of a `join`: what it is called and what it gives.
struct Query {
    name: Option<String>,
    plan: Plan,
    columns: Vec<String>,
    /// What each column is known to hold.
    kinds: Kinds,
}

/// What the columns of a query are known to hold.
type Kinds = Vec<(String, Option<Kind>)>;

/// What is known of the columns a query gives.
fn kinds_of(columns: &[String], passed: &Scope) -> Kinds {
    columns
        .iter()
        .map(|name| (name.clone(), passed.kinds.get(name).copied()))
        .collect()
}

/// What is known of the columns of several queries: what every query that has
/// the column says.
fn agreed<'k>(of: impl Iterator<Item = &'k Kinds>) -> Kinds {
    let mut found: Kinds = Vec::new();
    for (name, kind) in of.flatten() {
        match found.iter_mut().find(|(have, _)| have == name) {
            Some((_, have)) if have != kind => *have = None,
            Some(_) => {}
            None => found.push((name.clone(), *kind)),
        }
    }
    found
}

/// The text a token names something by, quoted or not.
fn named(token: &SyntaxToken) -> String {
    unquote(token).unwrap_or_else(|| unescape(token.text().trim_matches('`')))
}

/// Adds the names that are not yet there.
fn extend(columns: &mut Vec<String>, more: &[String]) {
    for name in more {
        if !columns.contains(name) {
            columns.push(name.clone());
        }
    }
}

impl Lower<'_> {
    /// `field in (query | …)`: the field is one of the values of the column the
    /// query gives under its name.
    pub(super) fn member(
        &mut self,
        subject: &Subject,
        cmp: Cmp,
        exact: bool,
        query: &ast::Subquery,
        at: ByteSpan,
    ) -> Predicate {
        // Only the event's own field is compared with what a subquery finds.
        let name = subject.name.clone().filter(|_| subject.raw);
        let (Cmp::In, Some(name), false) = (cmp, name, self.scope.capped) else {
            return self.box_pred("subquery", Why::Closed, at);
        };
        let below = spanned(query.syntax());
        let stages: Vec<ast::Stage> = query.stages().collect();
        // Measured: the 1,000 rows of a query with no limit are not a
        // subquery's.
        let (inner, _) = self.pipeline(query.expr(), &stages, true, below);
        if !inner.columns.is_some_and(|columns| columns.contains(&name)) {
            return self.box_pred("subquery", Why::Closed, at);
        }
        let read = self.term_at(Term::field(&name, None), below);
        let values = Aggregate::new("values", Agg::List(read))
            .at(self.session.place(below), self.session.via());
        let all = inner
            .plan
            .group(Keys::None, vec![values], OnEmpty::Row)
            .at(self.session.place(below), self.session.via());
        let all = self.shared("subquery", all);
        let values = self.term_at(Term::scalar(all, "values"), below);
        self.session.bound(
            "subquery values",
            Limit::by(From::Engine, MOST_VALUES),
            "SentinelOne tests more different values with a Bloom filter, which can match others",
        );
        let case = (!exact).then(|| self.folding(false));
        let test = Predicate::test(
            subject.term.again(),
            Op::Eq(case),
            vec![values],
            Truth::False,
        );
        self.pred_at(test, at)
    }

    /// A plan under a name of its own, which is evaluated once.
    fn shared(&mut self, what: &str, plan: Plan) -> Plan {
        let mut index = 1;
        let mut name = format!("{what}::{index}");
        while self.session.has_plan(&name) {
            index += 1;
            name = format!("{what}::{index}");
        }
        self.session.plan(&name, plan, true)
    }

    /// `join (…), (…) on x`.
    pub(super) fn join(&mut self, table: Table, of: &ast::JoinStage, at: ByteSpan) -> Table {
        let words: Vec<String> = of
            .syntax()
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .filter(|token| token.kind() == SyntaxKind::JOIN_KIND)
            .map(|token| token.text().to_ascii_lowercase())
            .collect();
        let every = words.iter().any(|word| word == "sql");
        let mut kinds = words.iter().filter(|word| *word != "sql");
        let kind = match (kinds.next().map(String::as_str), kinds.next()) {
            (None | Some("inner"), None) => JoinKind::Inner,
            (Some("left"), None) => JoinKind::Left,
            (Some("outer"), None) => JoinKind::Full,
            _ => return self.boxed_stage(table, "join", Why::Unsupported, at),
        };
        if of.branches().count() > MOST_QUERIES || of.branches().count() < 2 {
            return self.boxed_stage(table, "join", Why::Closed, at);
        }
        let mut queries = Vec::new();
        for branch in of.branches() {
            let below = spanned(branch.syntax());
            let stages: Vec<ast::Stage> = branch.stages().collect();
            let (made, passed) = self.pipeline(branch.expr(), &stages, false, below);
            // What the other rows' columns clash with is then not known.
            let Some(columns) = made.columns else {
                return self.boxed_stage(table, "join", Why::Unsupported, at);
            };
            queries.push(Query {
                name: branch.name().map(|name| named(&name)),
                plan: made.plan,
                kinds: kinds_of(&columns, &passed),
                columns,
            });
        }
        let Some(keys) = join_keys(of, &queries) else {
            return self.boxed_stage(table, "join", Why::Unsupported, at);
        };
        self.key_times(&mut queries, &keys, at);
        if !self.prefix(&mut queries, &keys, at) {
            return self.boxed_stage(table, "join", Why::Closed, at);
        }
        let mut columns = Vec::new();
        for query in &queries {
            extend(&mut columns, &query.columns);
        }
        let known = agreed(queries.iter().map(|query| &query.kinds));
        let mut queries = queries.into_iter();
        let mut keys = keys.into_iter();
        let (Some(first), Some(left_keys)) = (queries.next(), keys.next()) else {
            return self.boxed_stage(table, "join", Why::Closed, at);
        };
        let mut left = first.plan;
        for (query, right_keys) in queries.zip(keys) {
            left = self.pair(left, query.plan, &left_keys, &right_keys, kind, every, at);
        }
        self.new_table(known);
        self.scope.nulls = true;
        self.scope.capped = true;
        Table {
            plan: left,
            columns: Some(columns),
        }
    }

    /// Two queries joined on their keys. Without `sql` a row takes the first
    /// that matches it.
    #[expect(clippy::too_many_arguments, reason = "the parts of one join")]
    fn pair(
        &mut self,
        left: Plan,
        right: Plan,
        left_keys: &[String],
        right_keys: &[String],
        kind: JoinKind,
        every: bool,
        at: ByteSpan,
    ) -> Plan {
        // An outer join that takes one match still keeps each row of the right
        // that matches none.
        let outer = matches!(kind, JoinKind::Full) && !every;
        let (left, right) = if outer {
            (self.shared("join", left), self.shared("join", right))
        } else {
            (left, right)
        };
        let (left_name, right_name) = (reference(&left), reference(&right));
        let right = if every {
            right
        } else {
            let per = right_keys
                .iter()
                .map(|key| self.term_at(Term::field(key, None), at))
                .collect();
            right
                .keep(
                    Limit::by(From::Engine, 1),
                    Keys::by(per, MissingKey::Same),
                    Order::default(),
                )
                .at(self.session.place(at), self.session.via())
        };
        let kind = if outer { JoinKind::Left } else { kind };
        let on = self.on(left_keys, right_keys, at);
        let joined =
            Plan::join(kind, left, right, on).at(self.session.place(at), self.session.via());
        let (Some(left_name), Some(right_name), true) = (left_name, right_name, outer) else {
            return joined;
        };
        let on = self.on(right_keys, left_keys, at);
        let alone = Plan::join(
            JoinKind::Anti,
            Plan::named(&right_name).at(self.session.place(at), self.session.via()),
            Plan::named(&left_name).at(self.session.place(at), self.session.via()),
            on,
        )
        .at(self.session.place(at), self.session.via());
        Plan::union(vec![joined, alone]).at(self.session.place(at), self.session.via())
    }

    fn on(&mut self, left: &[String], right: &[String], at: ByteSpan) -> Keys<(Term, Term)> {
        let pairs: Vec<(Term, Term)> = left
            .iter()
            .zip(right)
            .map(|(left, right)| {
                (
                    self.term_at(Term::field(left, None), at),
                    self.term_at(Term::field(right, None), at),
                )
            })
            .collect();
        if pairs.is_empty() {
            return Keys::None;
        }
        // A key is a column of a table, which holds one value.
        Keys::By(
            pairs,
            MissingKey::Same.into(),
            Some(Choice::of(ListKey::Whole)),
        )
    }

    /// Makes a key that is a time in one query and not in another the number it
    /// is.
    fn key_times(&mut self, queries: &mut [Query], keys: &[Vec<String>], at: ByteSpan) {
        let kind = |query: &Query, key: &String| {
            let found = query.kinds.iter().find(|(name, _)| name == key);
            found.and_then(|(_, kind)| *kind)
        };
        let count = keys.first().map_or(0, Vec::len);
        for place in 0..count {
            let mut times = queries
                .iter()
                .zip(keys)
                .filter_map(|(query, keys)| Some(kind(query, keys.get(place)?)));
            if times.all(|kind| kind == Some(Kind::Time)) {
                continue;
            }
            for (query, keys) in queries.iter_mut().zip(keys) {
                if let Some(key) = keys.get(place) {
                    self.untimed(query, std::slice::from_ref(key), at);
                }
            }
        }
    }

    /// Makes those of some columns that are times the numbers they are.
    fn untimed(&mut self, query: &mut Query, names: &[String], at: ByteSpan) {
        let mut set = Vec::new();
        for (name, kind) in &mut query.kinds {
            if *kind == Some(Kind::Time) && names.contains(name) {
                *kind = Some(Kind::Number);
                let read = self.term_at(Term::field(name, None), at);
                set.push((name.clone(), self.nanoseconds(read, at)));
            }
        }
        if !set.is_empty() {
            let plan = std::mem::replace(&mut query.plan, Plan::named(""));
            query.plan = plan.map(set).at(self.session.place(at), self.session.via());
        }
    }

    /// Puts the query's name before a column that two queries have and that is
    /// no key. `false` where a query that has one has no name.
    fn prefix(&mut self, queries: &mut [Query], keys: &[Vec<String>], at: ByteSpan) -> bool {
        let all: Vec<Vec<String>> = queries.iter().map(|q| q.columns.clone()).collect();
        for (index, query) in queries.iter_mut().enumerate() {
            let twice: Vec<String> = query
                .columns
                .iter()
                .filter(|column| {
                    !keys[index].contains(column)
                        && all
                            .iter()
                            .enumerate()
                            .any(|(other, names)| other != index && names.contains(column))
                })
                .cloned()
                .collect();
            if twice.is_empty() {
                continue;
            }
            let Some(name) = &query.name else {
                return false;
            };
            let mut set = Vec::new();
            let mut keep = Vec::new();
            for column in &mut query.columns {
                if twice.contains(column) {
                    let new = format!("{name}.{column}");
                    set.push((new.clone(), self.term_at(Term::field(column, None), at)));
                    for (name, _) in &mut query.kinds {
                        if name == column {
                            name.clone_from(&new);
                        }
                    }
                    *column = new;
                } else {
                    keep.push(column.clone());
                }
            }
            let plan = std::mem::replace(&mut query.plan, Plan::named(""));
            query.plan = plan
                .project(set, keep)
                .at(self.session.place(at), self.session.via());
        }
        true
    }

    /// `union (…), (…)`: the rows of every query. A query that neither groups
    /// nor names its columns hands on the time, the message and what its stages
    /// defined.
    pub(super) fn union(&mut self, table: Table, of: &ast::UnionStage, at: ByteSpan) -> Table {
        if of.branches().count() > MOST_QUERIES {
            return self.boxed_stage(table, "union", Why::Closed, at);
        }
        let mut queries = Vec::new();
        for branch in of.branches() {
            let below = spanned(branch.syntax());
            let stages: Vec<ast::Stage> = branch.stages().collect();
            let (made, passed) = self.pipeline(branch.expr(), &stages, false, below);
            let mut query = Query {
                name: None,
                plan: made.plan,
                kinds: Vec::new(),
                columns: Vec::new(),
            };
            match made.columns {
                Some(names) => {
                    query.kinds = kinds_of(&names, &passed);
                    query.columns = names;
                }
                None if !passed.fresh => self.of_events(&mut query, &passed, below),
                None => return self.boxed_stage(table, "union", Why::Unsupported, at),
            }
            queries.push(query);
        }
        // A column that only one of them has as a time is a number in all.
        let known = agreed(queries.iter().map(|query| &query.kinds));
        let mixed: Vec<String> = known
            .into_iter()
            .filter(|(_, kind)| kind.is_none())
            .map(|(name, _)| name)
            .collect();
        let mut columns = Vec::new();
        for query in &mut queries {
            self.untimed(query, &mixed, at);
            extend(&mut columns, &query.columns);
        }
        let known = agreed(queries.iter().map(|query| &query.kinds));
        let plans = queries.into_iter().map(|query| query.plan).collect();
        let plan = Plan::union(plans).at(self.session.place(at), self.session.via());
        self.new_table(known);
        self.scope.capped = true;
        Table {
            plan,
            columns: Some(columns),
        }
    }

    /// The columns a query of a `union` gives of events: their time, their
    /// message and what its stages defined.
    fn of_events(&mut self, query: &mut Query, passed: &Scope, at: ByteSpan) {
        let mut keep: Vec<String> = passed.defined.iter().cloned().collect();
        keep.sort();
        query.kinds = kinds_of(&keep, passed);
        query.columns.clone_from(&keep);
        let mut set = Vec::new();
        for (name, reads, kind) in [
            ("timestamp", "$time", Some(Kind::Time)),
            ("message", "message", None),
        ] {
            if passed.raw(name) {
                query.columns.push(name.to_owned());
                query.kinds.push((name.to_owned(), kind));
                let read = self.term_at(Term::field(reads, None), at);
                set.push((name.to_owned(), read));
            }
        }
        let plan = std::mem::replace(&mut query.plan, Plan::named(""));
        query.plan = plan
            .project(set, keep)
            .at(self.session.place(at), self.session.via());
    }

    /// `lookup a, b from table by key = field`: the columns of the first row of
    /// the table that matches, null where none does.
    pub(super) fn lookup(&mut self, table: Table, of: &ast::LookupStage, at: ByteSpan) -> Table {
        let mut taken = Vec::new();
        for one in of.lookup_columns() {
            // `name=column`: the typed node's two tokens are of the same
            // kinds.
            let tokens: Vec<SyntaxToken> = one
                .syntax()
                .children_with_tokens()
                .filter_map(rowan::NodeOrToken::into_token)
                .filter(|token| {
                    matches!(
                        token.kind(),
                        SyntaxKind::IDENT
                            | SyntaxKind::BACKTICK_NAME
                            | SyntaxKind::STRING
                            | SyntaxKind::RAW_STRING
                            | SyntaxKind::TRIPLE_STRING
                    )
                })
                .collect();
            let (Some(name), Some(column)) = (tokens.first(), tokens.last()) else {
                return self.boxed_stage(table, "lookup", Why::Unsupported, at);
            };
            taken.push((named(column), named(name)));
        }
        let Some(source) = of.source_name().map(|name| source_text(&name)) else {
            return self.boxed_stage(table, "lookup", Why::Unsupported, at);
        };
        let Some(keys) = lookup_keys(of) else {
            return self.boxed_stage(table, "lookup", Why::Unsupported, at);
        };
        let mut columns = Vec::new();
        for (column, ..) in &keys {
            extend(&mut columns, std::slice::from_ref(column));
        }
        for (column, _) in &taken {
            extend(&mut columns, std::slice::from_ref(column));
        }
        let mut params = Vec::new();
        let mut tests = Vec::new();
        let mut order = Order::default();
        for (index, (column, how, value)) in keys.into_iter().enumerate() {
            let param = format!("k{index}");
            let (value, kind) = self.key_value(&column, value, at);
            params.push((param.clone(), value));
            let is_string = kind == Some(Kind::Text);
            tests.push(self.key_test(&column, how, &param, is_string, at));
            if how == Match::Cidr {
                order = self.longest_prefix(&column, at);
            }
        }
        let meets = match tests.len() {
            1 => tests.pop(),
            _ => None,
        };
        let meets = match meets {
            Some(one) => one,
            None => self.pred_at(Predicate::all(tests), at),
        };
        let mut held = Vec::new();
        let mut out = Vec::new();
        for (index, (column, name)) in taken.into_iter().enumerate() {
            let hidden = format!("$lookup{index}");
            held.push((hidden.clone(), self.term_at(Term::field(&column, None), at)));
            out.push((name, self.term_at(Term::field(&hidden, None), at)));
        }
        let found = Plan::reference(&source, columns)
            .at(self.session.place(at), self.session.via())
            .filter(meets)
            .at(self.session.place(at), self.session.via())
            .keep(Limit::by(From::Engine, 1), Keys::None, order)
            .at(self.session.place(at), self.session.via())
            .project(held, Vec::new())
            .at(self.session.place(at), self.session.via());
        let names: Vec<String> = out.iter().map(|(name, _)| name.clone()).collect();
        let plan = table
            .plan
            .apply(params, found, true)
            .at(self.session.place(at), self.session.via())
            .map(out)
            .at(self.session.place(at), self.session.via());
        let columns = table.columns.map(|mut columns| {
            extend(&mut columns, &names);
            columns
        });
        for name in names {
            self.scope.kinds.remove(&name);
            self.scope.copied.remove(&name);
            self.scope.defined.insert(name);
        }
        self.scope.nulls = true;
        Table { plan, columns }
    }

    /// What a key is compared with, else the event's field of the same name, and
    /// what it is known to be.
    fn key_value(
        &mut self,
        column: &str,
        value: Option<ast::Expr>,
        at: ByteSpan,
    ) -> (Term, Option<Kind>) {
        if let Some(value) = value {
            return (self.value(&value), self.kind_of(&value));
        }
        let kind = self.held(column);
        let name = self.column_name(column);
        let read = self.term_at(Term::field(&name, None), at);
        if kind == Some(Kind::Time) {
            (self.nanoseconds(read, at), kind)
        } else {
            (read, kind)
        }
    }

    /// Whether a row of the table is one for the value, which may be known to be
    /// a text.
    fn key_test(
        &mut self,
        column: &str,
        how: Match,
        param: &str,
        is_string: bool,
        at: ByteSpan,
    ) -> Predicate {
        let held = self.term_at(Term::field(column, None), at);
        let value = self.term_at(Term::param(param), at);
        let test = match how {
            Match::Exact if is_string => {
                Predicate::test(held, Op::Eq(None), vec![value], Truth::False)
            }
            Match::Exact => {
                // A table of a CSV file holds texts.
                let why = self.session.profile.unknown("lookup-key-type");
                let [held_text, value_text] = [&held, &value].map(|of| {
                    let written = Term::call("cast", vec![of.again()]).with("to", "string");
                    self.term_at(written, at)
                });
                let [strict, loose] = [(held, value), (held_text, value_text)].map(|(a, b)| {
                    let test = Predicate::test(a, Op::Eq(None), vec![b], Truth::False);
                    self.pred_at(test.both_missing(Truth::True), at)
                });
                return self.pred_at(Predicate::open(&why, strict, loose), at);
            }
            Match::Anycase => {
                let case = self.folding(false);
                let test = Predicate::test(held, Op::Eq(Some(case)), vec![value], Truth::False);
                return self.number_as_text(test, is_string, at);
            }
            Match::Wildcard => {
                // The pattern is the table's: `%` and `_`.
                let why = self.session.profile.unknown("wildcard-key-case");
                let case = Choice::open(&why, Case::Exact, Case::Ascii);
                let op = Op::Glob(case, Wildcards::Sql);
                let test = Predicate::test(value, op, vec![held], Truth::False);
                return self.number_as_text(test, is_string, at);
            }
            Match::Cidr => Predicate::test(value, Op::Cidr, vec![held], Truth::False),
        };
        // Measured and documented: null matches null.
        let test = if how == Match::Cidr {
            test
        } else {
            test.both_missing(Truth::True)
        };
        self.pred_at(test, at)
    }

    /// A test of a key's text, where the event may have a number: whether that
    /// is matched by its digits, or by nothing, no page says. Null matches null.
    fn number_as_text(&mut self, test: Predicate, is_string: bool, at: ByteSpan) -> Predicate {
        let strict = test.both_missing(Truth::True);
        if is_string {
            return self.pred_at(strict, at);
        }
        let why = self.session.profile.unknown("lookup-key-type");
        let loose = self.pred_at(strict.again().converted(As::Str), at);
        let strict = self.pred_at(strict, at);
        self.pred_at(Predicate::open(&why, strict, loose), at)
    }

    /// The range with the longest prefix comes first.
    fn longest_prefix(&mut self, column: &str, at: ByteSpan) -> Order {
        let range = self.term_at(Term::field(column, None), at);
        let slash = self.term_at(Term::text("/"), at);
        let parts = self.term_at(Term::call("split", vec![range, slash]), at);
        let one = self.term_at(Term::constant(crate::form::Constant::Int(1)), at);
        let bits = self.term_at(Term::call("get", vec![parts, one]), at);
        let bits = Term::call("cast", vec![bits]).with("to", "int");
        let bits = self.term_at(bits, at);
        Order(vec![(bits, Choice::of(Dir::Desc), Choice::of(Place::Last))])
    }
}

/// The keys of a `lookup`: each column of the table, how it is compared, and
/// the value of the event, else its field of the same name. `None` where there
/// is no key, two ranges, or a mode that is not lowered.
fn lookup_keys(of: &ast::LookupStage) -> Option<Vec<(String, Match, Option<ast::Expr>)>> {
    let mut keys = Vec::new();
    for key in of.lookup_by().into_iter().flat_map(|by| by.lookup_keys()) {
        let column = key.column().map(|c| named(&c))?;
        let modifier = key
            .lookup_modifier_token()
            .map(|token| token.text().trim_start_matches(':').to_ascii_lowercase());
        let how = match (key.operator().map(|o| o.kind()), modifier.as_deref()) {
            (Some(SyntaxKind::EQ_ANYCASE), None) | (_, Some("anycase")) => Match::Anycase,
            (_, Some("wildcard")) => Match::Wildcard,
            (_, Some("cidr")) => Match::Cidr,
            (_, None) => Match::Exact,
            _ => return None,
        };
        keys.push((column, how, key.value().map(strip)));
    }
    let ranges = keys
        .iter()
        .filter(|(_, how, _)| *how == Match::Cidr)
        .count();
    let unnamed = keys.iter().any(|(column, ..)| column.is_empty());
    (!unnamed && !keys.is_empty() && ranges <= 1).then_some(keys)
}

/// The name of the plan a `ref` reads.
fn reference(of: &Plan) -> Option<String> {
    match &crate::form::under(of.draft(), "plan")?.kind {
        opentide_mir::Kind::Str(name) => Some(name.clone()),
        _ => None,
    }
}

/// The key columns of each query, as `on` names them: `x`, or `a.x = b.y`
/// between two queries. None where it is something else.
fn join_keys(of: &ast::JoinStage, queries: &[Query]) -> Option<Vec<Vec<String>>> {
    let mut keys: Vec<Vec<String>> = vec![Vec::new(); queries.len()];
    let Some(on) = of.on_clause() else {
        return Some(keys);
    };
    for expr in on.exprs().map(strip) {
        match &expr {
            ast::Expr::Field(field) => {
                let name = field_name(field)?;
                for (query, keys) in queries.iter().zip(&mut keys) {
                    if !query.columns.contains(&name) {
                        return None;
                    }
                    keys.push(name.clone());
                }
            }
            ast::Expr::Comparison(comparison) => {
                if queries.len() != 2
                    || !matches!(
                        comparison.operator()?.kind(),
                        SyntaxKind::EQ | SyntaxKind::EQ_EQ
                    )
                {
                    return None;
                }
                let ast::Operand::Expr(rhs) = comparison.rhs()? else {
                    return None;
                };
                let (ast::Expr::Field(a), ast::Expr::Field(b)) =
                    (strip(comparison.lhs()?), strip(rhs))
                else {
                    return None;
                };
                let (a, b) = (field_name(&a)?, field_name(&b)?);
                let (left, right) = sides(&a, &b, &queries[0], &queries[1])
                    .or_else(|| sides(&b, &a, &queries[0], &queries[1]))?;
                keys[0].push(left);
                keys[1].push(right);
            }
            _ => return None,
        }
    }
    Some(keys)
}

/// `a` as a column of the first query and `b` of the second, each with or
/// without its query's name before it.
fn sides(a: &str, b: &str, first: &Query, second: &Query) -> Option<(String, String)> {
    let column = |name: &str, query: &Query| {
        let bare = query
            .name
            .as_ref()
            .and_then(|own| name.strip_prefix(own.as_str())?.strip_prefix('.'))
            .unwrap_or(name);
        query.columns.iter().find(|column| *column == bare).cloned()
    };
    Some((column(a, first)?, column(b, second)?))
}
