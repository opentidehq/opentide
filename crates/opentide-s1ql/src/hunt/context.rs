//! What reading an expression of a hunt knows of its names, and the forms that only a
//! hunt has. A rule body is read with a context that knows nothing.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use std::collections::{BTreeSet, HashMap, HashSet};

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;

use super::{Agg, Gives, Whole, Window, Within};
use crate::ast;
use crate::catalog::Catalog;
use crate::reading::{
    Against, Form, Function, Held, Literal, Math, Over, Part, Says, Sign, What, function, part,
    spanned, strip,
};
use crate::syntax::SyntaxKind as K;

/// What a column or an expression holds. A list is what no module says of a column, and
/// decides which function a name is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Number,
    Text,
    Bool,
    Time,
    List,
}

impl Kind {
    pub(super) const fn what(self) -> Option<What> {
        match self {
            Self::Number => Some(What::Number),
            Self::Text => Some(What::Text),
            Self::Bool => Some(What::Bool),
            Self::Time => Some(What::Time),
            Self::List => None,
        }
    }
}

const fn of_what(what: What) -> Kind {
    match what {
        What::Number => Kind::Number,
        What::Text => Kind::Text,
        What::Bool => Kind::Bool,
        What::Time => Kind::Time,
    }
}

/// What the commands a pipeline has passed say of its names.
#[derive(Debug, Default)]
pub(super) struct Scope {
    /// A command made the columns: no name is a field of the event any more.
    pub fresh: bool,
    /// The names a command defined.
    pub defined: BTreeSet<String>,
    /// Those of them that a `let` only copied from a field of the event.
    pub copied: HashSet<String>,
    /// `== null` is accepted in a filter.
    pub nulls: bool,
    /// A `group`, `sort` or `limit` has passed.
    pub capped: bool,
    /// What a column that a command made is known to hold.
    pub kinds: HashMap<String, Kind>,
}

impl Scope {
    /// Whether a name is the event's own field.
    pub fn raw(&self, name: &str) -> bool {
        !self.fresh && !self.defined.contains(name)
    }

    /// The columns a command made are all there are.
    pub fn new_table(&mut self, kinds: Vec<(String, Option<Kind>)>) {
        self.fresh = true;
        self.defined.clear();
        self.copied.clear();
        self.kinds = kinds
            .into_iter()
            .filter_map(|(name, kind)| Some((name, kind?)))
            .collect();
    }

    /// A column beside the others, which is no copy.
    pub fn defines(&mut self, name: &str, kind: Option<Kind>) {
        match kind {
            Some(kind) => {
                self.kinds.insert(name.to_owned(), kind);
            }
            None => {
                self.kinds.remove(name);
            }
        }
        self.copied.remove(name);
        self.defined.insert(name.to_owned());
    }
}

/// The aggregates of the `group` whose assignments are being read.
#[derive(Debug, Default)]
pub(super) struct Collected {
    pub aggs: Vec<Agg>,
    /// Where the value of the assignment being read is, and its name: the column of an
    /// aggregate that is all of it.
    pub direct: Option<(ByteSpan, String)>,
    /// The columns of the aggregates, and whether each gives a list.
    lists: HashMap<String, bool>,
    made: usize,
}

impl Collected {
    /// The aggregates of a command whose aggregate at a place has this name.
    pub(super) fn of(at: ByteSpan, name: String) -> Self {
        Self {
            direct: Some((at, name)),
            ..Self::default()
        }
    }

    fn column(&mut self, at: ByteSpan) -> String {
        match &self.direct {
            Some((whole, name)) if *whole == at => name.clone(),
            _ => {
                self.made += 1;
                format!("$agg{}", self.made)
            }
        }
    }
}

/// What the expression being read may name.
#[derive(Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one fact of its own about where the expression stands"
)]
pub(crate) struct Cx {
    /// Whether the expression is of a hunt: a rule body has none of what follows.
    pub(crate) hunt: bool,
    /// The expression is an initial filter, which alone has the fields of a shortcut.
    pub(super) initial: bool,
    /// The expression is a condition of a filter, where `== null` waits for a table.
    pub(crate) filter: bool,
    pub(super) scope: Scope,
    /// The parameter of the function being read.
    params: Vec<String>,
    /// What the same `let` has assigned so far.
    pub(super) assigned: HashMap<String, Part>,
    /// Inside an aggregate's argument, where a quoted number stays a text.
    strict: bool,
    pub(super) group: Option<Collected>,
    /// The aggregates over the whole table of the command being read; `None` where the
    /// command takes none.
    pub(super) windows: Option<Vec<Window>>,
    /// The subqueries of the command being read.
    pub(super) within: Vec<Within>,
    /// How many pipelines this one is inside of.
    pub(super) nesting: u32,
}

/// The most parts of an assigned value that another assignment of its `let` reads.
const MOST_ASSIGNED: u32 = 12;

impl Cx {
    pub(crate) fn rule() -> Self {
        Self::default()
    }

    pub(super) fn hunt() -> Self {
        Self {
            hunt: true,
            ..Self::default()
        }
    }

    /// Whether a filter here accepts `== null`.
    pub(crate) const fn scope_nulls(&self) -> bool {
        self.scope.nulls
    }

    /// A context for a pipeline inside this one, which has none of its names.
    pub(super) fn inner(&self) -> Self {
        Self {
            nesting: self.nesting,
            ..Self::hunt()
        }
    }

    /// What a name stands for where it is written.
    pub(crate) fn name(&self, name: String, at: ByteSpan, levels: u32) -> Says {
        if !self.hunt {
            return Says::Field(name);
        }
        if self.params.contains(&name) {
            return Says::Element(name);
        }
        let read = self.column(name.clone());
        let Some(assigned) = self.assigned.get(&name) else {
            return read;
        };
        // No page says whether a `let` reads what it has just assigned.
        let parts = parts_of(assigned);
        if parts > MOST_ASSIGNED || levels.checked_sub(parts.saturating_add(2)).is_none() {
            return Says::Other(Form::Deep);
        }
        let read = Part { at, says: read };
        Says::Either(
            "same-command-name".to_owned(),
            Box::new(read),
            Box::new(assigned.clone()),
        )
    }

    /// A name as the command finds it: a field of the event, or a column.
    fn column(&self, name: String) -> Says {
        if self.scope.raw(&name) {
            if !self.strict {
                return Says::Field(name);
            }
            let held = Held {
                what: catalogued(&name).map(of_what_kind),
                own: false,
            };
            let column = if name == "timestamp" {
                "$time".to_owned()
            } else {
                name
            };
            return Says::Column(column, held);
        }
        let held = Held {
            what: self.scope.kinds.get(&name).and_then(|kind| kind.what()),
            own: !self.strict && self.scope.copied.contains(&name),
        };
        Says::Column(name, held)
    }

    /// Whether a value is a field of the event as it is, or a copy of one.
    pub(super) fn copies(&self, of: &ast::Expr) -> bool {
        let ast::Expr::Field(field) = of else {
            return false;
        };
        crate::reading::field_name(field).is_some_and(|name| {
            !self.assigned.contains_key(&name)
                && (self.scope.raw(&name) || self.scope.copied.contains(&name))
        })
    }

    /// What an expression is known to hold.
    pub(super) fn kind(&self, of: &Part) -> Option<Kind> {
        if self.is_list(of) {
            return Some(Kind::List);
        }
        kind_of(of).map(of_what)
    }

    fn is_list(&self, of: &Part) -> bool {
        match &of.says {
            Says::Column(name, _) => {
                match self.group.as_ref().and_then(|group| group.lists.get(name)) {
                    Some(list) => *list,
                    None => self.scope.kinds.get(name) == Some(&Kind::List),
                }
            }
            Says::Call(_, name, _) => gives_list(name),
            Says::Over(Over::Map | Over::Filter, ..) => true,
            Says::Either(_, a, b) => self.is_list(a) && self.is_list(b),
            _ => false,
        }
    }

    /// A call of a hunt. `on` reads what it is called on, where `method` says it is
    /// called on something.
    pub(crate) fn call(
        &mut self,
        name: String,
        at: ByteSpan,
        list: Option<ast::ArgList>,
        levels: u32,
        method: bool,
        on: impl FnOnce(u32, &mut Self) -> Option<Part>,
    ) -> Option<Says> {
        let wheres: Vec<ast::Expr> = list
            .iter()
            .flat_map(ast::ArgList::where_clauses)
            .filter_map(|clause| clause.expr())
            .collect();
        let written: Vec<ast::Expr> = list.iter().flat_map(ast::ArgList::exprs).collect();
        let count = written.len() + usize::from(method);
        let of_one_row = matches!(name.as_str(), "min" | "max") && count > 1;
        let aggregates = self.group.is_some() && !of_one_row && is_aggregate(&name);
        if !aggregates && !wheres.is_empty() {
            return Some(Says::Other(Form::Where));
        }
        let over = over(&name).filter(|_| !aggregates);
        let function = hunt_function(&name, count);
        let cost = match (over, function) {
            (Some(_), _) => 6,
            (None, Function::ListSum | Function::ListMean) => 12,
            (None, Function::ListMin | Function::ListMax) => 12,
            (None, _) => crate::reading::around(function),
        };
        let Some(levels) = levels.checked_sub(cost) else {
            return Some(Says::Other(Form::Deep));
        };
        if let Some(over) = over {
            let on = on(levels, self);
            return Some(self.over(over, on, &written, levels));
        }
        if aggregates {
            return Some(self.aggregate(name, at, method, on, &written, &wheres, levels));
        }
        let mut args: Vec<Part> = on(levels, self).into_iter().collect();
        for of in &written {
            args.push(part(of, levels, self));
        }
        if let Some(window) = self.window(&name, at, &args) {
            return Some(window);
        }
        let function = if function == Function::Len && args.first().is_some_and(|a| self.is_list(a))
        {
            Function::Size
        } else {
            function
        };
        Some(Says::Call(function, name, args))
    }

    /// `array_map(list, func(x) -> …)` and its like. A function inside another is none
    /// that SentinelOne takes.
    fn over(&mut self, over: Over, on: Option<Part>, written: &[ast::Expr], levels: u32) -> Says {
        let lambda = |of: &ast::Expr| matches!(strip(of.clone()), ast::Expr::Lambda(_));
        let (list, function) = match (on, written) {
            (Some(list), [function]) => (list, function),
            (None, [function, array]) if lambda(function) && !lambda(array) => {
                (part(array, levels, self), function)
            }
            (None, [array, function]) => (part(array, levels, self), function),
            _ => return Says::Other(Form::Lambda),
        };
        let Some((parameter, body)) = parameter_of(function) else {
            return Says::Other(Form::Lambda);
        };
        if !self.params.is_empty() {
            return Says::Other(Form::Lambda);
        }
        self.params.push(parameter.clone());
        let body = part(&body, levels, self);
        self.params.pop();
        Says::Over(over, Box::new(list), parameter, Box::new(body))
    }

    /// An aggregate in a `group`: the column that holds what it gives. What it is not
    /// given as it takes it is a call that SentinelOne answers.
    #[expect(clippy::too_many_arguments, reason = "the parts of one call")]
    fn aggregate(
        &mut self,
        name: String,
        at: ByteSpan,
        method: bool,
        on: impl FnOnce(u32, &mut Self) -> Option<Part>,
        written: &[ast::Expr],
        wheres: &[ast::Expr],
        levels: u32,
    ) -> Says {
        let Some(mut group) = self.group.take() else {
            return Says::Other(Form::Broken);
        };
        let strict = std::mem::replace(&mut self.strict, true);
        let mut args: Vec<Part> = on(levels, self).into_iter().collect();
        for of in written {
            args.push(part(of, levels, self));
        }
        let mut when: Vec<Part> = wheres.iter().map(|of| part(of, levels, self)).collect();
        self.strict = strict;
        let gives = if method { None } else { gives(&name, &args) };
        let Some(gives) = gives else {
            self.group = Some(group);
            return Says::Call(function(&name), name, args);
        };
        if name == "count" {
            when.splice(0..0, args.first().cloned());
        }
        let kind = self.aggregate_kind(&name, &args);
        let column = group.column(at);
        group.lists.insert(column.clone(), kind == Some(Kind::List));
        group.aggs.push(Agg {
            at,
            column: column.clone(),
            gives,
            when,
        });
        self.group = Some(group);
        let held = Held {
            what: kind.and_then(Kind::what),
            own: false,
        };
        Says::Column(column, held)
    }

    /// What an aggregate gives: one that picks a value gives what it picks.
    fn aggregate_kind(&self, name: &str, args: &[Part]) -> Option<Kind> {
        match name {
            "min" | "max" | "any" | "first" | "last" | "newest" | "oldest" | "min_by"
            | "max_by" => args.first().and_then(|of| self.kind(of)),
            "any_true" | "all_true" => Some(Kind::Bool),
            "array_agg" | "array_agg_distinct" => Some(Kind::List),
            _ => Some(Kind::Number),
        }
    }

    /// `running_sum(x)`, `overall_count()`, `percent_of_total(x)` and their like: a
    /// column of the whole table. `None` where the command takes none.
    fn window(&mut self, name: &str, at: ByteSpan, args: &[Part]) -> Option<Says> {
        let windows = self.windows.as_mut()?;
        let (gives, so_far) = match (name, args.len()) {
            ("running_count", 0) => (Whole::Count, true),
            ("overall_count", 0) => (Whole::Count, false),
            ("running_sum", 1) => (Whole::Sum, true),
            ("overall_sum", 1) => (Whole::Sum, false),
            ("overall_min", 1) => (Whole::Min, false),
            ("overall_max", 1) => (Whole::Max, false),
            ("overall_avg" | "overall_mean" | "overall_average", 1) => (Whole::Mean, false),
            ("percent_of_total" | "running_percent", 1) => {
                let value = args.first()?;
                let part_of = if name == "running_percent" {
                    Part {
                        at,
                        says: column_of(windows, Whole::Sum, Some(value.clone()), true),
                    }
                } else {
                    value.clone()
                };
                let whole = Part {
                    at,
                    says: column_of(windows, Whole::Sum, Some(value.clone()), false),
                };
                return Some(Says::Call(
                    Function::Percent,
                    name.to_owned(),
                    vec![part_of, whole],
                ));
            }
            _ => return None,
        };
        Some(column_of(windows, gives, args.first().cloned(), so_far))
    }

    /// `x.expand()` and `expand(x)` in a `let`: the array, where the value is one.
    pub(super) fn array_of(&mut self, of: &ast::Expr, levels: u32) -> Option<Part> {
        let ast::Expr::Call(call) = of else {
            return None;
        };
        let token = call.name()?;
        let written = token.text();
        let args: Vec<ast::Expr> = call.arg_list().iter().flat_map(|l| l.exprs()).collect();
        let expands = |name: &str| {
            let name = name.to_ascii_lowercase();
            name == "expand" || name == "array_expand"
        };
        if let Some(receiver) = call.receiver() {
            return (expands(written.trim_start_matches('.')) && args.is_empty())
                .then(|| part(&ast::Expr::Call(receiver), levels, self));
        }
        if let Some((field, function)) = written.rsplit_once('.')
            && expands(function)
            && args.is_empty()
        {
            let from = usize::from(token.text_range().start());
            let at = ByteSpan::new(from, from + field.len());
            let says = self.name(crate::reading::unescape(field), at, levels);
            return Some(Part { at, says });
        }
        match args.as_slice() {
            [array] if expands(written) => Some(part(array, levels, self)),
            _ => None,
        }
    }

    /// `x == null` where SentinelOne accepts it: `x` is not there.
    pub(crate) fn absent(at: ByteSpan, left: Part, null: Part) -> Says {
        let missing = |of: Part| {
            let present = Says::Compare(
                Box::new(of),
                Sign::Ne,
                Against::Part(Box::new(null.clone())),
            );
            Says::Not(Box::new(Part { at, says: present }))
        };
        match left.says {
            // Of several fields, each is asked by itself.
            Says::Each(all, fields) => {
                let tests = fields
                    .into_iter()
                    .map(|field| {
                        if field.says == Says::Shortcut {
                            field
                        } else {
                            let says = missing(field);
                            Part { at, says }
                        }
                    })
                    .collect();
                if all {
                    Says::All(tests)
                } else {
                    Says::Any(tests)
                }
            }
            says => missing(Part { at: left.at, says }),
        }
    }

    /// `#hash` compared with something in an initial filter: the fields SentinelOne
    /// documents of that kind, and whatever else it searches. `None` where it stays a
    /// shortcut.
    pub(crate) fn shortcut(
        &self,
        of: &ast::ShortcutField,
        values: Option<usize>,
        levels: u32,
    ) -> Option<Part> {
        if !self.initial {
            return None;
        }
        let token = of.shortcut_token()?;
        let written = token.text().trim_start_matches('#').to_ascii_lowercase();
        let fields = shortcut_fields(&written);
        // What is not a value or a field is written for one field alone.
        let cheap = match values {
            Some(values) => fields.len().saturating_mul(values.max(1)) <= 10_000,
            None => fields.len() <= 1,
        };
        if fields.is_empty() || !cheap {
            return None;
        }
        let at = spanned(of.syntax());
        let mut parts: Vec<Part> = Vec::with_capacity(fields.len() + 1);
        for field in fields {
            let says = self.name(field.to_owned(), at, levels);
            parts.push(Part { at, says });
        }
        parts.push(Part {
            at,
            says: Says::Shortcut,
        });
        Some(Part {
            at,
            says: Says::Each(false, parts),
        })
    }

    /// The side of an `in` that is a field, or several: a quoted number is converted for
    /// them inside an aggregate too.
    pub(crate) fn listed(&mut self, of: &ast::Expr, levels: u32) -> Part {
        let strict = self.strict;
        if matches!(
            strip(of.clone()),
            ast::Expr::Field(_) | ast::Expr::FieldSet(_)
        ) {
            self.strict = false;
        }
        let made = part(of, levels, self);
        self.strict = strict;
        made
    }

    /// `field in (query | …)`: what the query finds, where the field is the event's and
    /// the query gives a column of its name.
    pub(crate) fn member(&mut self, left: &Part, query: &ast::Subquery, levels: u32) -> Part {
        let at = spanned(query.syntax());
        let other = Part {
            at,
            says: Says::Other(Form::Subquery),
        };
        let name = match &left.says {
            Says::Field(name) => name,
            Says::Column(name, held) if held.own => name,
            _ => return other,
        };
        if self.scope.capped {
            return other;
        }
        let stages: Vec<ast::Stage> = query.stages().collect();
        let mut inner = self.inner();
        let made = super::read::pipeline(&mut inner, query.expr(), &stages, at, levels);
        if !made.columns.is_some_and(|columns| columns.contains(name)) {
            return other;
        }
        let n = self.within.len();
        self.within.push(Within {
            hunt: made.hunt,
            column: name.clone(),
        });
        Part {
            at,
            says: Says::Found(n),
        }
    }
}

/// The column of an aggregate over the table that is put with the others.
fn column_of(windows: &mut Vec<Window>, gives: Whole, of: Option<Part>, so_far: bool) -> Says {
    let column = format!("$table{}", windows.len());
    windows.push(Window {
        column: column.clone(),
        gives,
        of,
        so_far,
    });
    let held = Held {
        what: matches!(gives, Whole::Count).then_some(What::Number),
        own: false,
    };
    Says::Column(column, held)
}

/// The parameter and the body of a function of one element.
fn parameter_of(of: &ast::Expr) -> Option<(String, ast::Expr)> {
    let ast::Expr::Lambda(lambda) = strip(of.clone()) else {
        return None;
    };
    let mut parameters = lambda
        .syntax()
        .children_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|token| token.kind() == K::IDENT && !token.text().eq_ignore_ascii_case("func"));
    let parameter = parameters.next()?.text().to_owned();
    if parameters.next().is_some() {
        return None;
    }
    Some((parameter, lambda.body()?))
}

/// What is asked of each element, where the name is such a function.
fn over(name: &str) -> Option<Over> {
    Some(match name.strip_prefix("array_").unwrap_or(name) {
        "map" => Over::Map,
        "filter" => Over::Filter,
        "match_any" => Over::Any,
        "match_all" => Over::All,
        _ => return None,
    })
}

/// The function a name is in a hunt, given so many arguments: a hunt has arrays and the
/// edges of its time range. `len` of a list is told by what it is given.
fn hunt_function(name: &str, count: usize) -> Function {
    match name {
        "querystart" => Function::Start,
        "queryend" => Function::End,
        "queryspan" => Function::Span,
        "array" => Function::List,
        "array_from_json" => Function::FromJson,
        "array_to_json" => Function::ToJson,
        "extract_matches" | "array_extract_matches" => Function::Matches(false),
        "extract_matches_matchcase" | "array_extract_matches_matchcase" => Function::Matches(true),
        "split" | "array_split" => Function::Split(false),
        "split_matchcase" | "array_split_matchcase" => Function::Split(true),
        "array_len" => Function::Size,
        "distinct" | "array_distinct" => Function::Distinct,
        "sort" | "array_sort" => Function::Sorted,
        "sum" | "array_sum" => Function::ListSum,
        "mean" | "array_mean" => Function::ListMean,
        // `min(a, b)` is of one row.
        "min" if count == 1 => Function::ListMin,
        "max" if count == 1 => Function::ListMax,
        "array_min" => Function::ListMin,
        "array_max" => Function::ListMax,
        "get" | "array_get" => Function::Get,
        "contains" | "array_contains" => Function::Has,
        "concat" | "array_concat" => Function::Concat,
        "intersect" | "array_intersect" => Function::Intersect,
        "to_string" | "array_to_string" => Function::Join,
        "slice" | "array_slice" => Function::Slice,
        _ => function(name),
    }
}

/// Whether a name is that of a function that gives a list.
fn gives_list(name: &str) -> bool {
    let name = match name.strip_prefix("array_") {
        Some(of) if !of.starts_with("agg") && !of.starts_with("from") => of,
        _ => name,
    };
    matches!(
        name,
        "array"
            | "array_from_json"
            | "array_agg"
            | "array_agg_distinct"
            | "split"
            | "split_matchcase"
            | "extract_matches"
            | "extract_matches_matchcase"
            | "distinct"
            | "filter"
            | "map"
            | "concat"
            | "intersect"
            | "slice"
            | "sort"
            | "sort_desc"
            | "set"
            | "zip"
    )
}

/// The aggregates of a `group`.
pub(super) fn is_aggregate(name: &str) -> bool {
    matches!(
        name,
        "count"
            | "sum"
            | "avg"
            | "mean"
            | "average"
            | "min"
            | "max"
            | "median"
            | "p10"
            | "p50"
            | "p90"
            | "p95"
            | "p99"
            | "p999"
            | "pct"
            | "stddev"
            | "estimate_distinct"
            | "array_agg"
            | "array_agg_distinct"
            | "any"
            | "any_true"
            | "all_true"
            | "first"
            | "last"
            | "newest"
            | "oldest"
            | "min_by"
            | "max_by"
            | "hacklist"
    )
}

/// What an aggregate gives of these arguments; `None` for one that is not given what it
/// takes.
fn gives(name: &str, args: &[Part]) -> Option<Gives> {
    let digits = |of: &Part| match &of.says {
        Says::Literal(Literal::Number(digits)) => Some(digits.clone()),
        _ => None,
    };
    let most = |of: Option<&Part>| match of {
        None => Some(None),
        Some(of) => digits(of)?.parse::<u32>().ok().filter(|n| *n > 0).map(Some),
    };
    let percentile = |p: &str, of: &Part| Gives::Percentile(of.clone(), p.to_owned());
    Some(match (name, args) {
        ("count", [] | [_]) => Gives::Count,
        ("sum", [of]) => Gives::Sum(of.clone()),
        ("avg" | "mean" | "average", [of]) => Gives::Mean(of.clone()),
        ("min", [of]) => Gives::Min(of.clone()),
        ("max", [of]) => Gives::Max(of.clone()),
        ("pct", [p, of]) => {
            let p = digits(p)?;
            let value: f64 = p.parse().ok()?;
            if !(0.0..=100.0).contains(&value) {
                return None;
            }
            percentile(&p, of)
        }
        ("median" | "p50", [of]) => percentile("50", of),
        ("p10", [of]) => percentile("10", of),
        ("p90", [of]) => percentile("90", of),
        ("p95", [of]) => percentile("95", of),
        ("p99", [of]) => percentile("99", of),
        ("p999", [of]) => percentile("99.9", of),
        ("stddev", [of]) => Gives::Deviation(of.clone()),
        ("estimate_distinct", [of]) => Gives::Distinct(of.clone()),
        ("array_agg", [of] | [of, _]) => Gives::List(of.clone(), most(args.get(1))?),
        ("array_agg_distinct", [of] | [of, _]) => Gives::Set(of.clone(), most(args.get(1))?),
        ("any", [of]) => Gives::Any(of.clone()),
        ("any_true", [of]) => Gives::AnyTrue(of.clone()),
        ("all_true", [of]) => Gives::AllTrue(of.clone()),
        ("first", [of]) => Gives::First(of.clone()),
        ("last", [of]) => Gives::Last(of.clone()),
        ("oldest", [of]) => Gives::Oldest(of.clone()),
        ("newest", [of]) => Gives::Newest(of.clone()),
        ("min_by", [of, by]) => Gives::MinBy(of.clone(), by.clone()),
        ("max_by", [of, by]) => Gives::MaxBy(of.clone(), by.clone()),
        _ => return None,
    })
}

/// What a published field holds.
fn catalogued(name: &str) -> Option<Kind> {
    match Catalog::cached().field(name)?.ty.as_str() {
        "number" => Some(Kind::Number),
        "string" => Some(Kind::Text),
        "boolean" => Some(Kind::Bool),
        "timestamp" if name == "timestamp" => Some(Kind::Time),
        _ => None,
    }
}

/// The kinds a field has are all ones a module says.
const fn of_what_kind(kind: Kind) -> What {
    match kind {
        Kind::Text => What::Text,
        Kind::Bool => What::Bool,
        Kind::Time => What::Time,
        Kind::Number | Kind::List => What::Number,
    }
}

/// What an expression is known to give, as the lowering's `meaning::kind_of` defines it.
fn kind_of(of: &Part) -> Option<What> {
    let plain = |what: Option<What>| match what {
        Some(What::Time) => Some(What::Number),
        other => other,
    };
    let either = |a: &Part, b: &Part| {
        let (a, b) = (plain(kind_of(a)), plain(kind_of(b)));
        if a == b { a } else { None }
    };
    match &of.says {
        Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_) => Some(What::Bool),
        Says::Any(parts) => parts
            .iter()
            .all(|part| kind_of(part) == Some(What::Bool))
            .then_some(What::Bool),
        Says::Minus(_) => Some(What::Number),
        Says::Math(a, Math::Plus, b) => {
            let (a, b) = (kind_of(a), kind_of(b));
            if a == Some(What::Text) || b == Some(What::Text) {
                Some(What::Text)
            } else {
                let number = Some(What::Number);
                (plain(a) == number && plain(b) == number).then_some(What::Number)
            }
        }
        Says::Math(..) => Some(What::Number),
        Says::Choose(_, a, b) | Says::Either(_, a, b) => either(a, b),
        Says::Call(f, _, args) => kind_of_call(*f, args),
        Says::Field(name) => catalogued(name).and_then(Kind::what),
        Says::Column(_, held) => held.what,
        Says::Over(Over::Any | Over::All, ..) => Some(What::Bool),
        Says::Literal(Literal::Text(_)) => Some(What::Text),
        Says::Literal(Literal::Number(_)) => Some(What::Number),
        Says::Literal(Literal::Bool(_)) => Some(What::Bool),
        _ => None,
    }
}

fn kind_of_call(f: Function, args: &[Part]) -> Option<What> {
    use Function as F;
    match f {
        F::Abs | F::Ceiling | F::Floor | F::Sqrt | F::Exp | F::Ln | F::Log | F::Pow => {
            Some(What::Number)
        }
        F::Len | F::Number | F::Start | F::End | F::Span | F::Percent | F::Size => {
            Some(What::Number)
        }
        F::ListSum | F::ListMean | F::ListMin | F::ListMax => Some(What::Number),
        F::Lower | F::Upper | F::Trim | F::TrimStart | F::TrimEnd => Some(What::Text),
        F::Substr | F::Replace | F::Join | F::ToJson | F::Text => Some(What::Text),
        F::Bool | F::IsEmpty | F::IsBlank | F::IsIp | F::IsIpv4 | F::IsIpv6 => Some(What::Bool),
        F::InSubnet | F::IsRfc1918 | F::IsRfc4193 | F::Has => Some(What::Bool),
        F::Min | F::Max => match args {
            [a, b] => {
                let plain = |what: Option<What>| match what {
                    Some(What::Time) => Some(What::Number),
                    other => other,
                };
                let (a, b) = (plain(kind_of(a)), plain(kind_of(b)));
                if a == b { a } else { None }
            }
            _ => None,
        },
        F::Bucket => bucketed(args).then_some(What::Time),
        _ => None,
    }
}

/// Whether a `timebucket` has a width that is read, of a time where it names one.
fn bucketed(args: &[Part]) -> bool {
    let unit = match args {
        [unit] => unit,
        [time, unit] if kind_of(time) == Some(What::Time) => unit,
        _ => return false,
    };
    match &unit.says {
        Says::Literal(Literal::Text(unit)) => is_width(unit),
        _ => false,
    }
}

/// Whether a text names a length of `timebucket`: `1h`, `5 minutes`.
fn is_width(unit: &str) -> bool {
    let unit = unit.trim();
    let word = unit.trim_start_matches(|c: char| c.is_ascii_digit());
    let digits = unit.len() - word.len();
    let number: Option<i64> = if digits == 0 {
        Some(1)
    } else {
        unit.get(..digits).and_then(|of| of.parse().ok())
    };
    let seconds: i64 = match word.trim() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hrs" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        _ => return false,
    };
    number
        .and_then(|n| n.checked_mul(seconds))
        .and_then(|n| n.checked_mul(1_000_000_000))
        .is_some_and(|length| length > 0)
}

/// The catalogued fields a shortcut searches, by how their names end.
fn endings(shortcut: &str) -> &'static [&'static str] {
    match shortcut {
        "cmdline" => &[".cmdline"],
        "filepath" => &[".file.path", ".image.path", "module.path"],
        "hash" => &[".md5", ".sha1", ".sha256"],
        "ip" => &[".ip.address"],
        "md5" => &[".md5"],
        "name" => &["process.name", "parent.name"],
        "sha1" => &[".sha1"],
        "sha256" => &[".sha256"],
        "storylineid" => &[".storyline.id"],
        "uid" => &[".uid"],
        "username" => &["process.user", "parent.user"],
        _ => &[],
    }
}

fn shortcut_fields(name: &str) -> Vec<&'static str> {
    Catalog::cached()
        .fields
        .iter()
        .map(|field| field.name.as_str())
        .filter(|field| {
            if name == "dns" {
                field.starts_with("event.dns.")
            } else {
                endings(name).iter().any(|end| field.ends_with(end))
            }
        })
        .collect()
}

/// How many parts a part is made of, itself one.
fn parts_of(of: &Part) -> u32 {
    let mut count: u32 = 0;
    let mut open = vec![of];
    while let Some(next) = open.pop() {
        count = count.saturating_add(1);
        match &next.says {
            Says::All(of) | Says::Any(of) | Says::Each(_, of) | Says::Call(_, _, of) => {
                open.extend(of);
            }
            Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => open.push(of),
            Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => {
                open.extend([&**a, &**b]);
            }
            Says::Choose(a, b, c) => open.extend([&**a, &**b, &**c]),
            Says::Compare(of, _, Against::Part(with)) => open.extend([&**of, &**with]),
            Says::Compare(of, _, Against::List(values)) => {
                count = count.saturating_add(u32::try_from(values.len()).unwrap_or(u32::MAX));
                open.push(of);
            }
            _ => {}
        }
    }
    count
}
