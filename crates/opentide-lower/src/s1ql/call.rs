//! Calls of the functions of one row. A function that is one expression is a
//! row of `data/catalogs/s1ql/mir/functions.toml`; what a row cannot write is
//! here.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_s1ql::{ast, catalog::Catalog};

use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Duration, Op, Predicate, Term, Why, int,
};
use crate::profile::{Given, Lowers};
use crate::words::Truth;

use super::expr::{DEEPEST_EXPR, Kind, Lower, MOST_COPIED, field_name, size, strip};
use super::literal::{Lit, literal, unescape};

/// A call as written: the function and what it is called on.
pub(super) struct Called {
    /// The function's name, in lower case.
    pub name: String,
    /// What the name is written after, where it is a method.
    pub on: Option<Receiver>,
    pub args: Vec<ast::Expr>,
    /// The conditions of its `where` clauses.
    pub wheres: Vec<ast::Expr>,
}

/// What a method is called on.
pub(super) enum Receiver {
    /// A call before it: `substr(x, 1).len()`.
    Call(ast::Call),
    /// A field before the dot: `src.process.cmdline.len()`.
    Field(String),
    /// An expression: `(a + b).len()`.
    Expr(ast::Expr),
}

pub(super) fn called(of: &ast::Call) -> Called {
    let written = of
        .name()
        .map(|name| name.text().to_owned())
        .unwrap_or_default();
    let list = of.arg_list();
    let wheres = list.as_ref().map(wheres_of).unwrap_or_default();
    let args = list.map(|list| list.exprs().collect()).unwrap_or_default();
    if let Some(receiver) = of.receiver() {
        return Called {
            name: written.trim_start_matches('.').to_ascii_lowercase(),
            on: Some(Receiver::Call(receiver)),
            args,
            wheres,
        };
    }
    if let Some((field, function)) = written.rsplit_once('.')
        && Catalog::cached().functions_named(function).next().is_some()
    {
        return Called {
            name: function.to_ascii_lowercase(),
            on: Some(Receiver::Field(unescape(field))),
            args,
            wheres,
        };
    }
    Called {
        name: written.to_ascii_lowercase(),
        on: None,
        args,
        wheres,
    }
}

fn wheres_of(list: &ast::ArgList) -> Vec<ast::Expr> {
    list.where_clauses()
        .filter_map(|clause| clause.expr())
        .collect()
}

/// The length a unit of `timebucket` names, in nanoseconds: `1h`, `5 minutes`.
pub(super) fn width(unit: &str) -> Option<Duration> {
    let unit = unit.trim();
    let digits = unit.len() - unit.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let (number, word) = unit.split_at(digits);
    let number: i64 = if number.is_empty() {
        1
    } else {
        number.parse().ok()?
    };
    let seconds: i64 = match word.trim() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hrs" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        _ => return None,
    };
    let length = number.checked_mul(seconds)?.checked_mul(1_000_000_000)?;
    (length > 0).then_some(Duration(length))
}

/// The aggregates over the whole table that a stage's expressions read, each
/// under a column of the module's own.
#[derive(Default)]
pub(super) struct Windows {
    /// Those over every row.
    pub all: Vec<Aggregate>,
    /// Those up to each row.
    pub so_far: Vec<Aggregate>,
}

impl Windows {
    fn next(&self) -> String {
        format!("$table{}", self.all.len() + self.so_far.len())
    }

    fn overall(&mut self, of: Agg) -> Term {
        let name = self.next();
        self.all.push(summed(&name, of));
        Term::field(&name, None)
    }

    fn running(&mut self, of: Agg) -> Term {
        let name = self.next();
        self.so_far.push(summed(&name, of));
        Term::field(&name, None)
    }
}

/// A replacement as the module writes it: `$1` is a group in both, and `\$` is
/// a dollar sign. `None` for another `$` or backslash, which no page explains.
fn replacement(of: &str) -> Option<String> {
    let mut out = String::with_capacity(of.len());
    let mut chars = of.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' if chars.next_if_eq(&'$').is_some() => out.push_str("$$"),
            '\\' => return None,
            '$' => {
                out.push('$');
                out.push(chars.next_if(char::is_ascii_digit)?);
                // Whether `$10` is the tenth group or the first and a 0.
                if chars.peek().is_some_and(char::is_ascii_digit) {
                    return None;
                }
            }
            _ => out.push(c),
        }
    }
    Some(out)
}

/// An aggregate, a sum of no values being 0.
pub(super) fn summed(name: &str, of: Agg) -> Aggregate {
    let sum = matches!(of, Agg::Sum(_));
    let made = Aggregate::new(name, of);
    if sum {
        made.with("empty", int(0))
    } else {
        made
    }
}

/// What a function of this name gives, where the name says it.
fn kind_named(name: &str) -> Option<Kind> {
    let name = name.strip_prefix("array_").map_or(name, |of| {
        if of.starts_with("agg") || of.starts_with("from") {
            name
        } else {
            of
        }
    });
    match name {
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
        | "zip" => Some(Kind::List),
        "len" | "number" | "count" | "sum" | "avg" | "mean" | "average" | "median" | "pct"
        | "p10" | "p50" | "p90" | "p95" | "p99" | "p999" | "stddev" | "estimate_distinct"
        | "running_count" | "overall_count" | "querystart" | "queryend" | "queryspan" => {
            Some(Kind::Number)
        }
        "any_true" | "all_true" => Some(Kind::Bool),
        "lower" | "upper" | "trim" | "ltrim" | "rtrim" | "substr" | "replace" | "string"
        | "to_string" | "array_to_json" | "format" => Some(Kind::Text),
        _ => None,
    }
}

pub(super) fn kind_of_method(of: &ast::MethodCall) -> Option<Kind> {
    of.arg_list()?;
    let name = of.name()?;
    kind_named(&name.text().trim_start_matches('.').to_ascii_lowercase())
}

/// The first argument of a call that gives one of the values it reads.
pub(super) fn picked(call: &Called) -> Option<&ast::Expr> {
    let picks = matches!(
        call.name.as_str(),
        "min" | "max" | "any" | "first" | "last" | "newest" | "oldest" | "min_by" | "max_by"
    );
    // `min(a, b)` is of one row.
    let two = usize::from(call.name.ends_with("_by"));
    (picks && call.on.is_none() && call.args.len() == 1 + two)
        .then(|| call.args.first())
        .flatten()
}

impl Lower<'_> {
    /// What a call is known to give.
    pub fn kind_of_called(&self, of: &ast::Call, levels: u32) -> Option<Kind> {
        let call = called(of);
        if self.bucketed(&call, levels).is_some() {
            return Some(Kind::Time);
        }
        if self.grouping.is_some()
            && let Some(of) = picked(&call)
        {
            return self.kind_within(of, levels);
        }
        kind_named(&call.name)
    }

    /// The width of a `timebucket` of a time.
    fn bucketed(&self, call: &Called, levels: u32) -> Option<Duration> {
        if call.name != "timebucket" || call.on.is_some() {
            return None;
        }
        let time = match call.args.as_slice() {
            [_] => self.held("timestamp"),
            [time, _] => self.kind_within(time, levels),
            _ => return None,
        };
        // Only a time is known to be one.
        if time != Some(Kind::Time) {
            return None;
        }
        width(&Self::written_text(call, call.args.len() - 1)?)
    }

    /// A call as a condition: a test row's test, else the truth of its value.
    pub fn call_pred(&mut self, of: &ast::Call, at: ByteSpan) -> Predicate {
        let call = called(of);
        if call.on.is_none() && call.name == "bool" && call.args.len() == 1 {
            return self.boolean(&call.args[0], at);
        }
        if self.stray_where(&call) {
            return self.box_pred(&call.name, Why::Unsupported, at);
        }
        if let Some(test) = self.test_row(&call, at) {
            return test;
        }
        let value = self.call_of(&call, at);
        self.truthy(value, at)
    }

    pub fn call_value(&mut self, of: &ast::Call, at: ByteSpan) -> Term {
        let call = called(of);
        if self.stray_where(&call) {
            return self.box_term(&call.name, Why::Unsupported, at);
        }
        if let Some(test) = self.test_row(&call, at) {
            return self.term_at(Term::bool(test), at);
        }
        self.call_of(&call, at)
    }

    /// Whether a call has a `where` and is no aggregate of a group, which is
    /// all that reads one.
    fn stray_where(&self, call: &Called) -> bool {
        let groups = self.search
            && self.grouping.is_some()
            && self.session.profile.row("aggregate", &call.name).is_some();
        !call.wheres.is_empty() && !groups
    }

    /// `receiver.name(…)`, or without arguments a path into the value.
    pub fn method_value(&mut self, of: &ast::MethodCall, at: ByteSpan) -> Term {
        let (Some(receiver), Some(name)) = (of.receiver(), of.name()) else {
            return self.box_term("method", Why::Unsupported, at);
        };
        let written = name.text().trim_start_matches('.').to_owned();
        if written.is_empty() || written.ends_with('.') {
            return self.box_term("method", Why::Unsupported, at);
        }
        let Some(list) = of.arg_list() else {
            let mut value = self.value(&receiver);
            if written.split('.').count() > super::expr::MOST_COPIED {
                return self.box_term(&written, Why::Unsupported, at);
            }
            for key in written.split('.') {
                let key = self.term_at(Term::text(&unescape(key)), at);
                value = self.term_at(Term::call("get", vec![value, key]), at);
            }
            return value;
        };
        // `tags[*].name.len()`: the path before the method is the field's.
        let (function, on) = match written.rsplit_once('.') {
            None => (written.clone(), Receiver::Expr(receiver)),
            Some((path, function)) => {
                let field = match strip(receiver) {
                    ast::Expr::Field(field) => field_name(&field),
                    _ => None,
                };
                let Some(field) = field else {
                    return self.box_term(&written, Why::Unsupported, at);
                };
                let path = format!("{field}.{}", unescape(path));
                (function.to_owned(), Receiver::Field(path))
            }
        };
        let call = Called {
            name: function.to_ascii_lowercase(),
            on: Some(on),
            wheres: wheres_of(&list),
            args: list.exprs().collect(),
        };
        if self.stray_where(&call) {
            return self.box_term(&call.name, Why::Unsupported, at);
        }
        if let Some(test) = self.test_row(&call, at) {
            return self.term_at(Term::bool(test), at);
        }
        self.call_of(&call, at)
    }

    /// The test of a call whose row is one.
    fn test_row(&mut self, call: &Called, at: ByteSpan) -> Option<Predicate> {
        let profile = self.session.profile;
        let row = profile.row("scalar", &call.name)?;
        if !matches!(row.lowers, Lowers::Test(_)) {
            return None;
        }
        let given = self.given(call, at);
        Some(match row.fill(&given) {
            Some(filled) => self.pred_at(Predicate::from_json(filled), at),
            None => self.box_pred(&call.name, Why::Unsupported, at),
        })
    }

    /// The arguments of a call, the receiver first.
    pub(super) fn arguments(&mut self, call: &Called, at: ByteSpan) -> Vec<Term> {
        let mut all = Vec::new();
        match &call.on {
            Some(Receiver::Call(receiver)) => {
                all.push(self.value(&ast::Expr::Call(receiver.clone())));
            }
            Some(Receiver::Field(name)) => {
                let column = self.column_name(name);
                let mut read = self.term_at(Term::field(&column, None), at);
                if self.held(name) == Some(Kind::Time) {
                    read = self.nanoseconds(read, at);
                }
                all.push(read);
            }
            Some(Receiver::Expr(expr)) => all.push(self.value(expr)),
            None => {}
        }
        for arg in &call.args {
            all.push(self.value(arg));
        }
        all
    }

    fn given(&mut self, call: &Called, at: ByteSpan) -> Vec<Given> {
        self.arguments(call, at)
            .into_iter()
            .map(|term| Given { term, test: None })
            .collect()
    }

    /// The value of a call that is no test.
    fn call_of(&mut self, call: &Called, at: ByteSpan) -> Term {
        let profile = self.session.profile;
        let count = call.args.len() + usize::from(call.on.is_some());
        if self.search {
            // `min(a, b)` in a `group` is of one row; `min(a)` is of the group.
            let of_one_row = matches!(call.name.as_str(), "min" | "max") && count > 1;
            if self.grouping.is_some()
                && !of_one_row
                && profile.row("aggregate", &call.name).is_some()
            {
                return self.aggregate(call, at);
            }
            if profile.row("window", &call.name).is_some() {
                return self.window_call(call, at);
            }
            if let Some(name) = self.array_name(call) {
                return self.array_call(&name, call, at);
            }
        }
        let Some(row) = profile.row("scalar", &call.name) else {
            let args = self.arguments(call, at);
            let args = args.into_iter().map(Argument::Of).collect();
            let why = if Catalog::cached()
                .functions_named(&call.name)
                .next()
                .is_some()
            {
                Why::Closed
            } else {
                Why::Unresolved
            };
            let made = Term::boxed(Boxed::new(&call.name, why, args));
            return self.term_at(made, at);
        };
        match &row.lowers {
            Lowers::Term(_) => {
                let given = self.given(call, at);
                match row.fill(&given) {
                    Some(filled) => self.term_at(Term::from_json(filled), at),
                    None => self.box_term(&call.name, Why::Unsupported, at),
                }
            }
            Lowers::Box(signature) => {
                let args = self.arguments(call, at);
                let args = args.into_iter().map(Argument::Of).collect();
                let made = Term::boxed(signature.of(&call.name, args));
                self.term_at(made, at)
            }
            Lowers::Code(_) => self.coded(call, at),
            Lowers::Test(_) | Lowers::Nothing(_) => self.box_term(&call.name, Why::Unsupported, at),
        }
    }

    /// The functions that are of the whole table, and those of the run's window.
    fn window_call(&mut self, call: &Called, at: ByteSpan) -> Term {
        let name = call.name.as_str();
        let count = call.args.len() + usize::from(call.on.is_some());
        let made = match (name, count) {
            ("querystart" | "queryend" | "queryspan", 0 | 1) => {
                let unit = match count {
                    0 => Some(Duration(1)),
                    _ => Self::written_text(call, 0).and_then(|unit| width(&unit)),
                };
                unit.map(|unit| {
                    let of = match name {
                        "querystart" => Term::edge(true),
                        "queryend" => Term::edge(false),
                        _ => Term::call("subtract", vec![Term::edge(false), Term::edge(true)]),
                    };
                    Term::call("cast", vec![of])
                        .with("to", "int")
                        .with("unit", unit)
                })
            }
            _ => self.table_aggregate(call, count, at),
        };
        match made {
            Some(made) => self.term_at(made, at),
            None => self.box_term(name, Why::Unsupported, at),
        }
    }

    /// `running_sum(x)`, `overall_count()`, `percent_of_total(x)` and their
    /// like: an aggregate of a `window`, which the stage puts below itself.
    fn table_aggregate(&mut self, call: &Called, count: usize, at: ByteSpan) -> Option<Term> {
        self.windows.as_ref()?;
        let value = match (call.name.as_str(), count) {
            ("running_count" | "overall_count", 0) => None,
            (
                "running_sum" | "running_percent" | "overall_sum" | "overall_min" | "overall_max"
                | "overall_avg" | "overall_mean" | "overall_average" | "percent_of_total",
                1,
            ) => Some(self.one(call, at)?),
            _ => return None,
        };
        if value
            .as_ref()
            .is_some_and(|of| size(of.draft()) > MOST_COPIED)
        {
            return None;
        }
        let windows = self.windows.as_mut()?;
        let sum = |of: &Term| Agg::Sum(of.again());
        Some(match (call.name.as_str(), value) {
            ("running_count", None) => windows.running(Agg::Rows),
            ("overall_count", None) => windows.overall(Agg::Rows),
            ("running_sum", Some(of)) => windows.running(sum(&of)),
            ("overall_sum", Some(of)) => windows.overall(sum(&of)),
            ("overall_min", Some(of)) => windows.overall(Agg::Min(of)),
            ("overall_max", Some(of)) => windows.overall(Agg::Max(of)),
            ("overall_avg" | "overall_mean" | "overall_average", Some(of)) => {
                windows.overall(Agg::Avg(of))
            }
            (share, Some(of)) => {
                let part = if share == "running_percent" {
                    windows.running(sum(&of))
                } else {
                    of.again()
                };
                let whole = windows.overall(sum(&of));
                let hundred =
                    Term::call("multiply", vec![Term::constant(Constant::Int(100)), part]);
                Term::call("divide", vec![hundred, whole]).with("result", "real")
            }
            _ => return None,
        })
    }

    /// The literal an argument is, where it is one.
    pub(super) fn written(call: &Called, n: usize) -> Option<Lit> {
        // The receiver of a method is the first argument.
        let n = n.checked_sub(usize::from(call.on.is_some()))?;
        match strip(call.args.get(n)?.clone()) {
            ast::Expr::Literal(lit) => literal(&lit),
            _ => None,
        }
    }

    pub(super) fn written_text(call: &Called, n: usize) -> Option<String> {
        match Self::written(call, n) {
            Some(Lit::Text(text)) => Some(text),
            _ => None,
        }
    }

    fn coded(&mut self, call: &Called, at: ByteSpan) -> Term {
        let count = call.args.len() + usize::from(call.on.is_some());
        let made = match (call.name.as_str(), count) {
            ("log", 1) => self
                .one(call, at)
                .map(|x| Term::call("log", vec![x]).with("base", int(10))),
            ("log", 2) => match Self::written(call, 1) {
                Some(Lit::Int(base)) if base > 1 => self
                    .one(call, at)
                    .map(|x| Term::call("log", vec![x]).with("base", int(base))),
                _ => None,
            },
            ("trim" | "ltrim" | "rtrim", 1 | 2) => self.trimmed(call, count, at),
            ("substr", 2 | 3) => self.substring(call, at),
            ("bool", 1) => {
                let test = match (&call.on, call.args.first()) {
                    (None, Some(of)) => Some(self.boolean(of, at)),
                    _ => None,
                };
                test.map(Term::bool)
            }
            ("replace", 3) => self.replaced(call, at),
            ("timebucket", 1 | 2) => self.bucket(call, at),
            _ => None,
        };
        match made {
            Some(made) => self.term_at(made, at),
            None => self.box_term(&call.name, Why::Unsupported, at),
        }
    }

    /// The first argument, of a call that is lowered.
    pub(super) fn one(&mut self, call: &Called, at: ByteSpan) -> Option<Term> {
        let first = Called {
            name: call.name.clone(),
            wheres: Vec::new(),
            on: match &call.on {
                Some(Receiver::Call(of)) => Some(Receiver::Call(of.clone())),
                Some(Receiver::Field(of)) => Some(Receiver::Field(of.clone())),
                Some(Receiver::Expr(of)) => Some(Receiver::Expr(of.clone())),
                None => None,
            },
            args: match call.on {
                Some(_) => Vec::new(),
                None => call.args.iter().take(1).cloned().collect(),
            },
        };
        self.arguments(&first, at).into_iter().next()
    }

    fn trimmed(&mut self, call: &Called, count: usize, at: ByteSpan) -> Option<Term> {
        let chars = match count {
            2 => Some(Self::written_text(call, 1)?),
            _ => None,
        };
        let side = match call.name.as_str() {
            "ltrim" => "start",
            "rtrim" => "end",
            _ => "both",
        };
        let x = self.one(call, at)?;
        let made = Term::call("trim", vec![x]).with("side", side);
        Some(match chars {
            Some(chars) => made.with("chars", chars.as_str()),
            None => made,
        })
    }

    /// `substr(x, y)` drops the first `y` characters; `substr(x, y, z)` takes
    /// `z` from there.
    fn substring(&mut self, call: &Called, at: ByteSpan) -> Option<Term> {
        let count = call.args.len() + usize::from(call.on.is_some());
        let mut bounds = Vec::new();
        for n in 1..count {
            match Self::written(call, n) {
                Some(Lit::Int(bound)) if bound >= 0 => {
                    bounds.push(self.term_at(Term::constant(Constant::Int(bound)), at));
                }
                _ => return None,
            }
        }
        let mut args = vec![self.one(call, at)?];
        args.append(&mut bounds);
        let why = self.session.profile.unknown("length-unit");
        Some(Term::call("substring", args).with("unit", Choice::open(&why, "utf16", "char")))
    }

    /// `bool(x)`: whether an empty text is true the two references differ on.
    fn boolean(&mut self, of: &ast::Expr, at: ByteSpan) -> Predicate {
        let value = self.value(of);
        // The value is written twice, and may hold another.
        if size(value.draft()) > MOST_COPIED {
            return self.box_pred("bool", Why::Unsupported, at);
        }
        let again = value.again();
        let strict = self.truthy(value, at);
        let falsy = [Constant::Int(0), Constant::Bool(false)]
            .map(|of| self.term_at(Term::constant(of), at))
            .into();
        let loose = Predicate::test(again, Op::Eq(None), falsy, Truth::False).negated();
        let loose = self.pred_at(loose, at);
        let why = self.session.profile.unknown("empty-text-truth");
        self.pred_at(Predicate::open(&why, strict, loose), at)
    }

    /// `replace(x, pattern, text)`, ignoring letter case.
    fn replaced(&mut self, call: &Called, at: ByteSpan) -> Option<Term> {
        let pattern = Self::written_text(call, 1)?;
        let new = Self::written_text(call, 2)?;
        if pattern.is_empty() {
            return None;
        }
        let new = replacement(&new)?;
        let x = self.one(call, at)?;
        let pattern = self.term_at(Term::text(&pattern), at);
        let new = self.term_at(Term::text(&new), at);
        let case = self.folding(false);
        Some(
            Term::call("replace", vec![x, pattern, new])
                .with("dialect", "re2")
                .with("case", case)
                .with("first", false),
        )
    }

    /// `timebucket(unit)` and `timebucket(timestamp, unit)`, of a time.
    fn bucket(&mut self, call: &Called, at: ByteSpan) -> Option<Term> {
        let width = self.bucketed(call, DEEPEST_EXPR)?;
        let time = if let [time, _] = call.args.as_slice() {
            self.kept(time)
        } else {
            let name = self.column_name("timestamp");
            self.term_at(Term::field(&name, None), at)
        };
        Some(Term::call("bin", vec![time]).with("width", width))
    }
}
