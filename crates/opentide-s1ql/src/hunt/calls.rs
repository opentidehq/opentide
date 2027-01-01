//! The calls of a hunt: its aggregates, what is of the whole table, the functions of
//! an array and of its elements.
//!
//! Verus: what decides is proved; what reads a `rowan` tree answers above its function

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;
use vstd::prelude::*;

use super::context::{Cx, Kind, Lists, copy_of};
#[cfg(verus_keep_ghost)]
use super::kinds::{aggregate_holds, column_put, listing, whole_named, window_put};
use super::{Agg, Gives, Whole, Window};
use crate::ast;
use crate::reading::{
    Form, Function, Held, Literal, Over, Part, Says, What, function, part, strip,
};
use crate::syntax::SyntaxKind as K;

#[verus_verify]
impl Cx {
    /// A call of a hunt. `on` reads what it is called on, where `method` says it is
    /// called on something.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[verus_verify(external)]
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
            return Some(self.over(over, name, on, &written, levels));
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
        // `len` is of a text or of a list, and of what may be either SentinelOne's answer.
        let function = match (function, args.first().map(|of| self.lists(of))) {
            (Function::Len, Some(Lists::All)) => Function::Size,
            (Function::Len, Some(Lists::Some)) => Function::Computed,
            _ => function,
        };
        Some(Says::Call(function, name, args))
    }

    /// `array_map(list, func(x) -> …)` and its like. One that does not have a list and a
    /// function of one element, and one inside another, which SentinelOne does not take,
    /// is a call that no module computes.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[verus_verify(external)]
    fn over(
        &mut self,
        over: Over,
        name: String,
        on: Option<Part>,
        written: &[ast::Expr],
        levels: u32,
    ) -> Says {
        let lambda = |of: &ast::Expr| matches!(strip(of.clone()), ast::Expr::Lambda(_));
        let asked = match (&on, written) {
            (Some(_), [function]) => Some((None, function)),
            (None, [function, array]) if lambda(function) && !lambda(array) => {
                Some((Some(array), function))
            }
            (None, [array, function]) => Some((Some(array), function)),
            _ => None,
        };
        let asked = asked
            .filter(|_| self.params.is_empty())
            .and_then(|(array, function)| Some((array, parameter_of(function)?)));
        let Some((array, (parameter, body))) = asked else {
            let mut args: Vec<Part> = on.into_iter().collect();
            for of in written {
                args.push(part(of, levels, self));
            }
            return Says::Call(Function::Computed, name, args);
        };
        let list = match (on, array) {
            (Some(list), _) => list,
            (None, Some(array)) => part(array, levels, self),
            (None, None) => return Says::Other(Form::Broken),
        };
        self.params.push(parameter.clone());
        let body = part(&body, levels, self);
        self.params.pop();
        Says::Over(over, Box::new(list), parameter, Box::new(body))
    }

    /// An aggregate in a `group`: the column that holds what it gives. What it is not
    /// given as it takes it is a call that SentinelOne answers.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[expect(clippy::too_many_arguments, reason = "the parts of one call")]
    #[verus_verify(external)]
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
        let gives = gives.unwrap_or_else(|| {
            when.clear();
            Gives::Unread(name.clone())
        });
        if matches!(gives, Gives::Count) {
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
    #[verus_spec(r => ensures r == aggregate_holds(*self, name@, args@))]
    fn aggregate_kind(&self, name: &str, args: &[Part]) -> Option<Kind> {
        if name == "min"
            || name == "max"
            || name == "any"
            || name == "first"
            || name == "last"
            || name == "newest"
            || name == "oldest"
            || name == "min_by"
            || name == "max_by"
        {
            match args.first() {
                Some(of) => self.kind(of),
                None => None,
            }
        } else if name == "any_true" || name == "all_true" {
            Some(Kind::Bool)
        } else if name == "array_agg" || name == "array_agg_distinct" {
            Some(Kind::List)
        } else {
            Some(Kind::Number)
        }
    }

    /// `running_sum(x)`, `overall_count()`, `percent_of_total(x)` and their like: a
    /// column of the whole table. `None` where the command takes none.
    #[verus_spec(r =>
        ensures
            window_put(*old(self), *final(self), name@, at, args@, r),
    )]
    fn window(&mut self, name: &str, at: ByteSpan, args: &[Part]) -> Option<Says> {
        let windows = self.windows.as_mut()?;
        proof_decl! { let ghost before = windows@; }
        if let Some((gives, so_far)) = whole_of(name, args.len()) {
            let of = args.first().map(copy_of);
            return Some(column_of(windows, name, gives, of, so_far));
        }
        let running = name == "running_percent";
        if !(running || name == "percent_of_total") || args.len() != 1 {
            return None;
        }
        let value = &args[0];
        let part_of = if running {
            let says = column_of(windows, name, Whole::Sum, Some(copy_of(value)), true);
            Part { at, says }
        } else {
            copy_of(value)
        };
        proof_decl! { let ghost between = windows@; }
        let says = column_of(windows, name, Whole::Sum, Some(copy_of(value)), false);
        let whole = Part { at, says };
        proof! {
            assert(running ==> between.drop_last() == before);
            assert(windows@.drop_last() == between);
        }
        Some(Says::Call(
            Function::Percent,
            name.to_owned(),
            vec![part_of, whole],
        ))
    }

    /// `x.expand()` and `expand(x)` in a `let`: the array, where the value is one.
    // unproved(library): it reads a `rowan` tree or the catalogue
    #[verus_verify(external)]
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
}

/// Which aggregate over the table a name is with so many arguments, and whether it is of the
/// rows up to each.
#[verus_spec(r => ensures r == whole_named(name@, count as nat))]
fn whole_of(name: &str, count: usize) -> Option<(Whole, bool)> {
    if count == 0 {
        if name == "running_count" {
            Some((Whole::Count, true))
        } else if name == "overall_count" {
            Some((Whole::Count, false))
        } else {
            None
        }
    } else if count == 1 {
        if name == "running_sum" {
            Some((Whole::Sum, true))
        } else if name == "overall_sum" {
            Some((Whole::Sum, false))
        } else if name == "overall_min" {
            Some((Whole::Min, false))
        } else if name == "overall_max" {
            Some((Whole::Max, false))
        } else if name == "overall_avg" || name == "overall_mean" || name == "overall_average" {
            Some((Whole::Mean, false))
        } else {
            None
        }
    } else {
        None
    }
}

/// The column of an aggregate over the table that is put with the others. `format!` has no
/// spec: what is proved is that the command reads the column by the name that the window has.
#[verus_spec(r =>
    ensures
        column_put(old(windows)@, final(windows)@, name@, gives, so_far, r),
        final(windows)@.last().of == of,
)]
fn column_of(
    windows: &mut Vec<Window>,
    name: &str,
    gives: Whole,
    of: Option<Part>,
    so_far: bool,
) -> Says {
    let column = format!("$table{}", windows.len());
    windows.push(Window {
        column: column.clone(),
        name: name.to_owned(),
        gives,
        of,
        so_far,
    });
    proof! { assert(windows@.drop_last() =~= old(windows)@); }
    let held = Held {
        what: if matches!(gives, Whole::Count) {
            Some(What::Number)
        } else {
            None
        },
        own: false,
    };
    Says::Column(column, held)
}

/// The parameter and the body of a function of one element.
// unproved(library): it reads a `rowan` tree or the catalogue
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
// unproved(library): it reads a `rowan` tree or the catalogue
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
// unproved(vendor): which function a name is, as SentinelOne's PowerQuery pages say;
// `a_hunt_has_arrays_and_functions_of_their_elements` and
// `the_length_of_one_of_two_lists_counts_elements` hold it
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
        // A module has none of these; `expand` makes rows only at the top of a `let`.
        "set" | "zip" | "reduce" | "sort_desc" | "median" | "expand" | "array_set"
        | "array_zip" | "array_reduce" | "array_sort_desc" | "array_median" | "array_expand" => {
            Function::Computed
        }
        _ => function(name),
    }
}

/// Whether a name is that of a function that gives a list.
// unproved(vendor): which of SentinelOne's functions give a list, as its PowerQuery pages say;
// `a_name_of_a_function_that_gives_a_list_is_told` holds it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == listing(name@))]
pub(super) fn gives_list(name: &str) -> bool {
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
// unproved(vendor): which functions SentinelOne's `group` page lists as aggregates;
// `a_name_of_an_aggregate_of_a_group_is_told` holds it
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
// unproved(vendor): what each aggregate takes and gives, as SentinelOne's `group` page says;
// `a_group_reads_its_aggregates_from_columns` and
// `an_aggregate_that_is_not_given_what_it_takes_is_unread_under_its_name` hold it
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
