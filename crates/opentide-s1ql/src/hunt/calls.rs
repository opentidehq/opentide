//! The calls of a hunt: its aggregates, what is of the whole table, the functions of
//! an array and of its elements.

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;
use vstd::prelude::*;

use super::context::{Cx, Kind, Lists, copy_of, parts_of};
#[cfg(verus_keep_ghost)]
use super::kinds::{
    absent_says, aggregate_holds, choose_part, column_added, either_part, equals_part,
    is_text_part, kind_in, kind_of_part, kind_shape, listing, lists_in, nan_part, no_number_part,
    null_part, number_part, numbers_of, of_nothing, one_order, parts_in, percent_part,
    sorted_first, text_flag, texts_out, whole_named, why_ordered, window_put, windows_of,
    windows_ordered,
};
use super::{Agg, Gives, Whole, Window};
use crate::ast;
use crate::reading::{
    Against, Form, Function, Held, Literal, Math, Over, Part, Says, Sign, What, function, part,
    strip,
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
            // What no page says of it is written around its column.
            (None, _) if self.windows.is_some() && is_window(&name) => 12,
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
        let after = group
            .before
            .take()
            .map(|before| std::mem::replace(&mut self.scope, before));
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
        if kind == Some(Kind::Sure) {
            group.sure.push(column.clone());
        }
        group.aggs.push(Agg {
            at,
            column: column.clone(),
            gives,
            when,
        });
        if let Some(after) = after {
            group.before = Some(std::mem::replace(&mut self.scope, after));
        }
        self.group = Some(group);
        let held = Held {
            what: kind.and_then(Kind::what),
            own: false,
        };
        Says::Column(column, held)
    }

    /// What an aggregate gives: one that picks a value gives what it picks.
    #[verus_spec(r =>
        ensures
            name@ == "any_true"@ || name@ == "all_true"@ ==> r == Some(Kind::Bool),
            name@ == "array_agg"@ || name@ == "array_agg_distinct"@ ==> r == Some(Kind::List),
            windows_ordered(windows_of(*self)) ==> r == aggregate_holds(*self, name@, args@),
    )]
    fn aggregate_kind(&self, name: &str, args: &[Part]) -> Option<Kind> {
        proof! {
            reveal_strlit("min");
            reveal_strlit("max");
            reveal_strlit("any");
            reveal_strlit("first");
            reveal_strlit("last");
            reveal_strlit("newest");
            reveal_strlit("oldest");
            reveal_strlit("min_by");
            reveal_strlit("max_by");
            reveal_strlit("any_true");
            reveal_strlit("all_true");
            reveal_strlit("array_agg");
            reveal_strlit("array_agg_distinct");
            assert("min"@[1] != "max"@[1]);
        }
        // Of no value `min` and `max` are `NaN`. That of times is a time here, which is known
        // to hold wherever every row has one.
        if name == "min" || name == "max" {
            match args.first() {
                Some(of) => match self.kind(of) {
                    Some(Kind::Sure) => Some(Kind::Number),
                    kind => kind,
                },
                None => None,
            }
        } else if name == "any"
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
        } else if name == "count"
            || name == "estimate_distinct"
            || name == "sum" && self.all_numbers(args)
        {
            Some(Kind::Sure)
        } else {
            Some(Kind::Number)
        }
    }

    /// Whether the values of every one are surely numbers or null.
    #[verus_spec(r =>
        ensures
            windows_ordered(windows_of(*self)) ==> r == forall|i: int|
                0 <= i < args@.len() ==> numbers_of(*self, #[trigger] args@[i]),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn all_numbers(&self, args: &[Part]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                windows_ordered(windows_of(*self)) ==> forall|k: int|
                    0 <= k < i ==> numbers_of(*self, #[trigger] args@[k]),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            if !self.numbers(&args[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// `running_sum(x)`, `overall_count()`, `percent_of_total(x)` and their like: a
    /// column of the whole table. `None` where the command takes none.
    #[verus_spec(r =>
        ensures
            window_put(*old(self), *final(self), name@, at, args@, r),
    )]
    fn window(&mut self, name: &str, at: ByteSpan, args: &[Part]) -> Option<Says> {
        proof_decl! { let ghost before = *self; }
        self.windows.as_ref()?;
        let Some((gives, so_far)) = whole_of(name, args.len()) else {
            let running = name == "running_percent";
            if !(running || name == "percent_of_total") || args.len() != 1 {
                return None;
            }
            let value = &args[0];
            let part_of = if running {
                self.column_of(name, Whole::Sum, Some(value), true)?
            } else if parts_of(value) > MOST_COPIED {
                return Some(Says::Other(Form::Deep));
            } else {
                let copy = copy_of(value);
                proof! {
                    assert(cloned(*value, copy));
                }
                copy.says
            };
            proof_decl! {
                let ghost mid = *self;
                let ghost first = part_of;
            }
            let whole = self.column_of(name, Whole::Sum, Some(value), false)?;
            proof_decl! {
                let ghost whole_cx = *self;
                let ghost second = whole;
            }
            let percent = percent_of(name, at, put(at, part_of), put(at, whole));
            proof_decl! { let ghost made = percent; }
            let out = self.of_texts(name, value, false, percent)?;
            proof! {
                if name@ == "running_percent"@ {
                    assert(column_added(before, mid, name@, Whole::Sum, Some(*value), true, first));
                } else {
                    assert(mid == before);
                }
                assert(column_added(mid, whole_cx, name@, Whole::Sum, Some(*value), false, second));
                assert(percent_part(
                    made,
                    name@,
                    at,
                    Part { at, says: first },
                    Part { at, says: second },
                ));
                assert(texts_out(whole_cx, *self, name@, *value, false, made, Some(out)));
            }
            return Some(out.says);
        };
        let of = args.first();
        let held = put(at, self.column_of(name, gives, of, so_far)?);
        let Some(of) = of else {
            return Some(held.says);
        };
        proof_decl! {
            let ghost mid = *self;
            let ghost read = held;
        }
        let made = if matches!(gives, Whole::Mean | Whole::Min | Whole::Max) {
            let null = put(at, Says::Literal(Literal::Null));
            let left = copy_of(&held);
            proof_decl! { let ghost (asked, nothing) = (left, null); }
            let none = put(at, Self::absent(at, left, null));
            let open = either("window-of-nothing", no_number(at), not_a_number(at));
            let made = choose(none, open, held);
            proof! {
                assert(cloned(read, asked));
                assert(absent_says(at, asked, nothing, none.says));
                assert(of_nothing(made, at, read));
            }
            made
        } else {
            held
        };
        proof_decl! { let ghost made_as = made; }
        let out = self.of_texts(name, of, so_far, made)?;
        proof! {
            assert(column_added(before, mid, name@, gives, Some(args@[0]), so_far, read.says));
            assert(texts_out(mid, *self, name@, args@[0], so_far, made_as, Some(out)));
        }
        Some(out.says)
    }

    /// What is computed of the table where a text may be among the values that it reads, as
    /// the `NaN` of arithmetic is: that, or `NaN` as in a `group`, which no page says.
    /// That `overall_min` and `overall_max` leave a text out, as a sum does, is no reading here.
    #[verus_spec(r =>
        ensures
            texts_out(*old(self), *final(self), name@, *of, so_far, made, r),
    )]
    fn of_texts(&mut self, name: &str, of: &Part, so_far: bool, made: Part) -> Option<Part> {
        let kind = self.kind(of);
        if matches!(
            kind,
            Some(Kind::Sure | Kind::Time | Kind::Bool | Kind::List)
        ) {
            return Some(made);
        }
        let at = made.at;
        let value = copy_of(of);
        proof_decl! { let ghost asked = value; }
        let text = choose(is_text(at, value), number(at, "1"), number(at, "0"));
        proof! {
            assert(cloned(*of, asked));
            assert(text_flag(text, at, *of));
        }
        let texts = put(at, self.column_of(name, Whole::Sum, Some(&text), so_far)?);
        // The reading that lets the texts pass counts none.
        let counted = either("window-of-text", number(at, "0"), texts);
        let none = equals(counted, number(at, "0"));
        Some(choose(none, made, not_a_number(at)))
    }

    /// The column of an aggregate over the table that is put with the others. `format!` has no
    /// spec: what is proved is that the command reads the column by the name that the window
    /// has.
    #[verus_spec(r =>
        ensures
            match r {
                Some(says) => column_added(
                    *old(self),
                    *final(self),
                    name@,
                    gives,
                    match of {
                        Some(of) => Some(*of),
                        None => None,
                    },
                    so_far,
                    says,
                ),
                None => old(self).windows is None && *final(self) == *old(self),
            },
    )]
    fn column_of(
        &mut self,
        name: &str,
        gives: Whole,
        of: Option<&Part>,
        so_far: bool,
    ) -> Option<Says> {
        let numbers = match gives {
            Whole::Count | Whole::Sum | Whole::Mean => true,
            Whole::Min | Whole::Max => match of {
                Some(of) => self.numbers(of),
                None => false,
            },
        };
        let copy = of.map(copy_of);
        let windows = self.windows.as_mut()?;
        proof_decl! { let ghost was = windows@; }
        let column = format!("$table{}", windows.len());
        windows.push(Window {
            column: column.clone(),
            name: name.to_owned(),
            gives,
            of: copy,
            so_far,
        });
        proof! { assert(windows@.drop_last() =~= was); }
        let held = Held {
            what: if numbers { Some(What::Number) } else { None },
            own: false,
        };
        Some(Says::Column(column, held))
    }

    /// The keys that order a table by a value: where it may be a number on one row and a text
    /// on another, first which of them come first. The reference calls comparing the two
    /// undefined, and says nothing of the `NaN` that stands for no number.
    #[verus_spec(r =>
        ensures
            r@.len() == 1 || r@.len() == 2,
            r@.last() == (value, descends),
            r@[0].1 == descends,
            windows_ordered(windows_of(*self)) ==> (r@.len() == 1 <==>
                one_order(kind_in(*self, value))),
            r@.len() == 2 ==> if parts_in(value) > 100 {
                r@[0].0 == (Part { at: value.at, says: Says::Other(Form::Deep) })
            } else {
                sorted_first(value, "order-of-nan"@, r@[0].0)
                    || sorted_first(value, "order-of-texts"@, r@[0].0)
            },
            r@.len() == 2 && parts_in(value) <= 100 && windows_ordered(windows_of(*self)) ==>
                sorted_first(value, why_ordered(kind_in(*self, value)), r@[0].0),
    )]
    pub(super) fn sort_keys(&self, value: Part, descends: bool) -> Vec<(Part, bool)> {
        let kind = self.kind(&value);
        if !matches!(kind, None | Some(Kind::Mixed | Kind::Number)) {
            return vec![(value, descends)];
        }
        let why = if matches!(kind, Some(Kind::Number)) {
            "order-of-nan"
        } else {
            "order-of-texts"
        };
        let at = value.at;
        if parts_of(&value) > MOST_COPIED {
            let deep = put(at, Says::Other(Form::Deep));
            return vec![(deep, descends), (value, descends)];
        }
        // A null stays where the key itself puts it.
        let null = put(at, Says::Literal(Literal::Null));
        let left = copy_of(&value);
        let tested = copy_of(&value);
        proof_decl! { let ghost (asked, nothing, shown) = (left, null, tested); }
        let absent = put(at, Self::absent(at, left, null));
        let other = choose(absent, no_number(at), number(at, "1"));
        let texts = choose(is_text(at, tested), number(at, "0"), other);
        let first = either(why, number(at, "0"), texts);
        proof! {
            assert(cloned(value, asked));
            assert(cloned(value, shown));
            assert(absent_says(at, asked, nothing, absent.says));
            assert(sorted_first(value, why@, first));
        }
        vec![(first, descends), (value, descends)]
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

/// What is of the whole table and has a value of each row.
// unproved(no-decision): a list of names
fn is_window(name: &str) -> bool {
    name.starts_with("overall_") || name.starts_with("running_") || name == "percent_of_total"
}

/// The most parts of a value that is written more than once.
#[verus_verify]
const MOST_COPIED: u32 = 100;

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

#[verus_spec(r => ensures r == (Part { at, says }))]
const fn put(at: ByteSpan, says: Says) -> Part {
    Part { at, says }
}

#[verus_spec(r => ensures number_part(r, at, digits@))]
fn number(at: ByteSpan, digits: &str) -> Part {
    put(at, Says::Literal(Literal::Number(digits.to_owned())))
}

/// The `NaN` that `number` gives, whose kind is a number's.
#[verus_spec(r => ensures nan_part(r, at))]
fn not_a_number(at: ByteSpan) -> Part {
    let text = put(at, Says::Literal(Literal::Text("NaN".to_owned())));
    let name = "number".to_owned();
    put(at, Says::Call(Function::Number, name, vec![text]))
}

/// The null that `abs` gives of one, whose kind is a number's.
#[verus_spec(r => ensures no_number_part(r, at))]
fn no_number(at: ByteSpan) -> Part {
    let null = put(at, Says::Literal(Literal::Null));
    put(at, Says::Call(Function::Abs, "abs".to_owned(), vec![null]))
}

#[verus_spec(r => ensures is_text_part(r, at, of))]
fn is_text(at: ByteSpan, of: Part) -> Part {
    let name = "is_text".to_owned();
    put(at, Says::Call(Function::IsText, name, vec![of]))
}

#[verus_spec(r => ensures choose_part(r, when, then, other))]
fn choose(when: Part, then: Part, other: Part) -> Part {
    let at = when.at;
    let (when, then, other) = (Box::new(when), Box::new(then), Box::new(other));
    put(at, Says::Choose(when, then, other))
}

#[verus_spec(r => ensures equals_part(r, of, with))]
fn equals(of: Part, with: Part) -> Part {
    let at = of.at;
    let with = Against::Part(Box::new(with));
    put(at, Says::Compare(Box::new(of), Sign::Eq, with))
}

/// Two readings, by the name of what no page says.
#[verus_spec(r => ensures either_part(r, name@, first, second))]
fn either(name: &str, first: Part, second: Part) -> Part {
    let at = first.at;
    let (first, second) = (Box::new(first), Box::new(second));
    put(at, Says::Either(name.to_owned(), first, second))
}

/// What part of a hundred a value is of a sum. Of a sum of 0 it is null, or what the operator
/// `/` gives, which no page says.
#[verus_spec(r => ensures percent_part(r, name@, at, value, whole))]
fn percent_of(name: &str, at: ByteSpan, value: Part, whole: Part) -> Part {
    let is_zero = equals(copy_of(&whole), number(at, "0"));
    let quotient = Says::Math(
        Box::new(copy_of(&value)),
        Math::Over,
        Box::new(copy_of(&whole)),
    );
    let of_zero = either("percent-of-zero", no_number(at), put(at, quotient));
    let percent = Says::Call(Function::Percent, name.to_owned(), vec![value, whole]);
    choose(is_zero, of_zero, put(at, percent))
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
