//! PowerQuery's arrays and the functions over their elements (`func(x) -> …`).
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::ast;

use crate::form::{Choice, Constant, Op, Predicate, Term, Why, int};
use crate::words::Truth;

use super::call::{Called, Receiver};
use super::expr::{Ctx, DEEPEST_EXPR, Kind, Lower, MOST_COPIED, size, spanned, strip};
use super::literal::{Lit, literal};

impl Lower<'_> {
    /// The array function a call is, without its `array_` spelling.
    pub(super) fn array_name(&self, call: &Called) -> Option<String> {
        let profile = self.session.profile;
        let name = call.name.as_str();
        profile.row("array", name)?;
        if let Some(short) = name.strip_prefix("array_")
            && !matches!(name, "array_from_json" | "array_to_json")
        {
            return Some(short.to_owned());
        }
        if profile.row("scalar", name).is_none() {
            return Some(name.to_owned());
        }
        // `len`, `min` and `max` are also of one row.
        let count = call.args.len() + usize::from(call.on.is_some());
        let of_list = match name {
            "len" => self.receiver_kind(call) == Some(Kind::List),
            _ => count == 1,
        };
        of_list.then(|| name.to_owned())
    }

    fn receiver_kind(&self, call: &Called) -> Option<Kind> {
        match &call.on {
            Some(Receiver::Call(of)) => self.kind_of_called(of, DEEPEST_EXPR),
            Some(Receiver::Field(name)) => self.scope.kinds.get(name).copied(),
            Some(Receiver::Expr(of)) => self.kind_of(of),
            None => self.kind_of(call.args.first()?),
        }
    }

    /// The arguments after the array.
    fn after(call: &Called) -> &[ast::Expr] {
        match call.on {
            Some(_) => &call.args,
            None => call.args.get(1..).unwrap_or_default(),
        }
    }

    /// The parameter and body of a function of one element. SentinelOne takes
    /// no function inside another.
    fn function(&self, of: Option<&ast::Expr>) -> Option<(String, ast::Expr)> {
        if !self.params.is_empty() {
            return None;
        }
        let ast::Expr::Lambda(lambda) = strip(of?.clone()) else {
            return None;
        };
        let mut parameters = lambda
            .syntax()
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .filter(|token| {
                token.kind() == opentide_s1ql::SyntaxKind::IDENT
                    && !token.text().eq_ignore_ascii_case("func")
            });
        let parameter = parameters.next()?.text().to_owned();
        if parameters.next().is_some() {
            return None;
        }
        Some((parameter, lambda.body()?))
    }

    /// The literal after the array, at a place.
    fn literal_after(call: &Called, n: usize) -> Option<Lit> {
        match strip(Self::after(call).get(n)?.clone()) {
            ast::Expr::Literal(lit) => literal(&lit),
            ast::Expr::PrefixExpr(prefix) if prefix.operator()?.text() == "-" => {
                let ast::Expr::Literal(lit) = strip(prefix.operand()?) else {
                    return None;
                };
                match literal(&lit)? {
                    Lit::Int(n) => n.checked_neg().map(Lit::Int),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The array function `name` of a call.
    pub(super) fn array_call(&mut self, name: &str, call: &Called, at: ByteSpan) -> Term {
        let made = self.array_term(name, call, at);
        match made {
            Some(made) => self.term_at(made, at),
            None => self.box_term(&call.name, Why::Unsupported, at),
        }
    }

    fn array_term(&mut self, name: &str, call: &Called, at: ByteSpan) -> Option<Term> {
        // A function is never the array, so `array_map(func(x) -> …, tags)`
        // says what `array_map(tags, func(x) -> …)` says.
        if let (None, [function, array]) = (&call.on, call.args.as_slice())
            && matches!(strip(function.clone()), ast::Expr::Lambda(_))
            && !matches!(strip(array.clone()), ast::Expr::Lambda(_))
        {
            let turned = Called {
                name: call.name.clone(),
                on: None,
                args: vec![array.clone(), function.clone()],
                wheres: Vec::new(),
            };
            return self.array_term(name, &turned, at);
        }
        let count = call.args.len() + usize::from(call.on.is_some());
        let after = count.saturating_sub(1);
        match name {
            "array" => return self.array_of(call, at),
            "array_from_json" if count == 1 => {
                let text = self.one(call, at)?;
                return Some(Term::call("parse_json", vec![text]));
            }
            "extract_matches" | "extract_matches_matchcase" if (1..=2).contains(&after) => {
                return self.matches_of(name.ends_with("matchcase"), call, at);
            }
            "split" | "split_matchcase" if (1..=2).contains(&after) => {
                return self.split(name.ends_with("matchcase"), call, at);
            }
            _ => {}
        }
        let list = self.one(call, at)?;
        Some(match (name, after) {
            ("len", 0) => Term::call("size", vec![list]),
            ("array_to_json", 0) => Term::call("to_json", vec![list]),
            ("distinct", 0) => Term::call("list_distinct", vec![list]),
            ("sort", 0) => Term::call("list_sort", vec![list]),
            ("sum" | "mean" | "min" | "max", 0) => return self.numbers(name, list, at),
            ("get", 1) => {
                let index = self.value(Self::after(call).first()?);
                Term::call("get", vec![list, index])
            }
            ("contains", 1) => {
                let value = self.value(Self::after(call).first()?);
                let test = Predicate::test(list, Op::Eq(None), vec![value], Truth::False);
                Term::bool(self.pred_at(test, at))
            }
            ("concat", 1) => {
                let more = self.value(Self::after(call).first()?);
                Term::call("list_concat", vec![list, more])
            }
            ("intersect", 1) => {
                let others = self.value(Self::after(call).first()?);
                let element = self.term_at(Term::element("$element"), at);
                let kept = Predicate::test(element, Op::Eq(None), vec![others], Truth::False);
                let kept = self.pred_at(kept, at);
                Term::call("list_filter", vec![list])
                    .with("as", "$element")
                    .with("where", kept)
            }
            ("to_string", 0 | 1) => {
                let between = match after {
                    0 => ",".to_owned(),
                    _ => match Self::literal_after(call, 0)? {
                        Lit::Text(text) => text,
                        _ => return None,
                    },
                };
                let between = self.term_at(Term::text(&between), at);
                Term::call("join", vec![list, between])
            }
            ("slice", 1 | 2) => return self.slice(list, after, call, at),
            ("map" | "filter" | "match_any" | "match_all", 1) => {
                let (parameter, body) = self.function(Self::after(call).first())?;
                let below = spanned(body.syntax());
                self.params.push(parameter.clone());
                let made = match name {
                    "map" => Term::call("list_map", vec![list])
                        .with("as", parameter.as_str())
                        .with("do", self.value(&body)),
                    "filter" => Term::call("list_filter", vec![list])
                        .with("as", parameter.as_str())
                        .with("where", self.pred(&body, Ctx::Value)),
                    _ => {
                        let meets = self.pred(&body, Ctx::Value);
                        let of = if name == "match_any" {
                            Predicate::some(list, &parameter, meets)
                        } else {
                            Predicate::every(list, &parameter, meets)
                        };
                        Term::bool(self.pred_at(of, below))
                    }
                };
                self.params.pop();
                made
            }
            _ => return None,
        })
    }

    /// `array(1, 'a')`. An array keeps a null and a list of the module does
    /// not, so the values have to be literals that are none.
    fn array_of(&mut self, call: &Called, at: ByteSpan) -> Option<Term> {
        let written = call.on.is_none()
            && call.args.iter().all(|of| {
                matches!(
                    strip(of.clone()),
                    ast::Expr::Literal(lit) if !matches!(literal(&lit), None | Some(Lit::Null))
                )
            });
        if !written {
            return None;
        }
        let values = self.arguments(call, at);
        Some(Term::call("list", values))
    }

    /// `sum`, `mean`, `min` and `max` of an array, `NaN` where an element is no
    /// number.
    fn numbers(&mut self, name: &str, list: Term, at: ByteSpan) -> Option<Term> {
        if size(list.draft()) > MOST_COPIED {
            return None;
        }
        let there = Predicate::present(list.again());
        let there = self.pred_at(there, at);
        let mut cases = Vec::new();
        let made = if name == "sum" {
            let zero = self.term_at(Term::constant(Constant::Int(0)), at);
            let count = self.term_at(Term::call("size", vec![list.again()]), at);
            let empty = Predicate::test(count, Op::Eq(None), vec![zero.again()], Truth::False);
            cases.push((self.pred_at(empty, at), zero));
            Term::call("list_sum", vec![list])
        } else if name == "mean" {
            let sum = self.term_at(Term::call("list_sum", vec![list.again()]), at);
            let count = self.term_at(Term::call("size", vec![list]), at);
            Term::call("divide", vec![sum, count]).with("result", "real")
        } else {
            self.end_of(name, list, at)
        };
        let made = self.term_at(made, at);
        cases.push((there, self.or_nan(made, at)));
        Some(Term::choose(cases, None))
    }

    /// The least or the greatest element of an array of numbers.
    fn end_of(&mut self, name: &str, list: Term, at: ByteSpan) -> Term {
        let element = self.term_at(Term::element("$element"), at);
        let kind = self.term_at(Term::call("type_of", vec![element]), at);
        let kinds = ["int", "real"].map(|of| self.term_at(Term::text(of), at));
        let other = Predicate::test(kind, Op::Eq(None), kinds.into(), Truth::False).negated();
        let other = self.pred_at(other, at);
        let other = self.pred_at(Predicate::some(list.again(), "$element", other), at);
        let sorted = self.term_at(Term::call("list_sort", vec![list]), at);
        let end = if name == "min" { 0 } else { -1 };
        let end = self.term_at(Term::constant(Constant::Int(end)), at);
        let value = self.term_at(Term::call("get", vec![sorted, end]), at);
        let number = self.pred_at(Predicate::settle(other), at);
        let number = self.pred_at(Predicate::not(number), at);
        Term::choose(vec![(number, value)], None)
    }

    /// `slice(from)` and `slice(from, to)`, `to` not included.
    fn slice(&mut self, list: Term, after: usize, call: &Called, at: ByteSpan) -> Option<Term> {
        let Lit::Int(from) = Self::literal_after(call, 0)? else {
            return None;
        };
        let count = match after {
            1 => i64::from(u32::MAX),
            _ => match Self::literal_after(call, 1)? {
                // A count needs both ends from the same side of the array.
                Lit::Int(to) if from >= 0 && to >= 0 => to.saturating_sub(from).max(0),
                _ => return None,
            },
        };
        let from = self.term_at(Term::constant(Constant::Int(from)), at);
        let count = self.term_at(Term::constant(Constant::Int(count)), at);
        Some(Term::call("slice", vec![list, from, count]))
    }

    /// The first group of each match, or the whole match.
    fn matches_of(&mut self, exact: bool, call: &Called, at: ByteSpan) -> Option<Term> {
        let Lit::Text(pattern) = Self::literal_after(call, 0)? else {
            return None;
        };
        let most = match Self::after(call).len() {
            1 => None,
            _ => match Self::literal_after(call, 1)? {
                Lit::Int(most) if most > 0 => Some(u32::try_from(most).ok()?),
                _ => return None,
            },
        };
        let text = self.one(call, at)?;
        let group = i64::from(super::parse::groups(&pattern) > 0);
        let case = self.folding(exact);
        let made = Term::call("capture", vec![text])
            .with("pattern", pattern.as_str())
            .with("dialect", "java")
            .with("case", case)
            .with("group", int(group))
            .with("all", true);
        // The page says null where nothing matches, and its example gives `[]`.
        let why = self.session.profile.unknown("no-match");
        let made = made.with("no_match", Choice::open(&why, "missing", "empty"));
        Some(match most {
            Some(most) => made.with("max", most),
            None => made,
        })
    }

    /// `split`, where the delimiter is plain text whose letter case does not
    /// matter.
    fn split(&mut self, exact: bool, call: &Called, at: ByteSpan) -> Option<Term> {
        let Lit::Text(between) = Self::literal_after(call, 0)? else {
            return None;
        };
        let pattern = between
            .contains(['.', '*', '+', '?', '(', ')', '[', ']', '{', '}', '|', '^'])
            || between.contains(['$', '\\']);
        let cased = !exact && between.chars().any(char::is_alphabetic);
        if between.is_empty() || pattern || cased {
            return None;
        }
        let most = match Self::after(call).len() {
            1 => None,
            _ => match Self::literal_after(call, 1)? {
                Lit::Int(most) if most >= 0 => Some(most),
                _ => return None,
            },
        };
        let text = self.one(call, at)?;
        let between = self.term_at(Term::text(&between), at);
        let made = self.term_at(Term::call("split", vec![text, between]), at);
        Some(match most {
            Some(most) => {
                let zero = self.term_at(Term::constant(Constant::Int(0)), at);
                let most = self.term_at(Term::constant(Constant::Int(most)), at);
                Term::call("slice", vec![made, zero, most])
            }
            None => made,
        })
    }
}
