//! Calls of the functions of one row. A function that is one expression is a
//! row of `data/catalogs/s1ql/mir/functions.toml`; what a row cannot write is
//! here.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_s1ql::{ast, catalog::Catalog};

use crate::form::{Argument, Boxed, Choice, Constant, Duration, Op, Predicate, Term, Why, int};
use crate::profile::{Given, Lowers};
use crate::words::Truth;

use super::expr::{Lower, MOST_COPIED, field_name, size, strip};
use super::literal::{Lit, literal, unescape};

/// A call as written: the function and what it is called on.
pub(super) struct Called {
    /// The function's name, in lower case.
    pub name: String,
    /// What the name is written after, where it is a method.
    pub on: Option<Receiver>,
    pub args: Vec<ast::Expr>,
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
    let args = of
        .arg_list()
        .map(|list| list.exprs().collect())
        .unwrap_or_default();
    if let Some(receiver) = of.receiver() {
        return Called {
            name: written.trim_start_matches('.').to_ascii_lowercase(),
            on: Some(Receiver::Call(receiver)),
            args,
        };
    }
    if let Some((field, function)) = written.rsplit_once('.')
        && Catalog::cached().functions_named(function).next().is_some()
    {
        return Called {
            name: function.to_ascii_lowercase(),
            on: Some(Receiver::Field(unescape(field))),
            args,
        };
    }
    Called {
        name: written.to_ascii_lowercase(),
        on: None,
        args,
    }
}

/// The length a unit of `timebucket` names, in nanoseconds: `1h`, `5 minutes`.
fn width(unit: &str) -> Option<Duration> {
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

/// Whether a call is a `timebucket` of the event's time, which gives a time.
pub(super) fn buckets_time(of: &ast::Call) -> bool {
    let call = called(of);
    let (Some(unit), None) = (call.args.last(), &call.on) else {
        return false;
    };
    let unit = match strip(unit.clone()) {
        ast::Expr::Literal(lit) => literal(&lit),
        _ => None,
    };
    let time = match call.args.as_slice() {
        [_] => true,
        [time, _] => matches!(
            strip(time.clone()),
            ast::Expr::Field(field) if field_name(&field).as_deref() == Some("timestamp")
        ),
        _ => false,
    };
    time && call.name == "timebucket"
        && matches!(unit, Some(Lit::Text(unit)) if width(&unit).is_some())
}

impl Lower<'_> {
    /// A call as a condition: a test row's test, else the truth of its value.
    pub fn call_pred(&mut self, of: &ast::Call, at: ByteSpan) -> Predicate {
        let call = called(of);
        if call.on.is_none() && call.name == "bool" && call.args.len() == 1 {
            return self.boolean(&call.args[0], at);
        }
        if let Some(test) = self.test_row(&call, at) {
            return test;
        }
        let value = self.call_of(&call, at);
        self.truthy(value, at)
    }

    pub fn call_value(&mut self, of: &ast::Call, at: ByteSpan) -> Term {
        let call = called(of);
        if let Some(test) = self.test_row(&call, at) {
            return self.term_at(Term::bool(test), at);
        }
        self.call_of(&call, at)
    }

    /// `receiver.name(…)`, or without arguments a path into the value.
    pub fn method_value(&mut self, of: &ast::MethodCall, at: ByteSpan) -> Term {
        let (Some(receiver), Some(name)) = (of.receiver(), of.name()) else {
            return self.box_term("method", Why::Unsupported, at);
        };
        let name = name.text().trim_start_matches('.').to_owned();
        let Some(list) = of.arg_list() else {
            let value = self.value(&receiver);
            let key = self.term_at(Term::text(&unescape(&name)), at);
            return self.term_at(Term::call("get", vec![value, key]), at);
        };
        let call = Called {
            name: name.to_ascii_lowercase(),
            on: Some(Receiver::Expr(receiver)),
            args: list.exprs().collect(),
        };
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
    fn arguments(&mut self, call: &Called, at: ByteSpan) -> Vec<Term> {
        let mut all = Vec::new();
        match &call.on {
            Some(Receiver::Call(receiver)) => {
                all.push(self.value(&ast::Expr::Call(receiver.clone())));
            }
            Some(Receiver::Field(name)) => {
                let name = self.column_name(name);
                all.push(self.term_at(Term::field(&name, None), at));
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
        let row = profile.row("scalar", &call.name).or_else(|| {
            if !self.search {
                return None;
            }
            ["array", "window", "aggregate"]
                .into_iter()
                .find_map(|of| profile.row(of, &call.name))
        });
        let Some(row) = row else {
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

    /// The literal an argument is, where it is one.
    fn written(call: &Called, n: usize) -> Option<Lit> {
        // The receiver of a method is the first argument.
        let n = n.checked_sub(usize::from(call.on.is_some()))?;
        match strip(call.args.get(n)?.clone()) {
            ast::Expr::Literal(lit) => literal(&lit),
            _ => None,
        }
    }

    fn written_text(call: &Called, n: usize) -> Option<String> {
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
            ("timebucket", 1 | 2) => self.bucket(call, count, at),
            _ => None,
        };
        match made {
            Some(made) => self.term_at(made, at),
            None => self.box_term(&call.name, Why::Unsupported, at),
        }
    }

    /// The first argument, of a call that is lowered.
    fn one(&mut self, call: &Called, at: ByteSpan) -> Option<Term> {
        let first = Called {
            name: call.name.clone(),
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
        // The two references differ on groups in the replacement.
        if pattern.is_empty() || new.contains(['$', '\\']) {
            return None;
        }
        let x = self.one(call, at)?;
        let pattern = self.term_at(Term::text(&pattern), at);
        let new = self.term_at(Term::text(&new), at);
        let case = self.folding(false);
        Some(
            Term::call("replace", vec![x, pattern, new])
                .with("dialect", "java")
                .with("case", case)
                .with("first", false),
        )
    }

    /// `timebucket(unit)` and `timebucket(timestamp, unit)`, of the event's
    /// time.
    fn bucket(&mut self, call: &Called, count: usize, at: ByteSpan) -> Option<Term> {
        let unit = Self::written_text(call, count - 1)?;
        let width = width(&unit)?;
        let time = if count == 2 {
            self.one(call, at)?
        } else {
            let name = self.column_name("timestamp");
            self.term_at(Term::field(&name, None), at)
        };
        // Only the event's own time is known to be a time.
        if !matches!(
            crate::form::under(time.draft(), "field").map(|f| &f.kind),
            Some(opentide_mir::Kind::Str(name)) if name == "$time"
        ) {
            return None;
        }
        Some(Term::call("bin", vec![time]).with("width", width))
    }
}
