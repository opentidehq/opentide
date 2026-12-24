//! A comparison of a condition as a test. What each operator does with each
//! type and with several values is `filter_compare.cpp` and
//! `sinsp_filtercheck*.cpp`; the profile says it row by row.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees; `crate::seal` checks
//! what comes out

use std::net::IpAddr;

use opentide_core::ByteSpan;
use opentide_falco::expr::{Expr, Span, unescape_str};

use super::field::{Cannot, Many, Operand, Ty};
use super::{Text, Work, pattern};
use crate::form::{Argument, Constant, Op, Predicate, Term, Why};
use crate::words::{As, Case, Dialect, Elements, Quantor, Span as Over, Truth, Wildcards};

/// How many items one comparison may take from its lists.
const MAX_ITEMS: usize = 20_000;

/// What a test does with one value.
#[derive(Clone, Copy)]
enum Test {
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
    Prefix,
    Suffix,
    Contains(Case),
    Glob(Case),
    Regex(Case, &'static str),
    Cidr,
}

impl Test {
    fn op(self) -> Op {
        match self {
            Self::Eq => Op::Eq(None),
            Self::Lt => Op::Lt,
            Self::Le => Op::Le,
            Self::Gt => Op::Gt,
            Self::Ge => Op::Ge,
            Self::Prefix => Op::Prefix(Case::Exact.into()),
            Self::Suffix => Op::Suffix(Case::Exact.into()),
            Self::Contains(case) => Op::Contains(case.into()),
            Self::Glob(case) => Op::Glob(case.into(), Wildcards::StarMark),
            Self::Regex(case, flags) => Op::Regex(case.into(), Dialect::Re2, flags, Over::Whole),
            Self::Cidr => Op::Cidr,
        }
    }
}

/// How the values of a comparison are put together.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Join {
    /// One of them, or more: `in`, and `anyof`.
    Any,
    All,
    /// Exactly one: `oneof`.
    One,
}

/// A test before its values.
#[derive(Clone, Copy)]
struct How {
    test: Test,
    negated: bool,
    join: Join,
    elements: Option<Elements>,
    converted: Option<As>,
}

impl How {
    fn of(&self, tested: Term, values: Vec<Term>) -> Predicate {
        let mut made = Predicate::test(tested, self.test.op(), values, Truth::False);
        if self.join == Join::All {
            made = made.matching(Quantor::All);
        }
        if let Some(elements) = self.elements {
            made = made.elements(elements);
        }
        if let Some(converted) = self.converted {
            made = made.converted(converted);
        }
        if self.negated {
            made = made.negated();
        }
        made
    }
}

const NAMES: [&str; 4] = ["fd.cip.name", "fd.sip.name", "fd.lip.name", "fd.rip.name"];

fn is_name(operand: &Operand) -> bool {
    operand.field.as_deref().is_some_and(|f| NAMES.contains(&f))
}

/// Whether libsinsp compares values of a type with an operator.
fn comparable(base: &str, ty: Ty) -> bool {
    let equality = matches!(base, "=" | "==" | "!=" | "in" | "intersects");
    match ty {
        Ty::Text | Ty::Unknown => !matches!(base, "bcontains" | "bstartswith"),
        Ty::Number { .. } | Ty::Port => equality || matches!(base, "<" | "<=" | ">" | ">="),
        Ty::Bool | Ty::Address | Ty::Network => equality,
        Ty::Bytes => equality || matches!(base, "contains" | "startswith" | "endswith"),
    }
}

/// A value as the type of its field reads it; `None` where Falco refuses it.
fn constant(value: &str, ty: Ty) -> Option<Term> {
    let of = match ty {
        Ty::Text | Ty::Bytes | Ty::Unknown => return Some(Term::text(value)),
        Ty::Number { signed } => {
            let n: i64 = value.parse().ok()?;
            if !signed && value.starts_with('-') {
                return None;
            }
            Constant::Int(n)
        }
        Ty::Port => Constant::Int(i64::from(value.parse::<u16>().ok()?)),
        Ty::Bool => Constant::Bool(match value {
            "true" => true,
            "false" => false,
            _ => return None,
        }),
        Ty::Address => {
            value.parse::<IpAddr>().ok()?;
            Constant::Ip(value.to_owned())
        }
        Ty::Network => {
            let (address, length) = value.split_once('/')?;
            let most = if address.parse::<IpAddr>().ok()?.is_ipv4() {
                32
            } else {
                128
            };
            if length.parse::<u8>().ok()? > most {
                return None;
            }
            Constant::Text(value.to_owned())
        }
    };
    Some(Term::constant(of))
}

fn converted(ty: Ty) -> Option<As> {
    match ty {
        Ty::Number { .. } | Ty::Port => Some(As::Number),
        Ty::Bool => Some(As::Bool),
        Ty::Address => Some(As::Ip),
        Ty::Text | Ty::Network | Ty::Bytes | Ty::Unknown => None,
    }
}

/// What an operator and its values come to.
enum Made {
    Test(Test),
    /// Every value of the field holds it: it asks only that there is one.
    OfAny,
}

/// The test an operator makes of a field of a type, with the values it is
/// given: a pattern that the MIR reads differently is rewritten. `None` where
/// Falco refuses it.
fn test_of(base: &str, ty: Ty, values: &mut Vec<String>) -> Option<Made> {
    let test = match base {
        "=" | "==" | "!=" | "in" | "intersects" if ty == Ty::Network => Test::Cidr,
        "<" => Test::Lt,
        "<=" => Test::Le,
        ">" => Test::Gt,
        ">=" => Test::Ge,
        "contains" => Test::Contains(Case::Exact),
        "icontains" => Test::Contains(Case::Ascii),
        "startswith" => Test::Prefix,
        "endswith" => Test::Suffix,
        "glob" | "iglob" => {
            let case = if base == "glob" {
                Case::Exact
            } else {
                Case::Ascii
            };
            if values.iter().any(|v| v.contains('[')) {
                *values = values.iter().map(|v| pattern::of_glob(v)).collect();
                Test::Regex(case, "s")
            } else {
                Test::Glob(case)
            }
        }
        "regex" => {
            if values.iter().any(|v| pattern::beyond_posix(v)) {
                return None;
            }
            // `^` and `$` also match at line breaks in POSIX mode.
            Test::Regex(Case::Exact, "m")
        }
        "pmatch" => {
            if !matches!(ty, Ty::Text | Ty::Unknown) {
                return None;
            }
            match values.iter().map(|v| pattern::under(v)).collect() {
                Some(under) => *values = under,
                None => return Some(Made::OfAny),
            }
            Test::Regex(Case::Exact, "s")
        }
        _ => Test::Eq,
    };
    Some(Made::Test(test))
}

/// How the values of a comparison with constants are put together.
fn how(left: &Operand, base: &str, join: Join, modifier: Option<Join>, test: Test) -> How {
    let negated = base == "!=";
    How {
        test,
        negated,
        // The result is swapped after the values are put together, so what
        // `!=` asks of each value is the other way round.
        join: match (join, negated) {
            (Join::One, _) => Join::One,
            (Join::Any, true) if modifier.is_some() => Join::All,
            (Join::All, false) => Join::All,
            _ => Join::Any,
        },
        elements: match left.many {
            Many::One => None,
            Many::List if base == "in" => Some(Elements::All),
            Many::Ancestors if negated => Some(Elements::All),
            _ => Some(Elements::Any),
        },
        converted: converted(left.ty),
    }
}

/// What stands on the right.
enum Right {
    Values(Vec<String>),
    Field(Box<Operand>),
    /// A list nobody gave.
    Unresolved(String),
}

impl Work<'_> {
    fn placed(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.session.place(at), self.session.via())
    }

    /// The box of a test that cannot be made, over what it reads.
    fn cannot(&mut self, cannot: Cannot, args: Vec<Term>, at: ByteSpan) -> Predicate {
        let mut of = cannot.0;
        of.args = args.into_iter().map(Argument::Of).collect();
        self.boxed_as(of, at)
    }

    /// `field exists`.
    pub(super) fn exists(&mut self, left: &Expr, text: Text<'_>, at: ByteSpan) -> Predicate {
        let left = match self.operand(left, 0) {
            Ok(left) => left,
            Err(cannot) => {
                let part = Term::text(text.part(at));
                return self.cannot(cannot, vec![part], at);
            }
        };
        // These are asked of the file descriptor, and are true of one that has
        // no address.
        let tested = if matches!(left.many, Many::Ends | Many::Nets) || is_name(&left) {
            Term::field("fd.type", None)
        } else {
            left.term
        };
        self.placed(Predicate::present(tested), at)
    }

    /// The items of a list, those of the lists it names among them.
    fn items(&mut self, name: &str, above: &mut Vec<String>, into: &mut Vec<String>) -> bool {
        let definitions = self.definitions;
        let catalog = self.catalog;
        let items = match definitions.lists.get(name) {
            Some(items) => items,
            None => match catalog.lists.get(name) {
                Some(list) if definitions.default_rules => &list.items,
                _ => return false,
            },
        };
        self.session.used(format!("list::{name}"));
        above.push(name.to_owned());
        for item in items {
            if into.len() >= MAX_ITEMS {
                break;
            }
            if item.starts_with(['"', '\'']) {
                let bytes = unescape_str(item.as_bytes()).unwrap_or_else(|_| item.clone().into());
                into.push(String::from_utf8_lossy(&bytes).into_owned());
            } else if above.contains(item) || !self.items(item, above, into) {
                into.push(item.clone());
            }
        }
        above.pop();
        true
    }

    /// The values written between parentheses, or as a list's name.
    fn right(
        &mut self,
        of: &Expr,
        text: Text<'_>,
        in_list_position: bool,
    ) -> Result<Right, Cannot> {
        // A list's name is bare: Falco replaces its text, not a quoted one.
        let bare = |value: &str, at: &Span| text.of(*at) == value;
        let mut values = Vec::new();
        match of {
            Expr::Value(value, at) => {
                let named = bare(value, at) && self.items(value, &mut Vec::new(), &mut values);
                if !named {
                    if in_list_position && bare(value, at) {
                        return Ok(Right::Unresolved(value.clone()));
                    }
                    values.push(value.clone());
                } else if !in_list_position && values.len() != 1 {
                    return Err(Cannot::new("list", Why::Closed));
                }
            }
            Expr::List(items, _) => {
                for (value, at) in items {
                    if !(bare(value, at) && self.items(value, &mut Vec::new(), &mut values)) {
                        values.push(value.clone());
                    }
                }
            }
            field => return Ok(Right::Field(Box::new(self.operand(field, 0)?))),
        }
        if values.len() >= MAX_ITEMS {
            return Err(Cannot::new("list", Why::Unsupported));
        }
        Ok(Right::Values(values))
    }

    /// `field op value`.
    pub(super) fn binary(
        &mut self,
        left: &Expr,
        op: &str,
        right: &Expr,
        text: Text<'_>,
        at: ByteSpan,
    ) -> Predicate {
        let whole = || Term::text(text.part(at));
        let (base, modifier) = match op.split_once(' ') {
            Some((base, modifier)) => (base, Some(modifier)),
            None => (op, None),
        };
        let join = match modifier {
            Some("allof") => Join::All,
            Some("oneof") => Join::One,
            _ => Join::Any,
        };
        let listed = modifier.is_some() || matches!(base, "in" | "intersects" | "pmatch");
        let left = match self.operand(left, 0) {
            Ok(left) => left,
            Err(cannot) => return self.cannot(cannot, vec![whole()], at),
        };
        let right = match self.right(right, text, listed) {
            Ok(right) => right,
            Err(cannot) => return self.cannot(cannot, vec![whole()], at),
        };
        let values = match right {
            Right::Unresolved(name) => {
                let cannot = Cannot::new(&name, Why::Unresolved);
                return self.cannot(cannot, vec![left.term], at);
            }
            Right::Field(right) => return self.fields(left, base, *right, at, whole()),
            Right::Values(values) => values,
        };
        if is_name(&left) {
            // Without the name in the event, the addresses the value has in
            // DNS are asked.
            let cannot = self.row_box("field", "fd.sip.name");
            let mut args = vec![left.term];
            args.extend(values.iter().map(|v| Term::text(v)));
            return self.cannot(cannot, args, at);
        }
        self.constants(left, base, modifier.map(|_| join), values, at, whole())
    }

    /// The box of a comparison with constants that no test is made of.
    fn refusal(
        &self,
        left: &Operand,
        base: &str,
        modifier: Option<Join>,
        several: bool,
    ) -> Option<Cannot> {
        let refused = || Some(Cannot::new(base, Why::Closed));
        let unsupported = || Some(Cannot::new(base, Why::Unsupported));
        if matches!(base, "bcontains" | "bstartswith") && left.ty == Ty::Bytes {
            return Some(self.row_box("operator", base));
        }
        if !comparable(base, left.ty)
            || (left.many == Many::List && !matches!(base, "in" | "intersects"))
        {
            return refused();
        }
        let by_each = modifier.is_some() && several;
        match left.many {
            Many::Ends => {
                let ordered = matches!(base, "<" | "<=" | ">" | ">=");
                let equality = matches!(base, "=" | "==" | "!=" | "in");
                if !(equality || (ordered && left.ty == Ty::Port)) {
                    return refused();
                }
                // A port comparison with a modifier reads the first value.
                if left.ty == Ty::Port && by_each {
                    return unsupported();
                }
            }
            // `intersects` is asked of a listening socket and of no other.
            Many::Nets if by_each || base == "intersects" => return unsupported(),
            _ => {}
        }
        if modifier == Some(Join::One) && several && left.many != Many::One {
            return unsupported();
        }
        None
    }

    /// A comparison with values the condition writes.
    fn constants(
        &mut self,
        left: Operand,
        base: &str,
        modifier: Option<Join>,
        mut values: Vec<String>,
        at: ByteSpan,
        whole: Term,
    ) -> Predicate {
        // A modifier over no values is false, also `allof`.
        if modifier.is_some() && values.is_empty() {
            return self.truth_of_nothing(at);
        }
        let several = values.len() > 1;
        if let Some(cannot) = self.refusal(&left, base, modifier, several) {
            let args = match cannot.0.why {
                Why::Closed => vec![whole],
                _ => vec![left.term],
            };
            return self.cannot(cannot, args, at);
        }
        if left.many == Many::Nets {
            // libsinsp reads the first value of the list, and no other.
            values.truncate(1);
        }
        let test = match test_of(base, left.ty, &mut values) {
            Some(Made::Test(test)) => test,
            // A `pmatch` prefix with no component is over every path.
            Some(Made::OfAny) => return self.placed(Predicate::present(left.term), at),
            None => return self.cannot(Cannot::new(base, Why::Closed), vec![whole], at),
        };
        let how = how(&left, base, modifier.unwrap_or(Join::Any), modifier, test);
        if left.ty == Ty::Unknown
            && modifier.is_none()
            && let Some(made) = self.either(&left, how, &values, at)
        {
            return made;
        }
        let mut terms = Vec::with_capacity(values.len());
        for value in &values {
            let term = match constant(value, left.ty) {
                Some(term) => term,
                // The host that runs Falco looks the name up.
                None if left.ty == Ty::Port && value.chars().all(|c| c.is_ascii_graphic()) => {
                    Term::any(&self.session.profile.unknown("service_port"))
                }
                None => return self.cannot(Cannot::new(base, Why::Closed), vec![whole], at),
            };
            terms.push(term);
        }
        if how.join == Join::One {
            if several {
                return self.exactly_one(left, how, terms, at);
            }
            let one = How {
                join: Join::Any,
                ..how
            };
            return self.placed(one.of(left.term, terms), at);
        }
        self.placed(how.of(left.term, terms), at)
    }

    /// A comparison of a field of no known type with numbers: as texts, or as
    /// numbers.
    fn either(
        &mut self,
        left: &Operand,
        how: How,
        values: &[String],
        at: ByteSpan,
    ) -> Option<Predicate> {
        let ordered = matches!(how.test, Test::Lt | Test::Le | Test::Gt | Test::Ge);
        if !(ordered || matches!(how.test, Test::Eq)) {
            return None;
        }
        let numbers: Vec<i64> = values
            .iter()
            .map(|v| v.parse().ok())
            .collect::<Option<_>>()?;
        if numbers.is_empty() {
            return None;
        }
        let as_number = How {
            converted: Some(As::Number),
            ..how
        };
        let as_number = as_number.of(
            left.term.again(),
            numbers
                .into_iter()
                .map(|n| Term::constant(Constant::Int(n)))
                .collect(),
        );
        let as_text = how.of(
            left.term.again(),
            values.iter().map(|v| Term::text(v)).collect(),
        );
        let why = self.session.profile.unknown("field_type");
        let as_number = self.placed(as_number, at);
        let as_text = self.placed(as_text, at);
        Some(self.placed(Predicate::open(&why, as_text, as_number), at))
    }

    /// `oneof`: the number of values the test holds of is one.
    fn exactly_one(
        &mut self,
        left: Operand,
        how: How,
        values: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        const VALUE: &str = "value";
        let one = How {
            join: Join::Any,
            ..how
        };
        let holds = self.placed(one.of(left.term, vec![Term::element(VALUE)]), at);
        let held = Term::call("list_filter", vec![Term::call("list", values)])
            .with("as", VALUE)
            .with("where", holds);
        let count = Term::call("size", vec![held]);
        let one = vec![Term::constant(Constant::Int(1))];
        let made = Predicate::test(count, Op::Eq(None), one, Truth::False);
        self.placed(made, at)
    }

    /// `field op val(field)`.
    fn fields(
        &mut self,
        left: Operand,
        base: &str,
        right: Operand,
        at: ByteSpan,
        whole: Term,
    ) -> Predicate {
        let member = matches!(base, "in" | "intersects");
        let allowed = !left.no_rhs
            && !right.no_rhs
            && !matches!(base, "pmatch" | "regex")
            && left.ty != Ty::Network
            && (left.ty == right.ty || left.ty == Ty::Unknown || right.ty == Ty::Unknown)
            && comparable(base, left.ty)
            && (member || (left.many == Many::One && right.many == Many::One));
        if !allowed {
            return self.cannot(Cannot::new(base, Why::Closed), vec![whole], at);
        }
        let test = match base {
            "<" => Test::Lt,
            "<=" => Test::Le,
            ">" => Test::Gt,
            ">=" => Test::Ge,
            "contains" => Test::Contains(Case::Exact),
            "icontains" => Test::Contains(Case::Ascii),
            "startswith" => Test::Prefix,
            "endswith" => Test::Suffix,
            // A pattern from the event may have a bracket, which the MIR's
            // glob does not read.
            "glob" | "iglob" => {
                let cannot = Cannot::new(base, Why::Unsupported);
                return self.cannot(cannot, vec![left.term, right.term], at);
            }
            _ => Test::Eq,
        };
        let how = How {
            test,
            negated: base == "!=",
            join: Join::Any,
            elements: match left.many {
                Many::List if base == "in" => Some(Elements::All),
                Many::List => Some(Elements::Any),
                _ => None,
            },
            converted: converted(left.ty),
        };
        self.placed(how.of(left.term, vec![right.term]), at)
    }
}
