//! A comparison of a condition as a test. What each operator does with each
//! type and with several values is `filter_compare.cpp` and
//! `sinsp_filtercheck*.cpp`; the profile says it row by row.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees; `crate::seal` checks
//! what comes out

use opentide_core::ByteSpan;
use opentide_falco::expr::{Expr, Span, unescape_str};

use super::constant::{self, Read};
use super::field::{Cannot, Kind, Many, Operand, Ty, operand};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Sort, allowed, comparable, is_order, join_in, operator_in, sign_in, takes_list, text_in,
};
use super::{MAX_NEST, Text as Written, Work, pattern};
#[cfg(verus_keep_ghost)]
use crate::called::lemma_find;
use crate::form::{Argument, Constant, Op, Predicate, Term, Why};
use crate::words::{As, Case, Dialect, Elements, Quantor, Span as Over, Truth, Wildcards};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::find;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Join {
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

/// An operator without its modifier.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// `contains`, or `icontains`, which takes `A` to `Z` in either case.
    Contains(bool),
    Starts,
    Ends,
    HexContains,
    HexStarts,
    /// `glob`, or `iglob`.
    Glob(bool),
    Regex,
    /// `pmatch`.
    Under,
    In,
    Intersects,
}

/// An operator with its modifier.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Operator {
    pub sign: Sign,
    pub modifier: Option<Join>,
}

#[verus_verify]
impl Operator {
    /// An operator as a condition has it: `startswith anyof`.
    #[verus_spec(r =>
        ensures
            r == operator_in(op@),
    )]
    fn read(op: &str) -> Option<Self> {
        let (base, modifier) = cut(op);
        let modifier = match modifier {
            None => None,
            Some(of) => Some(Join::read(of.as_str())?),
        };
        let sign = Sign::read(base.as_str())?;
        Some(Self { sign, modifier })
    }
}

/// An operator before and after its first blank.
#[verus_spec(r =>
    ensures
        match find(op@, " "@, 0) {
            Some(at) => r.0@ == op@.take(at as int) && (r.1 matches Some(of) && of@ == op@.skip(at as int + 1)),
            None => r.0@ == op@ && r.1 is None,
        },
)]
fn cut(op: &str) -> (String, Option<String>) {
    let mut base = String::new();
    let mut modifier: Option<String> = None;
    proof! { assert(op@.take(0) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == op@,
            is_cut(op@.take(iter.index() as int), base@, text_in(modifier)),
    ))]
    for c in op.chars() {
        proof_decl! { let ghost (n, head, tail) = (iter.index() as int, base@, text_in(modifier)); }
        match &mut modifier {
            Some(of) => of.push(c),
            None if c == ' ' => modifier = Some(String::new()),
            None => base.push(c),
        }
        proof! {
            let (before, now) = (op@.take(n), op@.take(n + 1));
            assert(now =~= before.push(c));
            match tail {
                Some(of) => {
                    assert(now =~= head + seq![' '] + of.push(c));
                },
                None => {
                    assert(now =~= head.push(c));
                    if c == ' ' {
                        assert(now =~= head + seq![' '] + Seq::<char>::empty());
                    }
                },
            }
        }
    }
    proof! {
        assert(op@.take(op@.len() as int) =~= op@);
        lemma_cut(op@, base@, text_in(modifier));
    }
    (base, modifier)
}

#[verus_verify]
impl Join {
    #[verus_spec(r =>
        ensures
            r == join_in(of@),
    )]
    fn read(of: &str) -> Option<Self> {
        if of == "anyof" {
            Some(Self::Any)
        } else if of == "allof" {
            Some(Self::All)
        } else if of == "oneof" {
            Some(Self::One)
        } else {
            None
        }
    }
}

#[verus_verify]
impl Sign {
    #[verus_spec(r =>
        ensures
            r == sign_in(base@),
    )]
    fn read(base: &str) -> Option<Self> {
        let of = if base == "=" || base == "==" {
            Self::Eq
        } else if base == "!=" {
            Self::Ne
        } else if base == "<" {
            Self::Lt
        } else if base == "<=" {
            Self::Le
        } else if base == ">" {
            Self::Gt
        } else if base == ">=" {
            Self::Ge
        } else if base == "contains" {
            Self::Contains(false)
        } else if base == "icontains" {
            Self::Contains(true)
        } else if base == "startswith" {
            Self::Starts
        } else if base == "endswith" {
            Self::Ends
        } else if base == "bcontains" {
            Self::HexContains
        } else if base == "bstartswith" {
            Self::HexStarts
        } else if base == "glob" {
            Self::Glob(false)
        } else if base == "iglob" {
            Self::Glob(true)
        } else if base == "regex" {
            Self::Regex
        } else if base == "pmatch" {
            Self::Under
        } else if base == "in" {
            Self::In
        } else if base == "intersects" {
            Self::Intersects
        } else {
            return None;
        };
        Some(of)
    }

    /// Whether libsinsp compares values of a type so.
    #[verus_spec(r =>
        ensures
            r == comparable(self, ty),
    )]
    fn compares(self, ty: Ty) -> bool {
        let equality = matches!(self, Self::Eq | Self::Ne | Self::In | Self::Intersects);
        match ty {
            Ty::Text | Ty::Unknown => !matches!(self, Self::HexContains | Self::HexStarts),
            Ty::Number { .. } | Ty::Port => equality || self.orders(),
            Ty::Bool | Ty::Address | Ty::Network => equality,
            Ty::Bytes => {
                equality
                    || matches!(
                        self,
                        Self::Contains(false)
                            | Self::Starts
                            | Self::Ends
                            | Self::HexContains
                            | Self::HexStarts
                    )
            }
        }
    }

    #[verus_spec(r =>
        ensures
            r == is_order(self),
    )]
    fn orders(self) -> bool {
        matches!(self, Self::Lt | Self::Le | Self::Gt | Self::Ge)
    }
}

#[verus_verify]
impl Operator {
    /// Whether it takes a list: one with a modifier does too.
    #[verus_spec(r =>
        ensures
            r == takes_list(self),
    )]
    fn listed(self) -> bool {
        self.modifier.is_some() || matches!(self.sign, Sign::In | Sign::Intersects | Sign::Under)
    }

    /// Whether Falco compares a side of this type and this many values with
    /// constants so.
    #[verus_spec(r =>
        ensures
            forall|sort: Sort| sort.ty == ty && sort.many == many ==> r == #[trigger] allowed(self, sort),
    )]
    fn allows(self, ty: Ty, many: Many) -> bool {
        let sign = self.sign;
        let equality = matches!(sign, Sign::Eq | Sign::Ne | Sign::In);
        let fits = match many {
            Many::List => matches!(sign, Sign::In | Sign::Intersects),
            Many::Ends => equality || (sign.orders() && matches!(ty, Ty::Port)),
            Many::One | Many::Ancestors | Many::Nets => true,
        };
        let plain = matches!(sign, Sign::In | Sign::Intersects | Sign::Under) || sign.orders();
        sign.compares(ty) && fits && !(self.modifier.is_some() && plain)
    }
}

verus! {

/// Whether a text is these two with a blank between them, or the first alone,
/// and that has none.
spec fn is_cut(of: Text, base: Text, modifier: Option<Text>) -> bool {
    &&& forall|i: int| 0 <= i < base.len() ==> base[i] != ' '
    &&& of == match modifier {
        Some(modifier) => base + seq![' '] + modifier,
        None => base,
    }
}

/// That is where the first blank is.
proof fn lemma_cut(of: Text, base: Text, modifier: Option<Text>)
    requires
        is_cut(of, base, modifier),
    ensures
        match find(of, " "@, 0) {
            Some(at) => base == of.take(at as int) && modifier == Some(of.skip(at as int + 1)),
            None => base == of && modifier is None,
        },
{
    reveal_strlit(" ");
    assert(" "@ =~= seq![' ']);
    lemma_find(of, ' ', 0);
    if let Some(modifier) = modifier {
        let n = base.len() as int;
        assert(of[n] == ' ');
        assert forall|i: int| 0 <= i < n implies of[i] != ' ' by {
            assert(of[i] == base[i]);
        }
        let at = find(of, " "@, 0)->0;
        assert(at == n);
        assert(of.take(n) =~= base);
        assert(of.skip(n + 1) =~= modifier);
    }
}

} // verus!
const NAMES: [&str; 4] = ["fd.cip.name", "fd.sip.name", "fd.lip.name", "fd.rip.name"];

fn is_name(operand: &Operand) -> bool {
    operand.field.as_deref().is_some_and(|f| NAMES.contains(&f))
}

/// The text that the hexadecimal digits of `bcontains` say.
///
/// # Errors
///
/// `Closed` where Falco refuses them, and `Unsupported` for bytes that are no
/// text.
fn unhexed(digits: &str) -> Result<String, Why> {
    let nibble = |b: &u8| {
        char::from(*b)
            .to_digit(16)
            .and_then(|d| u8::try_from(d).ok())
    };
    let mut bytes = Vec::with_capacity(digits.len() / 2);
    for pair in digits.as_bytes().chunks(2) {
        match pair {
            [high, low] => {
                let high = nibble(high).ok_or(Why::Closed)?;
                bytes.push(high << 4 | nibble(low).ok_or(Why::Closed)?);
            }
            _ => return Err(Why::Closed),
        }
    }
    String::from_utf8(bytes).map_err(|_| Why::Unsupported)
}

fn converted(ty: Ty) -> Option<As> {
    match ty {
        Ty::Number { .. } | Ty::Port => Some(As::Number),
        Ty::Bool => Some(As::Bool),
        Ty::Address => Some(As::Ip),
        Ty::Text | Ty::Network | Ty::Bytes | Ty::Unknown => None,
    }
}

/// What the values of a field are read as for a test. Falco refuses a rule that
/// asks an operator on texts of a field of numbers, so a field of no known type
/// holds texts where one is asked, also where the log has a number for it.
fn read_as(ty: Ty, test: Test) -> Option<As> {
    let texts = matches!(
        test,
        Test::Contains(_) | Test::Prefix | Test::Suffix | Test::Glob(_) | Test::Regex(..)
    );
    if ty == Ty::Unknown && texts {
        Some(As::Str)
    } else {
        converted(ty)
    }
}

/// The same comparison of a field of no known type, with its values read as the
/// type they are written as; `None` where that is a text.
fn typed(how: &How, values: &[String]) -> Option<(How, Vec<Term>)> {
    let ordered = matches!(how.test, Test::Lt | Test::Le | Test::Gt | Test::Ge);
    if values.is_empty() || !(ordered || matches!(how.test, Test::Eq)) {
        return None;
    }
    let number = Ty::Number {
        signed: true,
        bits: 64,
    };
    let types = if ordered {
        &[number][..]
    } else {
        &[number, Ty::Bool, Ty::Address, Ty::Network][..]
    };
    types.iter().find_map(|ty| {
        let terms = values.iter().map(|v| match constant::read(v, *ty, true) {
            Read::Of(term) => Some(term),
            _ => None,
        });
        let terms: Vec<Term> = terms.collect::<Option<_>>()?;
        let test = if *ty == Ty::Network {
            Test::Cidr
        } else {
            how.test
        };
        let converted = converted(*ty);
        let how = How {
            test,
            converted,
            ..*how
        };
        Some((how, terms))
    })
}

/// What an operator and its values come to.
enum Made {
    Test(Test),
    /// Every value of the field holds it: it asks only that there is one.
    OfAny,
}

/// The test an operator makes of a field of a type, with the values it is
/// given: a pattern that the MIR reads differently is rewritten.
///
/// # Errors
///
/// `Closed` where Falco refuses it, and `Unsupported` for a pattern that is not
/// rewritten.
fn test_of(base: &str, ty: Ty, values: &mut Vec<String>) -> Result<Made, Why> {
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
            if values.iter().any(|v| pattern::beyond_glob(v)) {
                let made: Option<Vec<_>> = values.iter().map(|v| pattern::of_glob(v)).collect();
                *values = made.ok_or(Why::Unsupported)?;
                Test::Regex(case, "s")
            } else {
                Test::Glob(case)
            }
        }
        "regex" => {
            let made: Option<Vec<_>> = values.iter().map(|v| pattern::of_posix(v)).collect();
            *values = made.ok_or(Why::Closed)?;
            // `^` and `$` also match at line breaks in POSIX mode.
            Test::Regex(Case::Exact, "m")
        }
        "pmatch" => {
            if !matches!(ty, Ty::Text | Ty::Unknown) {
                return Err(Why::Closed);
            }
            if values.iter().any(|v| v.split('/').all(str::is_empty)) {
                return Ok(Made::OfAny);
            }
            let made: Option<Vec<_>> = values.iter().map(|v| pattern::under(v)).collect();
            *values = made.ok_or(Why::Unsupported)?;
            Test::Regex(Case::Exact, "s")
        }
        _ => Test::Eq,
    };
    Ok(Made::Test(test))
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
            // It may be a list field.
            Many::One if base == "in" && left.ty == Ty::Unknown => Some(Elements::All),
            Many::One => None,
            Many::List if base == "in" => Some(Elements::All),
            Many::Ancestors if negated => Some(Elements::All),
            _ => Some(Elements::Any),
        },
        converted: read_as(left.ty, test),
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
    fn cannot(&mut self, cannot: &Cannot, args: Vec<Term>, at: ByteSpan) -> Predicate {
        let of = cannot.over(args.into_iter().map(Argument::Of).collect());
        self.boxed_as(of, at)
    }

    /// The box of a test with a side that is no term: the host has the event, and
    /// the text of the test.
    fn beyond(&mut self, cannot: &Cannot, text: Written<'_>, at: ByteSpan) -> Predicate {
        let mut args = vec![Argument::Of(Term::text(text.part(at)))];
        if cannot.kind != Kind::Refused {
            args.insert(0, Argument::Row);
        }
        self.boxed_as(cannot.over(args), at)
    }

    /// `field exists`.
    pub(super) fn exists(&mut self, left: &Expr, text: Written<'_>, at: ByteSpan) -> Predicate {
        let left = match operand(self.definitions, left, MAX_NEST) {
            Ok(left) => left,
            Err(cannot) => return self.beyond(&cannot, text, at),
        };
        // These are asked of the file descriptor, and are true of one that has
        // no address.
        let tested = if matches!(left.many, Many::Ends | Many::Nets) || is_name(&left) {
            Term::field("fd.type", None)
        } else {
            left.term
        };
        let mut made = Predicate::present(tested);
        if left.may_be_empty {
            made = made.with("empty_list", true);
        }
        self.placed(made, at)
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
        text: Written<'_>,
        in_list_position: bool,
    ) -> Result<Right, Cannot> {
        // A list's name is bare: Falco replaces its text, not a quoted one.
        let bare = |value: &str, at: &Span| text.of(*at) == value;
        let mut values = Vec::new();
        match of {
            Expr::Value(value, at) => {
                let named = bare(value, at) && self.items(value, &mut Vec::new(), &mut values);
                if !named {
                    if in_list_position && !self.definitions.complete && bare(value, at) {
                        return Ok(Right::Unresolved(value.clone()));
                    }
                    values.push(value.clone());
                } else if values.len() != 1 {
                    // Falco puts the items in the list's place, and no
                    // parentheses are around them.
                    return Err(Cannot::new("list", Why::Closed, Kind::Refused));
                }
            }
            Expr::List(items, _) => {
                for (value, at) in items {
                    if !(bare(value, at) && self.items(value, &mut Vec::new(), &mut values)) {
                        values.push(value.clone());
                    }
                }
            }
            field => {
                return Ok(Right::Field(Box::new(operand(
                    self.definitions,
                    field,
                    MAX_NEST,
                )?)));
            }
        }
        if values.len() >= MAX_ITEMS {
            return Err(Cannot::new("list", Why::Unsupported, Kind::TooDeep));
        }
        Ok(Right::Values(values))
    }

    /// `field op value`.
    pub(super) fn binary(
        &mut self,
        left: &Expr,
        op: &str,
        right: &Expr,
        text: Written<'_>,
        at: ByteSpan,
    ) -> Predicate {
        let whole = || Term::text(text.part(at));
        let Some(operator) = Operator::read(op) else {
            return self.cannot(
                &Cannot::new(op, Why::Closed, Kind::Refused),
                vec![whole()],
                at,
            );
        };
        let base = op.split(' ').next().unwrap_or(op);
        let left = match operand(self.definitions, left, MAX_NEST) {
            Ok(left) => left,
            Err(cannot) => return self.beyond(&cannot, text, at),
        };
        let right = match self.right(right, text, operator.listed()) {
            Ok(right) => right,
            Err(cannot) => return self.beyond(&cannot, text, at),
        };
        let values = match right {
            Right::Unresolved(name) => {
                let cannot = Cannot::new(&name, Why::Unresolved, Kind::ByAnything);
                return self.cannot(&cannot, vec![left.term], at);
            }
            Right::Field(right) => return self.fields(left, base, operator, *right, at, whole()),
            Right::Values(values) => values,
        };
        if is_name(&left) {
            // Without the name in the event, the addresses the value has in
            // DNS are asked.
            let cannot = Cannot::new("fd.sip.name", Why::Closed, Kind::ByAnything);
            let mut args = vec![left.term];
            args.extend(values.iter().map(|v| Term::text(v)));
            return self.cannot(&cannot, args, at);
        }
        self.constants(left, base, operator, values, at, whole())
    }

    /// A comparison with values the condition writes.
    fn constants(
        &mut self,
        left: Operand,
        base: &str,
        operator: Operator,
        mut values: Vec<String>,
        at: ByteSpan,
        whole: Term,
    ) -> Predicate {
        if !operator.allows(left.ty, left.many) {
            return self.cannot(
                &Cannot::new(base, Why::Closed, Kind::Refused),
                vec![whole],
                at,
            );
        }
        // A modifier over no values is false, also `allof`.
        if operator.modifier.is_some() && values.is_empty() {
            return self.truth_of_nothing(at);
        }
        // It is asked of a listening socket and of no other.
        if left.many == Many::Nets && operator.sign == Sign::Intersects {
            let cannot = Cannot::new(base, Why::Unsupported, Kind::ByAnything);
            return self.cannot(&cannot, vec![left.term], at);
        }
        let base = match base {
            "bcontains" | "bstartswith" => {
                match values.iter().map(|v| unhexed(v)).collect() {
                    Ok(texts) => values = texts,
                    Err(Why::Closed) => {
                        return self.cannot(
                            &Cannot::new(base, Why::Closed, Kind::Refused),
                            vec![whole],
                            at,
                        );
                    }
                    Err(why) => {
                        let mut args = vec![left.term];
                        args.extend(values.iter().map(|v| Term::text(v)));
                        return self.cannot(&Cannot::new(base, why, Kind::ByAnything), args, at);
                    }
                }
                base.trim_start_matches('b')
            }
            _ => base,
        };
        let test = match test_of(base, left.ty, &mut values) {
            Ok(Made::Test(test)) => test,
            // A `pmatch` prefix with no component is over every path.
            Ok(Made::OfAny) => return self.placed(Predicate::present(left.term), at),
            Err(Why::Closed) => {
                return self.cannot(
                    &Cannot::new(base, Why::Closed, Kind::Refused),
                    vec![whole],
                    at,
                );
            }
            Err(why) => {
                return self.cannot(&Cannot::new(base, why, Kind::ByAnything), vec![whole], at);
            }
        };
        let mut terms = Vec::with_capacity(values.len());
        for value in &values {
            let cannot = match constant::read(value, left.ty, self.definitions.complete) {
                Read::Of(term) => {
                    terms.push(term);
                    continue;
                }
                Read::AList => Cannot::new(value, Why::Unresolved, Kind::ByAnything),
                Read::TooGreat => Cannot::new(base, Why::Unsupported, Kind::ByAnything),
                Read::Refused => {
                    return self.cannot(
                        &Cannot::new(base, Why::Closed, Kind::Refused),
                        vec![whole],
                        at,
                    );
                }
            };
            return self.cannot(&cannot, vec![left.term], at);
        }
        let mut modifier = operator.modifier;
        if left.many.ignores_modifiers() && (modifier.is_some() || left.many == Many::Nets) {
            terms.truncate(1);
            modifier = None;
        }
        let how = how(&left, base, modifier.unwrap_or(Join::Any), modifier, test);
        let released = self.never_in(&left, base);
        let typed = (left.ty == Ty::Unknown)
            .then(|| typed(&how, &values))
            .flatten();
        let tested = left.term.again();
        let made = self.put_together(left.term, left.may_be_empty, how, terms, at);
        if let Some((how, terms)) = typed {
            let why = self.session.profile.unknown("field_type");
            let other = self.put_together(tested, false, how, terms, at);
            return self.placed(Predicate::open(&why, made, other), at);
        }
        if released {
            let why = self.session.profile.unknown("in_of_numbers");
            let never = self.truth_of_nothing(at);
            return self.placed(Predicate::open(&why, made, never), at);
        }
        made
    }

    /// Whether this is an `in` that released versions of Falco find no value
    /// with: they compare the length of the value too, and take it to be 0.
    fn never_in(&self, left: &Operand, base: &str) -> bool {
        match (left.many, left.ty) {
            (Many::Ends, Ty::Address) => base == "in",
            (Many::Ancestors, Ty::Number { .. }) => matches!(base, "in" | "intersects"),
            _ => false,
        }
    }

    /// The test of a field with its values.
    fn put_together(
        &mut self,
        left: Term,
        may_be_empty: bool,
        how: How,
        terms: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        const VALUE: &str = "of";
        if how.join == Join::One {
            if terms.len() > 1 {
                return self.exactly_one(left, how, terms, at);
            }
            let one = How {
                join: Join::Any,
                ..how
            };
            return self.placed(one.of(left, terms), at);
        }
        if may_be_empty && matches!(how.elements, Some(Elements::All)) {
            // Every one of no values is in the set.
            let one = How {
                elements: None,
                ..how
            };
            let each = self.placed(one.of(Term::element(VALUE), terms), at);
            let every = self.placed(Predicate::every(left, VALUE, each), at);
            return self.placed(Predicate::settle(every), at);
        }
        self.placed(how.of(left, terms), at)
    }

    /// `oneof`: the number of values the test holds of is one.
    fn exactly_one(&mut self, left: Term, how: How, values: Vec<Term>, at: ByteSpan) -> Predicate {
        const VALUE: &str = "value";
        let one = How {
            join: Join::Any,
            ..how
        };
        let holds = self.placed(one.of(left, vec![Term::element(VALUE)]), at);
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
        operator: Operator,
        right: Operand,
        at: ByteSpan,
        whole: Term,
    ) -> Predicate {
        let member = matches!(base, "in" | "intersects");
        let allowed = !left.no_rhs
            && !right.no_rhs
            && !matches!(base, "pmatch" | "regex")
            && left.ty != Ty::Network
            && (left.ty == Ty::Unknown
                || right.ty == Ty::Unknown
                || (left.declared == right.declared && left.many == right.many))
            && operator.modifier.is_none()
            && operator.sign.compares(left.ty)
            && (member || (left.many == Many::One && right.many == Many::One));
        if !allowed {
            return self.cannot(
                &Cannot::new(base, Why::Closed, Kind::Refused),
                vec![whole],
                at,
            );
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
                let cannot = Cannot::new(base, Why::Unsupported, Kind::ByAnything);
                return self.cannot(&cannot, vec![left.term, right.term], at);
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
            converted: read_as(left.ty, test),
        };
        self.placed(how.of(left.term, vec![right.term]), at)
    }
}
