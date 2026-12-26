//! Calls of the functions of one row.
//!
//! What is proved: a call gives what `meaning` says of the values of its arguments. A
//! function that a module does not compute is a box of them.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::{Function, Literal, Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::kind::{bucketed, kind_of, maybe_nan, number};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
use crate::form::{Choice, Constant, Op, Predicate, Term, Why, int};
use crate::placed::{both, present, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
use crate::words::{Case, Depends, Dialect, Span, Truth};

/// The whole number that an argument is as written.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        meaning::written_int(*of) == match r { Some(n) => Some(n as int), None => None },
)]
fn written_int(of: &Part) -> Option<i64> {
    match &of.says {
        Says::Literal(Literal::Number(digits)) => match number(digits) {
            Some(Constant::Int(n)) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// The text that an argument is as written.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        meaning::written_text(*of) == match r { Some(text) => Some(text@), None => None },
)]
fn written_text(of: &Part) -> Option<&str> {
    match &of.says {
        Says::Literal(Literal::Text(text)) => Some(text),
        _ => None,
    }
}

/// A replacement as the module writes it.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        meaning::replacement(of@) == match r { Some(text) => Some(text@), None => None },
)]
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

#[verus_verify]
impl Lower<'_, '_> {
    /// What a call gives, from its arguments and their values. `time` is what a
    /// `timebucket` reads: the first of two arguments as a time, or the event's.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), worth(w, time, here, t)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && worth(w, time, here, t) && terms.len() == args.len()
                    ==> worth(w, r, here, meaning::called(q, f, name@, args@, vs, t, at)),
    )]
    pub fn call(
        &self,
        f: Function,
        name: &str,
        args: &[Part],
        terms: Vec<Term>,
        time: Term,
        at: ByteSpan,
    ) -> Term {
        let (why, reads) = match f {
            Function::Located => (Why::Closed, Depends::Outside),
            Function::Computed => (Why::Unsupported, Depends::Args),
            Function::Listed => (Why::Closed, Depends::Args),
            Function::Unlisted => (Why::Unresolved, Depends::Args),
            _ => {
                if let Some(test) = self.tested(f, args, &terms, at) {
                    return self.bool(test, at);
                }
                return match self.given(f, args, &terms, time, at) {
                    Some(made) => term(self.s, made, at),
                    None => self.boxed(name, Why::Unsupported, at),
                };
            }
        };
        self.answered(name, why, reads, terms, at)
    }

    /// Whether an address is in one of these networks.
    #[verus_verify(external_body)]
    fn in_one(&self, of: Term, networks: &[&str], at: ByteSpan) -> Predicate {
        let networks = networks.iter().map(|of| self.text(of, at)).collect();
        let test = Predicate::test(of, Op::Cidr, networks, Truth::False);
        put(self.s, test, at)
    }

    /// A function that is a test.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && terms.len() == args.len()
                    ==> match (r, meaning::tested(q, f, args@, vs)) {
                        (Some(is), Some(so)) => true_when(w, is, here, so),
                        (None, None) => true,
                        _ => false,
                    },
    )]
    pub fn tested(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        at: ByteSpan,
    ) -> Option<Predicate> {
        let count = if matches!(f, Function::InSubnet) {
            2
        } else {
            1
        };
        if terms.len() != count || args.len() != count {
            return None;
        }
        let of = terms[0].again();
        Some(match f {
            Function::Bool => self.truthy_bool(maybe_nan(&args[0]), of, at),
            Function::IsEmpty => {
                let empty = vec![self.text("", at)];
                self.or_absent(of, Op::Eq(None), empty, at)
            }
            Function::IsBlank => {
                let ascii = self.text(r"^[ \t\n\r\f]*$", at);
                let unicode = self.text(
                    r"^[\t-\r \u001c-\u001f\u0085\u00a0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]*$",
                    at,
                );
                let pattern = vec![self.either_term("blank", ascii, unicode, at)];
                let op = Op::Regex(Case::Exact.into(), Dialect::Java, "", Span::Whole);
                self.or_absent(of, op, pattern, at)
            }
            Function::IsIp => self.in_one(of, &["0.0.0.0/0", "::/0"], at),
            Function::IsIpv4 => self.in_one(of, &["0.0.0.0/0"], at),
            Function::IsIpv6 => self.in_one(of, &["::/0"], at),
            Function::InSubnet => {
                let networks = vec![terms[1].again()];
                put(
                    self.s,
                    Predicate::test(of, Op::Cidr, networks, Truth::False),
                    at,
                )
            }
            Function::IsRfc1918 => self.in_one(
                of,
                &[
                    "10.0.0.0/8",
                    "172.16.0.0/12",
                    "192.168.0.0/16",
                    "127.0.0.0/8",
                ],
                at,
            ),
            Function::IsRfc4193 => self.in_one(of, &["fc00::/7"], at),
            _ => return None,
        })
    }

    /// A test that a value passes too that is not there.
    #[verus_verify(external_body)]
    fn or_absent(&self, of: Term, op: Op, values: Vec<Term>, at: ByteSpan) -> Predicate {
        put(self.s, Predicate::test(of, op, values, Truth::True), at)
    }

    /// `min(a, b)`, `max(a, b)`: what they give when one is null is open.
    #[verus_verify(external_body)]
    fn extreme(&self, function: &str, a: &Term, b: &Term, at: ByteSpan) -> Term {
        let made = || term(self.s, Term::call(function, vec![a.again(), b.again()]), at);
        let there = both(
            self.s,
            present(self.s, a.again(), at),
            present(self.s, b.again(), at),
            at,
        );
        let strict = term(self.s, Term::choose(vec![(there, made())], None), at);
        self.either_term("least-missing", made(), strict, at)
    }

    /// `trim`, of white space or of these characters.
    #[verus_verify(external_body)]
    fn trimmed(&self, side: &str, args: &[Part], terms: &[Term]) -> Option<Term> {
        let made = |chars: Option<&str>| {
            let made = Term::call("trim", vec![terms[0].again()]).with("side", side);
            match chars {
                Some(chars) => made.with("chars", chars),
                None => made,
            }
        };
        match args {
            [_] => Some(made(None)),
            [_, chars] => Some(made(Some(written_text(chars)?))),
            _ => None,
        }
    }

    /// A function of a value.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>, t: Value|
                #![trigger self.fits(q, w, here), all_worth(w, terms@, here, vs), worth(w, time, here, t)]
                self.fits(q, w, here) && all_worth(w, terms@, here, vs) && worth(w, time, here, t) && terms.len() == args.len()
                    ==> match (r, meaning::given(q, f, args@, vs, t)) {
                        (Some(made), Some(v)) => worth(w, made, here, v),
                        (None, None) => true,
                        _ => false,
                    },
    )]
    fn given(
        &self,
        f: Function,
        args: &[Part],
        terms: &[Term],
        time: Term,
        at: ByteSpan,
    ) -> Option<Term> {
        let all = || terms.iter().map(Term::again).collect::<Vec<_>>();
        let of_one = |name: &str| (args.len() == 1).then(|| Term::call(name, all()));
        let of_two = |name: &str| (args.len() == 2).then(|| Term::call(name, all()));
        let unit = || Choice::open(&self.unknown("length-unit"), "utf16", "char");
        let mapping = || Choice::open(&self.unknown("case-mapping"), Case::Simple, Case::Full);
        match f {
            Function::Abs => of_one("abs"),
            Function::Ceiling => of_one("ceil"),
            Function::Floor => of_one("floor"),
            Function::Sqrt => of_one("sqrt"),
            Function::Exp => of_one("exp"),
            Function::Ln => of_one("log"),
            Function::Pow => of_two("pow"),
            Function::Log => {
                let base = match args {
                    [_] => 10,
                    [_, base] => written_int(base).filter(|base| *base > 1)?,
                    _ => return None,
                };
                Some(Term::call("log", vec![terms[0].again()]).with("base", int(base)))
            }
            Function::Min if args.len() == 2 => {
                Some(self.extreme("least", &terms[0], &terms[1], at))
            }
            Function::Max if args.len() == 2 => {
                Some(self.extreme("greatest", &terms[0], &terms[1], at))
            }
            Function::Len => of_one("length").map(|made| made.with("unit", unit())),
            Function::Lower => of_one("lower").map(|made| made.with("case", mapping())),
            Function::Upper => of_one("upper").map(|made| made.with("case", mapping())),
            Function::Trim => self.trimmed("both", args, terms),
            Function::TrimStart => self.trimmed("start", args, terms),
            Function::TrimEnd => self.trimmed("end", args, terms),
            Function::Substr if args.len() == 2 || args.len() == 3 => {
                for bound in &args[1..] {
                    if written_int(bound)? < 0 {
                        return None;
                    }
                }
                Some(Term::call("substring", all()).with("unit", unit()))
            }
            Function::Replace if args.len() == 3 => {
                let (pattern, new) = (written_text(&args[1])?, written_text(&args[2])?);
                let new = replacement(new)?;
                if pattern.is_empty() {
                    return None;
                }
                let of = vec![
                    terms[0].again(),
                    self.text(pattern, at),
                    self.text(&new, at),
                ];
                Some(
                    Term::call("replace", of)
                        .with("dialect", "re2")
                        .with("case", self.folding(false))
                        .with("first", false),
                )
            }
            Function::Text => of_one("cast").map(|made| made.with("to", "string")),
            Function::Number if args.len() == 1 => {
                let of = self.share(terms[0].again(), "$value", at);
                let there = present(self.s, of.read.again(), at);
                let read = Term::call("cast", vec![of.read.again()]).with("to", "real");
                let read = self.or_nan(term(self.s, read, at), at);
                let zero = self.constant(Constant::Int(0), at);
                let made = self.choose(there, read, zero, at);
                Some(self.unshare(of, made, at))
            }
            Function::Bucket => {
                let first = if args.is_empty() {
                    None
                } else {
                    kind_of(&args[0])
                };
                let width = bucketed(args, first)?;
                Some(Term::call("bin", vec![time]).with("width", width))
            }
            _ => None,
        }
    }
}
