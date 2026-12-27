//! The functions of texts that have code: `SUBSTRING`, `LOCATE`, `REPLACE`,
//! `HASH` and `FIELD_EXTRACT`.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;

use super::expr::{Lower, Stands, constant, joined, lowercase, pure, some_of_it, whole};
use super::once::{bound, held};
use super::value::{Ty, Val};
use crate::form::{Constant, Op, Predicate, Term};
use crate::words::{Case, Dialect, Truth};

impl Lower<'_> {
    /// `SUBSTRING`.
    // unproved(pending #5242)
    pub(super) fn substring(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.is_empty() || args.len() > 3 {
            return None;
        }
        let of = self.value(&args[0], stands);
        if args.len() < 2 {
            return None;
        }
        let start = self.value(&args[1], stands).int()?;
        let length = if args.len() > 2 {
            Some(self.value(&args[2], stands))
        } else {
            None
        };
        // A negative length fails, which is null with a warning.
        let written = length.as_ref().and_then(Val::int);
        if written.is_some_and(|n| n < 0) {
            self.s
                .leave_out(args[0].outer, "the answer is null whatever it says");
            return Some(constant(Constant::Missing, Ty::Null));
        }
        // A length that the text does not give is asked whether it is negative,
        // which writes it twice. Counting from the end writes the text twice.
        let guarded = length.is_some() && written.is_none();
        let mut given = vec![of];
        if let Some(length) = length {
            given.push(length);
        }
        let (mut given, held) = if start < 0 || guarded {
            held(given)
        } else {
            (given, Vec::new())
        };
        let length = if given.len() > 1 { given.pop() } else { None };
        let of = given.pop()?.term;
        let from = if start >= 0 {
            whole(if start > 1 { start - 1 } else { 0 })
        } else {
            let end = by_chars("length", vec![of.again()]);
            let from = Term::call("add", vec![end, whole(start)]);
            Term::call("greatest", vec![whole(0), from])
        };
        let mut parts = vec![of, from];
        let mut fits = None;
        if let Some(length) = length {
            if guarded {
                let none = vec![whole(0)];
                let test = Predicate::test(length.term.again(), Op::Ge, none, Truth::False);
                fits = Some(test);
            }
            parts.push(length.term);
        }
        let term = by_chars("substring", parts);
        let term = match fits {
            Some(fits) => Term::choose(vec![(fits, term)], None),
            None => term,
        };
        Some(Val::one(bound(term, held), Ty::Text))
    }

    /// `LOCATE` without a start.
    // unproved(pending #5242)
    pub(super) fn locate(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let of = self.value(&args[0], stands);
        let what = self.value(&args[1], stands);
        let (values, held) = held(vec![of, what]);
        let (of, what) = (&values[0], &values[1]);
        let there = Predicate::all(vec![single(of), single(what)]);
        let found = Term::call("index_of", vec![of.term.again(), what.term.again()]);
        let found = Term::call("add", vec![found, whole(1)]);
        let found = Term::call("coalesce", vec![found, whole(0)]);
        let term = bound(Term::choose(vec![(there, found)], None), held);
        Some(Val::one(term, Ty::Int))
    }

    /// `REPLACE`, whose pattern the query writes.
    // unproved(pending #5242)
    pub(super) fn replace(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 3 {
            return None;
        }
        let what = self.string(&args[1])?;
        let new = self.value(&args[2], stands);
        match new.text() {
            Some(text) if is_plain_replacement(text) => {}
            _ => return None,
        }
        let (what, case) = flagged(&what);
        let of = self.value(&args[0], stands).term;
        let term = Term::call("replace", vec![of, Term::text(what), new.term])
            .with("dialect", Dialect::Java)
            .with("case", case);
        Some(Val::one(term, Ty::Text))
    }

    /// `HASH` by an algorithm the query writes.
    // unproved(pending #5242)
    pub(super) fn hash(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let algorithm = algorithm_named(&self.string(&args[0])?);
        if !is_hash(&algorithm) {
            return None;
        }
        let of = self.value(&args[1], stands).term;
        let term = Term::call("hash", vec![of]).with("algorithm", algorithm.as_str());
        Some(Val::one(term, Ty::Text))
    }

    /// `FIELD_EXTRACT`. The index holds each value of a `flattened` field as a
    /// text, whatever the event had, and an object is no value. A fraction keeps
    /// the text of the event (`1.0`, `1.50`, `1e-05`), which its value does not
    /// say.
    // unproved(pending #5242)
    pub(super) fn field_extract(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let key = self.string(&args[1])?;
        let field = self.value(&args[0], stands);
        if field.one {
            return None;
        }
        let column = Term::field(&joined(field.column()?, '.', &key), None);
        let values = Term::call("list_filter", vec![column])
            .with("as", "v")
            .with("where", Predicate::not(element_is("map")));
        let written = pure("FIELD_EXTRACT", vec![Term::element("v")]);
        let odd = vec![(element_is("real"), Term::boxed(written))];
        let text = Term::call("cast", vec![Term::element("v")]).with("to", "string");
        let text = Term::choose(odd, Some(text));
        let all = Term::call("list_map", vec![values])
            .with("as", "v")
            .with("do", text);
        Some(some_of_it(all, Ty::Text))
    }
}

/// A call that counts in code points.
fn by_chars(name: &str, args: Vec<Term>) -> Term {
    Term::call(name, args).with("unit", "char")
}

/// Whether a value is there and is one: a list has no place in it that a text
/// would have.
// unproved(pending #5242)
fn single(of: &Val) -> Predicate {
    if of.one {
        Predicate::present(of.term.again())
    } else {
        let size = Term::call("size", vec![of.term.again()]);
        Predicate::test(size, Op::Eq(None), vec![whole(1)], Truth::False)
    }
}

/// Whether the element at hand is of a type.
// unproved(pending #5242)
fn element_is(ty: &str) -> Predicate {
    let of = Term::call("type_of", vec![Term::element("v")]);
    Predicate::test(of, Op::Eq(None), vec![Term::text(ty)], Truth::False)
}

/// Whether a new text says its groups and nothing else: `$1` is a group, and any
/// other `$` an error.
// unproved(pending #5242)
fn is_plain_replacement(new: &str) -> bool {
    !new.contains('\\')
        && new
            .split('$')
            .skip(1)
            .all(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
}

/// A pattern without its leading `(?i)`, and how it compares letters.
// unproved(pending #5242)
fn flagged(pattern: &str) -> (&str, Case) {
    match pattern.strip_prefix("(?i)") {
        Some(pattern) => (pattern, Case::Ascii),
        None => (pattern, Case::Exact),
    }
}

/// The name of an algorithm as a module has it, whatever its case and `-`.
fn algorithm_named(written: &str) -> String {
    lowercase(written).replace('-', "")
}

/// Whether a module has the algorithm.
// unproved(pending #5242)
fn is_hash(algorithm: &str) -> bool {
    algorithm == "md5" || algorithm == "sha1" || algorithm == "sha256" || algorithm == "sha512"
}
