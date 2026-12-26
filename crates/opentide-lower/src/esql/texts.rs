//! The functions of texts that have code: `SUBSTRING`, `LOCATE`, `REPLACE`,
//! `HASH` and `FIELD_EXTRACT`.
//!
//! Verus: pending #5242

use opentide_esql::reading::Expr;

use super::expr::{Lower, Stands, lowercase, some_of_it, whole};
use super::value::{Ty, Val};
use crate::form::{Argument, Boxed, Op, Predicate, Term, Why};
use crate::words::{Case, Dialect, Truth};

impl Lower<'_> {
    /// `SUBSTRING`.
    // unproved(pending #5242)
    pub(super) fn substring(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.is_empty() || args.len() > 3 {
            return None;
        }
        let of = self.value(&args[0], stands).term;
        if args.len() < 2 {
            return None;
        }
        let start = self.value(&args[1], stands).int()?;
        let from = if start >= 0 {
            whole(if start > 1 { start - 1 } else { 0 })
        } else {
            let end = by_chars("length", vec![of.again()]);
            let from = Term::call("add", vec![end, whole(start)]);
            Term::call("greatest", vec![whole(0), from])
        };
        let mut given = vec![of, from];
        if args.len() > 2 {
            given.push(self.value(&args[2], stands).term);
        }
        Some(Val::one(by_chars("substring", given), Ty::Text))
    }

    /// `LOCATE` without a start.
    // unproved(pending #5242)
    pub(super) fn locate(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let of = self.value(&args[0], stands);
        let what = self.value(&args[1], stands);
        let there = Predicate::all(vec![single(&of), single(&what)]);
        let found = Term::call("index_of", vec![of.term, what.term]);
        let found = Term::call("add", vec![found, whole(1)]);
        let found = Term::call("coalesce", vec![found, whole(0)]);
        Some(Val::one(Term::choose(vec![(there, found)], None), Ty::Int))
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
        let column = Term::field(&dotted(field.column()?, &key), None);
        let values = Term::call("list_filter", vec![column])
            .with("as", "v")
            .with("where", Predicate::not(element_is("map")));
        let written = vec![Argument::Of(Term::element("v"))];
        let written = Boxed::new("FIELD_EXTRACT", Why::Unsupported, written);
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
// unproved(pending #5242)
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

/// The name of the column of a key of a field.
// unproved(pending #5242)
fn dotted(column: &str, key: &str) -> String {
    let mut of = String::from(column);
    of.push('.');
    of.push_str(key);
    of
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
// unproved(pending #5242)
fn algorithm_named(written: &str) -> String {
    lowercase(written).replace('-', "")
}

/// Whether a module has the algorithm.
// unproved(pending #5242)
fn is_hash(algorithm: &str) -> bool {
    algorithm == "md5" || algorithm == "sha1" || algorithm == "sha256" || algorithm == "sha512"
}
