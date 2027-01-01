//! `mvzip`: the values of two in pairs, each pair one text.
use super::Val;
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller};
use super::listed::as_held;
#[cfg(verus_keep_ghost)]
use super::said::lemma_value_said_stays;
#[cfg(verus_keep_ghost)]
use super::sides::told_both;
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::zipped_said::{
    is_zipped, joins_pair, lemma_the_element, lemma_the_text, lemma_zip, lemma_zip_said,
    lemma_zip_term, pair_text, separator, zip_made, zip_of,
};
#[cfg(verus_keep_ghost)]
use super::{Made, Meant, cut_free, lemma_cut_free_chain, made_said, value_said};
use crate::called::{join, mapped, plain_call};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_worth, per_text, together};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::spl::Lowering;
use crate::spl::plain::{Expr, Says};
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Function;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The names of the functions of the module that are called here.
#[cfg(verus_keep_ghost)]
macro_rules! called_here {
    () => { letters!["split" "join" "size" "list" "get" "concat" "least" "slice" "list_sort"
        "list_distinct" "list_concat" "list_zip" "index_of"] };
}

/// What a call of `mvzip` writes between the two of a pair.
#[verus_spec(r =>
    ensures
        r matches Some(by) ==> is_zipped(name@, args@) && by@ == separator(args@),
        r is None ==> !is_zipped(name@, args@),
)]
pub(super) fn zipped_by<'a>(name: &str, args: &'a [Expr]) -> Option<&'a str> {
    if name != "mvzip" {
        return None;
    }
    if args.len() == 2 {
        return Some(",");
    }
    if args.len() != 3 {
        return None;
    }
    match &args[2].says {
        Says::Text(by) => Some(by.as_str()),
        _ => None,
    }
}

/// The values of two in pairs, as far as the shorter goes.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value, u: Value| #[trigger] two_worth(w, a, b, at, v, u)
            ==> worth(w, r, at, zip_made(v, u)),
)]
fn paired(a: Term, b: Term) -> Term {
    proof! { called_here!(); }
    let args = vec![a, b];
    proof_decl! { let ghost given = args@; }
    let r = plain_call("list_zip", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value, u: Value| #[trigger] two_worth(w, a, b, at, v, u)
            implies worth(w, r, at, zip_made(v, u)) by {
            lemma_zip(w.env, v, u);
            lemma_call_worth(w, r, Function::ListZip, given, at, seq![v, u], zip_made(v, u));
        }
    }
    r
}

/// The text of a pair, which is read as `it`.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] joins_pair(w, r, at, by@),
)]
fn pair_joined(by: &str) -> Term {
    let it = Term::element("it");
    let sign = Term::text(by);
    proof_decl! { let ghost (read, written) = (it, sign); }
    let r = join(it, sign);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] joins_pair(w, r, at, by@) by {
            assert forall|x: Value| one(x) == x implies worth(w, r, #[trigger] at.element(0, "it"@, x), pair_text(by@)(x)) by {
                let here = at.element(0, "it"@, x);
                lemma_the_element(w, read, at, "it"@, x);
                lemma_the_text(w, written, here, by@);
                assert(worth(w, r, here, per_text(Value::Str(by@), |by: Seq<char>| together(listed(x), by))));
            }
        }
    }
    r
}

/// The texts of the pairs as Splunk has them.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, x: Meant, y: Meant| #[trigger] told_both(*a, *b, w, at, x, y)
            ==> worth(w, r, at, zip_of(x, y, by@)),
)]
fn zip_term(a: &Val, b: &Val, by: &str) -> Term {
    let left = a.plain();
    let right = b.plain();
    proof_decl! { let ghost (one, two) = (left, right); }
    let both = paired(left, right);
    proof_decl! { let ghost of = both; }
    let make = pair_joined(by);
    proof_decl! { let ghost body = make; }
    let texts = mapped(both, "it", make);
    proof_decl! { let ghost all = texts; }
    let r = as_held(texts);
    proof! {
        assert forall|w: World, at: Scope, x: Meant, y: Meant| #[trigger] told_both(*a, *b, w, at, x, y)
            implies worth(w, r, at, zip_of(x, y, by@)) by {
            assert(joins_pair(w, body, at, by@));
            lemma_zip_term(*a, *b, (one, two), of, body, all, w, at, x, y, by@);
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// `mvzip(a, b)` and `mvzip(a, b, "…")`.
    #[verus_spec(r =>
        requires
            calls_it(*of, "mvzip"@, args@),
            is_zipped("mvzip"@, args@),
            by@ == separator(args@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn zip_call(&mut self, of: &Expr, args: &[Expr], by: &str, table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! {
            lemma_argument_smaller(*of, 0);
            lemma_argument_smaller(*of, 1);
        }
        let a = self.value(&args[0], table);
        proof_decl! { let ghost before = *self; }
        let b = self.value(&args[1], table);
        let r = Val {
            term: zip_term(&a, &b, by),
            kind: Kind::Str,
            list: true,
            types: super::Types::of(Kind::Str),
            check: Check::Several,
            whole: false,
            whole_of: None,
        };
        proof! {
            self.lemma_aside_trans(before, start);
            if cut_free(*self, start) {
                lemma_cut_free_chain(start, before, *self);
                lemma_value_said_stays(before, start, *table, args@[1], b);
                assert(value_said(start, *table, args@[0], a));
                lemma_zip_said(start, *table, *of, args@, a, b, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}
