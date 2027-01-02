//! `urldecode`, of whose meaning nothing is proved (that it ends and leaves the lowering as it
//! was is), and what `sed` replaces.
#[cfg(verus_keep_ghost)]
use super::base_test;
#[cfg(verus_keep_ghost)]
use super::called_said::lemma_argument_smaller;
#[cfg(verus_keep_ghost)]
use super::finds::bare_of;
#[cfg(verus_keep_ghost)]
use super::replaced::is_flat;
use super::replaced::one_or;
use super::swaps;
use super::{Made, Val, is, matches, pattern};
#[cfg(verus_keep_ghost)]
use super::{cut_free, is_call, made_said};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::compared::{lemma_asked, lemma_both, lemma_exists_one, says_when, tested_as};
use crate::spl::plain::Expr;
use crate::spl::table::{Kind, Table};
use crate::spl::time::characters;
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::filled;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::Match;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, listed, one};
use vstd::prelude::*;

#[verus_verify]
impl Lowering<'_> {
    /// `urldecode`, of which the proof says nothing (`is_covered` leaves it out): that it
    /// ends, and that the lowering stays as it was.
    #[verus_spec(
        requires
            is_call(*of, name@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
        decreases *of, 0int,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the contract names the expression")
    )]
    pub(super) fn coded_texts(
        &mut self,
        of: &Expr,
        name: &str,
        args: &[Expr],
        table: &Table,
    ) -> Option<Made> {
        proof! { old(self).lemma_aside_self(); }
        if name != "urldecode" || args.len() != 1 {
            return None;
        }
        proof! { lemma_argument_smaller(*of, 0); }
        // What is broken stays and the rest is decoded, which no function of the module does.
        let of = self.value(&args[0], table).plain();
        // A `%` that two hexadecimal digits do not follow.
        let broken = matches(
            of.again(),
            "%([^0-9A-Fa-f]|[0-9A-Fa-f][^0-9A-Fa-f]|[0-9A-Fa-f]?$)",
        );
        let stays = self.boxed("eval", name, vec![Argument::Of(of.again())]);
        let decoded = Term::call("url_decode", vec![of])
            .with("plus", "space")
            .with("on_fail", "missing");
        let of = Term::choose(vec![(broken, Term::boxed(stays))], Some(decoded));
        Some(Made::Value(Val::made(of, Kind::Str)))
    }
}

/// `\1` as the module writes a group, and a dollar sign as it writes one.
#[verus_spec(r =>
    ensures
        r@ == swaps::grouped(of@),
        forall|m: Match| #[trigger] filled(r@, m) == swaps::put_groups(of@, m),
)]
pub(in crate::spl) fn groups(of: &str) -> String {
    let s = characters(of);
    let mut out = String::new();
    let mut i = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(out@ + swaps::grouped(s@) =~= swaps::grouped(s@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == of@,
            out@ + swaps::grouped(s@.skip(i as int)) == swaps::grouped(of@),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        proof_decl! { let ghost (had, rest) = (out@, s@.skip(i as int)); }
        proof! {
            assert(rest.skip(1) =~= s@.skip(i + 1));
            if i + 1 < s@.len() {
                assert(rest.skip(2) =~= s@.skip(i + 2));
            }
        }
        if c == '$' {
            out.push('$');
            out.push('$');
            i += 1;
        } else if c == '\\' && i + 1 < s.len() && s[i + 1].is_ascii_digit() {
            out.push('$');
            out.push('{');
            out.push(s[i + 1]);
            out.push('}');
            i += 2;
        } else {
            out.push(c);
            i += 1;
        }
        proof! { assert(out@ + swaps::grouped(s@.skip(i as int)) =~= had + swaps::grouped(rest)); }
    }
    proof! {
        assert(out@ =~= swaps::grouped(of@));
        assert forall|m: Match| #[trigger] filled(out@, m) == swaps::put_groups(of@, m) by {
            swaps::lemma_grouped(of@, m);
        }
    }
    out
}

verus! {

/// Whether a pattern may match an empty text, by its characters: it has one of `*?|^${(`, or none.
pub(in crate::spl) open spec fn stays_empty(bare: Text) -> bool {
    bare.len() == 0 || exists|i: int| 0 <= i < bare.len() && may_match_nothing(#[trigger] bare[i])
}

pub(in crate::spl) open spec fn may_match_nothing(c: char) -> bool {
    c == '*' || c == '?' || c == '|' || c == '^' || c == '$' || c == '{' || c == '('
}

/// What [`swapped`] gives of a value.
pub(in crate::spl) open spec fn replaced_of(
    v: Value,
    regex: Text,
    new: Text,
    first: bool,
) -> Value {
    if stays_empty(bare_of(regex)) && as_text(v) == Some(Seq::<char>::empty()) {
        v
    } else if first {
        swaps::first_swapped_in(v, regex, new)
    } else {
        swaps::swapped_in(v, regex, new)
    }
}

/// A value that is one of a field is equal to the empty text where its text is empty.
#[verifier::spinoff_prover]
proof fn lemma_equal_empty(e: Env, own: Map<Text, Text>, u: Value)
    requires
        is_flat(u),
    ensures
        (compare(e, own, asking(means::Op::Eq, Case::Exact, None), u, Value::Str(""@)) is True) == (
        as_text(u) == Some(Seq::<char>::empty())),
{
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    reveal_with_fuel(one, 2);
    reveal_with_fuel(key, 2);
}

} // verus!
/// Whether a pattern may match an empty text ([`stays_empty`]).
#[verus_spec(r =>
    ensures
        r == stays_empty(bare@),
)]
fn may_stay_empty(bare: &str) -> bool {
    let s = characters(bare);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == bare@,
            forall|j: int| 0 <= j < i ==> !may_match_nothing(#[trigger] s@[j]),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        if c == '*' || c == '?' || c == '|' || c == '^' || c == '$' || c == '{' || c == '(' {
            proof! { assert(may_match_nothing(s@[i as int])); }
            return true;
        }
        i += 1;
    }
    s.is_empty()
}

/// A text with what a pattern matches replaced. An empty text stays, also where
/// the pattern would match it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v && !(v is List)
            && (stays_empty(bare_of(regex@)) ==> is_flat(v))
            ==> worth(w, r, at, replaced_of(v, regex@, new@, first)),
)]
pub(in crate::spl) fn swapped(of: Term, regex: &str, new: &str, first: bool) -> Term {
    let (what, _) = pattern(regex);
    let given = of.again();
    proof_decl! { let ghost own = given; }
    let swap = if first {
        swaps::swap_first(given, regex, new)
    } else {
        swaps::swap(given, regex, new)
    };
    if !may_stay_empty(what) {
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && one(v) == v
                implies worth(w, swap, at, replaced_of(v, regex@, new@, first)) by {
                assert(worth(w, own, at, v));
            }
        }
        return swap;
    }
    let empty = equals_empty(&of);
    proof_decl! { let ghost (test, kept, swapped) = (empty, of, swap); }
    let r = one_or(empty, of, swap);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, kept, at, v) && one(v) == v && !(v is List)
            && is_flat(v) implies worth(w, r, at, replaced_of(v, regex@, new@, first)) by {
            let holds = as_text(v) == Some(Seq::<char>::empty());
            assert(worth(w, own, at, v));
            assert(true_when(w, test, at, holds));
            assert(worth(w, swapped, at, if first {
                swaps::first_swapped_in(v, regex@, new@)
            } else {
                swaps::swapped_in(v, regex@, new@)
            }));
            assert(one_case(w, test, kept, at, holds, v));
        }
    }
    r
}

/// Whether a value is the empty text, as `swapped` asks.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && is_flat(v)
            ==> true_when(w, r, at, as_text(v) == Some(Seq::<char>::empty())),
)]
fn equals_empty(of: &Term) -> Predicate {
    let tested = of.again();
    let none = Term::text("");
    proof_decl! { let ghost (left, right) = (tested, none); }
    let op = Op::Eq(None);
    let r = is(tested, op, none);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        lemma_asked(r.formal(), left.formal(), op, right.formal());
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && is_flat(v)
            implies true_when(w, r, at, as_text(v) == Some(Seq::<char>::empty())) by {
            assert(worth(w, left, at, v));
            lemma_text_worth(w, right, at, ""@);
            lemma_empty_found(w, at, r.formal(), left, right, op, v);
        }
    }
    r
}

verus! {

/// What the test says, of the value and of the empty text.
#[verifier::spinoff_prover]
proof fn lemma_empty_found(
    w: World,
    at: Scope,
    j: formal::Json,
    of: Term,
    given: Term,
    op: Op,
    v: Value,
)
    requires
        op == Op::Eq(None),
        tested_as(j, base_test(of.formal(), op, given.formal()), None, false),
        worth(w, of, at, v),
        worth(w, given, at, Value::Str(""@)),
        is_flat(v),
    ensures
        says_when(w, j, at, as_text(v) == Some(Seq::<char>::empty())),
{
    hide(compare);
    let b = Value::Str(""@);
    let (e, names) = (w.env, w.module.tokenizers);
    let p = asking(means::Op::Eq, Case::Exact, None);
    lemma_both(w, at, j, of, given, op, means::Op::Eq, Case::Exact, None, v, b);
    let taken = |x: Value| compare(e, names, p, x, b) is True;
    lemma_exists_one(e, names, p, b, v, taken);
    lemma_equal_empty(e, names, v);
    assert(one(v) == v);
    if v is Missing {
        lemma_missing_equal(e, names, p);
        assert forall|i: int| 0 <= i < listed(v).len() implies !taken(#[trigger] listed(v)[i]) by {
            assert(listed(v)[i] == v);
        }
    } else {
        assert(listed(v) =~= seq![v]);
        assert(listed(v)[0] == v);
    }
}

proof fn lemma_missing_equal(e: Env, own: Map<Text, Text>, p: means::Test)
    ensures
        !(compare(e, own, p, Value::Missing, Value::Str(""@)) is True),
{
}

} // verus!
