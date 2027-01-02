//! What the proof of an expression's value rests on: the state that a part
//! leaves as it was, a term that says where the query writes it, and a
//! condition as a value.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Expr, Says, Sign};
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::Scope;
use opentide_semantics::function::{trimmed_end, trimmed_start};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred, term, visible};
use opentide_semantics::module as means;
use opentide_semantics::spelled::lemma_bool;
use opentide_semantics::text::{digits_value, fits as fits_number, leading, read_number, unsigned};
use opentide_semantics::truth::Truth;
use opentide_semantics::unicode::unicode_space;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::expr::{Lower, Stands};
use super::fits::{
    agrees_chain, agrees_chain_types, agrees_interval, agrees_number, agrees_opaque, agrees_range,
    agrees_read, bare, calendar, chain_step, cols_of, column_in, const_agrees, const_of,
    constant_truth, covered, digits_only, everywhere, finds_in, fits, gives_chain, gives_constant,
    gives_expr, gives_opaque, keeps, no_query, refused, representable, said_of, shaped, steady,
    steady_under, takes_row, truth_of, typed, unwraps, whole_literal, worth_of, written_only,
};
use super::meaning::{self, Asked};
use super::value::{Ty, Val};
use crate::form::{Argument, Boxed, Constant, Duration, Predicate, Term, Value as _};
use crate::made::{argument_says, box_says, dressed, lemma_dressed_term, plainly, says_term};
use crate::told::exact::{comes_to, may_be, only};
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
use crate::told::{alike, gives, value_in, worth};
use crate::told::{argument_gives, lemma_box_gives};
use crate::words::{Depends, OnFailure, Repeats};

verus! {

/// Two states that differ in nothing that a contract reads give the same
/// values.
pub(super) proof fn lemma_same_state(
    before: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    of: Expr,
    stands: Stands,
)
    requires
        keeps(before, after),
        gives_expr(after, r, of, stands),
    ensures
        gives_expr(before, r, of, stands),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    if !written_only(of) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            #![trigger fits(before, q, w, at), meaning::value(q, of)]
            fits(before, q, w, at) && covered(q, stands.choosing, of) && steady(
                q,
                stands,
                of,
            ) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            assert(fits(after, q, w, at));
            assert(worth_of(after, r, of, stands));
            assert(stays_worth(w, r.term, at, meaning::value(q, of)));
        }
    }
}

/// The same of a chain.
pub(super) proof fn lemma_same_chain(
    before: Lower<'_>,
    after: Lower<'_>,
    r: Val,
    of: Expr,
    n: int,
    stands: Stands,
)
    requires
        after.env == before.env,
        after.aggs is None <==> before.aggs is None,
        after.text@ == before.text@,
        gives_chain(after, r, of, n, stands),
    ensures
        gives_chain(before, r, of, n, stands),
{
}

/// Where a term is says nothing of what it gives.
pub(super) proof fn lemma_placed(l: Lower<'_>, before: Val, after: Val, of: Expr, stands: Stands)
    requires
        gives_expr(l, before, of, stands),
        bare(l, before, of, stands),
        dressed(after.term.formal(), before.term.formal()),
        !plainly(before.term.formal()) || plainly(after.term.formal()),
        after.ty == before.ty,
        after.one == before.one,
    ensures
        gives_expr(l, after, of, stands),
        bare(l, after, of, stands),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    reveal(bare);
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("bool");
    assert(get(after.term.formal(), "bool"@) == get(before.term.formal(), "bool"@));
    assert(get(after.term.formal(), "const"@) == get(before.term.formal(), "const"@));
    if !super::expr_proof::is_condition(of) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, after.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
                q,
                stands,
                of,
            ) implies const_agrees(after.term.formal(), meaning::value(q, of)) by {
            let held = stays_worth(w, before.term, at, meaning::value(q, of));
            assert(const_agrees(before.term.formal(), meaning::value(q, of)));
        }
        assert(unwraps(l, before, of, stands));
        assert(unwraps(l, after, of, stands));
    }
    assert(const_of(after.term) == const_of(before.term));
    assert(column_in(after.term) == column_in(before.term));
    if !written_only(of) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, after.term, at, meaning::value(q, of))]
            #![trigger fits(l, q, w, at), meaning::value(q, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, after.term, at, meaning::value(q, of))
            &&& after.one ==> !(meaning::value(q, of) is List)
        } by {
            assert(stays_worth(w, before.term, at, meaning::value(q, of)));
            lemma_placed_worth(w, before.term, after.term, at, meaning::value(q, of));
        }
    }
}

/// The same of one value.
proof fn lemma_placed_worth(w: World, before: Term, after: Term, at: Scope, v: Value)
    requires
        stays_worth(w, before, at, v),
        dressed(after.formal(), before.formal()),
    ensures
        stays_worth(w, after, at, v),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, after, here, v) by {
        assert(worth(w, before, here, v));
        assert forall|x: means::Term| #[trigger] says_term(after.formal(), x) implies gives(
            w,
            x,
            here,
            v,
        ) by {
            lemma_dressed_term(after.formal(), before.formal(), x);
        }
    }
}

/// A predicate as a value is its truth.
pub(super) proof fn lemma_as_value(w: World, p: Predicate, r: Term, at: Scope, truth: Truth)
    requires
        stays_truth(w, p, at, truth),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Bool(q) && crate::made::says(
                p.formal(),
                *q,
            )),
    ensures
        stays_worth(w, r, at, meaning::as_value(truth)),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        r,
        here,
        meaning::as_value(truth),
    ) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            here,
            meaning::as_value(truth),
        ) by {
            let q = x->Bool_0;
            assert(may_be(w, p, here, only(truth)));
            assert(comes_to(w, *q, here, only(truth)));
            reveal(comes_to);
            reveal(gives);
            assert forall|there: Scope| #[trigger] alike(there, here) implies (term(
                w,
                x,
                there,
            ) matches Ok(u) && u == meaning::as_value(truth)) by {
                assert(only(truth)(pred(w, *q, there)));
                lemma_bool(w, q, there);
            }
        }
    }
}

/// A predicate that comes to a truth value at a place is worth it there as a value.
pub(super) proof fn lemma_as_value_here(w: World, p: Predicate, r: Term, here: Scope, truth: Truth)
    requires
        may_be(w, p, here, only(truth)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Bool(q) && crate::made::says(
                p.formal(),
                *q,
            )),
    ensures
        worth(w, r, here, meaning::as_value(truth)),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        here,
        meaning::as_value(truth),
    ) by {
        let q = x->Bool_0;
        assert(comes_to(w, *q, here, only(truth)));
        reveal(comes_to);
        reveal(gives);
        assert forall|there: Scope| #[trigger] alike(there, here) implies (term(
            w,
            x,
            there,
        ) matches Ok(u) && u == meaning::as_value(truth)) by {
            assert(only(truth)(pred(w, *q, there)));
            lemma_bool(w, q, there);
        }
    }
}

/// Beside aggregates a term is asked for no more than to be one.
pub(super) proof fn lemma_beside_aggregates(l: Lower<'_>, r: Val, of: Expr, stands: Stands)
    requires
        l.aggs is Some,
        plainly(r.term.formal()),
    ensures
        gives_expr(l, r, of, stands),
{
}

/// A term that is no predicate and no constant says nothing as a condition.
pub(super) proof fn lemma_bare_plain(l: Lower<'_>, r: Val, of: Expr, stands: Stands)
    requires
        get(r.term.formal(), "bool"@) is None,
        get(r.term.formal(), "const"@) is None,
    ensures
        bare(l, r, of, stands),
{
    reveal(bare);
}

/// A constant that a value reads says of a condition what that value does.
pub(super) proof fn lemma_constant_truth(of: Constant)
    requires
        value_in(of) is Some,
    ensures
        constant_truth(of.says().0) == meaning::as_truth(value_in(of)->0),
{
}

/// The first operand of a chain is the chain after no step.
pub(super) proof fn lemma_chain_start(l: Lower<'_>, r: Val, of: Expr, stands: Stands)
    requires
        of.says matches Says::Chain(first, _) && gives_expr(l, r, *first, stands),
    ensures
        gives_chain(l, r, of, 0, stands),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    let cols = cols_of(l.env);
    let first = match of.says {
        Says::Chain(first, _) => *first,
        _ => of,
    };
    if l.aggs is None && typed(cols, of) {
        assert(agrees_read(of));
        assert(typed(cols, first));
        assert(!written_only(first));
        assert(shaped(cols, r, first));
        assert(meaning::chain_type(cols, of, 0) == meaning::type_of(cols, first));
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::chain_value(q, of, 0))]
        #![trigger fits(l, q, w, at), meaning::chain_value(q, of, 0)]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
        &&& stays_worth(w, r.term, at, meaning::chain_value(q, of, 0))
        &&& r.one ==> !(meaning::chain_value(q, of, 0) is List)
    } by {
        assert(typed(q.cols, of));
        assert(typed(cols, of));
        assert(covered(q, stands.choosing, first));
        assert(steady(q, stands, first));
        assert(meaning::chain_value(q, of, 0) == meaning::value(q, first));
        assert(worth_of(l, r, first, stands));
        assert(stays_worth(w, r.term, at, meaning::value(q, first)));
    }
}

/// A chain after all its steps is the chain.
pub(super) proof fn lemma_chain_end(l: Lower<'_>, r: Val, of: Expr, stands: Stands)
    requires
        of.says matches Says::Chain(_, rest) && gives_chain(l, r, of, rest@.len() as int, stands),
    ensures
        gives_expr(l, r, of, stands),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    let cols = cols_of(l.env);
    let n = match of.says {
        Says::Chain(_, rest) => rest@.len(),
        _ => 0,
    };
    if l.aggs is None && typed(cols, of) {
        assert(agrees_read(of));
        assert(n > 0);
        assert(meaning::type_of(cols, of) == meaning::chain_type(cols, of, n));
        assert(meaning::single(cols, of));
        assert(meaning::text_literal(of) is None);
        assert(whole_literal(of) is None);
        assert(shaped(cols, r, of));
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
        #![trigger fits(l, q, w, at), meaning::value(q, of)]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
        &&& stays_worth(w, r.term, at, meaning::value(q, of))
        &&& r.one ==> !(meaning::value(q, of) is List)
    } by {
        assert(typed(q.cols, of));
        assert(meaning::value(q, of) == meaning::chain_value(q, of, n));
        assert(stays_worth(w, r.term, at, meaning::chain_value(q, of, n)));
    }
}

/// Where the values of a condition read the same, so do those under it.
pub(super) proof fn lemma_steady_under(q: Asked, stands: Stands, of: Expr)
    requires
        steady(q, stands, of),
    ensures
        steady_under(q, stands, of),
    decreases of,
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies steady_under(
                q,
                stands,
                #[trigger] parts@[i],
            ) by {
                lemma_steady_under(q, stands, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies steady_under(
                q,
                stands,
                #[trigger] parts@[i],
            ) by {
                lemma_steady_under(q, stands, parts@[i]);
            }
        },
        Says::Not(x) => {
            lemma_steady_under(q, stands, *x);
        },
        Says::Compare(op, left, right) => {
            reveal(super::compared_said::reads_alike);
            reveal_with_fuel(super::fits::everywhere, 2);
        },
        _ => {},
    }
}

/// A condition that looks in no query asks nothing of the run.
pub(super) proof fn lemma_no_query(w: World, of: Expr)
    requires
        no_query(of),
    ensures
        finds_in(w, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies finds_in(
                w,
                #[trigger] parts@[i],
            ) by {
                lemma_no_query(w, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies finds_in(
                w,
                #[trigger] parts@[i],
            ) by {
                lemma_no_query(w, parts@[i]);
            }
        },
        Says::Not(x) => lemma_no_query(w, *x),
        _ => {},
    }
}

/// Nor does one that stands in a value.
pub(super) proof fn lemma_steady_finds(q: Asked, stands: Stands, w: World, of: Expr)
    requires
        steady(q, stands, of),
    ensures
        finds_in(w, of),
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies finds_in(
                w,
                #[trigger] parts@[i],
            ) by {
                lemma_steady_finds(q, stands, w, parts@[i]);
            }
        },
        Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies finds_in(
                w,
                #[trigger] parts@[i],
            ) by {
                lemma_steady_finds(q, stands, w, parts@[i]);
            }
        },
        Says::Not(x) => lemma_steady_finds(q, stands, w, *x),
        _ => {},
    }
}

/// Whether an expression is a condition, whose value is its truth.
pub(super) open spec fn is_condition(of: Expr) -> bool {
    of.says is Compare || of.says is All || of.says is Any || of.says is Not || of.says is In
        || of.says is InQuery || of.says is InTuples || of.says is IsNull || of.says is Like
        || of.says is Match
}

/// The predicate of a condition, as a value, is the value of the condition.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_condition_value(
    l: Lower<'_>,
    p: Predicate,
    r: Val,
    of: Expr,
    stands: Stands,
)
    requires
        is_condition(of),
        truth_of(
            l,
            p,
            of,
            Stands { choosing: stands.choosing, several: stands.several, under_not: false },
        ),
        r.ty == Ty::Bool,
        r.one,
        plainly(r.term.formal()),
        const_of(r.term) is None,
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Bool(q) && crate::made::says(
                p.formal(),
                *q,
            )),
    ensures
        gives_expr(l, r, of, stands),
        bare(l, r, of, stands),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    reveal(bare);
    let cols = cols_of(l.env);
    let cleared = Stands { choosing: stands.choosing, several: stands.several, under_not: false };
    if l.aggs is None && typed(cols, of) {
        assert(meaning::type_of(cols, of) == Ty::Bool);
        assert(meaning::single(cols, of));
        assert(meaning::text_literal(of) is None);
        assert(whole_literal(of) is None);
        assert(shaped(cols, r, of));
    }
    lemma_condition_worth(l, p, r, of, stands);
}

/// The same of the value, at every question.
#[verifier::spinoff_prover]
proof fn lemma_condition_worth(l: Lower<'_>, p: Predicate, r: Val, of: Expr, stands: Stands)
    requires
        is_condition(of),
        truth_of(
            l,
            p,
            of,
            Stands { choosing: stands.choosing, several: stands.several, under_not: false },
        ),
        r.one,
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Bool(q) && crate::made::says(
                p.formal(),
                *q,
            )),
    ensures
        worth_of(l, r, of, stands),
{
    hide(truth_of);
    hide(fits);
    hide(covered);
    hide(steady);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
        &&& stays_worth(w, r.term, at, meaning::value(q, of))
        &&& r.one ==> !(meaning::value(q, of) is List)
    } by {
        lemma_condition_question(l, p, r, of, stands, q, w, at);
    }
}

/// The same of one question.
proof fn lemma_condition_question(
    l: Lower<'_>,
    p: Predicate,
    r: Val,
    of: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        is_condition(of),
        truth_of(
            l,
            p,
            of,
            Stands { choosing: stands.choosing, several: stands.several, under_not: false },
        ),
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Bool(c) && crate::made::says(
                p.formal(),
                *c,
            )),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        !(meaning::value(q, of) is List),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    let cleared = Stands { choosing: stands.choosing, several: stands.several, under_not: false };
    lemma_steady_under(q, cleared, of);
    lemma_steady_finds(q, stands, w, of);
    lemma_said(q, of, stands);
    lemma_condition_is_truth(q, of);
    let truth = meaning::holds(q, of);
    assert(steady_under(q, cleared, of));
    assert(stays_truth(w, p, at, said_of(q, of, cleared)));
    lemma_as_value(w, p, r.term, at, truth);
}

/// Where the values read the same, the predicate of a condition says whether it
/// holds.
proof fn lemma_said(q: Asked, of: Expr, stands: Stands)
    requires
        is_condition(of),
        steady(q, stands, of),
    ensures
        said_of(
            q,
            of,
            Stands { choosing: stands.choosing, several: stands.several, under_not: false },
        ) == meaning::holds(q, of),
{
}

/// A condition's value is its truth.
proof fn lemma_condition_is_truth(q: Asked, of: Expr)
    requires
        is_condition(of),
    ensures
        meaning::as_value(meaning::holds(q, of)) == meaning::value(q, of),
        !(meaning::value(q, of) is List),
{
}

/// What a chain has after its first `n` steps, closed, so that a loop over the
/// steps carries it without what is in it.
#[verifier::opaque]
pub(super) open spec fn chain_so_far(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    n: int,
    stands: Stands,
) -> bool {
    gives_chain(l, r, of, n, stands)
}

/// Something that only the query's text says gives what it should, where no
/// more is known of the expression.
pub(super) proof fn lemma_opaque(l: Lower<'_>, r: Val, of: Expr, stands: Stands)
    requires
        gives_opaque(l, r, of),
        (of.says matches Says::Name(None)) || of.says is Parameter || of.says is Deep
            || written_only(of) || !typed(cols_of(l.env), of) || l.aggs is Some,
    ensures
        gives_expr(l, r, of, stands),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    let cols = cols_of(l.env);
    if l.aggs is None && !written_only(of) && typed(cols, of) {
        assert(meaning::type_of(cols, of) == Ty::Unknown);
        assert(meaning::text_literal(of) is None);
        assert(whole_literal(of) is None);
        assert(shaped(cols, r, of));
    }
    if !written_only(of) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            #![trigger fits(l, q, w, at), meaning::value(q, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            assert(typed(q.cols, of));
            assert(meaning::value(q, of) == meaning::opaque(q, of));
            reveal_with_fuel(everywhere, 1);
            assert(agrees_opaque(of));
        }
    }
}

/// Digits alone are read as the number they write, where it fits.
pub(super) proof fn lemma_read_digits(s: Text)
    requires
        s.len() > 0,
        digits_only(s),
    ensures
        fits_number(digits_value(s) as int) ==> read_number(s) == Some(
            Value::Int(digits_value(s) as int),
        ),
        !fits_number(digits_value(s) as int) ==> !(read_number(s) matches Some(Value::Int(_))),
{
    lemma_all_digits(s);
    assert(unsigned(s) == s);
    assert(s.skip(s.len() as int).len() == 0);
}

/// A text of digits is digits to its end.
proof fn lemma_all_digits(s: Text)
    requires
        digits_only(s),
    ensures
        leading(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.skip(1).len() implies '0' <= #[trigger] s.skip(1)[i]
            <= '9' by {
            assert(s.skip(1)[i] == s[i + 1]);
        }
        lemma_all_digits(s.skip(1));
    }
}

/// Digits and then something else lead a text as far as they go.
pub(super) proof fn lemma_digits_lead(s: Text, k: int)
    requires
        0 <= k <= s.len(),
        forall|i: int| 0 <= i < k ==> '0' <= #[trigger] s[i] <= '9',
        k < s.len() ==> !('0' <= s[k] <= '9'),
    ensures
        leading(s) == k,
    decreases k,
{
    if k > 0 {
        assert forall|i: int| 0 <= i < k - 1 implies '0' <= #[trigger] s.skip(1)[i] <= '9' by {
            assert(s.skip(1)[i] == s[i + 1]);
        }
        if k < s.len() {
            assert(s.skip(1)[k - 1] == s[k]);
        }
        lemma_digits_lead(s.skip(1), k - 1);
    }
}

/// A text without the blanks at its start is what follows them.
pub(super) proof fn lemma_blanks(s: Text, k: int, blank: spec_fn(char) -> bool)
    requires
        0 <= k <= s.len(),
        forall|c: char| #[trigger] blank(c) == unicode_space(c),
        forall|i: int| 0 <= i < k ==> unicode_space(#[trigger] s[i]),
        k < s.len() ==> !unicode_space(s[k]),
    ensures
        trimmed_start(s, blank) == s.skip(k),
    decreases k,
{
    if k > 0 {
        assert(blank(s[0]));
        assert forall|i: int| 0 <= i < k - 1 implies unicode_space(#[trigger] s.skip(1)[i]) by {
            assert(s.skip(1)[i] == s[i + 1]);
        }
        if k < s.len() {
            assert(s.skip(1)[k - 1] == s[k]);
        }
        lemma_blanks(s.skip(1), k - 1, blank);
        assert(s.skip(1).skip(k - 1) =~= s.skip(k));
    } else {
        if s.len() > 0 {
            assert(!blank(s[0]));
        }
        assert(s.skip(0) =~= s);
    }
}

/// A text with its blanks off at its start and then its end is the same with
/// its end off first.
proof fn lemma_strip_ends(s: Text, blank: spec_fn(char) -> bool)
    ensures
        trimmed_end(trimmed_start(trimmed_end(s, blank), blank), blank) == trimmed_end(
            trimmed_start(s, blank),
            blank,
        ),
    decreases s.len(),
{
    if s.len() > 0 && blank(s.last()) {
        lemma_strip_ends(s.drop_last(), blank);
        lemma_start_then_end(s, blank);
    }
}

/// A last blank goes whether the start goes first or the end.
proof fn lemma_start_then_end(s: Text, blank: spec_fn(char) -> bool)
    requires
        s.len() > 0,
        blank(s.last()),
    ensures
        trimmed_end(trimmed_start(s, blank), blank) == trimmed_end(
            trimmed_start(s.drop_last(), blank),
            blank,
        ),
    decreases s.len(),
{
    reveal_with_fuel(trimmed_start, 2);
    reveal_with_fuel(trimmed_end, 2);
    if blank(s[0]) {
        assert(trimmed_start(s, blank) == trimmed_start(s.skip(1), blank));
        if s.len() > 1 {
            lemma_start_then_end(s.skip(1), blank);
            assert(s.skip(1).drop_last() =~= s.drop_last().skip(1));
            assert(s.skip(1).last() == s.last());
            assert(s.drop_last()[0] == s[0]);
            assert(trimmed_start(s.drop_last(), blank) == trimmed_start(
                s.drop_last().skip(1),
                blank,
            ));
        } else {
            assert(s.skip(1) =~= Seq::<char>::empty());
            assert(s.drop_last() =~= Seq::<char>::empty());
        }
    } else {
        assert(s.len() > 1);
        assert(s.drop_last()[0] == s[0]);
        assert(trimmed_start(s, blank) == s);
        assert(trimmed_start(s.drop_last(), blank) == s.drop_last());
        assert(trimmed_end(s, blank) == trimmed_end(s.drop_last(), blank));
    }
}

/// The span of a text is that of the text without the blanks at its end.
pub(super) proof fn lemma_span_text_ends(s: Text)
    ensures
        meaning::span_text(s) == meaning::span_text(trimmed_end(s, |c: char| unicode_space(c))),
{
    lemma_strip_ends(s, |c: char| unicode_space(c));
}

/// The box of a part's text is what `meaning` asks, where it takes the row.
pub(super) proof fn lemma_opaque_box(l: Lower<'_>, of: Expr, b: Boxed, made: Term)
    requires
        b.name@ == meaning::source_at(l.text@, of.at),
        b.args@ == if takes_row(of) {
            seq![Argument::Row]
        } else {
            seq![]
        },
        b.reads == Some(Depends::Args),
        b.same_answer == Some(Repeats::Always),
        b.on_failure == Some(OnFailure::Missing),
        made.formal() == formal::Json::Object(b.says()),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                b,
                call,
            )),
    ensures
        const_of(made) is None,
        column_in(made) is None,
        get(made.formal(), "bool"@) is None,
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, made, at, meaning::opaque(q, of))]
            fits(l, q, w, at) && takes_row(of) ==> stays_worth(w, made, at, meaning::opaque(q, of)),
{
    reveal_strlit("box");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("bool");
    let says = b.says();
    assert(says.len() == 6);
    assert(says[0].0 == "box"@ && says[1].0 == "args"@ && says[2].0 == "why"@);
    assert(says[3].0 == "reads"@ && says[4].0 == "same_answer"@ && says[5].0 == "on_failure"@);
    reveal_with_fuel(member, 8);
    assert(member(says, "const"@) is None);
    assert(member(says, "field"@) is None);
    assert(member(says, "bool"@) is None);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, made, at, meaning::opaque(q, of))]
        fits(l, q, w, at) && takes_row(of) implies stays_worth(
        w,
        made,
        at,
        meaning::opaque(q, of),
    ) by {
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            made,
            here,
            meaning::opaque(q, of),
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
                w,
                x,
                here,
                meaning::opaque(q, of),
            ) by {
                let call = x->Opaque_0;
                let args = seq![Value::Map(visible(q.row))];
                assert(argument_says(b.args@[0], call.args[0]));
                assert(argument_gives(w, call.args[0], here, args[0]));
                lemma_box_gives(w, call, here, args);
            }
        }
    }
}

/// The box of `NOT` and a part's text is what the engine is asked of the part
/// under a `NOT`, where it takes the row.
pub(super) proof fn lemma_opaque_not_box(l: Lower<'_>, of: Expr, b: Boxed, made: Term)
    requires
        b.name@ == "NOT"@.push(' ') + meaning::source_at(l.text@, of.at),
        b.args@ == if takes_row(of) {
            seq![Argument::Row]
        } else {
            seq![]
        },
        b.reads == Some(Depends::Args),
        b.same_answer == Some(Repeats::Always),
        b.on_failure == Some(OnFailure::Missing),
        made.formal() == formal::Json::Object(b.says()),
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                b,
                call,
            )),
    ensures
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, made, at, super::compared_said::negated_asked(q, of))]
            fits(l, q, w, at) && takes_row(of) ==> stays_worth(
                w,
                made,
                at,
                super::compared_said::negated_asked(q, of),
            ),
{
    reveal_strlit("box");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("bool");
    let says = b.says();
    assert(says.len() == 6);
    assert(says[0].0 == "box"@ && says[1].0 == "args"@ && says[2].0 == "why"@);
    assert(says[3].0 == "reads"@ && says[4].0 == "same_answer"@ && says[5].0 == "on_failure"@);
    reveal_with_fuel(member, 8);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, made, at, super::compared_said::negated_asked(q, of))]
        fits(l, q, w, at) && takes_row(of) implies stays_worth(
        w,
        made,
        at,
        super::compared_said::negated_asked(q, of),
    ) by {
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            made,
            here,
            super::compared_said::negated_asked(q, of),
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
                w,
                x,
                here,
                super::compared_said::negated_asked(q, of),
            ) by {
                let call = x->Opaque_0;
                let args = seq![Value::Map(visible(q.row))];
                assert(argument_says(b.args@[0], call.args[0]));
                assert(argument_gives(w, call.args[0], here, args[0]));
                lemma_box_gives(w, call, here, args);
            }
        }
    }
}

/// What a lowering leaves to the engine is no expression that is compared.
pub(super) proof fn lemma_untyped(cols: meaning::Columns, of: Expr)
    requires
        of.says matches Says::Number(s) && refused(s@) || of.says is Interval && (!agrees_interval(
            of,
        ) || meaning::span_of(of) is None || calendar(meaning::span_of(of)) || !representable(
            meaning::span_of(of),
        )),
    ensures
        !typed(cols, of),
{
    hide(agrees_chain_types);
    if typed(cols, of) {
        assert(agrees_number(of));
        assert(agrees_interval(of));
    }
}

/// The same of what does not read.
pub(super) proof fn lemma_unread(cols: meaning::Columns, of: Expr)
    requires
        of.says is Broken || (of.says matches Says::Text(None)) || (of.says matches Says::Cast(_, t)
            && !super::fits::cast_named(t@)),
    ensures
        !typed(cols, of),
{
    hide(agrees_chain_types);
    if typed(cols, of) {
        assert(agrees_read(of));
        assert(super::fits::agrees_cast(of));
    }
}

/// A span that the query writes, of a fixed length, is that span.
pub(super) proof fn lemma_span(l: Lower<'_>, r: Val, of: i64, expr: Expr, stands: Stands)
    requires
        expr.says is Interval,
        meaning::interval_value(expr) == Value::Duration(of as int),
        gives_constant(r, Constant::Duration(Duration(of)), Ty::Span),
    ensures
        gives_expr(l, r, expr, stands),
        bare(l, r, expr, stands),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    reveal(bare);
    let cols = cols_of(l.env);
    if l.aggs is None && typed(cols, expr) {
        assert(agrees_interval(expr));
        assert(meaning::type_of(cols, expr) == Ty::Span);
        assert(shaped(cols, r, expr));
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, expr))]
        #![trigger fits(l, q, w, at), meaning::value(q, expr)]
        fits(l, q, w, at) && covered(q, stands.choosing, expr) && steady(q, stands, expr) implies {
        &&& stays_worth(w, r.term, at, meaning::value(q, expr))
        &&& r.one ==> !(meaning::value(q, expr) is List)
    } by {
        assert(meaning::value(q, expr) == meaning::interval_value(expr));
    }
}

} // verus!
