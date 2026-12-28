//! What the proof of a call rests on: the terms a box is given, and what a box
//! of a call gives.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::expr::{Lower, Stands};
use super::fits::{calls, covered, fits, gives_box, keeps, steady, written_only};
use super::meaning::{self, Asked};
use super::texts_proof::lemma_part;
use super::value::{Ty, Val};
use crate::form::{Term, Value as _};
use crate::made::{plainly, says_term};
use crate::told::filled::{elsewhere, stays_worth};
use crate::told::{asks, gives, lemma_asks_worth, worth};

verus! {

/// The type a profile's row names, in the language's words.
pub open spec fn read_ty(word: Text) -> Ty {
    if word == "boolean"@ {
        Ty::Bool
    } else if word == "integer"@ {
        Ty::Int
    } else if word == "long"@ || word == "unsigned_long"@ {
        Ty::Long
    } else if word == "double"@ {
        Ty::Double
    } else if word == "keyword"@ {
        Ty::Text
    } else if word == "date"@ {
        Ty::Time
    } else if word == "duration"@ {
        Ty::Span
    } else if word == "ip"@ {
        Ty::Ip
    } else if word == "version"@ {
        Ty::Version
    } else if word == "dense_vector"@ {
        Ty::Vector
    } else if word == "summary"@ {
        Ty::Summary
    } else {
        Ty::Unknown
    }
}

/// The marks that end the type of a row: `*` and `[]`.
pub(super) open spec fn is_mark(c: char) -> bool {
    c == '*' || c == '[' || c == ']'
}

/// What a row says it gives, without the marks of a list.
pub(super) open spec fn word_of(gives: Text) -> Text
    decreases gives.len(),
{
    if gives.len() > 0 && is_mark(gives[gives.len() - 1]) {
        word_of(gives.drop_last())
    } else {
        gives
    }
}

/// Whether what a row says it gives is a list: it ends in `[]`.
pub(super) open spec fn gives_list(gives: Text) -> bool {
    gives.len() >= 2 && gives[gives.len() - 2] == '[' && gives[gives.len() - 1] == ']'
}

/// Whether what a row says it gives may be a list: it ends in `*` or `]`.
pub(super) open spec fn gives_maybe_list(gives: Text) -> bool {
    gives.len() > 0 && (gives[gives.len() - 1] == '*' || gives[gives.len() - 1] == ']')
}

/// Dropping marks that the end of a text has, one at a time, ends in its word.
pub(super) proof fn lemma_word_of_cut(gives: Text, n: int)
    requires
        0 < n <= gives.len(),
        is_mark(gives[n - 1]),
    ensures
        word_of(gives.take(n)) == word_of(gives.take(n - 1)),
{
    assert(gives.take(n).drop_last() =~= gives.take(n - 1));
}

/// The functions that read more than their arguments: the event, and the time of
/// the run.
pub(super) open spec fn reads_event(name: Text) -> bool {
    name == "kql"@ || name == "qstr"@ || name == "tbucket"@
}

/// What a term that stands for an argument of a call is worth: the value of the
/// part of the query it is made of, which for `*` and a map of options is its
/// text as it is written.
pub(super) open spec fn gives_term(l: Lower<'_>, t: Term, of: Expr, stands: Stands) -> bool {
    &&& plainly(t.formal())
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, t, at, meaning::value(q, of))]
        fits(l, q, w, at) && (written_only(of) || (covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ))) ==> stays_worth(w, t, at, meaning::value(q, of))
}

/// A term is worth the same in a state that [`keeps`] what the contracts read.
pub(super) proof fn lemma_same_term(
    before: Lower<'_>,
    after: Lower<'_>,
    t: Term,
    of: Expr,
    stands: Stands,
)
    requires
        keeps(before, after),
        gives_term(after, t, of, stands),
    ensures
        gives_term(before, t, of, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, t, at, meaning::value(q, of))]
        fits(before, q, w, at) && (written_only(of) || (covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ))) implies stays_worth(w, t, at, meaning::value(q, of)) by {
        assert(fits(after, q, w, at));
    }
}

/// The terms of the arguments of a call, one for each, as `args` are written.
pub(super) open spec fn gives_terms(
    l: Lower<'_>,
    given: Seq<Term>,
    args: Seq<Expr>,
    stands: Stands,
) -> bool {
    &&& given.len() == args.len()
    &&& forall|i: int| 0 <= i < args.len() ==> gives_term(l, #[trigger] given[i], args[i], stands)
}

/// A box that the vendor answers by what its arguments are worth has what
/// `meaning` asks of it for a call of this name.
pub(super) proof fn lemma_boxed_gives(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    given: Seq<Term>,
    stands: Stands,
)
    requires
        gives_terms(l, given, args, stands),
        plainly(r.term.formal()),
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(r.term.formal(), x) ==> asks(x, meaning::upper(name), given),
    ensures
        gives_box(l, r, name, args, stands),
{
    assert forall|of: Expr, q: Asked, w: World, at: Scope|
        #![trigger calls(of, name, args), stays_worth(w, r.term, at, meaning::value(q, of))]
        calls(of, name, args) && fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ) && (of.says matches Says::Call(c) && meaning::value(q, of) == meaning::call_box(
            q,
            c,
            meaning::values_to(q, of, args.len()),
        )) implies stays_worth(w, r.term, at, meaning::value(q, of)) by {
        match of.says {
            Says::Call(c) => {
                let values = meaning::values_to(q, of, args.len());
                meaning::lemma_values_to(q, of, args.len());
                assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
                    w,
                    r.term,
                    here,
                    meaning::value(q, of),
                ) by {
                    assert forall|x: opentide_semantics::module::Term| #[trigger]
                        says_term(r.term.formal(), x) implies gives(
                        w,
                        x,
                        here,
                        meaning::value(q, of),
                    ) by {
                        assert forall|i: int| 0 <= i < args.len() implies plainly(
                            (#[trigger] given[i]).formal(),
                        ) && worth(w, given[i], here, values[i]) by {
                            lemma_part(q, of, c, i, stands);
                            assert(gives_term(l, given[i], args[i], stands));
                            assert(values[i] == meaning::value_at(q, of, i));
                            assert(meaning::value_at(q, of, i) == meaning::value(q, c.args@[i]));
                            assert(stays_worth(w, given[i], at, meaning::value(q, args[i])));
                        }
                        lemma_asks_worth(w, x, meaning::upper(name), given, here, values);
                        assert(meaning::value(q, of) == meaning::call_box(q, c, values));
                        assert(meaning::call_box(q, c, values) == meaning::boxed(
                            q,
                            meaning::upper(c.name@),
                            values,
                        ));
                    }
                }
            },
            _ => {},
        }
    }
}

} // verus!
