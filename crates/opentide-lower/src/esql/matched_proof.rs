//! The proofs of the full-text matches.

#[cfg(verus_keep_ghost)]
use super::coded::{lemma_full_text, lemma_match_shape};
#[cfg(verus_keep_ghost)]
use super::compared_proof::{
    boolean_word, held, lemma_one_twice, lemma_read_constant, lemma_same_worth, lemma_text_value,
    readings_of,
};
#[cfg(verus_keep_ghost)]
use super::condition_proof::lemma_stays_any;
#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::expr_proof::lemma_as_value;
#[cfg(verus_keep_ghost)]
use super::fits::{
    calls, cols_of, column_in, covered, everywhere, fits, gives_call, gives_converted, gives_expr,
    keeps, mapping_of, number_says, proved, read_as_meant, refused, steady, text_of, typed,
    written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::ordered_proof::lemma_stays_open;
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val, address_of};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::{Constant, Op};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Unknown, Value as _};
#[cfg(verus_keep_ghost)]
use crate::indexed::{some_value, within};
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::worded;
#[cfg(verus_keep_ghost)]
use crate::made::constant_says;
#[cfg(verus_keep_ghost)]
use crate::made::{opens, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::texts::time::{date_in, instant_in};
#[cfg(verus_keep_ghost)]
use crate::told::exact::comes_to;
#[cfg(verus_keep_ghost)]
use crate::told::exact::lemma_settle_exact;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{as_known, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::value_in;
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, lemma_tests_tell, one_meets, plain, second, tells, tests, true_when, worth,
};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Compare, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_kuery::reading::Reader;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fits as fits_long, fold, leading, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

/// The name of the box of a match no node says.
pub(super) open spec fn match_name(phrase: bool) -> Text {
    if phrase {
        "MATCH_PHRASE"@
    } else {
        "MATCH"@
    }
}

/// What the engine answers of such a match, as a truth value.
pub(super) open spec fn match_box(e: Env, phrase: bool, a: Value, b: Value) -> Truth {
    meaning::as_truth(answer(e, match_name(phrase), seq![a, b]))
}

/// A part of a second is written by one more character or by those before it.
pub(super) proof fn lemma_fraction_push(s: Text, c: char)
    ensures
        meaning::has_fraction(s.push(c)) == (meaning::has_fraction(s) || c == '.' || c == ','),
{
    let longer = s.push(c);
    assert forall|x: char| #[trigger] longer.contains(x) <==> s.contains(x) || x == c by {
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(longer[i] == x);
        }
        if x == c {
            assert(longer[s.len() as int] == x);
        }
    }
}

// KQL and QSTR ---------------------------------------------------------------------
/// Whether an expression stands by itself, with no parentheses and no `+` around it.
pub(super) open spec fn standing(of: Expr) -> bool {
    of.at.start == of.outer.start && of.at.end == of.outer.end
}

/// Whether a question and a world are those of one run.
pub(super) open spec fn one_run(q: Asked, w: World) -> bool {
    q.env == w.env && q.own == w.module.tokenizers && q.now == w.run.now
}

/// What the lowering of `KQL` and `QSTR` is told of the readers of the query
/// they hold, which the meaning does not say (`kql_reading` and `lucene_holds` are
/// open there). Elasticsearch reads the text with Kibana's KQL and with Lucene's
/// query string, which `kuery` and `lucene` prove:
///
/// - The lowering reads a call of one text, where the columns are open and the
///   text stands by itself ([`reads_text`]). Else it asks the engine of the event, and the
///   meaning asks of the text alone or does not ask. Such a call is left out of the theorem.
///   Elasticsearch refuses one after a command that changes the columns, and one of a text
///   that the language does not read.
/// - `kql_reading` has a clause where the reader has one, and the clause holds
///   for an event as `kuery`'s meaning says of it. `lucene_holds` is `lucene`'s.
///
/// What it trusts, by name: `opentide_kuery::reading` and `opentide_lucene::reading`
/// read these texts as `kql_reading` and `lucene_holds` do, which the cases of
/// `esql.json` with `KQL` and `QSTR` hold.
#[verifier::opaque]
pub(super) open spec fn agrees_held(q: Asked, c: Call) -> bool {
    (c.name@ == "kql"@ || c.name@ == "qstr"@) && c.args@.len() == 1 ==> match meaning::written_text(
        c,
        0,
    ) {
        Some(text) => if c.name@ == "kql"@ {
            let read = crate::kuery::tree_of(text, Reader::Elasticsearch);
            &&& reads_text(q.cols.open, c.name@, c.args@[0])
            &&& meaning::kql_reading(text) is Some
            &&& forall|w: World|
                #![trigger crate::kuery::asked_of(w, Reader::Elasticsearch, q.cols.ecs, q.row)]
                one_run(q, w) ==> meaning::kql_holds(q, meaning::kql_reading(text)->0)
                    == crate::kuery::found_by(
                    crate::kuery::asked_of(w, Reader::Elasticsearch, q.cols.ecs, q.row),
                    read->0,
                )
        } else {
            let dialect = opentide_lucene::Dialect::Esql { lenient: true };
            let read = crate::lucene::tree_of(text, dialect);
            &&& reads_text(q.cols.open, c.name@, c.args@[0])
            &&& forall|w: World|
                #![trigger crate::lucene::asked_of(w, dialect, q.cols.ecs, q.row)]
                one_run(q, w) ==> meaning::lucene_holds(q.env, q.row, text)
                    == crate::lucene::found_by(
                    crate::lucene::asked_of(w, dialect, q.cols.ecs, q.row),
                    read->0,
                )
        },
        None => true,
    }
}

/// Whether the lowering reads the text of a `KQL` or a `QSTR`: a text that stands by itself,
/// where the columns are open, and that its language reads.
pub(super) open spec fn reads_text(open: bool, name: Text, of: Expr) -> bool {
    meaning::text_literal(of) matches Some(text) && {
        &&& open
        &&& standing(of)
        &&& if name == "kql"@ {
            crate::kuery::tree_of(text, Reader::Elasticsearch) is Some
        } else {
            crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true }) is Some
        }
    }
}

/// What a condition takes of a term that is a predicate as a value: the predicate says what
/// the value does.
pub(super) proof fn lemma_truth_bare(l: Lower<'_>, r: Val, p: Predicate, of: Expr, stands: Stands)
    requires
        opentide_semantics::canonical::get(r.term.formal(), "const"@) is None,
        opentide_semantics::canonical::get(r.term.formal(), "bool"@) == Some(p.formal()),
        forall|q: Asked, w: World, at: Scope|
            #![trigger fits(l, q, w, at), meaning::value(q, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of)
                ==> stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of))),
    ensures
        super::fits::bare(l, r, of, stands),
{
    reveal(super::fits::bare);
    assert forall|other: Predicate, q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, other, at, meaning::as_truth(meaning::value(q, of)))]
        opentide_semantics::canonical::get(r.term.formal(), "bool"@) == Some(other.formal())
            && fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ) implies stays_truth(w, other, at, meaning::as_truth(meaning::value(q, of))) by {
        let truth = meaning::as_truth(meaning::value(q, of));
        assert(stays_truth(w, p, at, truth));
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
            w,
            other,
            here,
            only(truth),
        ) by {
            assert(may_be(w, p, here, only(truth)));
        }
    }
}

/// A call of `KQL` or `QSTR` whose text the lowering does not read is left out, so that what
/// the engine is asked in its place is only a truth value.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_unread_text(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
)
    requires
        name == "kql"@ || name == "qstr"@,
        args.len() == 1,
        args[0].says matches Says::Text(Some(_)),
        !reads_text(l.env.open, name, args[0]),
        r.ty == Ty::Bool,
        !r.one,
        plainly(r.term.formal()),
        opentide_semantics::canonical::get(r.term.formal(), "const"@) is None,
        opentide_semantics::canonical::get(r.term.formal(), "bool"@) is None,
    ensures
        gives_call(l, r, name, args, stands),
        super::fits::gives_bare(l, r, name, args, stands),
{
    hide(covered);
    hide(steady);
    reveal(agrees_held);
    assert forall|of: Expr| #[trigger] calls(of, name, args) implies gives_expr(l, r, of, stands)
        && super::fits::bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        let cols = cols_of(l.env);
        if l.aggs is None && typed(cols, of) {
            lemma_match_shape(cols, r, of, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger fits(l, q, w, at), covered(q, stands.choosing, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) implies false by {
            lemma_covered_held(q, stands.choosing, of, c);
            assert(meaning::written(c, 0) == Some(args[0]));
            assert(q.cols.open == l.env.open);
        }
        assert(super::fits::worth_of(l, r, of, stands));
        super::expr_proof::lemma_bare_plain(l, r, of, stands);
    }
}

/// What is covered of a call says what it takes of the readers of its text.
proof fn lemma_covered_held(q: Asked, choosing: bool, of: Expr, c: Call)
    requires
        covered(q, choosing, of),
        of.says == Says::Call(c),
    ensures
        agrees_held(q, c),
{
    reveal_with_fuel(everywhere, 1);
    assert(super::fits::agrees_call(q, of));
}

/// `KQL` of a text that stands by itself, where the columns are open, is the
/// predicate that Kibana's KQL says for the text.
pub(super) proof fn lemma_kql_gives(
    l: Lower<'_>,
    r: Val,
    p: Predicate,
    args: Seq<Expr>,
    stands: Stands,
    ecs: bool,
    text: Text,
)
    requires
        args.len() == 1,
        args[0].says matches Says::Text(Some(s)) && s@ == text,
        standing(args[0]),
        l.env.open,
        ecs == l.env.ecs,
        crate::kuery::tree_of(text, Reader::Elasticsearch) is Some,
        forall|w: World, at: Scope|
            #![trigger may_be(w, p, at, only(as_known(crate::kuery::found_by(crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, at.row), crate::kuery::tree_of(text, Reader::Elasticsearch)->0))))]
            admits(w.module, w.env) ==> may_be(
                w,
                p,
                at,
                only(
                    as_known(
                        crate::kuery::found_by(
                            crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, at.row),
                            crate::kuery::tree_of(text, Reader::Elasticsearch)->0,
                        ),
                    ),
                ),
            ),
        r.ty == Ty::Bool,
        r.one,
        plainly(r.term.formal()),
        opentide_semantics::canonical::get(r.term.formal(), "const"@) is None,
        opentide_semantics::canonical::get(r.term.formal(), "bool"@) == Some(p.formal()),
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches opentide_semantics::module::Term::Bool(q)
                && says(p.formal(), *q)),
    ensures
        gives_call(l, r, "kql"@, args, stands),
        super::fits::gives_bare(l, r, "kql"@, args, stands),
{
    hide(covered);
    hide(steady);
    reveal(agrees_held);
    assert forall|of: Expr| #[trigger] calls(of, "kql"@, args) implies gives_expr(l, r, of, stands)
        && super::fits::bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        let cols = cols_of(l.env);
        reveal_strlit("kql");
        reveal_strlit("qstr");
        reveal_strlit("match");
        reveal_strlit("match_phrase");
        if l.aggs is None && typed(cols, of) {
            lemma_match_shape(cols, r, of, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            #![trigger fits(l, q, w, at), meaning::value(q, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of)))
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            lemma_covered_held(q, stands.choosing, of, c);
            lemma_full_text(q, of, c);
            reveal(meaning::full_text);
            assert(meaning::written(c, 0) == Some(args[0]));
            assert(meaning::written_text(c, 0) == Some(text));
            assert(!meaning::has_options(c)) by {
                assert forall|i: int| 0 <= i < c.args@.len() implies !((
                #[trigger] c.args@[i]).says is Options) by {
                    assert(i == 0);
                }
            }
            assert(q.cols.open == l.env.open);
            assert(q.cols.ecs == ecs);
            assert(meaning::kql_reading(text) is Some);
            assert(one_run(q, w));
            let b = meaning::kql_holds(q, meaning::kql_reading(text)->0);
            assert(b == crate::kuery::found_by(
                crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, q.row),
                crate::kuery::tree_of(text, Reader::Elasticsearch)->0,
            ));
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
                w,
                p,
                here,
                only(meaning::said(b)),
            ) by {
                assert(admits(w.module, w.env));
                assert(here.row == q.row);
                assert(may_be(
                    w,
                    p,
                    here,
                    only(
                        as_known(
                            crate::kuery::found_by(
                                crate::kuery::asked_of(w, Reader::Elasticsearch, ecs, here.row),
                                crate::kuery::tree_of(text, Reader::Elasticsearch)->0,
                            ),
                        ),
                    ),
                ));
                assert(as_known(b) == meaning::said(b));
            }
            assert(stays_truth(w, p, at, meaning::said(b)));
            lemma_as_value(w, p, r.term, at, meaning::said(b));
            assert(meaning::value(q, of) == meaning::as_value(meaning::said(b)));
            meaning::lemma_truth_of_value(meaning::said(b));
        }
        lemma_truth_bare(l, r, p, of, stands);
        assert(plainly(r.term.formal()));
        assert(!written_only(of));
        assert(super::fits::worth_of(l, r, of, stands));
    }
}

/// `QSTR` of a text that stands by itself, where the columns are open, is the
/// predicate that Lucene's query string says for the text.
pub(super) proof fn lemma_qstr_gives(
    l: Lower<'_>,
    r: Val,
    p: Predicate,
    args: Seq<Expr>,
    stands: Stands,
    ecs: bool,
    text: Text,
)
    requires
        args.len() == 1,
        args[0].says matches Says::Text(Some(s)) && s@ == text,
        standing(args[0]),
        l.env.open,
        ecs == l.env.ecs,
        crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true }) is Some,
        forall|w: World, at: Scope|
            #![trigger may_be(w, p, at, only(as_known(crate::lucene::found_by(crate::lucene::asked_of(w, opentide_lucene::Dialect::Esql { lenient: true }, ecs, at.row), crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true })->0))))]
            admits(w.module, w.env) ==> may_be(
                w,
                p,
                at,
                only(
                    as_known(
                        crate::lucene::found_by(
                            crate::lucene::asked_of(
                                w,
                                opentide_lucene::Dialect::Esql { lenient: true },
                                ecs,
                                at.row,
                            ),
                            crate::lucene::tree_of(
                                text,
                                opentide_lucene::Dialect::Esql { lenient: true },
                            )->0,
                        ),
                    ),
                ),
            ),
        r.ty == Ty::Bool,
        r.one,
        plainly(r.term.formal()),
        opentide_semantics::canonical::get(r.term.formal(), "const"@) is None,
        opentide_semantics::canonical::get(r.term.formal(), "bool"@) == Some(p.formal()),
        forall|x: opentide_semantics::module::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches opentide_semantics::module::Term::Bool(q)
                && says(p.formal(), *q)),
    ensures
        gives_call(l, r, "qstr"@, args, stands),
        super::fits::gives_bare(l, r, "qstr"@, args, stands),
{
    hide(covered);
    hide(steady);
    reveal(agrees_held);
    assert forall|of: Expr| #[trigger] calls(of, "qstr"@, args) implies gives_expr(l, r, of, stands)
        && super::fits::bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        let cols = cols_of(l.env);
        reveal_strlit("kql");
        reveal_strlit("qstr");
        reveal_strlit("match");
        reveal_strlit("match_phrase");
        if l.aggs is None && typed(cols, of) {
            lemma_match_shape(cols, r, of, c);
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            #![trigger fits(l, q, w, at), meaning::value(q, of)]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
            &&& stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of)))
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        } by {
            lemma_covered_held(q, stands.choosing, of, c);
            lemma_full_text(q, of, c);
            reveal(meaning::full_text);
            assert(meaning::written(c, 0) == Some(args[0]));
            assert(meaning::written_text(c, 0) == Some(text));
            assert(!meaning::has_options(c)) by {
                assert forall|i: int| 0 <= i < c.args@.len() implies !((
                #[trigger] c.args@[i]).says is Options) by {
                    assert(i == 0);
                }
            }
            assert(q.cols.open == l.env.open);
            assert(q.cols.ecs == ecs);
            assert(true);
            assert(one_run(q, w));
            let b = meaning::lucene_holds(q.env, q.row, text);
            assert(b == crate::lucene::found_by(
                crate::lucene::asked_of(
                    w,
                    opentide_lucene::Dialect::Esql { lenient: true },
                    ecs,
                    q.row,
                ),
                crate::lucene::tree_of(text, opentide_lucene::Dialect::Esql { lenient: true })->0,
            ));
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
                w,
                p,
                here,
                only(meaning::said(b)),
            ) by {
                assert(admits(w.module, w.env));
                assert(here.row == q.row);
                assert(may_be(
                    w,
                    p,
                    here,
                    only(
                        as_known(
                            crate::lucene::found_by(
                                crate::lucene::asked_of(
                                    w,
                                    opentide_lucene::Dialect::Esql { lenient: true },
                                    ecs,
                                    here.row,
                                ),
                                crate::lucene::tree_of(
                                    text,
                                    opentide_lucene::Dialect::Esql { lenient: true },
                                )->0,
                            ),
                        ),
                    ),
                ));
                assert(as_known(b) == meaning::said(b));
            }
            assert(stays_truth(w, p, at, meaning::said(b)));
            lemma_as_value(w, p, r.term, at, meaning::said(b));
            assert(meaning::value(q, of) == meaning::as_value(meaning::said(b)));
            meaning::lemma_truth_of_value(meaning::said(b));
        }
        lemma_truth_bare(l, r, p, of, stands);
        assert(plainly(r.term.formal()));
        assert(!written_only(of));
        assert(super::fits::worth_of(l, r, of, stands));
    }
}

// `:`, `MATCH` and `MATCH_PHRASE` ---------------------------------------------------
/// Whether ECS maps a field as text, whose values are read as words.
pub uninterp spec fn ecs_text(name: Text) -> bool;

/// The column of a name as the row has it, all of it.
pub(super) open spec fn raw_of(q: Asked, field: Expr) -> Value {
    match field.says {
        Says::Name(Some(n)) => column(Value::Map(q.row), meaning::stored(q.cols, n@)),
        _ => Value::Missing,
    }
}

/// No value of a column is a list.
pub(super) open spec fn flat(raw: Value) -> bool {
    forall|i: int| 0 <= i < listed(raw).len() ==> !((#[trigger] listed(raw)[i]) is List)
}

/// Every value of a column is a text or null.
pub(super) open spec fn only_texts(raw: Value) -> bool {
    forall|i: int|
        0 <= i < listed(raw).len() ==> (#[trigger] listed(raw)[i]) is Str || listed(
            raw,
        )[i] is Missing
}

/// Every value of a column is a number or null.
pub(super) open spec fn only_numbers(raw: Value) -> bool {
    forall|i: int|
        0 <= i < listed(raw).len() ==> ((#[trigger] listed(raw)[i]) is Int || listed(raw)[i] is Real
            || listed(raw)[i] is Missing)
}

/// Every value of a column is an address or null.
pub(super) open spec fn only_ips(raw: Value) -> bool {
    forall|i: int|
        0 <= i < listed(raw).len() ==> (#[trigger] listed(raw)[i]) is Ip || listed(
            raw,
        )[i] is Missing
}

/// Every value of a column is a time or null.
pub(super) open spec fn only_times(raw: Value) -> bool {
    forall|i: int|
        0 <= i < listed(raw).len() ==> (#[trigger] listed(raw)[i]) is Time || listed(
            raw,
        )[i] is Missing
}

/// No value of a column is an address.
pub(super) open spec fn no_ip(raw: Value) -> bool {
    forall|i: int| 0 <= i < listed(raw).len() ==> !((#[trigger] listed(raw)[i]) is Ip)
}

/// Whether the lowering reads a text as a network (`10.0.0.0/8`), as `std` reads one.
pub uninterp spec fn network_text(s: Text) -> bool;

/// What a match of the text takes of a column whose type only the mapping says, beside what
/// it takes of any (`read_as_meant`), where the lowering asks for the values that the text
/// may stand for:
///
/// - the text is no network to the meaning that it is not to the lowering;
/// - a time in the column is what the engine finds for a text that is no date exactly where
///   the text is digits and the time is of their millisecond of the epoch, as its format
///   `strict_date_optional_time||epoch_millis` has it (`moment_met`), from 1973 to 2262. For
///   any other text it finds nothing: `indexedValueForSearch` is lenient in a match.
pub(super) open spec fn agrees_direct(q: Asked, raw: Value, s: Text) -> bool {
    &&& read_as_meant(s)
    &&& !network_text(s) ==> !(opentide_semantics::address::read_network(s) matches Some(
        (_, _, Some(_)),
    ))
    &&& meaning::dated(s) is None ==> forall|i: int|
        0 <= i < listed(raw).len() && (#[trigger] listed(raw)[i]) is Time ==> meaning::equals_one(
            q,
            listed(raw)[i],
            Value::Str(s),
        ) == moment_met(q.env, q.own, listed(raw)[i], s)
}

/// The millisecond of the epoch that a text is beside a date, and the instant that digits
/// behind a point name in it, both in nanoseconds: 19 digits at most, and 6 behind the point.
/// A number before 1973 is taken for a number alone, and one after 2262 is no time.
pub(super) open spec fn moment_of(s: Text) -> Option<(int, Option<int>)> {
    let point = leading(s) as int;
    let ms = digits_value(s.take(point)) as int;
    let from = ms * 1_000_000;
    let rest = s.skip(point);
    let behind = rest.skip(1);
    if point > 19 || ms < 100_000_000_000 || !fits_long(from) {
        None
    } else if rest.len() == 0 {
        Some((from, None))
    } else if rest[0] == '.' && behind.len() <= 6 && leading(behind) == behind.len() {
        let at = from + digits_value(behind) as int * nanos_of(behind.len() as int);
        if fits_long(at) {
            Some((from, Some(at)))
        } else {
            None
        }
    } else {
        None
    }
}

/// How many nanoseconds the last of so many digits behind a millisecond counts.
pub(super) open spec fn nanos_of(digits: int) -> int {
    if digits == 0 {
        1_000_000
    } else if digits == 1 {
        100_000
    } else if digits == 2 {
        10_000
    } else if digits == 3 {
        1_000
    } else if digits == 4 {
        100
    } else if digits == 5 {
        10
    } else {
        1
    }
}

/// Whether one of some values is a time of the millisecond that the text is: any in it, or,
/// of a text with a point, its start (a `date` holds no more) or the very instant.
pub(super) open spec fn moment_met(e: Env, own: Map<Text, Text>, v: Value, s: Text) -> bool {
    match moment_of(s) {
        None => false,
        Some((from, None)) => some_value(
            v,
            within(
                e,
                own,
                from,
                if from + 1_000_000 > i64::MAX {
                    i64::MAX as int
                } else {
                    from + 1_000_000
                },
            ),
        ),
        Some((from, Some(at))) => one_meets(
            e,
            own,
            means::Op::Eq,
            Case::Exact,
            v,
            seq![Value::Time(from), Value::Time(at)],
        ),
    }
}

/// The same as a truth value.
pub(super) open spec fn moment_truth(w: World, v: Value, s: Text) -> Truth {
    meaning::said(moment_met(w.env, w.module.tokenizers, v, s))
}

/// A test that says whether a field has a time of the text's millisecond.
pub(super) open spec fn moment_made(r: Predicate, of: Term, s: Text) -> bool {
    forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of, at, v), stays_truth(w, r, at, moment_truth(w, v, s))]
        stays_worth(w, of, at, v) ==> stays_truth(w, r, at, moment_truth(w, v, s))
}

/// The test of digits alone: a time from the start of the millisecond to its end.
pub(super) proof fn lemma_moment_within(
    r: Predicate,
    is: Predicate,
    of: Term,
    s: Text,
    from: i64,
    to: i64,
)
    requires
        moment_of(s) == Some((from as int, None::<int>)),
        to == if from + 1_000_000 > i64::MAX {
            i64::MAX as int
        } else {
            from + 1_000_000
        },
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(t) && says(
                is.formal(),
                *t,
            )),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) ==> true_when(
                w,
                is,
                at,
                some_value(v, within(w.env, w.module.tokenizers, from as int, to as int)),
            ),
    ensures
        moment_made(r, of, s),
{
    assert forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of, at, v), stays_truth(w, r, at, moment_truth(w, v, s))]
        stays_worth(w, of, at, v) implies stays_truth(w, r, at, moment_truth(w, v, s)) by {
        let h = moment_met(w.env, w.module.tokenizers, v, s);
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
            w,
            r,
            here,
            only(meaning::said(h)),
        ) by {
            assert(worth(w, of, here, v));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                here,
                only(meaning::said(h)),
            ) by {
                let t = p->Settle_0;
                assert(says(is.formal(), *t));
                assert(tells(w, *t, here, h));
                lemma_settle_exact(w, *t, here, h);
                assert(as_known(h) == meaning::said(h));
            }
        }
    }
}

/// The test of digits with a point: one of two times.
pub(super) proof fn lemma_moment_either(
    r: Predicate,
    of: Term,
    s: Text,
    from: i64,
    part: i64,
    given: Seq<Term>,
)
    requires
        moment_of(s) == Some((from as int, Some(part as int))),
        given.len() == 2,
        forall|x: means::Term| #[trigger]
            says_term(given[0].formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Time(from).says(),
                v,
            )),
        forall|x: means::Term| #[trigger]
            says_term(given[1].formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Time(part).says(),
                v,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(t) && tests(
                *t,
                of,
                Op::Eq(None),
                given,
            )),
    ensures
        moment_made(r, of, s),
{
    hide(one_meets);
    let vs = seq![Value::Time(from as int), Value::Time(part as int)];
    assert forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of, at, v), stays_truth(w, r, at, moment_truth(w, v, s))]
        stays_worth(w, of, at, v) implies stays_truth(w, r, at, moment_truth(w, v, s)) by {
        lemma_read_constant(w, Constant::Time(from), given[0], at);
        lemma_read_constant(w, Constant::Time(part), given[1], at);
        lemma_any_says(w, r, of, Op::Eq(None), means::Op::Eq, given, at, v, vs);
    }
}

/// What the lowering of `:`, `MATCH` and `MATCH_PHRASE` is told of the column, the
/// text and the engine, which the meaning does not say. A match is left out of the
/// theorem where:
///
/// - the field is no name of the index (`MATCH(TO_LOWER(title), "a")`): the engine
///   matches the value that the expression gives, and `meaning` has no rule of it;
///   a conversion (`title::keyword : "a b"`) is one;
/// - the text is no text the query writes, or a list.
///
/// Held, by name: a column holds no list in a list, and a column typed as text, a
/// number, an address or a time holds those; of a column whose type only the mapping says,
/// what `agrees_direct` says; what the engine answers of a `MATCH` the lowering asks
/// of it is what `matched` says; ECS maps `text` and `match_only_text` fields as
/// text (`ecs_text`), and a field of another type as no text, which the cases of
/// `esql.json` with `:` hold; and the words that Kibana's KQL cuts a text into
/// (`worded`) are those of the standard analyzer that `matched` cuts.
///
/// The box is a function of the kind of match, the value and the text alone. So the premise
/// still holds of no run where two matches of one kind and text that are both left to the box
/// ([`writes_test`] says which are not) find one value in columns of which `matched` says two
/// answers, as columns of two types might.
pub(super) open spec fn agrees_matched(q: Asked, field: Expr, asked: Expr, phrase: bool) -> bool {
    let raw = raw_of(q, field);
    let t = meaning::type_of(q.cols, field);
    let id = meaning::mapping_id(q, field);
    let a = meaning::value(q, asked);
    &&& field.says matches Says::Name(Some(_))
    &&& !written_only(asked)
    &&& flat(raw)
    &&& !(
    a is List)
    // The box names no column and no type, so it is taken only where the lowering may ask it.
    &&& !(meaning::text_literal(asked) matches Some(s) && writes_test(t, s)) ==> match_box(
        q.env,
        phrase,
        meaning::value(q, field),
        a,
    ) == meaning::said(meaning::matched(q, field, a, phrase))
    &&& a is Str ==> meaning::text_literal(asked) is Some
    &&& t is Unknown ==> (a matches Value::Str(s) ==> agrees_direct(q, raw, s))
    &&& !(a is Str) ==> !(a is Ip) && !(t is Ip) && no_ip(raw)
    &&& t is Text ==> only_texts(raw)
    &&& (t is Int || t is Long || t is Double) ==> only_numbers(raw)
    &&& t is Ip ==> only_ips(raw)
    &&& t is Time ==> only_times(raw)
    &&& a matches Value::Str(s) ==> ((t is Ip || t is Time) ==> read_as_meant(s))
    &&& t is Text ==> (second(q.env, id) <==> (q.cols.ecs && (field.says matches Says::Name(Some(n))
        && ecs_text(n@))))
    &&& ((t is Text || t is Unknown) && second(q.env, id)) ==> (a matches Value::Str(s) ==> worded(
        q.env,
        q.own,
        meaning::value(q, field),
        s,
        phrase,
    ) == meaning::found(q, raw, t, id, a, phrase))
}

/// Whether the text is a day that no module can write a time of ([`is_far`]).
pub(super) open spec fn far_day(s: Text) -> bool {
    date_in(s) matches Some(at) && at is Beyond
}

/// Where the lowering of a match of a text writes a test and no box: beside a column of a
/// type `t` that it reads itself, and of one that only the mapping says a text that is no
/// network, date or far day.
pub(super) open spec fn writes_test(t: Ty, s: Text) -> bool {
    match t {
        Ty::Text => true,
        Ty::Int | Ty::Long | Ty::Double => !refused(s),
        Ty::Ip => network_text(s) || address_of(s) is Some,
        Ty::Time => meaning::has_fraction(s) && instant_in(s) is Some,
        Ty::Unknown => !network_text(s) && instant_in(s) is None && !far_day(s),
        _ => false,
    }
}

/// What `covered` holds of a `:`.
pub(super) open spec fn agrees_matches(q: Asked, e: Expr) -> bool {
    e.says matches Says::Match(f, a) ==> agrees_matched(q, *f, *a, false)
}

/// The contract of the lowering of `:`, `MATCH` and `MATCH_PHRASE` of a field and
/// a query.
pub(super) open spec fn truth_matched(
    l: Lower<'_>,
    r: Predicate,
    field: Expr,
    asked: Expr,
    phrase: bool,
    stands: Stands,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, meaning::said(meaning::matched(q, field, meaning::value(q, asked), phrase)))]
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            asked,
        ) && steady(q, stands, field) && steady(q, stands, asked) && agrees_matched(
            q,
            field,
            asked,
            phrase,
        ) ==> stays_truth(
            w,
            r,
            at,
            meaning::said(meaning::matched(q, field, meaning::value(q, asked), phrase)),
        )
}

/// A column's one value, if it has one, is the column's values.
proof fn lemma_listed_one(raw: Value)
    requires
        flat(raw),
    ensures
        listed(one(raw)) == listed(raw),
        one(one(raw)) == one(raw),
{
    lemma_one_twice(raw);
    if let Value::List(items) = raw {
        if items.len() == 1 {
            assert(listed(raw)[0] == items[0]);
            assert(!(items[0] is List));
            assert(one(items[0]) == items[0]);
            assert(listed(one(raw)) =~= items);
        }
    }
}

/// What the two values that `matches` reads, and the question, say.
#[verifier::spinoff_prover]
proof fn lemma_context(
    l: Lower<'_>,
    l2: Lower<'_>,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, field),
        covered(q, stands.choosing, query),
        steady(q, stands, field),
        steady(q, stands, query),
        agrees_matched(q, field, query, phrase),
    ensures
        held(w, at, of, meaning::value(q, field)),
        held(w, at, av, meaning::value(q, query)),
        of.ty == meaning::type_of(q.cols, field),
        text_of(av) == meaning::text_literal(query),
        meaning::value(q, field) == one(raw_of(q, field)),
{
    assert(q.cols == cols_of(l.env));
    assert(typed(q.cols, field) && typed(q.cols, query));
    assert(!written_only(field));
    assert(!written_only(query));
    assert(l.aggs is None);
    assert(super::fits::shaped(cols_of(l.env), of, field));
    assert(super::fits::worth_of(l, of, field, stands));
    assert(l.env == l2.env);
    assert(super::fits::shaped(cols_of(l2.env), av, query));
    assert(super::fits::worth_of(l2, av, query, stands));
    super::condition_proof::lemma_kept(l, l2, q, w, at);
    lemma_worth_at(l2, av, query, stands, q, w, at);
    match field.says {
        Says::Name(Some(n)) => {
            assert(meaning::value(q, field) == meaning::read(q, n@));
        },
        _ => {},
    }
}

/// A match that the engine answers: the box of it.
pub(super) proof fn lemma_branch_box(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        text_of(av) matches Some(s) ==> !writes_test(of.ty, s),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, match_box(w.env, phrase, a, b))]
            admits(w.module, w.env) && held(w, at, of, a) && held(w, at, av, b) ==> stays_truth(
                w,
                r,
                at,
                match_box(w.env, phrase, a, b),
            ),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        let a = meaning::value(q, field);
        let b = meaning::value(q, query);
        assert(admits(w.module, w.env));
        assert(stays_truth(w, r, at, match_box(w.env, phrase, a, b)));
        assert(q.env == w.env);
    }
}

/// A column is proved.
pub(super) proof fn lemma_name_proved(of: Expr)
    requires
        of.says is Name,
    ensures
        proved(of),
{
    reveal_with_fuel(everywhere, 1);
}

/// A match that is the box of it.
pub(super) open spec fn box_made(r: Predicate, of: Val, query: Val, phrase: bool) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_truth(w, r, at, match_box(w.env, phrase, a, b))]
        admits(w.module, w.env) && held(w, at, of, a) && held(w, at, query, b) ==> stays_truth(
            w,
            r,
            at,
            match_box(w.env, phrase, a, b),
        )
}

/// What a text may stand for in a match of a column whose type only the mapping says, where
/// it is no date: the text, an address, a boolean where it is exactly one of the two words,
/// and a number.
pub(super) open spec fn match_readings(s: Text) -> Seq<Value> {
    let ip = match meaning::addressed(s) {
        Some(address) => seq![address],
        None => Seq::empty(),
    };
    let truth = if s == "true"@ || s == "false"@ {
        seq![Value::Bool(s == "true"@)]
    } else {
        Seq::empty()
    };
    let number = if read_number(s) is None {
        Seq::empty()
    } else {
        seq![read_number(s)->0]
    };
    seq![Value::Str(s)] + ip + truth + number
}

/// What a match of a column of such a type says.
pub(super) open spec fn either_said(w: World, id: Text, v: Value, s: Text, phrase: bool) -> Truth {
    if second(w.env, id) {
        as_known(worded(w.env, w.module.tokenizers, v, s, phrase))
    } else {
        meaning::said(
            one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, match_readings(s))
                || moment_met(w.env, w.module.tokenizers, v, s),
        )
    }
}

/// A match that is either of the two, where the text is no date.
pub(super) open spec fn either_made(
    r: Predicate,
    id: Text,
    of: Term,
    query: Val,
    s: Text,
    phrase: bool,
) -> bool {
    forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of, at, v), stays_truth(w, r, at, either_said(w, id, v, s, phrase))]
        admits(w.module, w.env) && stays_worth(w, of, at, v) && stays_worth(
            w,
            query.term,
            at,
            Value::Str(s),
        ) && plainly(query.term.formal()) && read_as_meant(s) && meaning::dated(s) is None
            ==> stays_truth(w, r, at, either_said(w, id, v, s, phrase))
}

/// What the lowering makes of a match of a text and a column of such a type.
pub(super) open spec fn direct_made(
    r: Predicate,
    of: Val,
    query: Val,
    s: Text,
    phrase: bool,
) -> bool {
    ||| box_made(r, of, query, phrase) && (network_text(s) || instant_in(s) is Some || far_day(s))
    ||| !network_text(s) && instant_in(s) is None && either_made(
        r,
        mapping_of(of),
        of.term,
        query,
        s,
        phrase,
    )
}

/// The terms of the readings of a text, without the boolean where it is no word of one in
/// a match, and with the number, are worth [`match_readings`].
#[verifier::spinoff_prover]
proof fn lemma_match_readings(
    w: World,
    at: Scope,
    s: Text,
    read: Seq<Term>,
    kept: Seq<Term>,
    written: Option<Constant>,
    given: Seq<Term>,
)
    requires
        read_as_meant(s),
        meaning::dated(s) is None,
        read.len() == readings_of(s).len(),
        forall|k: int|
            0 <= k < read.len() ==> stays_worth(w, #[trigger] read[k], at, readings_of(s)[k]),
        kept == if boolean_word(fold(Case::Ascii, s)) && !(s == "true"@ || s == "false"@) {
            read.drop_last()
        } else {
            read
        },
        written is None ==> read_number(s) is None && given == kept,
        written matches Some(c) ==> value_in(c) is Some && read_number(s) == value_in(c)
            && given.len() == kept.len() + 1 && given.drop_last() == kept && stays_worth(
            w,
            given.last(),
            at,
            value_in(c)->0,
        ),
    ensures
        given.len() == match_readings(s).len(),
        forall|k: int|
            0 <= k < given.len() ==> stays_worth(w, #[trigger] given[k], at, match_readings(s)[k]),
        forall|k: int|
            0 <= k < match_readings(s).len() ==> !((#[trigger] match_readings(s)[k]) is List),
{
    lemma_fold_words();
    let (ip, truth) = (
        match meaning::addressed(s) {
            Some(address) => seq![address],
            None => Seq::<Value>::empty(),
        },
        if boolean_word(fold(Case::Ascii, s)) {
            seq![Value::Bool(fold(Case::Ascii, s) == "true"@)]
        } else {
            Seq::<Value>::empty()
        },
    );
    assert(readings_of(s) =~= seq![Value::Str(s)] + ip + truth);
    let all = match_readings(s);
    assert forall|k: int|
        #![trigger all[k]]
        #![trigger kept[k]]
        #![trigger read[k]]
        0 <= k < kept.len() implies all[k] == readings_of(s)[k] && kept[k] == read[k] by {}
    assert forall|k: int| 0 <= k < given.len() implies stays_worth(
        w,
        #[trigger] given[k],
        at,
        all[k],
    ) by {
        if k < kept.len() {
            assert(given[k] == kept[k]);
            assert(stays_worth(w, read[k], at, readings_of(s)[k]));
        } else {
            assert(given[k] == given.last());
            assert(all[k] == read_number(s)->0);
        }
    }
    assert forall|k: int| 0 <= k < all.len() implies !((#[trigger] all[k]) is List) by {
        if k == 0 {
        } else if k < 1 + ip.len() {
            assert(all[k] == ip[0]);
        } else if k < all.len() - 1 || read_number(s) is None {
            assert(all[k] is Bool);
        } else {
            assert(all[k] == read_number(s)->0 || all[k] is Bool);
        }
    }
}

/// Lower-casing `true` and `false` leaves them as they are.
#[verifier::spinoff_prover]
proof fn lemma_fold_words()
    ensures
        fold(Case::Ascii, "false"@) == "false"@,
        fold(Case::Ascii, "true"@) == "true"@,
        "true"@ != "false"@,
{
    reveal_strlit("false");
    reveal_strlit("true");
    assert(fold(Case::Ascii, "false"@) =~= "false"@);
    assert(fold(Case::Ascii, "true"@) =~= "true"@);
    assert("true"@.len() != "false"@.len());
}

/// Either of two known truths.
proof fn lemma_any_two(a: bool, b: bool)
    ensures
        any(seq![meaning::said(a), meaning::said(b)]) == meaning::said(a || b),
{
    let ts = seq![meaning::said(a), meaning::said(b)];
    assert(ts[0] == meaning::said(a) && ts[1] == meaning::said(b));
}

/// The two that `either` makes, opened by what the mapping says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_either(
    r: Predicate,
    why: Unknown,
    usual: Predicate,
    timed: Option<Predicate>,
    equal: Predicate,
    words: Predicate,
    of: Val,
    query: Val,
    s: Text,
    phrase: bool,
    read: Seq<Term>,
    kept: Seq<Term>,
    written: Option<Constant>,
    given: Seq<Term>,
)
    requires
        text_of(query) == Some(s),
        why.name() == super::expr::open_name("mapping"@, column_in(of.term)),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(o) && opens(
                o,
                why,
                equal.formal(),
                words.formal(),
            )),
        forall|p: means::Predicate| #[trigger]
            says(usual.formal(), p) ==> (p matches means::Predicate::Settle(t) && tests(
                *t,
                of.term,
                Op::Eq(None),
                given,
            )),
        match timed {
            None => moment_of(s) is None && equal == usual,
            Some(other) => moment_made(other, of.term, s) && forall|p: means::Predicate| #[trigger]
                says(equal.formal(), p) ==> (p matches means::Predicate::Any(ps)
                    && crate::made::each_says(seq![usual, other], ps)),
        },
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, of.term, at, v) ==> may_be(
                w,
                words,
                at,
                only(as_known(worded(w.env, w.module.tokenizers, v, s, phrase))),
            ),
        forall|w: World, at: Scope, t: Text|
            #![trigger stays_worth(w, query.term, at, Value::Str(t))]
            text_of(query) == Some(t) && stays_worth(w, query.term, at, Value::Str(t)) && plainly(
                query.term.formal(),
            ) && read_as_meant(t) ==> read.len() == readings_of(t).len() && forall|k: int|
                0 <= k < read.len() ==> plainly((#[trigger] read[k]).formal()) && stays_worth(
                    w,
                    read[k],
                    at,
                    readings_of(t)[k],
                ),
        read.len() > 0 ==> kept == if boolean_word(fold(Case::Ascii, s)) && !(s == "true"@ || s
            == "false"@) {
            read.drop_last()
        } else {
            read
        },
        written is None ==> read_number(s) is None && given == kept,
        written matches Some(c) ==> value_in(c) is Some && read_number(s) == value_in(c)
            && given.len() == kept.len() + 1 && given.drop_last() == kept && (forall|x: means::Term|
         #[trigger]
            says_term(given.last().formal(), x) ==> (x matches means::Term::Const(v)
                && constant_says(c.says(), v))),
    ensures
        either_made(r, mapping_of(of), of.term, query, s, phrase),
{
    hide(readings_of);
    hide(match_readings);
    hide(worded);
    hide(one_meets);
    let id = mapping_of(of);
    assert(why.name() =~= id) by {
        reveal_strlit("esql");
        reveal_strlit("mapping");
        reveal_strlit("esql:mapping");
        reveal_strlit("esql:mapping:");
    }
    assert forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of.term, at, v), stays_truth(w, r, at, either_said(w, id, v, s, phrase))]
        admits(w.module, w.env) && stays_worth(w, of.term, at, v) && stays_worth(
            w,
            query.term,
            at,
            Value::Str(s),
        ) && plainly(query.term.formal()) && read_as_meant(s) && meaning::dated(
            s,
        ) is None implies stays_truth(w, r, at, either_said(w, id, v, s, phrase)) by {
        let vs = match_readings(s);
        if let Some(c) = written {
            lemma_read_constant(w, c, given.last(), at);
        }
        assert(read.len() > 0) by {
            reveal(readings_of);
        }
        lemma_match_readings(w, at, s, read, kept, written, given);
        lemma_any_says(w, usual, of.term, Op::Eq(None), means::Op::Eq, given, at, v, vs);
        let met = one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, vs);
        let time = moment_met(w.env, w.module.tokenizers, v, s);
        let t = meaning::said(met || time);
        if let Some(other) = timed {
            let ts = seq![meaning::said(met), meaning::said(time)];
            assert(moment_truth(w, v, s) == meaning::said(time));
            assert(stays_truth(w, other, at, moment_truth(w, v, s)));
            lemma_stays_any(w, equal, seq![usual, other], at, ts);
            lemma_any_two(met, time);
        }
        let u = as_known(worded(w.env, w.module.tokenizers, v, s, phrase));
        assert(stays_truth(w, words, at, u)) by {
            assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
                w,
                words,
                here,
                only(u),
            ) by {
                assert(worth(w, of.term, here, v));
            }
        }
        lemma_stays_open(w, r, why, equal, words, at, t, u);
    }
}

/// What is no time is neither a time nor after one.
#[verifier::spinoff_prover]
proof fn lemma_beside_time(e: Env, own: Map<Text, Text>, item: Value, at: int)
    requires
        !(item is List),
        !(item is Time),
    ensures
        !(compare(e, own, plain(means::Op::Eq, Case::Exact), item, Value::Time(at)) is True),
        !(compare(e, own, plain(means::Op::Ge, Case::Exact), item, Value::Time(at)) is True),
{
}

/// What is no time is of no millisecond.
proof fn lemma_no_moment(e: Env, own: Map<Text, Text>, item: Value, s: Text)
    requires
        !(item is List),
        !(item is Time),
    ensures
        !moment_met(e, own, item, s),
{
    hide(compare);
    hide(moment_of);
    if let Some((from, at)) = moment_of(s) {
        lemma_beside_time(e, own, item, from);
        if let Some(at) = at {
            lemma_beside_time(e, own, item, at);
        }
    }
    lemma_scalar(e, own, item, 0);
}

/// A list has a time of a millisecond where one of its values is one.
#[verifier::spinoff_prover]
proof fn lemma_moment_listed(e: Env, own: Map<Text, Text>, raw: Value, s: Text)
    requires
        flat(raw),
    ensures
        moment_met(e, own, one(raw), s) == exists|i: int|
            0 <= i < listed(raw).len() && moment_met(e, own, #[trigger] listed(raw)[i], s),
{
    hide(compare);
    hide(moment_of);
    lemma_listed_one(raw);
    let items = listed(raw);
    assert(listed(one(one(raw))) == items);
    if moment_met(e, own, one(raw), s) {
        match moment_of(s) {
            Some((from, None)) => {
                let is = within(
                    e,
                    own,
                    from,
                    if from + 1_000_000 > i64::MAX {
                        i64::MAX as int
                    } else {
                        from + 1_000_000
                    },
                );
                let i = choose|i: int|
                    0 <= i < listed(one(raw)).len() && is(#[trigger] listed(one(raw))[i]);
                assert(is(items[i]));
                lemma_scalar(e, own, items[i], from);
                assert(listed(items[i])[0] == items[i]);
                assert(moment_met(e, own, items[i], s));
            },
            Some((from, Some(at))) => {
                let vs = seq![Value::Time(from), Value::Time(at)];
                let p = plain(means::Op::Eq, Case::Exact);
                let (i, j) = choose|i: int, j: int|
                    0 <= i < items.len() && 0 <= j < vs.len() && #[trigger] compare(
                        e,
                        own,
                        p,
                        items[i],
                        vs[j],
                    ) is True;
                lemma_scalar(e, own, items[i], vs[j]->Time_0);
                assert(listed(one(items[i]))[0] == items[i]);
                assert(compare(e, own, p, listed(one(items[i]))[0], vs[j]) is True);
                assert(moment_met(e, own, items[i], s));
            },
            None => {},
        }
    }
    if exists|i: int| 0 <= i < items.len() && moment_met(e, own, #[trigger] items[i], s) {
        let i = choose|i: int| 0 <= i < items.len() && moment_met(e, own, #[trigger] items[i], s);
        let x = items[i];
        lemma_scalar(e, own, x, 0);
        assert(listed(x).len() > 0 ==> listed(x)[0] == x);
        match moment_of(s) {
            Some((from, None)) => {
                let is = within(
                    e,
                    own,
                    from,
                    if from + 1_000_000 > i64::MAX {
                        i64::MAX as int
                    } else {
                        from + 1_000_000
                    },
                );
                assert(is(x));
                assert(is(listed(one(raw))[i]));
            },
            Some((from, Some(at))) => {
                let vs = seq![Value::Time(from), Value::Time(at)];
                let p = plain(means::Op::Eq, Case::Exact);
                let (k, j) = choose|k: int, j: int|
                    0 <= k < listed(one(x)).len() && 0 <= j < vs.len() && #[trigger] compare(
                        e,
                        own,
                        p,
                        listed(one(x))[k],
                        vs[j],
                    ) is True;
                assert(compare(e, own, p, listed(one(one(raw)))[i], vs[j]) is True);
            },
            None => {},
        }
    }
}

/// A value that is no list is all of its values, and one that is missing beside a time is
/// neither it nor after it.
proof fn lemma_scalar(e: Env, own: Map<Text, Text>, x: Value, at: int)
    ensures
        !(x is List) ==> one(x) == x,
        !(x is List) && !(x is Missing) ==> listed(x) == seq![x],
        x is Missing ==> !(compare(
            e,
            own,
            plain(means::Op::Eq, Case::Exact),
            x,
            Value::Time(at),
        ) is True) && !(compare(
            e,
            own,
            plain(means::Op::Ge, Case::Exact),
            x,
            Value::Time(at),
        ) is True),
{
}

/// A number is an `int` or a `real`.
proof fn lemma_number_kind(s: Text)
    ensures
        read_number(s) matches Some(v) ==> v is Int || v is Real,
{
}

/// One value of a column is what the text is asked as exactly where it has the key of one
/// of the readings.
#[verifier::spinoff_prover]
proof fn lemma_direct_item(q: Asked, raw: Value, i: int, s: Text)
    requires
        0 <= i < listed(raw).len(),
        !(listed(raw)[i] is Missing),
        !(listed(raw)[i] is List),
        agrees_direct(q, raw, s),
        meaning::dated(s) is None,
        !network_text(s),
    ensures
        meaning::equals_one(q, listed(raw)[i], Value::Str(s)) == ((exists|j: int|
            0 <= j < match_readings(s).len() && #[trigger] compare(
                q.env,
                q.own,
                plain(means::Op::Eq, Case::Exact),
                listed(raw)[i],
                match_readings(s)[j],
            ) is True) || moment_met(q.env, q.own, listed(raw)[i], s)),
{
    hide(opentide_semantics::address::read_network);
    hide(read_number);
    hide(read_as_meant);
    hide(moment_met);
    let item = listed(raw)[i];
    if !(item is Time) {
        lemma_no_moment(q.env, q.own, item, s);
    }
    lemma_number_kind(s);
    let vs = match_readings(s);
    let p = plain(means::Op::Eq, Case::Exact);
    let ip = match meaning::addressed(s) {
        Some(address) => seq![address],
        None => Seq::<Value>::empty(),
    };
    let exact = s == "true"@ || s == "false"@;
    let met = exists|j: int|
        0 <= j < vs.len() && #[trigger] compare(q.env, q.own, p, item, vs[j]) is True;
    assert(vs[0] == Value::Str(s));
    assert(meaning::addressed(s) is Some ==> vs[1] == ip[0]);
    assert(exact ==> vs[1 + ip.len() as int] == Value::Bool(s == "true"@));
    assert(read_number(s) is Some ==> vs[vs.len() - 1] == read_number(s)->0);
    assert(read_number(s) is Some ==> read_number(s)->0 is Int || read_number(s)->0 is Real);
    // Which reading has the kind of the value.
    assert forall|j: int| 0 <= j < vs.len() implies {
        ||| j == 0
        ||| j == 1 && meaning::addressed(s) is Some && vs[j] is Ip
        ||| exact && vs[j] == Value::Bool(s == "true"@)
        ||| read_number(s) is Some && j == vs.len() - 1
    } by {}
    match item {
        Value::Ip(..) => {
            assert(met == (meaning::addressed(s) is Some && compare(
                q.env,
                q.own,
                p,
                item,
                vs[1],
            ) is True));
            if let Some(n) = meaning::addressed(s) {
                lemma_address_item(q, item, s, n);
            } else {
                assert(!(in_network(item, Value::Str(s)) is True));
            }
        },
        Value::Time(_) => {
            assert(!met);
        },
        Value::Bool(_) => {
            assert(met == (exact && compare(
                q.env,
                q.own,
                p,
                item,
                Value::Bool(s == "true"@),
            ) is True)) by {
                if exact {
                    assert(vs[1 + ip.len() as int] == Value::Bool(s == "true"@));
                }
            }
        },
        Value::Int(_) | Value::Real(_) => {
            assert(met == (read_number(s) is Some && compare(
                q.env,
                q.own,
                p,
                item,
                read_number(s)->0,
            ) is True)) by {
                if read_number(s) is Some {
                    assert(vs[vs.len() - 1] == read_number(s)->0);
                }
            }
        },
        _ => {
            assert(met == (compare(q.env, q.own, p, item, vs[0]) is True));
        },
    }
}

/// A match of a text beside a column whose type only the mapping says, where that says it
/// is no text, is the usual test of the readings.
#[verifier::spinoff_prover]
proof fn lemma_found_direct(q: Asked, raw: Value, id: Text, s: Text, phrase: bool)
    requires
        flat(raw),
        !second(q.env, id),
        agrees_direct(q, raw, s),
        meaning::dated(s) is None,
        !network_text(s),
    ensures
        meaning::found(q, raw, Ty::Unknown, id, Value::Str(s), phrase) == (one_meets(
            q.env,
            q.own,
            means::Op::Eq,
            Case::Exact,
            one(raw),
            match_readings(s),
        ) || moment_met(q.env, q.own, one(raw), s)),
{
    hide(moment_met);
    hide(compare);
    hide(meaning::equals_one);
    hide(match_readings);
    hide(agrees_direct);
    lemma_moment_listed(q.env, q.own, raw, s);
    lemma_listed_one(raw);
    let items = listed(raw);
    let vs = match_readings(s);
    let a = Value::Str(s);
    let p = plain(means::Op::Eq, Case::Exact);
    let found = meaning::found(q, raw, Ty::Unknown, id, a, phrase);
    let met = one_meets(q.env, q.own, means::Op::Eq, Case::Exact, one(raw), vs);
    assert(listed(one(one(raw))) == items);
    if found {
        let i = choose|i: int|
            0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && meaning::equals_one(
                q,
                items[i],
                a,
            );
        lemma_direct_item(q, raw, i, s);
        if !moment_met(q.env, q.own, items[i], s) {
            let j = choose|j: int|
                0 <= j < vs.len() && #[trigger] compare(q.env, q.own, p, items[i], vs[j]) is True;
            assert(compare(q.env, q.own, p, listed(one(one(raw)))[i], vs[j]) is True);
            assert(met);
        }
    }
    if moment_met(q.env, q.own, one(raw), s) {
        let i = choose|i: int|
            0 <= i < items.len() && moment_met(q.env, q.own, #[trigger] items[i], s);
        assert(!(items[i] is Missing)) by {
            reveal(moment_met);
            reveal(compare);
        }
        lemma_direct_item(q, raw, i, s);
        assert(found);
    }
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(one(raw))).len() && 0 <= j < vs.len() && #[trigger] compare(
                q.env,
                q.own,
                p,
                listed(one(one(raw)))[i],
                vs[j],
            ) is True;
        assert(!(items[i] is Missing)) by {
            reveal(compare);
        }
        lemma_direct_item(q, raw, i, s);
        assert(meaning::equals_one(q, items[i], a));
        assert(found);
    }
}

/// What the two tests say of such a column is what the meaning does.
#[verifier::spinoff_prover]
proof fn lemma_unknown_said(q: Asked, w: World, field: Expr, query: Expr, s: Text, phrase: bool)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        meaning::type_of(q.cols, field) is Unknown,
        meaning::value(q, field) == one(raw_of(q, field)),
        meaning::value(q, query) == Value::Str(s),
        agrees_matched(q, field, query, phrase),
        meaning::dated(s) is None,
        !network_text(s),
    ensures
        either_said(w, meaning::mapping_id(q, field), meaning::value(q, field), s, phrase)
            == meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
{
    hide(meaning::found);
    hide(meaning::value);
    hide(meaning::type_of);
    hide(meaning::mapping_id);
    hide(match_box);
    hide(raw_of);
    hide(one_meets);
    hide(moment_met);
    hide(match_readings);
    hide(worded);
    hide(agrees_direct);
    let id = meaning::mapping_id(q, field);
    lemma_matched_found(q, field, Value::Str(s), phrase);
    let v = meaning::value(q, field);
    let found = meaning::found(q, raw_of(q, field), Ty::Unknown, id, Value::Str(s), phrase);
    assert(meaning::type_of(q.cols, field) == Ty::Unknown);
    if second(q.env, id) {
        assert(worded(w.env, w.module.tokenizers, v, s, phrase) == found);
        assert(as_known(found) == meaning::said(found));
    } else {
        assert(v == one(raw_of(q, field)));
        lemma_found_direct(q, raw_of(q, field), id, s, phrase);
    }
}

/// A match of a text beside a column whose type only the mapping says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_branch_unknown(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    text: Text,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        of.ty is Unknown,
        text_of(av) == Some(text),
        field.says matches Says::Name(Some(_)) ==> direct_made(r, of, av, text, phrase),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    hide(one_meets);
    hide(either_said);
    hide(moment_met);
    hide(moment_of);
    hide(match_readings);
    hide(worded);
    hide(one_meets);
    hide(agrees_direct);
    if box_made(r, of, av, phrase) && (network_text(text) || instant_in(text) is Some || far_day(
        text,
    )) {
        lemma_branch_box(l, l2, r, of, av, field, query, stands, phrase);
        return;
    }
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        lemma_text_value(q, query);
        let a = meaning::value(q, query);
        let v = meaning::value(q, field);
        let id = meaning::mapping_id(q, field);
        let raw = raw_of(q, field);
        assert(a == Value::Str(text));
        assert(super::fits::shaped(cols_of(l.env), of, field)) by {
            assert(typed(q.cols, field));
        }
        assert(mapping_of(of) == id);
        assert(read_as_meant(text) && meaning::dated(text) is None) by {
            reveal(agrees_direct);
        }
        assert(stays_truth(w, r, at, either_said(w, id, v, text, phrase)));
        lemma_unknown_said(q, w, field, query, text, phrase);
    }
}

/// What a usual test of `==` with values that are worth some says.
pub(super) proof fn lemma_any_says(
    w: World,
    r: Predicate,
    of: Term,
    op: Op,
    m: means::Op,
    values: Seq<Term>,
    at: Scope,
    v: Value,
    vs: Seq<Value>,
)
    requires
        (op == Op::Eq(None) && m == means::Op::Eq) || (op == Op::Cidr && m == means::Op::Cidr),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(
                *q,
                of,
                op,
                values,
            )),
        stays_worth(w, of, at, v),
        vs.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> stays_worth(w, #[trigger] values[i], at, vs[i]),
        forall|i: int| 0 <= i < vs.len() ==> !((#[trigger] vs[i]) is List),
    ensures
        stays_truth(
            w,
            r,
            at,
            meaning::said(one_meets(w.env, w.module.tokenizers, m, Case::Exact, v, vs)),
        ),
{
    let h = one_meets(w.env, w.module.tokenizers, m, Case::Exact, v, vs);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
        w,
        r,
        here,
        only(meaning::said(h)),
    ) by {
        assert(worth(w, of, here, v));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(meaning::said(h)),
        ) by {
            let q = p->Settle_0;
            assert(tests(*q, of, op, values));
            assert forall|i: int| 0 <= i < values.len() implies worth(
                w,
                #[trigger] values[i],
                here,
                vs[i],
            ) by {
                assert(stays_worth(w, values[i], at, vs[i]));
            }
            lemma_tests_tell(w, *q, of, op, values, here, v, vs);
            let t = q->Test_0;
            assert(t.op == m);
            assert(t.case == means::Choice::Set(Case::Exact));
            assert(taken(w.env, t.case) == Case::Exact);
            assert(tells(w, *q, here, h));
            lemma_settle_exact(w, *q, here, h);
            assert(as_known(h) == meaning::said(h));
        }
    }
}

/// A match of a text beside a column that holds texts is the usual test.
proof fn lemma_found_text(q: Asked, raw: Value, id: Text, s: Text, phrase: bool)
    requires
        flat(raw),
        only_texts(raw),
        !second(q.env, id),
    ensures
        meaning::found(q, raw, Ty::Text, id, Value::Str(s), phrase) == one_meets(
            q.env,
            q.own,
            means::Op::Eq,
            Case::Exact,
            one(raw),
            seq![Value::Str(s)],
        ),
{
    lemma_listed_one(raw);
    let items = listed(raw);
    let a = Value::Str(s);
    let t = Ty::Text;
    let found = meaning::found(q, raw, t, id, a, phrase);
    let met = one_meets(q.env, q.own, means::Op::Eq, Case::Exact, one(raw), seq![a]);
    if found {
        let i = choose|i: int|
            0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && meaning::equals_one(
                q,
                items[i],
                a,
            );
        assert(items[i] is Str);
        assert(meaning::meet(q, Compare::Eq, items[i], a) is True);
        assert(compare(
            q.env,
            q.own,
            plain(means::Op::Eq, Case::Exact),
            listed(one(one(raw)))[i],
            seq![a][0],
        ) is True);
        assert(met);
    }
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(one(raw))).len() && 0 <= j < seq![a].len() && #[trigger] compare(
                q.env,
                q.own,
                plain(means::Op::Eq, Case::Exact),
                listed(one(one(raw)))[i],
                seq![a][j],
            ) is True;
        assert(j == 0);
        assert(items[i] is Str || items[i] is Missing);
        assert(!(items[i] is Missing));
        assert(meaning::meet(q, Compare::Eq, items[i], a) is True);
        assert(meaning::equals_one(q, items[i], a));
        assert(found);
    }
}

/// A match of a value that is no text beside a column with no address in it.
proof fn lemma_found_plain(q: Asked, raw: Value, t: Ty, id: Text, a: Value, phrase: bool)
    requires
        flat(raw),
        no_ip(raw),
        !(t is Ip),
        !(a is Str),
        !(a is List),
        !(a is Ip),
    ensures
        meaning::found(q, raw, t, id, a, phrase) == one_meets(
            q.env,
            q.own,
            means::Op::Eq,
            Case::Exact,
            one(raw),
            seq![a],
        ),
{
    lemma_listed_one(raw);
    let items = listed(raw);
    let found = meaning::found(q, raw, t, id, a, phrase);
    let met = one_meets(q.env, q.own, means::Op::Eq, Case::Exact, one(raw), seq![a]);
    if found {
        let i = choose|i: int|
            0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && (if t is Ip {
                opentide_semantics::test::in_network(items[i], a) is True
            } else if (t is Unknown || t is Text) && second(q.env, id) {
                meaning::has_words(q, items[i], a, phrase)
            } else {
                meaning::equals_one(q, items[i], a)
            });
        assert(meaning::equals_one(q, items[i], a));
        assert(meaning::meet(q, Compare::Eq, items[i], a) is True);
        assert(compare(
            q.env,
            q.own,
            plain(means::Op::Eq, Case::Exact),
            listed(one(one(raw)))[i],
            seq![a][0],
        ) is True);
        assert(met);
    }
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(one(raw))).len() && 0 <= j < seq![a].len() && #[trigger] compare(
                q.env,
                q.own,
                plain(means::Op::Eq, Case::Exact),
                listed(one(one(raw)))[i],
                seq![a][j],
            ) is True;
        assert(j == 0);
        assert(!(items[i] is Missing));
        assert(meaning::meet(q, Compare::Eq, items[i], a) is True);
        assert(meaning::equals_one(q, items[i], a));
        assert(meaning::has_words(q, items[i], a, phrase));
        assert(found);
    }
}

/// A match of a text by its words.
pub(super) proof fn lemma_branch_words(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    says: Text,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        of.ty is Text,
        text_of(av) == Some(says),
        l.env.open && l.env.ecs,
        field.says matches Says::Name(Some(n)) && ecs_text(n@),
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, of.term, at, v) ==> may_be(
                w,
                r,
                at,
                only(as_known(worded(w.env, w.module.tokenizers, v, says, phrase))),
            ),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        lemma_text_value(q, query);
        let a = meaning::value(q, query);
        let v = meaning::value(q, field);
        let t = meaning::type_of(q.cols, field);
        let id = meaning::mapping_id(q, field);
        assert(a == Value::Str(says));
        assert(t is Text);
        assert(q.cols.ecs);
        assert(second(q.env, id));
        reveal(meaning::matched);
        let b = meaning::found(q, raw_of(q, field), t, id, a, phrase);
        assert(meaning::matched(q, field, a, phrase) == b);
        assert(worded(q.env, q.own, v, says, phrase) == b);
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
            w,
            r,
            here,
            only(meaning::said(b)),
        ) by {
            assert(worth(w, of.term, here, v));
            assert(admits(w.module, w.env));
            assert(as_known(b) == meaning::said(b));
        }
    }
}

/// A match of a text beside a column of texts.
pub(super) proof fn lemma_branch_text(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    vals: Seq<Term>,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        of.ty is Text,
        text_of(av) is Some,
        !(l.env.open && l.env.ecs && (field.says matches Says::Name(Some(n)) && ecs_text(n@))),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(
                *q,
                of.term,
                Op::Eq(None),
                vals,
            )),
        vals.len() == 1,
        vals[0].formal() == av.term.formal(),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        lemma_text_value(q, query);
        let a = meaning::value(q, query);
        let t = meaning::type_of(q.cols, field);
        let id = meaning::mapping_id(q, field);
        let raw = raw_of(q, field);
        let s = text_of(av)->0;
        assert(a == Value::Str(s));
        assert(t is Text);
        assert(q.cols.ecs == (l.env.open && l.env.ecs));
        assert(!second(q.env, id));
        reveal(meaning::matched);
        lemma_found_text(q, raw, id, s, phrase);
        assert(meaning::matched(q, field, a, phrase) == meaning::found(q, raw, t, id, a, phrase));
        crate::esql::compared_proof::lemma_same_worth(w, av.term, vals[0], at, a);
        lemma_any_says(
            w,
            r,
            of.term,
            Op::Eq(None),
            means::Op::Eq,
            vals,
            at,
            meaning::value(q, field),
            seq![a],
        );
    }
}

/// A match of a value that is no text.
pub(super) proof fn lemma_branch_plain(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    vals: Seq<Term>,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        text_of(av) is None,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(
                *q,
                of.term,
                Op::Eq(None),
                vals,
            )),
        vals.len() == 1,
        vals[0].formal() == av.term.formal(),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        let a = meaning::value(q, query);
        let t = meaning::type_of(q.cols, field);
        let id = meaning::mapping_id(q, field);
        let raw = raw_of(q, field);
        assert(meaning::text_literal(query) is None);
        assert(!(a is Str));
        reveal(meaning::matched);
        lemma_found_plain(q, raw, t, id, a, phrase);
        assert(meaning::matched(q, field, a, phrase) == meaning::found(q, raw, t, id, a, phrase));
        crate::esql::compared_proof::lemma_same_worth(w, av.term, vals[0], at, a);
        lemma_any_says(
            w,
            r,
            of.term,
            Op::Eq(None),
            means::Op::Eq,
            vals,
            at,
            meaning::value(q, field),
            seq![a],
        );
    }
}

/// What the value of an expression is worth, where it is asked.
#[verifier::spinoff_prover]
proof fn lemma_worth_at(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        super::fits::worth_of(l, r, of, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        r.one ==> !(meaning::value(q, of) is List),
{
}

// Columns of numbers, addresses and times ------------------------------------------
/// A match of a number beside a column of numbers.
proof fn lemma_found_number(q: Asked, raw: Value, t: Ty, id: Text, s: Text, n: Value, phrase: bool)
    requires
        flat(raw),
        only_numbers(raw),
        t is Int || t is Long || t is Double,
        read_number(s) == Some(n),
        n is Int || n is Real,
    ensures
        meaning::found(q, raw, t, id, Value::Str(s), phrase) == one_meets(
            q.env,
            q.own,
            means::Op::Eq,
            Case::Exact,
            one(raw),
            seq![n],
        ),
{
    lemma_listed_one(raw);
    let items = listed(raw);
    let a = Value::Str(s);
    let found = meaning::found(q, raw, t, id, a, phrase);
    let met = one_meets(q.env, q.own, means::Op::Eq, Case::Exact, one(raw), seq![n]);
    if found {
        let i = choose|i: int|
            0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && meaning::equals_one(
                q,
                items[i],
                a,
            );
        assert(items[i] is Int || items[i] is Real);
        assert(meaning::meet(q, Compare::Eq, items[i], n) is True);
        assert(compare(
            q.env,
            q.own,
            plain(means::Op::Eq, Case::Exact),
            listed(one(one(raw)))[i],
            seq![n][0],
        ) is True);
        assert(met);
    }
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(one(raw))).len() && 0 <= j < seq![n].len() && #[trigger] compare(
                q.env,
                q.own,
                plain(means::Op::Eq, Case::Exact),
                listed(one(one(raw)))[i],
                seq![n][j],
            ) is True;
        assert(j == 0);
        assert(!(items[i] is Missing));
        assert(meaning::meet(q, Compare::Eq, items[i], n) is True);
        assert(meaning::equals_one(q, items[i], a));
        assert(found);
    }
}

/// A match of a text beside a column of addresses, by the network it names.
proof fn lemma_found_cidr(q: Asked, raw: Value, id: Text, s: Text, phrase: bool)
    requires
        flat(raw),
    ensures
        meaning::found(q, raw, Ty::Ip, id, Value::Str(s), phrase) == one_meets(
            q.env,
            q.own,
            means::Op::Cidr,
            Case::Exact,
            one(raw),
            seq![Value::Str(s)],
        ),
{
    lemma_listed_one(raw);
    let items = listed(raw);
    let a = Value::Str(s);
    let found = meaning::found(q, raw, Ty::Ip, id, a, phrase);
    let met = one_meets(q.env, q.own, means::Op::Cidr, Case::Exact, one(raw), seq![a]);
    if found {
        let i = choose|i: int|
            0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && in_network(
                items[i],
                a,
            ) is True;
        assert(compare(
            q.env,
            q.own,
            plain(means::Op::Cidr, Case::Exact),
            listed(one(one(raw)))[i],
            seq![a][0],
        ) is True);
        assert(met);
    }
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(one(raw))).len() && 0 <= j < seq![a].len() && #[trigger] compare(
                q.env,
                q.own,
                plain(means::Op::Cidr, Case::Exact),
                listed(one(one(raw)))[i],
                seq![a][j],
            ) is True;
        assert(j == 0);
        assert(!(items[i] is Missing));
        assert(in_network(items[i], a) is True);
        assert(found);
    }
}

/// An address is in the network that the text of an address names exactly when it
/// is that address.
#[verifier::spinoff_prover]
proof fn lemma_address_item(q: Asked, item: Value, s: Text, n: Value)
    requires
        item is Ip,
        meaning::addressed(s) == Some(n),
        n is Ip,
    ensures
        (in_network(item, Value::Str(s)) is True) == (compare(
            q.env,
            q.own,
            plain(means::Op::Eq, Case::Exact),
            item,
            n,
        ) is True),
{
    reveal_with_fuel(opentide_semantics::value::two_to, 1);
}

/// A match of the text of an address beside a column of addresses.
proof fn lemma_found_address(q: Asked, raw: Value, id: Text, s: Text, n: Value, phrase: bool)
    requires
        flat(raw),
        only_ips(raw),
        meaning::addressed(s) == Some(n),
        n is Ip,
    ensures
        meaning::found(q, raw, Ty::Ip, id, Value::Str(s), phrase) == one_meets(
            q.env,
            q.own,
            means::Op::Eq,
            Case::Exact,
            one(raw),
            seq![n],
        ),
{
    hide(compare);
    hide(in_network);
    lemma_listed_one(raw);
    let items = listed(raw);
    let a = Value::Str(s);
    let found = meaning::found(q, raw, Ty::Ip, id, a, phrase);
    let met = one_meets(q.env, q.own, means::Op::Eq, Case::Exact, one(raw), seq![n]);
    if found {
        let i = choose|i: int|
            0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && in_network(
                items[i],
                a,
            ) is True;
        assert(items[i] is Ip);
        lemma_address_item(q, items[i], s, n);
        assert(compare(
            q.env,
            q.own,
            plain(means::Op::Eq, Case::Exact),
            listed(one(one(raw)))[i],
            seq![n][0],
        ) is True);
        assert(met);
    }
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(one(raw))).len() && 0 <= j < seq![n].len() && #[trigger] compare(
                q.env,
                q.own,
                plain(means::Op::Eq, Case::Exact),
                listed(one(one(raw)))[i],
                seq![n][j],
            ) is True;
        assert(j == 0);
        assert(items[i] is Ip) by {
            reveal(compare);
        }
        lemma_address_item(q, items[i], s, n);
        assert(in_network(items[i], a) is True);
        assert(found);
    }
}

/// A match of a text with a part of a second beside a column of times.
proof fn lemma_found_time(q: Asked, raw: Value, id: Text, s: Text, phrase: bool)
    requires
        flat(raw),
        only_times(raw),
        meaning::has_fraction(s),
        meaning::dated(s) is Some,
    ensures
        meaning::found(q, raw, Ty::Time, id, Value::Str(s), phrase) == one_meets(
            q.env,
            q.own,
            means::Op::Eq,
            Case::Exact,
            one(raw),
            seq![Value::Time(meaning::millis(meaning::dated(s)->0))],
        ),
{
    lemma_listed_one(raw);
    let items = listed(raw);
    let a = Value::Str(s);
    let n = Value::Time(meaning::millis(meaning::dated(s)->0));
    let found = meaning::found(q, raw, Ty::Time, id, a, phrase);
    let met = one_meets(q.env, q.own, means::Op::Eq, Case::Exact, one(raw), seq![n]);
    if found {
        let i = choose|i: int|
            0 <= i < items.len() && !((#[trigger] items[i]) is Missing) && meaning::equals_one(
                q,
                items[i],
                a,
            );
        assert(items[i] is Time);
        assert(meaning::meet(q, Compare::Eq, items[i], n) is True);
        assert(compare(
            q.env,
            q.own,
            plain(means::Op::Eq, Case::Exact),
            listed(one(one(raw)))[i],
            seq![n][0],
        ) is True);
        assert(met);
    }
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(one(raw))).len() && 0 <= j < seq![n].len() && #[trigger] compare(
                q.env,
                q.own,
                plain(means::Op::Eq, Case::Exact),
                listed(one(one(raw)))[i],
                seq![n][j],
            ) is True;
        assert(j == 0);
        assert(!(items[i] is Missing));
        assert(meaning::meet(q, Compare::Eq, items[i], n) is True);
        assert(meaning::equals_one(q, items[i], a));
        assert(found);
    }
}

/// What a column typed as numbers, addresses or times reads of a text, in the
/// places that `matches` has for each.
proof fn lemma_matched_found(q: Asked, field: Expr, a: Value, phrase: bool)
    requires
        field.says matches Says::Name(Some(_)),
    ensures
        meaning::matched(q, field, a, phrase) == meaning::found(
            q,
            raw_of(q, field),
            meaning::type_of(q.cols, field),
            meaning::mapping_id(q, field),
            a,
            phrase,
        ),
{
    reveal(meaning::matched);
}

/// A match of a number beside a column of numbers.
pub(super) proof fn lemma_branch_number(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    vals: Seq<Term>,
    c: Constant,
    ty: Ty,
    text: Text,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        of.ty is Int || of.ty is Long || of.ty is Double,
        text_of(av) == Some(text),
        number_says(text, c, ty),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(
                *q,
                of.term,
                Op::Eq(None),
                vals,
            )),
        vals.len() == 1,
        forall|x: means::Term| #[trigger]
            says_term(vals[0].formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                c.says(),
                v,
            )),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        lemma_text_value(q, query);
        let a = meaning::value(q, query);
        let t = meaning::type_of(q.cols, field);
        let id = meaning::mapping_id(q, field);
        let raw = raw_of(q, field);
        let n = value_in(c)->0;
        assert(read_number(text) == value_in(c));
        assert(n is Int || n is Real) by {
            match c {
                Constant::Int(_) => {},
                Constant::Real(_) => {},
                _ => {},
            }
        }
        assert(a == Value::Str(text));
        lemma_matched_found(q, field, a, phrase);
        lemma_found_number(q, raw, t, id, text, n, phrase);
        lemma_read_constant(w, c, vals[0], at);
        lemma_any_says(
            w,
            r,
            of.term,
            Op::Eq(None),
            means::Op::Eq,
            vals,
            at,
            meaning::value(q, field),
            seq![n],
        );
    }
}

/// A match of a text beside a column of addresses, by its network.
pub(super) proof fn lemma_branch_cidr(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    vals: Seq<Term>,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        of.ty is Ip,
        text_of(av) is Some,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(
                *q,
                of.term,
                Op::Cidr,
                vals,
            )),
        vals.len() == 1,
        vals[0].formal() == av.term.formal(),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        lemma_text_value(q, query);
        let a = meaning::value(q, query);
        let t = meaning::type_of(q.cols, field);
        let id = meaning::mapping_id(q, field);
        let raw = raw_of(q, field);
        let s = text_of(av)->0;
        assert(a == Value::Str(s));
        lemma_matched_found(q, field, a, phrase);
        lemma_found_cidr(q, raw, id, s, phrase);
        lemma_same_worth(w, av.term, vals[0], at, a);
        lemma_any_says(
            w,
            r,
            of.term,
            Op::Cidr,
            means::Op::Cidr,
            vals,
            at,
            meaning::value(q, field),
            seq![a],
        );
    }
}

/// A match of the text of an address beside a column of addresses.
pub(super) proof fn lemma_branch_address(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    conv: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    vals: Seq<Term>,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        of.ty is Ip,
        text_of(av) is Some,
        gives_converted(av, Ty::Ip, conv),
        crate::esql::value::address_of(text_of(av)->0) is Some,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(
                *q,
                of.term,
                Op::Eq(None),
                vals,
            )),
        vals.len() == 1,
        vals[0].formal() == conv.term.formal(),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        lemma_text_value(q, query);
        let a = meaning::value(q, query);
        let t = meaning::type_of(q.cols, field);
        let id = meaning::mapping_id(q, field);
        let raw = raw_of(q, field);
        let s = text_of(av)->0;
        assert(a == Value::Str(s));
        assert(read_as_meant(s));
        assert(meaning::addressed(s) is Some);
        let n = meaning::addressed(s)->0;
        assert(n is Ip);
        assert(meaning::converted(Ty::Ip, a) == n);
        lemma_matched_found(q, field, a, phrase);
        lemma_found_address(q, raw, id, s, n, phrase);
        lemma_same_worth(w, conv.term, vals[0], at, n);
        lemma_any_says(
            w,
            r,
            of.term,
            Op::Eq(None),
            means::Op::Eq,
            vals,
            at,
            meaning::value(q, field),
            seq![n],
        );
    }
}

/// A match of a text with a part of a second beside a column of times.
pub(super) proof fn lemma_branch_time(
    l: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    of: Val,
    av: Val,
    conv: Val,
    field: Expr,
    query: Expr,
    stands: Stands,
    phrase: bool,
    vals: Seq<Term>,
)
    requires
        gives_expr(l, of, field, stands),
        keeps(l, l2),
        gives_expr(l2, av, query, stands),
        of.ty is Time,
        text_of(av) is Some,
        meaning::has_fraction(text_of(av)->0),
        crate::texts::time::instant_in(text_of(av)->0) is Some,
        gives_converted(av, Ty::Time, conv),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && tests(
                *q,
                of.term,
                Op::Eq(None),
                vals,
            )),
        vals.len() == 1,
        vals[0].formal() == conv.term.formal(),
    ensures
        truth_matched(l, r, field, query, phrase, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(l, q, w, at) && covered(q, stands.choosing, field) && covered(
            q,
            stands.choosing,
            query,
        ) && steady(q, stands, field) && steady(q, stands, query) && agrees_matched(
            q,
            field,
            query,
            phrase,
        ) implies #[trigger] stays_truth(
        w,
        r,
        at,
        meaning::said(meaning::matched(q, field, meaning::value(q, query), phrase)),
    ) by {
        lemma_context(l, l2, of, av, field, query, stands, phrase, q, w, at);
        lemma_text_value(q, query);
        let a = meaning::value(q, query);
        let t = meaning::type_of(q.cols, field);
        let id = meaning::mapping_id(q, field);
        let raw = raw_of(q, field);
        let s = text_of(av)->0;
        assert(a == Value::Str(s));
        assert(read_as_meant(s));
        assert(meaning::dated(s) is Some);
        let n = Value::Time(meaning::millis(meaning::dated(s)->0));
        assert(meaning::converted(Ty::Time, a) == n);
        lemma_matched_found(q, field, a, phrase);
        lemma_found_time(q, raw, id, s, phrase);
        lemma_same_worth(w, conv.term, vals[0], at, n);
        lemma_any_says(
            w,
            r,
            of.term,
            Op::Eq(None),
            means::Op::Eq,
            vals,
            at,
            meaning::value(q, field),
            seq![n],
        );
    }
}

} // verus!
