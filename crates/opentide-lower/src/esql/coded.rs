//! The functions whose lowering goes by what the query writes, and `CASE`.
//!
//! Verus: proved in #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};

#[cfg(verus_keep_ghost)]
use super::case_proof::{
    agreed, built, cleared, first_known, lemma_built_start, lemma_case, lemma_case_ends,
    lemma_case_even, lemma_case_pushed, lemma_widened_same, lined, vals, widened_cases,
};
#[cfg(verus_keep_ghost)]
use super::condition_proof::lemma_truth_kept;
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::expr_proof::{lemma_as_value, lemma_same_state};
#[cfg(verus_keep_ghost)]
use super::fits::with_type;
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_call, agrees_case_types, agrees_match, all_proved, bare, calls, cols_of, covered, fits,
    gives_bare, gives_box, gives_call, gives_expr, keeps, proved, shaped, steady, typed,
    unproved_code, whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::fits_call::always_coded;
#[cfg(verus_keep_ghost)]
use super::matched_proof::{agrees_matched, lemma_truth_bare, reads_text, truth_matched};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::value::{Ty, Val};
use super::widened::widened;
#[cfg(verus_keep_ghost)]
use super::widened::widened_of;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{stays_truth, stays_worth};
use vstd::prelude::*;

verus! {

broadcast use {super::fits::lemma_extends_refl, super::fits::lemma_extends_trans};

/// What the box of a `CASE` of one argument is: no `CASE` that is compared.
proof fn lemma_case_alone(l: Lower<'_>, r: Val, args: Seq<Expr>, stands: Stands)
    requires
        args.len() <= 1,
        gives_box(l, r, "case"@, args, stands),
    ensures
        gives_call(l, r, "case"@, args, stands),
{
    assert forall|of: Expr| #[trigger] calls(of, "case"@, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) by {
        reveal_with_fuel(super::fits::everywhere, 1);
        assert(!agrees_case_types(cols_of(l.env), of));
        assert(!typed(cols_of(l.env), of));
    }
}

/// A call of `MATCH` or `MATCH_PHRASE` of two arguments is the predicate that
/// says it, as a value.
#[verifier::spinoff_prover]
proof fn lemma_matched(
    l: Lower<'_>,
    p: Predicate,
    r: Val,
    args: Seq<Expr>,
    phrase: bool,
    stands: Stands,
)
    requires
        args.len() == 2,
        truth_matched(l, p, args[0], args[1], phrase, stands),
        r.ty == Ty::Bool,
        r.one,
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "bool"@) == Some(p.formal()),
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Bool(q) && says(
                p.formal(),
                *q,
            )),
    ensures
        gives_call(l, r, matching(phrase), args, stands),
        gives_bare(l, r, matching(phrase), args, stands),
{
    let name = matching(phrase);
    assert forall|of: Expr| #[trigger] calls(of, name, args) implies gives_expr(l, r, of, stands)
        && bare(l, r, of, stands) by {
        let c = match of.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        let cols = cols_of(l.env);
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
            lemma_match_value(q, stands, of, c, phrase);
            let truth = meaning::said(
                meaning::matched(q, args[0], meaning::value(q, args[1]), phrase),
            );
            assert(stays_truth(w, p, at, truth));
            lemma_as_value(w, p, r.term, at, truth);
            meaning::lemma_truth_of_value(truth);
        }
        lemma_truth_bare(l, r, p, of, stands);
    }
}

/// The name of a call that matches words, or a phrase.
pub open spec fn matching(phrase: bool) -> Text {
    if phrase {
        "match_phrase"@
    } else {
        "match"@
    }
}

/// Whether a call reads text for words as the lowering does: `MATCH` and `MATCH_PHRASE` of a
/// field and a query with no options, `KQL` and `QSTR` of a text that the query writes.
pub(super) open spec fn asks_text(name: Text, args: Seq<Expr>) -> bool {
    ||| {
        &&& name == "match"@ || name == "match_phrase"@
        &&& args.len() == 2 && !written_only(args[0]) && !written_only(args[1])
    }
    ||| (name == "kql"@ || name == "qstr"@) && args.len() == 1 && args[0].says matches Says::Text(
        Some(_),
    )
}

/// What the names of [`asks_text`] are in the meaning: functions of code that give a truth
/// value.
pub(super) proof fn lemma_asks_text(name: Text, args: Seq<Expr>)
    ensures
        meaning::is_full_text(name) ==> {
            &&& !super::fits_call::row_called(name, args.len())
            &&& !super::fits_call::coded_called(name, args.len())
            &&& !super::fits_call::rounding_called(name, args.len())
            &&& name != "cidr_match"@
            &&& forall|types: Seq<Ty>| #[trigger] meaning::call_of(name, types) is Bool
        },
        asks_text(name, args) ==> meaning::is_full_text(name),
{
    reveal_names();
    reveal_strlit("date_parse");
    reveal_strlit("date_trunc");
    reveal_strlit("bucket");
    reveal_strlit("to_version");
    reveal_strlit("to_ip");
    reveal_strlit("to_datetime");
}

/// What is known of such a call beside its term.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_match_shape(cols: meaning::Columns, r: Val, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        meaning::is_full_text(c.name@),
        r.ty == Ty::Bool,
        get(r.term.formal(), "const"@) is None,
    ensures
        shaped(cols, r, of),
{
    reveal_names();
    meaning::lemma_types_to(cols, of, c.args@.len());
    let types = meaning::types_to(cols, of, c.args@.len());
    let first = Ty::Null;
    assert forall|first: Ty| #[trigger] meaning::call_type(c.name@, types, first) == Ty::Bool by {}
    assert(meaning::type_of(cols, of) == meaning::call_of(c.name@, types));
    assert(meaning::type_of(cols, of) == Ty::Bool);
    assert(meaning::call_single(c.name@, meaning::singles_to(cols, of, c.args@.len()), Ty::Bool));
    assert(meaning::single(cols, of));
    assert(meaning::text_literal(of) is None);
    assert(whole_literal(of) is None);
}

/// What `meaning` says of such a call.
#[verifier::spinoff_prover]
proof fn lemma_match_value(q: Asked, stands: Stands, of: Expr, c: Call, phrase: bool)
    requires
        of.says == Says::Call(c),
        c.name@ == (if phrase {
            "match_phrase"@
        } else {
            "match"@
        }),
        c.args@.len() == 2,
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        covered(q, stands.choosing, c.args@[0]),
        covered(q, stands.choosing, c.args@[1]),
        steady(q, stands, c.args@[0]),
        steady(q, stands, c.args@[1]),
        agrees_matched(q, c.args@[0], c.args@[1], phrase),
        meaning::value(q, of) == meaning::as_value(
            meaning::said(meaning::matched(q, c.args@[0], meaning::value(q, c.args@[1]), phrase)),
        ),
{
    lemma_match_parts(q, stands, of, c);
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    assert("match"@.len() != "match_phrase"@.len());
    assert((c.name@ == "match_phrase"@) == phrase);
    lemma_full_text(q, of, c);
    let values = meaning::values_to(q, of, c.args@.len());
    assert(values[1] == meaning::value(q, c.args@[1]));
    lemma_matched_values(q, c, values, phrase);
}

/// What reading text for words gives for the values of two arguments.
#[verifier::spinoff_prover]
proof fn lemma_matched_values(q: Asked, c: Call, values: Seq<Value>, phrase: bool)
    requires
        c.name@ == (if phrase {
            "match_phrase"@
        } else {
            "match"@
        }),
        c.args@.len() == 2,
        values.len() == 2,
        !written_only(c.args@[0]),
        !written_only(c.args@[1]),
    ensures
        meaning::full_text(q, c, values) == meaning::as_value(
            meaning::said(meaning::matched(q, c.args@[0], values[1], phrase)),
        ),
{
    reveal(meaning::full_text);
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    assert(!meaning::has_options(c)) by {
        assert forall|i: int| 0 <= i < c.args@.len() implies !((
        #[trigger] c.args@[i]).says is Options) by {
            assert(i == 0 || i == 1);
        }
    }
    assert(meaning::written(c, 0) == Some(c.args@[0]));
    assert("match"@.len() != "match_phrase"@.len());
    assert((c.name@ == "match_phrase"@) == phrase);
}

/// What the premises of such a call say of its two arguments.
#[verifier::spinoff_prover]
proof fn lemma_match_parts(q: Asked, stands: Stands, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "match"@ || c.name@ == "match_phrase"@,
        c.args@.len() == 2,
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        covered(q, stands.choosing, c.args@[0]),
        covered(q, stands.choosing, c.args@[1]),
        steady(q, stands, c.args@[0]),
        steady(q, stands, c.args@[1]),
        !written_only(c.args@[0]),
        !written_only(c.args@[1]),
        agrees_matched(q, c.args@[0], c.args@[1], c.name@ == "match_phrase"@),
{
    hide(meaning::value);
    reveal_with_fuel(super::fits::everywhere, 1);
    assert(agrees_call(q, of));
    reveal(agrees_match);
    reveal_strlit("match");
    reveal_strlit("match_phrase");
}

/// A call that reads text for words has what [`meaning::full_text`] gives for
/// the values of its arguments.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_full_text(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        meaning::is_full_text(c.name@),
    ensures
        meaning::values_to(q, of, c.args@.len()).len() == c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> #[trigger] meaning::values_to(q, of, c.args@.len())[i]
                == meaning::value(q, c.args@[i]),
        meaning::value(q, of) == meaning::full_text(q, c, meaning::values_to(q, of, c.args@.len())),
{
    reveal_strlit("case");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("kql");
    reveal_strlit("qstr");
    meaning::lemma_values_to(q, of, c.args@.len());
    assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] meaning::values_to(
        q,
        of,
        c.args@.len(),
    )[i] == meaning::value(q, c.args@[i]) by {
        assert(meaning::value_at(q, of, i) == meaning::value(q, c.args@[i]));
    }
}

/// The names that the type of a call goes by, letter by letter.
proof fn reveal_names() {
    reveal_strlit("abs");
    reveal_strlit("ceil");
    reveal_strlit("floor");
    reveal_strlit("round");
    reveal_strlit("greatest");
    reveal_strlit("least");
    reveal_strlit("clamp");
    reveal_strlit("clamp_max");
    reveal_strlit("clamp_min");
    reveal_strlit("coalesce");
    reveal_strlit("mv_append");
    reveal_strlit("mv_dedupe");
    reveal_strlit("mv_intersection");
    reveal_strlit("mv_difference");
    reveal_strlit("mv_union");
    reveal_strlit("mv_first");
    reveal_strlit("mv_last");
    reveal_strlit("mv_min");
    reveal_strlit("mv_max");
    reveal_strlit("mv_sort");
    reveal_strlit("mv_slice");
    reveal_strlit("mv_sum");
    reveal_strlit("to_counter");
    reveal_strlit("to_gauge");
    reveal_strlit("acos");
    reveal_strlit("asin");
    reveal_strlit("atan");
    reveal_strlit("cos");
    reveal_strlit("sin");
    reveal_strlit("tan");
    reveal_strlit("exp");
    reveal_strlit("atan2");
    reveal_strlit("sqrt");
    reveal_strlit("pow");
    reveal_strlit("log");
    reveal_strlit("log10");
    reveal_strlit("signum");
    reveal_strlit("e");
    reveal_strlit("pi");
    reveal_strlit("tau");
    reveal_strlit("mv_avg");
    reveal_strlit("to_double");
    reveal_strlit("acosh");
    reveal_strlit("asinh");
    reveal_strlit("atanh");
    reveal_strlit("cosh");
    reveal_strlit("sinh");
    reveal_strlit("tanh");
    reveal_strlit("cbrt");
    reveal_strlit("copy_sign");
    reveal_strlit("hypot");
    reveal_strlit("scalb");
    reveal_strlit("round_to");
    reveal_strlit("to_degrees");
    reveal_strlit("to_radians");
    reveal_strlit("concat");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("substring");
    reveal_strlit("trim");
    reveal_strlit("ltrim");
    reveal_strlit("rtrim");
    reveal_strlit("replace");
    reveal_strlit("split");
    reveal_strlit("to_lower");
    reveal_strlit("to_upper");
    reveal_strlit("url_decode");
    reveal_strlit("from_base64");
    reveal_strlit("reverse");
    reveal_strlit("hash");
    reveal_strlit("md5");
    reveal_strlit("sha1");
    reveal_strlit("sha256");
    reveal_strlit("repeat");
    reveal_strlit("space");
    reveal_strlit("to_base64");
    reveal_strlit("url_encode");
    reveal_strlit("url_encode_component");
    reveal_strlit("json_extract");
    reveal_strlit("chunk");
    reveal_strlit("field_extract");
    reveal_strlit("date_format");
    reveal_strlit("day_name");
    reveal_strlit("month_name");
    reveal_strlit("mv_concat");
    reveal_strlit("to_string");
    reveal_strlit("to_text");
    reveal_strlit("length");
    reveal_strlit("byte_length");
    reveal_strlit("bit_length");
    reveal_strlit("locate");
    reveal_strlit("date_diff");
    reveal_strlit("mv_count");
    reveal_strlit("to_integer");
    reveal_strlit("date_extract");
    reveal_strlit("to_long");
    reveal_strlit("to_unsigned_long");
    reveal_strlit("contains");
    reveal_strlit("starts_with");
    reveal_strlit("ends_with");
    reveal_strlit("cidr_match");
    reveal_strlit("mv_contains");
    reveal_strlit("mv_intersects");
    reveal_strlit("to_boolean");
    reveal_strlit("match");
    reveal_strlit("match_phrase");
    reveal_strlit("case");
    reveal_strlit("kql");
    reveal_strlit("qstr");
}

} // verus!
#[verus_verify]
impl Lower<'_> {
    /// The functions whose lowering goes by what the query writes. `None` where
    /// it does not write what one needs: a box.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> (r matches Some(v) ==> (!unproved_code(function@) ==> gives_call(*old(self), v, function@, args@, stands))),
            always_coded(function@) && args@.len() > 0 ==> r is Some,
            function@ == "case"@ ==> get(r->0.term.formal(), "bool"@) is None && get(r->0.term.formal(), "const"@) is None,
            asks_text(function@, args@) && all_proved(args@) ==> match r {
                Some(v) => gives_bare(*old(self), v, function@, args@, stands),
                None => (function@ == "kql"@ || function@ == "qstr"@) && !reads_text(old(self).env.open, function@, args@[0]),
            },
            function@ == "substring"@ && all_proved(args@) ==> (r matches Some(v) ==> gives_bare(*old(self), v, function@, args@, stands)),
    )]
    pub(super) fn coded(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Option<Val> {
        if function == "case" {
            if args.len() > 1 {
                Some(self.case(args, stands))
            } else {
                let r = self.boxed(function, args, None, stands);
                proof! {
                    reveal_strlit("case");
                    reveal_strlit("kql");
                    reveal_strlit("qstr");
                    reveal_strlit("tbucket");
                    if all_proved(args@) {
                        lemma_case_alone(*old(self), r, args@, stands);
                    }
                }
                Some(r)
            }
        } else if function == "match" || function == "match_phrase" {
            self.match_called(args, function == "match_phrase", stands)
        } else if function == "kql" || function == "qstr" {
            self.held(function, args, at, stands)
        } else if function == "greatest" || function == "least" {
            self.extreme(function, args, stands)
        } else if function == "log" {
            self.log(args, stands)
        } else if function == "substring" {
            self.substring(args, stands)
        } else if function == "locate" {
            self.locate(args, stands)
        } else if function == "replace" {
            self.replace(args, stands)
        } else if function == "hash" {
            self.hash(args, stands)
        } else if function == "field_extract" {
            self.field_extract(args, stands)
        } else if function == "mv_union" {
            self.mv_union(args, stands)
        } else if function == "mv_sort" {
            self.mv_sort(args, stands)
        } else if function == "mv_slice" {
            self.mv_slice(args, stands)
        } else if function == "date_diff" {
            self.date_diff(args, stands)
        } else if function == "date_extract" {
            self.date_extract(args, stands)
        } else if function == "date_format" {
            self.date_format(args, stands)
        } else if function == "day_name" {
            self.named_part("%A", args, stands)
        } else if function == "month_name" {
            self.named_part("%B", args, stands)
        } else if function == "date_parse" {
            self.date_parse(args, stands)
        } else if function == "date_trunc" {
            self.date_trunc(args, stands)
        } else if function == "bucket" {
            self.bucket(args, stands)
        } else if function == "tbucket" {
            self.tbucket(args, stands)
        } else if function == "to_dateperiod" || function == "to_timeduration" {
            self.to_span(args)
        } else {
            None
        }
    }

    /// `MATCH` and `MATCH_PHRASE`.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            args@.len() == 2 ==> r is Some,
            all_proved(args@) ==> (r matches Some(v) ==> gives_call(*old(self), v, matching(phrase), args@, stands)
                && gives_bare(*old(self), v, matching(phrase), args@, stands)),
    )]
    fn match_called(&mut self, args: &[Expr], phrase: bool, stands: Stands) -> Option<Val> {
        if args.len() != 2 {
            return None;
        }
        let of = self.matches(&args[0], &args[1], phrase, stands);
        proof_decl! { let ghost p = of; }
        let r = Val::one(Term::bool(of), Ty::Bool);
        proof! {
            if all_proved(args@) { assert(proved(args@[0]) && proved(args@[1])); lemma_matched(*old(self), p, r, args@, phrase, stands); }
        }
        Some(r)
    }

    /// `CASE`: a condition and its value in turn, and the value where none
    /// holds.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_verify(spinoff_prover, rlimit(40))]
    #[expect(clippy::too_many_lines, reason = "the proof stands between the lines")]
    #[verus_spec(r =>
        requires
            args@.len() > 1,
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> gives_call(*old(self), r, "case"@, args@, stands),
            get(r.term.formal(), "bool"@) is None && get(r.term.formal(), "const"@) is None,
    )]
    fn case(&mut self, args: &[Expr], stands: Stands) -> Val {
        proof_decl! {
            let ghost before = *self;
            let ghost mut thens: Seq<Val> = Seq::empty();
        }
        // A condition among the values stands as one that nothing is right
        // over.
        let own = Stands {
            choosing: stands.choosing,
            several: stands.several,
            under_not: false,
        };
        let mut cases = Vec::new();
        let (mut ty, mut one) = (Ty::Null, true);
        let mut i = 0;
        proof! { lemma_built_start(before, args@, stands); }
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    i == 2 * cases@.len(),
                    i <= args@.len(),
                    keeps(before, *self),
                    args@.len() > 1,
                    own == cleared(stands),
                    thens.len() == cases@.len(),
                    all_proved(args@) ==> built(before, args@, stands, cases@, thens),
                    one ==> forall|k: int| 0 <= k < thens.len() ==> (#[trigger] thens[k]).one,
                    all_proved(args@) && lined(before, args@) && agreed(cols_of(before.env), args@) ==> {
                        &&& ty == first_known(vals(cols_of(before.env), args@).take(i as int))
                        &&& (ty is Null || ty == first_known(vals(cols_of(before.env), args@)))
                    },
                decreases args@.len() - i,
            )
        )]
        while i + 1 < args.len() {
            proof_decl! { let ghost held = *self; }
            let when = self.condition(&args[i], own);
            proof_decl! { let ghost mid = *self; }
            let then = self.value(&args[i + 1], stands);
            let next = either(ty, then.ty);
            proof! {
                if all_proved(args@) {
                assert(proved(args@[i as int]));
                assert(proved(args@[i as int + 1]));
                lemma_truth_kept(before, held, when, args@[i as int], cleared(stands));
                lemma_same_state(before, mid, then, args@[i as int + 1], stands);
                lemma_case_pushed(
                    before, args@, stands, cases@, thens, when, then, ty, next, i as int,
                );
                }
                thens = thens.push(then);
            }
            ty = next;
            one = one && then.one;
            cases.push((when, then.term));
            i += 2;
        }
        proof_decl! { let ghost made = cases@; }
        if i < args.len() {
            proof_decl! { let ghost held = *self; }
            let rest = self.value(&args[i], stands);
            let next = either(ty, rest.ty);
            proof! {
                if all_proved(args@) {
                assert(proved(args@[i as int]));
                lemma_same_state(before, held, rest, args@[i as int], stands);
                lemma_case_ends(before, args@, stands, cases@, thens, rest, ty, next, i as int);
                }
            }
            let wide = matches!(next, Ty::Double);
            let one = one && rest.one;
            proof_decl! { let ghost fin = rest; }
            let (cases, otherwise) = if wide {
                (widen_cases(cases), widened(rest.term))
            } else {
                proof! { lemma_widened_same(cases@); }
                (cases, rest.term)
            };
            proof_decl! { let ghost made_again = cases@; let ghost last = otherwise; }
            let term = Term::choose(cases, Some(otherwise));
            let r = Val {
                term,
                ty: next,
                one,
            };
            proof! {
                if all_proved(args@) { lemma_case(before, args@, stands, made, made_again, thens, Some(fin), Some(last), wide, r); }
            }
            r
        } else {
            proof! { if all_proved(args@) { lemma_case_even(before, args@, ty, cases@, i as int); } }
            let wide = matches!(ty, Ty::Double);
            let cases = if wide {
                widen_cases(cases)
            } else {
                proof! { lemma_widened_same(cases@); }
                cases
            };
            proof_decl! { let ghost made_again = cases@; }
            let term = Term::choose(cases, None);
            let r = Val { term, ty, one };
            proof! {
                if all_proved(args@) { lemma_case(before, args@, stands, made, made_again, thens, None, None, wide, r); }
            }
            r
        }
    }
}

/// The cases with the term of each one widened to a double.
#[verus_spec(r =>
    ensures
        widened_cases(cases@, r@, true),
)]
fn widen_cases(cases: Vec<(Predicate, Term)>) -> Vec<(Predicate, Term)> {
    proof_decl! { let ghost all = cases@; }
    let mut made: Vec<(Predicate, Term)> = Vec::with_capacity(cases.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            made@.len() == iter.index(),
            forall|k: int| 0 <= k < made@.len() ==> (#[trigger] made@[k]).0 == all[k].0 && widened_of(all[k].1, made@[k].1),
    ))]
    for (when, then) in cases {
        proof_decl! { let ghost n = iter.index() as int; }
        proof! { assert(all[n] == (when, then)); }
        made.push((when, widened(then)));
    }
    proof! {
        reveal(widened_cases);
        assert(made@.len() == all.len());
    }
    made
}

/// The type of a value that is one of two.
#[verus_spec(r =>
    ensures
        ty is Null ==> r == other,
        other is Null ==> r == ty,
        ty == other ==> r == ty,
        !(ty is Null) && !(other is Null) ==> r == ty || r == with_type(ty, other),
)]
fn either(ty: Ty, other: Ty) -> Ty {
    if matches!(ty, Ty::Null) {
        other
    } else if !matches!(other, Ty::Null) && !same_ty(ty, other) {
        ty.with(other)
    } else {
        ty
    }
}

/// Whether two types are the same one. Its derived equality is not told to the
/// verifier.
#[verus_spec(r =>
    ensures
        r == (a == b),
)]
pub(super) fn same_ty(a: Ty, b: Ty) -> bool {
    matches!(
        (a, b),
        (Ty::Unknown, Ty::Unknown)
            | (Ty::Null, Ty::Null)
            | (Ty::Bool, Ty::Bool)
            | (Ty::Int, Ty::Int)
            | (Ty::Long, Ty::Long)
            | (Ty::Double, Ty::Double)
            | (Ty::Text, Ty::Text)
            | (Ty::Time, Ty::Time)
            | (Ty::Span, Ty::Span)
            | (Ty::Ip, Ty::Ip)
            | (Ty::Version, Ty::Version)
            | (Ty::Vector, Ty::Vector)
            | (Ty::Summary, Ty::Summary)
            | (Ty::Other, Ty::Other)
    )
}

#[cfg(test)]
mod tests {
    use super::{Ty, either, same_ty};

    const ALL: [Ty; 14] = [
        Ty::Unknown,
        Ty::Null,
        Ty::Bool,
        Ty::Int,
        Ty::Long,
        Ty::Double,
        Ty::Text,
        Ty::Time,
        Ty::Span,
        Ty::Ip,
        Ty::Version,
        Ty::Vector,
        Ty::Summary,
        Ty::Other,
    ];

    #[test]
    fn two_types_are_the_same_where_they_are_equal() {
        for a in ALL {
            for b in ALL {
                assert_eq!(same_ty(a, b), a == b, "{a:?} {b:?}");
            }
        }
    }

    #[test]
    fn a_value_of_a_type_beside_null_or_itself_has_that_type() {
        for ty in ALL {
            assert_eq!(either(Ty::Null, ty), ty, "null, {ty:?}");
            assert_eq!(either(ty, Ty::Null), ty, "{ty:?}, null");
            assert_eq!(either(ty, ty), ty, "{ty:?}, {ty:?}");
        }
    }

    #[test]
    fn a_value_of_another_type_is_the_sum_of_the_two() {
        for (a, b, sum) in [
            (Ty::Int, Ty::Long, Ty::Long),
            (Ty::Long, Ty::Int, Ty::Long),
            (Ty::Int, Ty::Double, Ty::Double),
            (Ty::Double, Ty::Long, Ty::Double),
            (Ty::Unknown, Ty::Int, Ty::Unknown),
            (Ty::Time, Ty::Int, Ty::Time),
            (Ty::Bool, Ty::Text, Ty::Int),
        ] {
            assert_eq!(either(a, b), sum, "{a:?}, {b:?}");
        }
    }
}
