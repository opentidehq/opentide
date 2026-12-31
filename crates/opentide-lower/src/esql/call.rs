//! A call of a function, by what its row says it lowers to.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Call, Expr, Kind, Says};

use super::arithmetic::within_32_bits;
#[cfg(verus_keep_ghost)]
use super::call_proof::{
    calls_scalar, given_type, gives_casts, gives_list, gives_maybe_list, gives_scalars, gives_term,
    gives_terms, is_call, is_mark, lemma_box_shape, lemma_boxed_gives, lemma_call_gives,
    lemma_coded_box, lemma_coded_called, lemma_coded_made, lemma_coded_type,
    lemma_first_known_prefix, lemma_over_under, lemma_plain_box, lemma_row_bound, lemma_row_call,
    lemma_row_called, lemma_row_casts, lemma_row_settles, lemma_same_term, lemma_scalar_box,
    lemma_term_over, lemma_test_over, lemma_unwraps_held, lemma_word_of_cut, read_ty, reads_event,
    row_bare, row_keys, row_settles, row_unwraps, row_worth, row_worth_under, takes_every,
    types_of, word_of,
};
#[cfg(verus_keep_ghost)]
use super::case_proof::{first_known, lemma_first_known_push};
use super::compared::converted;
use super::expr::{Lower, Stands, pure, pure_of, terms, uppercase, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{
    all_proved, bare, calls, casts, cols_of, covered, filled_row, fits, gives_box, gives_call,
    gives_expr, keeps, proved, steady, typed, written_only,
};
#[cfg(verus_keep_ghost)]
use super::fits_call::{
    always_coded, box_row, code_type, coded_called, converts, esql_says, lists_some, narrows,
    never_one, pending_name, plain_function, plain_operator, plain_signature, proved_name,
    rounding_rows, row_called, takes_lists, test_called,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::networks::{asks_networks, lemma_cidr, lemma_cidr_events, lemma_networks_box};
use super::once::{bound, held, held_one};
use super::rounded::is_rounding;
use super::settled::settled;
use super::value::{Ty, Val};
use super::widened::widened;
use crate::fill::writes_again;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Op, Predicate, Term, Why, under};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::profile::LowersSays;
use crate::profile::{Given, Lowers, Profile, Row, Signature, Template, asks};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{asks as asks_box, lemma_text_worth};
use crate::words::{Case, Dialect, Repeats, Span, Truth};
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
use vstd::prelude::*;

verus! {

broadcast use super::fits::lemma_extends_refl, super::fits::lemma_extends_trans;

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// A call of a function or an aggregate.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|of: Expr| #[trigger] is_call(of, *call) && proved(of) ==> gives_expr(*old(self), r, of, stands)
                && bare(*old(self), r, of, stands),
    )]
    pub(super) fn call(&mut self, call: &Call, at: ByteSpan, stands: Stands) -> Val {
        if matches!(call.kind, Kind::Unknown) {
            return self.call_unknown(call, stands);
        }
        if matches!(call.kind, Kind::Aggregate) && self.aggs.is_some() {
            return self.aggregate_of(call, at, stands);
        }
        let r = self.function(&call.name, &call.args, at, stands);
        proof! { lemma_call_gives(*old(self), r, *call, stands); }
        r
    }

    /// A call of a function that the catalogue does not have: a box of its name.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn call_unknown(&mut self, call: &Call, stands: Stands) -> Val {
        let args = self.arguments(&call.args, stands, Vec::new());
        let of = Boxed::new(&uppercase(&call.name), Why::Unresolved, args);
        boxed_value(of)
    }

    /// An aggregate beside a `STATS`: the aggregates are the stage's.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn aggregate_of(&mut self, call: &Call, at: ByteSpan, stands: Stands) -> Val {
        self.aggregated(&call.name, &call.args, at, stands)
    }

    /// The arguments of a box, in order, after those it already has.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn arguments(
        &mut self,
        of: &[Expr],
        stands: Stands,
        mut arguments: Vec<Argument>,
    ) -> Vec<Argument> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                keeps(*old(self), *self),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            let one = self.argument(&of[i], stands);
            arguments.push(one);
            i += 1;
        }
        arguments
    }

    /// An argument of a box.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn argument(&mut self, expr: &Expr, stands: Stands) -> Argument {
        Argument::Of(self.argument_term(expr, stands))
    }

    /// The term of an argument of a box: the value of a part of the query, and
    /// the text of `*` and of a map of options as they are written.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(t =>
        ensures
            keeps(*old(self), *final(self)),
            proved(*expr) ==> gives_term(*old(self), t, *expr, stands),
    )]
    fn argument_term(&mut self, expr: &Expr, stands: Stands) -> Term {
        match &expr.says {
            Says::Star | Says::Options => {
                let text = self.of(expr.at);
                let t = Term::text(text.as_str());
                proof! {
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger stays_worth(w, t, at, meaning::value(q, *expr))]
                        fits(*old(self), q, w, at) implies stays_worth(
                        w,
                        t,
                        at,
                        meaning::value(q, *expr),
                    ) by {
                        reveal_with_fuel(meaning::value, 2);
                        let said = meaning::source_at(q.text, expr.at);
                        assert(meaning::value(q, *expr) == Value::Str(said));
                        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::worth(
                            w,
                            t,
                            here,
                            Value::Str(said),
                        ) by {
                            lemma_text_worth(w, t, here, said);
                        }
                    }
                }
                t
            }
            _ => self.value(expr, stands).term,
        }
    }

    /// The terms of the arguments of a call, one for each.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(of@) ==> gives_terms(*old(self), r@, of@, stands),
    )]
    fn argument_terms(&mut self, of: &[Expr], stands: Stands) -> Vec<Term> {
        let mut terms: Vec<Term> = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                keeps(*old(self), *self),
                terms@.len() == i,
                all_proved(of@) ==> gives_terms(*old(self), terms@, of@.take(i as int), stands),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost before = *self; }
            let t = self.argument_term(&of[i], stands);
            proof! {
                if all_proved(of@) {
                    assert(proved(of@[i as int]));
                    lemma_same_term(*old(self), before, t, of@[i as int], stands);
                }
            }
            terms.push(t);
            i += 1;
        }
        proof! { assert(of@.take(of@.len() as int) =~= of@); }
        terms
    }

    /// A box of a call: with what its row says of it, or, where the row is not
    /// of a box, as a function of what it reads that gives null where it fails.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            !(says is None && reads_event(function@)) ==> {
                &&& r.ty is Unknown && !r.one
                &&& plainly(r.term.formal())
                &&& get(r.term.formal(), "const"@) is None
                &&& get(r.term.formal(), "field"@) is None
                &&& get(r.term.formal(), "bool"@) is None
            },
            (if let Some(s) = says { plain_signature(s.says()) } else { !reads_event(function@) })
                && all_proved(args@) ==> gives_box(*old(self), r, function@, args@, stands),
    )]
    pub(super) fn boxed(
        &mut self,
        function: &str,
        args: &[Expr],
        says: Option<&Signature>,
        stands: Stands,
    ) -> Val {
        if says.is_none() && reads_the_event(function) {
            return self.boxed_of_event(function, args, stands);
        }
        let name = uppercase(function);
        let terms = self.argument_terms(args, stands);
        proof_decl! { let ghost given = terms@; }
        let arguments = as_arguments(terms);
        let of = match says {
            Some(says) => says.of(&name, arguments),
            None => pure_of(&name, arguments),
        };
        proof_decl! { let ghost asked = of; }
        let term = Term::boxed(of);
        let r = Val {
            term,
            ty: Ty::Unknown,
            one: false,
        };
        proof! {
            lemma_box_shape(asked, r.term);
            if (if let Some(s) = says { plain_signature(s.says()) } else { true }) {
                lemma_plain_box(asked, r.term, given);
                if all_proved(args@) {
                    lemma_boxed_gives(*old(self), r, function@, args@, given, stands);
                }
            }
        }
        r
    }

    /// A box of a call that reads the event, and the time of the run.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn boxed_of_event(&mut self, function: &str, args: &[Expr], stands: Stands) -> Val {
        let name = uppercase(function);
        let args = self.arguments(args, stands, vec![Argument::Row]);
        let mut of = pure_of(&name, args);
        // It reads the time of the run as well, as `now-1d` does.
        of.same_answer = Some(Repeats::Run);
        boxed_value(of)
    }

    /// The lowering of a function by what its row says.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) && proved_name(function@, args@) ==> gives_scalars(*old(self), r, function@, args@, stands),
            all_proved(args@) && converts(function@) && args@.len() == 1 && !written_only(args@[0]) ==> gives_casts(
                *old(self),
                r,
                function@,
                args@[0],
                stands,
            ),
    )]
    pub(super) fn function(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        stands: Stands,
    ) -> Val {
        proof! {
            reveal_strlit("function");
            lemma_row_called(function@, args@.len());
            lemma_coded_called(function@, args@.len());
            reveal_strlit("cidr_match");
        }
        if is_row_called(function, args.len()) && !has_options(args) {
            return self.row_call(function, args, stands);
        }
        if function == "cidr_match" && args.len() > 1 && !has_options(args) {
            return self.cidr_match(args, stands);
        }
        if is_rounding(function, args.len()) && !has_options(args) {
            return self.rounded(function, args, stands);
        }
        if is_coded_called(function, args.len()) && !has_options(args) {
            return self.code_call(function, args, at, stands);
        }
        match rows().row("function", function) {
            None => self.boxed(function, args, None, stands),
            Some(row) => match &row.lowers {
                Lowers::Box(says) => {
                    let made = self.boxed(function, args, Some(says), stands);
                    let r = as_given(made, gives_of(row));
                    proof! {
                        if all_proved(args@) && proved_name(function@, args@) {
                            lemma_scalar_box(*old(self), made, r, function@, args@, stands);
                        }
                    }
                    r
                }
                _ => self.function_other(function, args, at, row, stands),
            },
        }
    }

    /// `CIDR_MATCH`, or the engine asked for it.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            asks_networks("cidr_match"@, args@.len()),
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) && (forall|i: int| 0 <= i < args@.len() ==> !written_only(#[trigger] args@[i])) ==> gives_scalars(
                *old(self),
                r,
                "cidr_match"@,
                args@,
                stands,
            ),
    )]
    fn cidr_match(&mut self, args: &[Expr], stands: Stands) -> Val {
        proof_decl! { let ghost before = *self; }
        if let Some(of) = self.in_networks(args, stands) {
            return of;
        }
        let made = self.boxed("cidr_match", args, None, stands);
        let r = Val {
            term: made.term,
            ty: Ty::Bool,
            one: false,
        };
        proof! {
            lemma_cidr();
            lemma_cidr_events();
            if all_proved(args@) {
                lemma_networks_box(before, made, r, args@, stands);
            }
        }
        r
    }

    /// A call of a function of [`row_called`]. Nothing is converted around it as `filled`
    /// does, for that is not needed.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            row_called(function@, args@.len()),
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) && proved_name(function@, args@) ==> gives_scalars(*old(self), r, function@, args@, stands),
            all_proved(args@) && converts(function@) && args@.len() == 1 && !written_only(args@[0]) ==> gives_casts(
                *old(self),
                r,
                function@,
                args@[0],
                stands,
            ),
    )]
    fn row_call(&mut self, function: &str, args: &[Expr], stands: Stands) -> Val {
        let values = self.values(args, stands);
        proof_decl! { let ghost given = values@; }
        let one = !is_never_one(function) && (!is_takes_lists(function) || all_one(&values));
        // A date is counted from 1970.
        let dated =
            (function == "to_long" || function == "to_double") && matches!(values[0].ty, Ty::Time);
        let (gives, filled) = match rows().row("function", function) {
            Some(row) if dated => (gives_of(row), None),
            Some(row) if is_converts(function) || is_lists_some(function) => {
                (gives_of(row), row_settled(row, &values, one))
            }
            Some(row) => (gives_of(row), row_holding(row, &values)),
            None => ("", None),
        };
        let ty = type_given(gives, &values);
        let ty = if is_clamp(function) {
            clamped(&values, ty)
        } else {
            ty
        };
        proof_decl! {
            let ghost asked = filled is None;
            let ghost made;
        }
        let term = match filled {
            Some(of) => {
                proof! { made = of; }
                of
            }
            None if dated => {
                let (date, held) = held_one(&values[0]);
                let of = since_1970(&date, function == "to_long");
                proof! { made = of; }
                bound(settled(of, one), held)
            }
            None => {
                let of = boxed_call(function, values);
                proof! { made = of; }
                of
            }
        };
        // Each value is in the type of the call (`meaning::case_value`), and an `integer`
        // has 32 bits.
        let term = if (function == "coalesce" || is_clamp(function)) && matches!(ty, Ty::Double) {
            widened(term)
        } else if is_narrowed(function) && matches!(ty, Ty::Int) {
            within_32_bits(term)
        } else {
            term
        };
        let r = Val { term, ty, one };
        proof! {
            reveal_strlit("function");
            reveal_strlit("coalesce");
            reveal_strlit("mv_append");
            reveal_strlit("to_long");
            reveal_strlit("to_double");
            assert(plain_function(function@));
            if all_proved(args@) && proved_name(function@, args@) {
                lemma_row_call(*old(self), made, r, function@, args@, given, asked, stands);
            }
            if all_proved(args@) && converts(function@) && !written_only(args@[0]) {
                assert(args@ =~= seq![args@[0]]);
                lemma_row_casts(*old(self), made, r, function@, args@[0], given, asked, stands);
            }
        }
        r
    }

    /// A call of a function of [`coded_called`]: by its code, or, where the query does not
    /// write what that needs, asked of the engine, with the type that the function gives.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            coded_called(function@, args@.len()),
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> gives_scalars(*old(self), r, function@, args@, stands),
    )]
    fn code_call(&mut self, function: &str, args: &[Expr], at: ByteSpan, stands: Stands) -> Val {
        proof_decl! {
            let ghost before = *self;
            let ghost proved_all = all_proved(args@);
        }
        proof! { lemma_coded_called(function@, args@.len()); }
        let ty = match self.coded(function, args, at, stands) {
            Some(of) => {
                // The null of a negative length is the one constant. That no other is a
                // constant or a truth value is what the proof reads here: a condition would
                // take it for one.
                if function == "substring" || function == "case" || is_plain_call(&of.term) {
                    proof! {
                        reveal_strlit("substring");
                        reveal_strlit("case");
                        reveal_strlit("field_extract");
                        if proved_all {
                            lemma_coded_made(before, of, function@, args@, stands);
                        }
                    }
                    return of;
                }
                of.ty
            }
            None => self.asked_type(function, args, stands),
        };
        proof_decl! { let ghost middle = *self; }
        let made = self.boxed(function, args, None, stands);
        let r = Val {
            term: made.term,
            ty,
            one: false,
        };
        proof! {
            reveal_strlit("case");
            if proved_all {
                assert forall|of: Expr|
                    #![trigger calls_scalar(of, function@, args@)]
                    calls_scalar(of, function@, args@) && before.aggs is None
                        && typed(cols_of(before.env), of) implies ty == meaning::type_of(
                    cols_of(before.env),
                    of,
                ) by {
                    assert(calls(of, function@, args@));
                }
                lemma_coded_box(before, made, r, function@, args@, stands);
            }
        }
        r
    }

    /// The type of such a call that the engine is asked.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        requires
            coded_called(function@, args@.len()),
            !always_coded(function@),
        ensures
            keeps(*old(self), *final(self)),
            all_proved(args@) ==> forall|of: Expr|
                #![trigger calls_scalar(of, function@, args@)]
                calls_scalar(of, function@, args@) && old(self).aggs is None
                    && typed(cols_of(old(self).env), of) ==> r == meaning::type_of(cols_of(old(self).env), of),
    )]
    fn asked_type(&mut self, function: &str, args: &[Expr], stands: Stands) -> Ty {
        proof_decl! {
            let ghost before = *self;
            let ghost mut first: Option<Val> = None;
        }
        let ty = if let Some(ty) = type_of_code(function) {
            ty
        } else {
            let of = if function == "date_trunc" {
                self.value(&args[1], stands)
            } else {
                self.value(&args[0], stands)
            };
            proof! { first = Some(of); }
            if function == "bucket" && !matches!(of.ty, Ty::Time) {
                Ty::Unknown
            } else {
                of.ty
            }
        };
        proof! {
            if all_proved(args@) {
                assert forall|of: Expr|
                    #![trigger calls_scalar(of, function@, args@)]
                    calls_scalar(of, function@, args@) && before.aggs is None
                        && typed(cols_of(before.env), of) implies ty == meaning::type_of(
                    cols_of(before.env),
                    of,
                ) by {
                    let c = match of.says {
                        Says::Call(c) => c,
                        _ => arbitrary(),
                    };
                    lemma_coded_type(before, ty, first, of, c, stands);
                }
            }
        }
        ty
    }

    /// A function whose row is a term, a test, code or nothing.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn function_other(
        &mut self,
        function: &str,
        args: &[Expr],
        at: ByteSpan,
        row: &Row,
        stands: Stands,
    ) -> Val {
        let options = has_options(args);
        match &row.lowers {
            Lowers::Code(_) if !options => match self.coded(function, args, at, stands) {
                Some(of) => of,
                None => self.boxed(function, args, None, stands),
            },
            Lowers::Term(_) if function == "exp" => match self.power_of_e(args, stands) {
                Some(of) => of,
                None => self.boxed(function, args, None, stands),
            },
            // A call of nothing is no term.
            Lowers::Term(_) | Lowers::Test(_) => {
                if options || args.is_empty() && function == "coalesce" {
                    return self.boxed(function, args, None, stands);
                }
                let values = self.values(args, stands);
                self.filled("function", function, function, values)
            }
            Lowers::Box(says) => {
                let of = self.boxed(function, args, Some(says), stands);
                as_given(of, gives_of(row))
            }
            _ => self.boxed(function, args, None, stands),
        }
    }

    /// A row's expression over these arguments, or a box where they do not fit.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    pub(super) fn filled(&mut self, of: &str, name: &str, called: &str, args: Vec<Val>) -> Val {
        let profile = self.s.profile;
        let Some(row) = profile.row(of, name) else {
            return Val::one(Term::any(&self.unknown("mapping", None)), Ty::Unknown);
        };
        let args = as_taken(&row.takes, &args);
        let gives = gives_of(row);
        if (name == "mv_min" || name == "mv_max")
            && args.len() == 1
            && let Some(plain) = filled_with(row, &args[0])
        {
            let rank = self.rank(&args[0]);
            let ty = args[0].ty;
            let (of, held) = held_one(&args[0]);
            let plain = if held.is_empty() {
                Some(plain)
            } else {
                filled_with(row, &of)
            };
            if let Some(plain) = plain {
                let term = rank.choose(plain, boxed_call(called, vec![of]));
                return Val::one(bound(term, held), ty);
            }
        }
        let ty = type_given(gives, &args);
        let one = !is_list(gives) && (!may_be_list(gives) || all_one(&args));
        // Arguments that are written again, where the row or the code here does.
        let again = matches!(&row.lowers, Lowers::Term(template) | Lowers::Test(template) if writes_again(template, args.len(), one));
        let (args, held) = if again {
            held(args)
        } else {
            (args, Vec::new())
        };
        let term = match row_over(row, &args) {
            Some(of) => of,
            None => boxed_call(called, args),
        };
        let ty = if matches!(row.lowers, Lowers::Test(_)) {
            Ty::Bool
        } else {
            ty
        };
        let term = bound(term, held);
        Val { term, ty, one }
    }

    /// `EXP`.
    // unproved(pending #5242)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
    )]
    fn power_of_e(&mut self, args: &[Expr], stands: Stands) -> Option<Val> {
        if args.len() != 1 {
            return None;
        }
        let (of, held) = held_one(&self.value(&args[0], stands));
        // Past this it is infinite, which no number of a module is.
        let most = vec![Term::constant(Constant::Real(709.0))];
        let fits = Predicate::test(of.term.again(), Op::Le, most, Truth::False);
        let large = Term::boxed(pure("EXP", vec![of.term.again()]));
        let there = Predicate::present(of.term.again());
        let single = Term::call("size", vec![of.term.again()]);
        let single = Predicate::test(single, Op::Gt, vec![whole(1)], Truth::False);
        let is_large = Predicate::all(vec![there, Predicate::not(single)]);
        let term = Term::call("exp", vec![of.term]);
        let term = Term::choose(vec![(fits, term), (is_large, large)], None);
        Some(Val::one(bound(term, held), Ty::Double))
    }
}

/// The profile that ES|QL's lowering reads its rows from: the data of the catalogue,
/// read once by `crate::esql::profile`. Tests read that the rows of `-x` and `%` are the
/// calls it claims (`each_row_that_is_a_term_or_a_test_is_tidy_and_takes_nothing`), and
/// those of the functions of [`row_called`] (`the_row_of_a_proved_call_is_a_call`) and of a
/// rounding (`the_rows_of_a_rounding_are_plain`). That
/// they are the rows the meaning names (`row_of`) is what the meaning's name stands for.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r.says() == esql_says(),
        plain_operator("neg"@) && plain_operator("mod"@),
        forall|name: Text, args: nat| #[trigger] row_called(name, args) ==> plain_function(name),
        rounding_rows(),
        plain_function("cidr_match"@),
)]
pub(super) fn rows() -> &'static Profile {
    super::profile()
}

/// Terms as the arguments of a box, in order.
#[verus_spec(r =>
    ensures
        r@ == terms@.map_values(|t: Term| Argument::Of(t)),
)]
fn as_arguments(terms: Vec<Term>) -> Vec<Argument> {
    let mut all: Vec<Argument> = Vec::with_capacity(terms.len());
    proof_decl! { let ghost given = terms@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            all@ == given.take(iter.index() as int).map_values(|one: Term| Argument::Of(one)),
    ))]
    for one in terms {
        proof_decl! { let ghost n = iter.index() as int; }
        all.push(Argument::Of(one));
        proof! {
            assert(all@ =~= given.take(n + 1).map_values(|one: Term| Argument::Of(one)));
        }
    }
    proof! { assert(given.take(given.len() as int) =~= given); }
    all
}

/// A box as a value.
#[verus_spec(r =>
    ensures
        r.ty is Unknown && !r.one,
)]
fn boxed_value(of: Boxed) -> Val {
    Val {
        term: Term::boxed(of),
        ty: Ty::Unknown,
        one: false,
    }
}

/// Whether a call is one of those that `row_call` lowers ([`row_called`]).
#[verus_spec(r =>
    ensures
        r == row_called(name@, args as nat),
)]
fn is_row_called(name: &str, args: usize) -> bool {
    proof! {
        reveal_strlit("acos");
        reveal_strlit("asin");
        reveal_strlit("atan");
        reveal_strlit("cos");
        reveal_strlit("sin");
        reveal_strlit("tan");
        reveal_strlit("sqrt");
        reveal_strlit("log10");
        reveal_strlit("length");
        reveal_strlit("byte_length");
        reveal_strlit("bit_length");
        reveal_strlit("trim");
        reveal_strlit("ltrim");
        reveal_strlit("rtrim");
        reveal_strlit("md5");
        reveal_strlit("sha1");
        reveal_strlit("sha256");
        reveal_strlit("mv_count");
        reveal_strlit("atan2");
        reveal_strlit("pow");
        reveal_strlit("left");
        reveal_strlit("mv_concat");
        reveal_strlit("concat");
        reveal_strlit("signum");
        reveal_strlit("mv_avg");
        reveal_strlit("right");
        reveal_strlit("coalesce");
        reveal_strlit("to_lower");
        reveal_strlit("to_upper");
        reveal_strlit("clamp");
        reveal_strlit("clamp_max");
        reveal_strlit("clamp_min");
        reveal_strlit("mv_append");
    }
    args == 1 && is_converts(name)
        || args == 1
            && (name == "acos"
                || name == "asin"
                || name == "atan"
                || name == "cos"
                || name == "sin"
                || name == "tan"
                || name == "sqrt"
                || name == "log10"
                || name == "length"
                || name == "byte_length"
                || name == "bit_length"
                || name == "trim"
                || name == "ltrim"
                || name == "rtrim"
                || name == "md5"
                || name == "sha1"
                || name == "sha256"
                || name == "mv_count"
                || name == "signum"
                || name == "mv_avg"
                || name == "to_lower"
                || name == "to_upper"
                || name == "mv_dedupe"
                || is_narrowed(name))
        || args == 2
            && (name == "atan2"
                || name == "pow"
                || name == "left"
                || name == "mv_concat"
                || name == "right"
                || name == "clamp_max"
                || name == "clamp_min"
                || name == "mv_append"
                || name == "split"
                || name == "mv_intersection"
                || name == "mv_difference"
                || is_test_called(name))
        || args == 3 && name == "clamp"
        || args >= 1 && (name == "concat" || name == "coalesce")
}

/// Whether a function keeps a value between two others ([`meaning::clamps`]).
#[verus_spec(r =>
    ensures
        r == meaning::clamps(name@),
)]
fn is_clamp(name: &str) -> bool {
    proof! {
        reveal_strlit("clamp");
        reveal_strlit("clamp_max");
        reveal_strlit("clamp_min");
    }
    name == "clamp" || name == "clamp_max" || name == "clamp_min"
}

/// Whether an `integer` of a function is null past 32 bits ([`narrows`]).
#[verus_spec(r =>
    ensures
        r == narrows(name@),
)]
fn is_narrowed(name: &str) -> bool {
    proof! {
        reveal_strlit("abs");
        reveal_strlit("mv_sum");
    }
    name == "abs" || name == "mv_sum"
}

/// The type of numbers kept between two others: the widest of theirs, and of anything
/// else, the first.
#[verus_spec(r =>
    ensures
        r == meaning::clamped_type(types_of(args@), first),
)]
fn clamped(args: &[Val], first: Ty) -> Ty {
    proof! { reveal(meaning::clamped_type); }
    if !matches!(first, Ty::Int | Ty::Long | Ty::Unknown) {
        return first;
    }
    let mut unknown = false;
    let mut long = false;
    let mut i = 0;
    proof_decl! { let ghost tys = types_of(args@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            tys == types_of(args@),
            tys.len() == args@.len(),
            first is Int || first is Long || first is Unknown,
            forall|j: int| 0 <= j < i ==> !((#[trigger] tys[j]) is Double),
            unknown == exists|j: int| 0 <= j < i && (#[trigger] tys[j]) is Unknown,
            long == exists|j: int| 0 <= j < i && (#[trigger] tys[j]) is Long,
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        proof! { assert(tys[i as int] == args@[i as int].ty); }
        match args[i].ty {
            Ty::Double => {
                proof! {
                    reveal(meaning::clamped_type);
                    assert(tys[i as int] == Ty::Double);
                }
                return Ty::Double;
            }
            Ty::Unknown => unknown = true,
            Ty::Long => long = true,
            _ => {}
        }
        i += 1;
    }
    if unknown {
        Ty::Unknown
    } else if long {
        Ty::Long
    } else {
        first
    }
}

/// The type of the functions of code that have one ([`code_type`]).
#[verus_spec(r =>
    ensures
        r == code_type(name@),
)]
fn type_of_code(name: &str) -> Option<Ty> {
    if name == "substring"
        || name == "replace"
        || name == "hash"
        || name == "date_format"
        || name == "day_name"
        || name == "month_name"
    {
        Some(Ty::Text)
    } else if name == "locate" || name == "date_diff" {
        Some(Ty::Int)
    } else if name == "date_extract" {
        Some(Ty::Long)
    } else if name == "date_parse" {
        Some(Ty::Time)
    } else if name == "log" {
        Some(Ty::Double)
    } else {
        None
    }
}

/// Whether a call is one of those that `code_call` lowers ([`coded_called`]).
#[verus_spec(r =>
    ensures
        r == coded_called(name@, args as nat),
)]
fn is_coded_called(name: &str, args: usize) -> bool {
    args > 0
        && (type_of_code(name).is_some()
            || name == "case"
            || name == "greatest"
            || name == "least"
            || name == "mv_union"
            || args <= 2 && name == "mv_sort"
            || args == 3 && name == "mv_slice"
            || args == 2 && (name == "date_trunc" || name == "bucket"))
}

/// Whether a term is no constant and no truth value.
#[verus_spec(r =>
    ensures
        r ==> get(of.formal(), "const"@) is None && get(of.formal(), "bool"@) is None,
)]
fn is_plain_call(of: &Term) -> bool {
    under(of.draft(), "const").is_none() && under(of.draft(), "bool").is_none()
}

/// Whether the row of a function of [`row_called`] is a test ([`test_called`]).
#[verus_spec(r =>
    ensures
        r == test_called(name@),
)]
fn is_test_called(name: &str) -> bool {
    proof! {
        reveal_strlit("contains");
        reveal_strlit("starts_with");
        reveal_strlit("ends_with");
        reveal_strlit("mv_contains");
        reveal_strlit("mv_intersects");
    }
    name == "contains"
        || name == "starts_with"
        || name == "ends_with"
        || name == "mv_contains"
        || name == "mv_intersects"
}

/// Whether a function of [`row_called`] gives a list of a list ([`takes_lists`]).
#[verus_spec(r =>
    ensures
        r == takes_lists(name@),
)]
fn is_takes_lists(name: &str) -> bool {
    proof! {
        reveal_strlit("coalesce");
        reveal_strlit("to_lower");
        reveal_strlit("to_upper");
    }
    name == "coalesce" || name == "to_lower" || name == "to_upper" || is_converts(name)
}

/// Whether a function gives some values of a list ([`lists_some`]).
#[verus_spec(r =>
    ensures
        r == lists_some(name@),
)]
fn is_lists_some(name: &str) -> bool {
    proof! {
        reveal_strlit("split");
        reveal_strlit("mv_dedupe");
        reveal_strlit("mv_intersection");
        reveal_strlit("mv_difference");
    }
    name == "split" || name == "mv_dedupe" || name == "mv_intersection" || name == "mv_difference"
}

/// Whether a function may give a list of no list ([`never_one`]).
#[verus_spec(r =>
    ensures
        r == never_one(name@),
)]
fn is_never_one(name: &str) -> bool {
    proof! { reveal_strlit("mv_append"); }
    name == "mv_append" || is_lists_some(name)
}

/// Whether a function converts each value of a list ([`converts`]).
#[verus_spec(r =>
    ensures
        r == converts(name@),
)]
fn is_converts(name: &str) -> bool {
    proof! {
        reveal_strlit("to_string");
        reveal_strlit("to_text");
        reveal_strlit("to_version");
        reveal_strlit("to_long");
        reveal_strlit("to_integer");
        reveal_strlit("to_unsigned_long");
        reveal_strlit("to_double");
        reveal_strlit("to_boolean");
        reveal_strlit("to_ip");
        reveal_strlit("to_datetime");
    }
    name == "to_string"
        || name == "to_text"
        || name == "to_version"
        || name == "to_long"
        || name == "to_integer"
        || name == "to_unsigned_long"
        || name == "to_double"
        || name == "to_boolean"
        || name == "to_ip"
        || name == "to_datetime"
}

/// Whether a call names an option.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < args@.len() && (#[trigger] args@[i]).says is Options,
)]
fn has_options(args: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] args@[j]).says is Options),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if matches!(args[i].says, Says::Options) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a function reads more than its arguments: the event and the time of
/// the run.
#[verus_spec(r =>
    ensures
        r == reads_event(function@),
)]
fn reads_the_event(function: &str) -> bool {
    function == "kql" || function == "qstr" || function == "tbucket"
}

/// What a row says it gives, or nothing.
#[verus_spec(r =>
    ensures
        r@ == match row.gives {
            Some(g) => g@,
            None => Seq::<char>::empty(),
        },
)]
fn gives_of(row: &Row) -> &str {
    proof! { reveal_strlit(""); }
    match &row.gives {
        Some(gives) => gives.as_str(),
        None => "",
    }
}

/// Whether a mark ends the type of a row: `*`, `[` and `]`.
#[verus_spec(r =>
    ensures
        r == is_mark(c),
)]
fn marks(c: char) -> bool {
    c == '*' || c == '[' || c == ']'
}

/// The word of the type, without the marks of a list.
#[verus_spec(r =>
    ensures
        r@ == word_of(gives@),
)]
fn type_word(gives: &str) -> &str {
    let mut n = gives.unicode_len();
    proof! { assert(gives@.take(n as int) =~= gives@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= gives@.len(),
            word_of(gives@) == word_of(gives@.take(n as int)),
        decreases n,
    ))]
    while n > 0 && marks(gives.get_char(n - 1)) {
        proof! { lemma_word_of_cut(gives@, n as int); }
        n -= 1;
    }
    proof! { assert(gives@.take(n as int).len() == n); }
    gives.substring_char(0, n)
}

/// Whether it is a list: `[]`.
#[verus_spec(r =>
    ensures
        r == gives_list(gives@),
)]
fn is_list(gives: &str) -> bool {
    let n = gives.unicode_len();
    n >= 2 && gives.get_char(n - 2) == '[' && gives.get_char(n - 1) == ']'
}

/// Whether it may be a list: `*`, or `[]`.
#[verus_spec(r =>
    ensures
        r == gives_maybe_list(gives@),
)]
fn may_be_list(gives: &str) -> bool {
    let n = gives.unicode_len();
    n > 0 && (gives.get_char(n - 1) == '*' || gives.get_char(n - 1) == ']')
}

/// The box of a row, with the type and the number of values it gives.
#[verus_spec(r =>
    ensures
        r.term == of.term,
        r.ty == read_ty(word_of(gives@)),
        r.one == (gives@.len() > 0 && !gives_maybe_list(gives@)),
)]
fn as_given(of: Val, gives: &str) -> Val {
    let ty = Ty::read(type_word(gives));
    let one = gives.unicode_len() > 0 && !may_be_list(gives);
    Val {
        term: of.term,
        ty,
        one,
    }
}

/// Arguments, each as the type its row takes it as. The last type is that of
/// every argument after it.
// unproved(pending #5242)
fn as_taken(takes: &[String], args: &[Val]) -> Vec<Val> {
    let mut converted_to = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len() {
        let of = if takes.is_empty() {
            args[i].again()
        } else {
            let n = if i < takes.len() { i } else { takes.len() - 1 };
            converted(&args[i], Ty::read(&takes[n]))
        };
        converted_to.push(of);
        i += 1;
    }
    converted_to
}

/// The type of what a row gives over these arguments.
#[verus_spec(r =>
    ensures
        r == given_type(gives@, types_of(args@)),
)]
fn type_given(gives: &str, args: &[Val]) -> Ty {
    proof! { reveal_strlit("same"); }
    let word = type_word(gives);
    if word != "same" {
        return Ty::read(word);
    }
    // That of the first argument that has one.
    let mut i = 0;
    proof_decl! { let ghost tys = types_of(args@); }
    proof! { assert(tys.take(0) =~= Seq::<Ty>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            tys == types_of(args@),
            word@ == "same"@,
            word@ == word_of(gives@),
            first_known(tys.take(i as int)) is Null,
            forall|j: int| 0 <= j < i ==> (#[trigger] args@[j]).ty is Null,
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if !matches!(args[i].ty, Ty::Null) {
            proof! {
                assert(tys.len() == args@.len());
                assert(tys[i as int] == args@[i as int].ty);
                assert(tys.take(i as int + 1) =~= tys.take(i as int).push(tys[i as int]));
                lemma_first_known_push(tys.take(i as int), tys[i as int]);
                lemma_first_known_prefix(tys, i as int + 1);
                assert(word_of(gives@) == "same"@);
            }
            return args[i].ty;
        }
        proof! {
            assert(tys[i as int] == args@[i as int].ty);
            assert(tys.take(i as int + 1) =~= tys.take(i as int).push(tys[i as int]));
            lemma_first_known_push(tys.take(i as int), tys[i as int]);
        }
        i += 1;
    }
    proof! { assert(tys.take(args@.len() as int) =~= tys); }
    Ty::Null
}

/// Whether no argument holds a list.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < args@.len() ==> (#[trigger] args@[i]).one,
)]
fn all_one(args: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] args@[j]).one,
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if !args[i].one {
            return false;
        }
        i += 1;
    }
    true
}

/// The arguments, for the holes of a row's template.
#[verus_spec(r =>
    ensures
        r@.len() == args@.len(),
        forall|i: int| 0 <= i < args@.len() ==> {
            &&& (#[trigger] r@[i]).term.formal() == args@[i].term.formal()
            &&& r@[i].test is None
        },
)]
fn holes_of(args: &[Val]) -> Vec<Given> {
    let mut holes: Vec<Given> = Vec::with_capacity(args.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            holes@.len() == i,
            forall|j: int| 0 <= j < i ==> {
                &&& (#[trigger] holes@[j]).term.formal() == args@[j].term.formal()
                &&& holes@[j].test is None
            },
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        holes.push(Given {
            term: args[i].term.again(),
            test: None,
        });
        i += 1;
    }
    holes
}

/// A row's term or test over arguments, where it has a hole for each of them. A
/// tidy row is worth what `meaning::by_row` says of the arguments' values
/// (`row_worth`).
#[verus_spec(r =>
    ensures
        r matches Some(term) ==> row_worth(row.says(), args@, term),
        r matches Some(term) ==> row_worth_under(row.says(), args@, term),
        r is Some ==> match row.says().lowers {
            LowersSays::Term(t) | LowersSays::Test(t) => takes_every(t, args@.len()),
            _ => false,
        },
        r matches Some(term) ==> row_keys(row.says(), term),
        r matches Some(term) ==> row_unwraps(row.says(), args@, term),
)]
pub(super) fn row_over(row: &Row, args: &[Val]) -> Option<Term> {
    let holes = holes_of(args);
    match &row.lowers {
        Lowers::Term(template) => {
            if !takes_all(template, args.len()) {
                return None;
            }
            let of = Term::from_json(row.fill(&holes)?);
            proof! {
                lemma_term_over(row.says(), template.formal(), args@, holes@, of);
                lemma_over_under(row.says(), args@, holes@, None, of);
            }
            Some(of)
        }
        Lowers::Test(template) => {
            if !takes_all(template, args.len()) {
                return None;
            }
            let test = Predicate::from_json(row.fill(&holes)?);
            proof_decl! { let ghost asked = test; }
            let of = Term::bool(test);
            proof! {
                lemma_test_over(row.says(), template.formal(), args@, holes@, asked, of);
                lemma_over_under(row.says(), args@, holes@, Some(asked), of);
            }
            Some(of)
        }
        _ => None,
    }
}

/// The same arguments once more.
#[verus_spec(r =>
    ensures
        r@.len() == args@.len(),
        forall|i: int| 0 <= i < args@.len() ==> (#[trigger] r@[i]).term.formal() == args@[i].term.formal(),
)]
fn again_each(args: &[Val]) -> Vec<Val> {
    let mut again: Vec<Val> = Vec::with_capacity(args.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            again@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] again@[j]).term.formal() == args@[j].term.formal(),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        again.push(args[i].again());
        i += 1;
    }
    again
}

/// [`row_over`] of a row that may write an argument several times: a large one is held.
#[verus_spec(r =>
    ensures
        r matches Some(term) ==> row_worth(row.says(), args@, term),
        r matches Some(term) ==> row_bare(row.says(), term),
        r matches Some(term) ==> row_unwraps(row.says(), args@, term),
)]
pub(super) fn row_holding(row: &Row, args: &[Val]) -> Option<Term> {
    let again = match &row.lowers {
        Lowers::Term(template) => writes_again(template, args.len(), true),
        Lowers::Test(template) => writes_again(template, args.len(), true),
        _ => false,
    };
    if !again {
        return row_over(row, args);
    }
    let again = again_each(args);
    proof_decl! { let ghost copy = again@; }
    let (now, held) = held(again);
    let body = row_over(row, &now)?;
    proof_decl! {
        let ghost inner = body;
        let ghost around = held@;
    }
    let r = bound(body, held);
    proof! {
        lemma_row_bound(row.says(), args@, copy, now@, around, inner, r);
        lemma_unwraps_held(row.says(), args@, copy, now@, around, inner, r);
    }
    Some(r)
}

/// What a column holds of the list that a row gives of these arguments ([`settled`]), where
/// a large argument is held. `one` says that it is asked of lists of one value at most.
#[verus_spec(r =>
    ensures
        r matches Some(term) ==> row_settles(row.says(), args@, term, one),
        r matches Some(term) ==> plainly(term.formal()) && get(term.formal(), "const"@) is None && get(
            term.formal(),
            "field"@,
        ) is None && get(term.formal(), "bool"@) is None,
        r matches Some(term) ==> row_unwraps(row.says(), args@, term),
)]
fn row_settled(row: &Row, args: &[Val], one: bool) -> Option<Term> {
    if one {
        let of = row_holding(row, args)?;
        return Some(settled(of, true));
    }
    let again = again_each(args);
    proof_decl! { let ghost copy = again@; }
    let (now, held) = held(again);
    let of = row_over(row, &now)?;
    proof_decl! {
        let ghost list = of;
        let ghost around = held@;
    }
    let body = settled(of, false);
    proof_decl! { let ghost inner = body; }
    let r = bound(body, held);
    proof! { lemma_row_settles(row.says(), args@, copy, now@, around, list, inner, r); }
    Some(r)
}

/// A row's template over one argument, where it fits.
// unproved(pending #5242)
fn filled_with(row: &Row, of: &Val) -> Option<Term> {
    let holes = vec![Given {
        term: of.term.again(),
        test: None,
    }];
    let filled = row.fill(&holes)?;
    Some(Term::from_json(filled))
}

/// Whether a template has a hole for each of so many arguments. One that leaves
/// an argument out does not stand for the call.
#[verus_spec(r =>
    ensures
        r == takes_every(template.formal(), given as nat),
)]
fn takes_all(template: &Template, given: usize) -> bool {
    let asks = asks(template);
    asks.rest || asks.least == given
}

/// The box of a call of these arguments.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        get(r.formal(), "bool"@) is None,
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==>
            asks_box(x, meaning::upper(called@), args@.map_values(|x: Val| x.term)),
)]
pub(super) fn boxed_call(called: &str, args: Vec<Val>) -> Term {
    let terms = terms(args);
    proof_decl! { let ghost given = terms@; }
    let of = pure(&uppercase(called), terms);
    proof_decl! { let ghost asked = of; }
    let r = Term::boxed(of);
    proof! {
        lemma_box_shape(asked, r);
        lemma_plain_box(asked, r, given);
    }
    r
}

/// Each date of a value as its milliseconds, in a list. A time with more than those is a
/// `date_nanos`, which counts in nanoseconds.
// unproved(pending #5242)
#[verus_verify(external_body)]
fn since_1970(of: &Val, whole: bool) -> Term {
    let (to, name) = if whole {
        ("int", "TO_LONG")
    } else {
        ("real", "TO_DOUBLE")
    };
    let says = Term::call("cast", vec![Term::element("v")]).with("to", "string");
    let date = Op::Regex(Choice::of(Case::Exact), Dialect::Re2, "", Span::Whole);
    let date = Predicate::test(
        says,
        date,
        vec![Term::text("[^.]*([.][0-9]{1,3})?Z")],
        Truth::False,
    );
    let count = Term::call("cast", vec![Term::element("v")])
        .with("to", to)
        .with("unit", "1ms");
    let count = if whole {
        count.with("fraction", "floor")
    } else {
        count
    };
    let each = Term::choose(
        vec![(date, count)],
        Some(Term::boxed(pure(name, vec![Term::element("v")]))),
    );
    Term::call("list_map", vec![of.term.again()])
        .with("as", "v")
        .with("do", each)
}

#[cfg(test)]
#[expect(
    clippy::string_slice,
    reason = "the texts cut are the sources of this crate and the names in them, all ASCII"
)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::{
        Given, Lowers, Repeats, Term, Ty, is_row_called, is_test_called, takes_all, under,
        uppercase,
    };
    use crate::words::{Depends, OnFailure};
    use opentide_mir::Kind as Is;

    /// Whether a term converts each element of a list.
    fn maps(of: &Term) -> bool {
        match under(of.draft(), "call") {
            Some(called) => matches!(&called.kind, Is::Str(call) if call == "list_map"),
            None => false,
        }
    }

    /// The names that stand between double quotes and `@`, as the meaning and
    /// the premises write them, in a text.
    fn names_in(text: &str) -> BTreeSet<String> {
        let mut found = BTreeSet::new();
        let mut rest = text;
        while let Some(start) = rest.find('"') {
            let after = &rest[start + 1..];
            let Some(end) = after.find("\"@") else { break };
            let name = &after[..end];
            if !name.is_empty()
                && name
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
            {
                found.insert(name.to_owned());
            }
            rest = &after[end + 2..];
        }
        found
    }

    /// The text of a spec function, from its first line to the line that ends it.
    fn spec_fn<'a>(source: &'a str, name: &str) -> &'a str {
        let marker = format!("spec fn {name}(");
        let start = source
            .find(&marker)
            .unwrap_or_else(|| panic!("`{name}` is gone"));
        let body = &source[start..];
        body.find("\n}\n").map_or(body, |end| &body[..end])
    }

    /// What the meaning and the premises call pending: a term, a test or code.
    fn pending() -> BTreeSet<String> {
        let mut all = names_in(spec_fn(include_str!("meaning.rs"), "has_row"));
        all.extend(names_in(spec_fn(
            include_str!("fits_call.rs"),
            "coded_name",
        )));
        all.extend(names_in(spec_fn(
            include_str!("fits_call.rs"),
            "typed_by_arguments",
        )));
        all
    }

    /// The type that the meaning gives each function that has one of its own.
    fn fixed_types() -> BTreeMap<String, String> {
        // `call_type`'s chain of names and the type each gives, where it is one.
        let source = spec_fn(include_str!("meaning.rs"), "call_type");
        let mut typed: BTreeMap<String, String> = BTreeMap::new();
        for chunk in source.split("} else if ").skip(1) {
            let Some((condition, body)) = chunk.split_once('{') else {
                continue;
            };
            let body = body.trim();
            let Some(ty) = body.strip_prefix("Ty::") else {
                continue;
            };
            let ty: String = ty
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric())
                .collect();
            // The chunk ends where the next branch begins, or at the last `}`.
            let after = body[4..].trim_start_matches(&*ty).trim_start();
            if after.is_empty() || after.starts_with('}') {
                for name in names_in(condition) {
                    typed.insert(name, ty.clone());
                }
            }
        }
        typed
    }

    /// Whether a row says it gives one value: its type has no mark of a list.
    fn says_one(gives: &str) -> bool {
        !(gives.is_empty() || gives.ends_with('*') || gives.ends_with(']'))
    }

    /// The signature a box row says it has, as the proof reads it.
    fn is_plain(says: &crate::profile::Signature) -> bool {
        let made = says.of("F", Vec::new());
        matches!(made.reads, Some(Depends::Args))
            && matches!(made.same_answer, Some(Repeats::Always))
            && matches!(made.on_failure, Some(OnFailure::Missing))
    }

    #[test]
    fn a_box_is_called_by_its_name_in_upper_case_and_only_the_ascii_letters_change() {
        assert_eq!(uppercase("mv_count"), "MV_COUNT");
        assert_eq!(uppercase("st_x2"), "ST_X2");
        assert_eq!(uppercase("é_ß"), "é_ß");
        assert_eq!(uppercase(""), "");
    }

    #[test]
    fn each_function_of_a_row_that_is_code_or_a_term_or_a_test_is_a_pending_name() {
        let pending = pending();
        for (of, name, row) in crate::esql::profile().rows() {
            if of != "function" {
                continue;
            }
            let boxed = matches!(row.lowers, Lowers::Box(_));
            assert!(
                boxed || pending.contains(name),
                "`{name}` has a row that is no box, and the proof does not say that it is pending",
            );
        }
        // A name of the meaning that has no row is a box asked by its name.
        for name in &pending {
            assert!(
                crate::esql::profile().row("function", name).is_some(),
                "`{name}` is named by the meaning and has no row",
            );
        }
    }

    /// What `rows` claims of the rows of a rounding (`fits_call::rounding_rows`): each that
    /// `meaning::rounding_row` names is a call or a choice that takes what it is given.
    #[test]
    fn the_rows_of_a_rounding_are_plain() {
        let mut seen = BTreeSet::new();
        for name in ["ceil", "floor", "round"] {
            for ty in [Ty::Unknown, Ty::Double, Ty::Int, Ty::Text] {
                for (several, digits) in [(false, None), (true, Some(0)), (true, Some(15))] {
                    let row = crate::esql::rounded::rounding_row(name, ty, several, digits);
                    let (of, row) = row.expect("a row");
                    let args = if row.starts_with("round_at") { 2 } else { 1 };
                    seen.insert((of, row, args));
                }
            }
        }
        assert_eq!(seen.len(), 10);
        for (of, name, args) in seen {
            let row = crate::esql::profile().row(of, name).expect("a row");
            let Lowers::Term(template) = &row.lowers else {
                panic!("`{name}` is a term");
            };
            assert!(crate::told::filled::is_tidy(template), "{name}");
            assert!(row.absent.is_none() && row.takes.is_empty(), "{name}");
            assert!(takes_all(template, args), "{name}");
            let holes: Vec<Given> = (0..args)
                .map(|_| Given {
                    term: Term::field("a", None),
                    test: None,
                })
                .collect();
            let filled = Term::from_json(row.fill(&holes).expect("each hole is filled"));
            for key in ["row", "const", "field", "bool"] {
                assert!(under(filled.draft(), key).is_none(), "{name}: {key}");
            }
        }
    }

    /// What `rows` claims of the functions of `row_called` (`fits_call::plain_function`),
    /// and that the row is all that `row_call` writes, but for a large argument that it
    /// holds around the row (`row_holding`), the cast of a `COALESCE` or a `CLAMP` that is a
    /// `double` (`widened`), the bounds of an `ABS` or a `MV_SUM` that is an `integer`
    /// (`within_32_bits`), and what a column holds of the list that a conversion maps
    /// (`settled`): nothing else is converted or taken from a list.
    #[test]
    fn the_row_of_a_proved_call_is_a_call() {
        let names = names_in(spec_fn(include_str!("fits_call.rs"), "row_called"));
        assert_eq!(names.len(), 37);
        let lists = names_in(spec_fn(include_str!("fits_call.rs"), "takes_lists"));
        let fixed = fixed_types();
        let narrowed = names_in(spec_fn(include_str!("fits_call.rs"), "narrows"));
        let converts = names_in(spec_fn(include_str!("fits_call.rs"), "converts"));
        assert_eq!(converts.len(), 10);
        let some = names_in(spec_fn(include_str!("fits_call.rs"), "lists_some"));
        assert_eq!(some.len(), 4);
        for name in names.iter().chain(&narrowed).chain(&converts) {
            let args = (1..=3).find(|n| is_row_called(name, *n)).expect("a call");
            let row = crate::esql::profile().row("function", name).expect("a row");
            let Lowers::Term(template) = &row.lowers else {
                panic!("`{name}` is a term");
            };
            assert!(crate::told::filled::is_tidy(template), "{name}");
            assert!(row.absent.is_none() && row.takes.is_empty(), "{name}");
            assert!(takes_all(template, args), "{name}");
            let gives = row.gives.as_deref().unwrap_or_default();
            if converts.contains(name) {
                // Each value of a list, in the type of the function.
                let own = gives.strip_suffix('*').expect("a list of a list");
                assert_eq!(
                    Some(&format!("{:?}", Ty::read(own))),
                    fixed.get(name.as_str()),
                    "{name}"
                );
            } else if lists.contains(name) {
                // A list of a list, of the type of the arguments or a text.
                let own = if name == "coalesce" {
                    "same*"
                } else {
                    "keyword*"
                };
                assert_eq!(gives, own, "{name}");
            } else if name == "split" {
                assert_eq!(gives, "keyword[]", "{name}");
            } else if name == "mv_append" || some.contains(name) {
                assert_eq!(gives, "same[]", "{name}");
            } else if name.starts_with("clamp") || narrowed.contains(name) {
                assert_eq!(gives, "same", "{name}");
            } else {
                assert!(says_one(gives), "{name}");
                assert_eq!(
                    Some(&format!("{:?}", Ty::read(gives))),
                    fixed.get(name.as_str()),
                    "{name}"
                );
            }
            let holes: Vec<Given> = (0..args)
                .map(|_| Given {
                    term: Term::field("a", None),
                    test: None,
                })
                .collect();
            let filled = Term::from_json(row.fill(&holes).expect("each hole is filled"));
            assert_eq!(maps(&filled), converts.contains(name), "{name}");
            for key in ["row", "const", "field", "bool"] {
                assert!(under(filled.draft(), key).is_none(), "{name}: {key}");
            }
        }
    }

    /// The same of those whose row is a test (`fits_call::test_called`): it takes what it is
    /// given and gives one truth value.
    #[test]
    fn the_row_of_a_proved_test_is_a_test() {
        let names = names_in(spec_fn(include_str!("fits_call.rs"), "test_called"));
        assert_eq!(names.len(), 5);
        let fixed = fixed_types();
        // `CIDR_MATCH` takes any number of networks (`networks`).
        let networks = "cidr_match".to_owned();
        for name in names.iter().chain([&networks]) {
            if name != &networks {
                assert!(is_test_called(name) && is_row_called(name, 2), "{name}");
                assert!(!is_row_called(name, 1) && !is_row_called(name, 3), "{name}");
            }
            let row = crate::esql::profile().row("function", name).expect("a row");
            let Lowers::Test(template) = &row.lowers else {
                panic!("`{name}` is a test");
            };
            assert!(crate::told::filled::is_tidy_test(template), "{name}");
            assert!(row.takes.is_empty() && takes_all(template, 2), "{name}");
            assert_eq!(row.gives.as_deref(), Some("boolean"), "{name}");
            assert_eq!(
                fixed.get(name.as_str()).map(String::as_str),
                Some("Bool"),
                "{name}"
            );
        }
    }

    #[test]
    fn the_calls_of_boxes_that_the_proof_leaves_out_are_these() {
        let pending = pending();
        let mut plain_not = BTreeSet::new();
        let mut one_value = BTreeSet::new();
        for (of, name, row) in crate::esql::profile().rows() {
            let (true, Lowers::Box(says)) =
                (of == "function" && !pending.contains(name), &row.lowers)
            else {
                continue;
            };
            assert!(
                !name.is_empty() && !name.starts_with('?'),
                "`{name}` is no name of a function"
            );
            if !is_plain(says) {
                plain_not.insert(name.to_owned());
            }
            let gives = row.gives.as_deref().unwrap_or_default();
            if says_one(gives) {
                one_value.insert(name.to_owned());
            }
        }
        // A box that is not a function of its arguments alone: its answer is
        // what the vendor gives at that time, or of a model.
        let stands_out: BTreeSet<String> = [
            "absent_over_time",
            "avg_over_time",
            "categorize",
            "count_distinct_over_time",
            "count_over_time",
            "delta",
            "deriv",
            "embedding",
            "first_over_time",
            "idelta",
            "increase",
            "irate",
            "knn",
            "last_over_time",
            "max_over_time",
            "median_absolute_deviation",
            "min_over_time",
            "percentile_over_time",
            "present_over_time",
            "rate",
            "sample",
            "score",
            "sparkline",
            "st_centroid_agg",
            "st_extent_agg",
            "stddev_over_time",
            "sum_over_time",
            "text_embedding",
            "trange",
            "tstep",
            "variance_over_time",
            "without",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        assert_eq!(plain_not, stands_out);
        // A row that says it gives one value, where the meaning does not take a
        // function of no code of its own to give one.
        let ones: BTreeSet<String> = [
            "from_base64",
            "reverse",
            "to_aggregate_metric_double",
            "to_exponential_histogram",
            "to_tdigest",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        assert_eq!(one_value, ones);
    }

    #[test]
    fn the_type_a_box_row_gives_is_the_one_the_meaning_gives_the_function() {
        let typed = fixed_types();
        let pending = pending();
        for (of, name, row) in crate::esql::profile().rows() {
            let (true, Lowers::Box(says)) =
                (of == "function" && !pending.contains(name), &row.lowers)
            else {
                continue;
            };
            let gives = row.gives.as_deref().unwrap_or_default();
            if !is_plain(says) || says_one(gives) {
                continue;
            }
            let word = gives.trim_end_matches(['*', '[', ']']);
            let row_says = format!("{:?}", Ty::read(word));
            let meaning_says = typed.get(name).map_or("Unknown", String::as_str);
            assert_eq!(
                row_says, meaning_says,
                "`{name}`: its row gives {gives:?}, the meaning {meaning_says}"
            );
        }
    }
}
