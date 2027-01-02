//! `beta:param()` (functions-beta-param): the value that a parameter of the query has when it
//! runs.
//!
//! What is proved: it is worth what `param_given` says of the call, the value the run has for
//! the profile's `parameter_value`, and the vendor's answer where that says nothing: a
//! parameter that a saved search's `?p` names.

#[cfg(verus_keep_ghost)]
use super::super::seen::{lemma_seen, parameter_said, vendors};
use crate::form::Argument;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, lemma_text_worth};
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;
use vstd::prelude::*;

use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::values::param_given;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, args_of, open_name};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
use super::super::steps::given;
use super::super::{Columns, Lowerer};

#[verus_verify]
impl Lowerer<'_> {
    /// The value of the parameter that a call names; its box where it names none that the
    /// query writes.
    #[verus_spec(r =>
        ensures
            final(self).as_before(*old(self)),
            forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*_cols).sees(q, w, s), worth(w, boxed, s, v0)]
                old(self).place(*_cols).sees(q, w, s) && worth(w, boxed, s, v0) && one_string(v0) ==> {
                    let v = match param_given(q, args_of(*call)) { Some(v) => v, None => v0 };
                    worth(w, r, s, v) && one_string(v)
                },
    )]
    pub(super) fn param_value(
        &mut self,
        call: &Call,
        _cols: &Columns,
        boxed: Term,
        at: ByteSpan,
    ) -> Term {
        let Some(arg) = given(call, "parameter") else {
            return boxed;
        };
        let Some(name) = arg.literal() else {
            return boxed;
        };
        self.s.leave_out(
            arg.at,
            "the value of a parameter is open, whatever it is called",
        );
        let r = self.asked_parameter(&name, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*_cols).sees(q, w, s), worth(w, boxed, s, v0)]
                old(self).place(*_cols).sees(q, w, s) && worth(w, boxed, s, v0) && one_string(v0) implies ({
                    let v = match param_given(q, args_of(*call)) { Some(v) => v, None => v0 };
                    worth(w, r, s, v) && one_string(v)
                }) by {
                lemma_seen(old(self).place(*_cols), q, w, s);
                let x = parameter_said(w.env, name@);
                assert(x is Str || x is Missing);
                reveal_with_fuel(opentide_semantics::value::one, 1);
                assert(worth(w, r, s, x));
            }
        }
        r
    }

    /// What the run has for the parameter of a name, asked for the name.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #![trigger worth(w, r, s, parameter_said(w.env, name@))]
                admits(w.module, w.env) && vendors(w.env) ==> worth(w, r, s, parameter_said(w.env, name@)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn asked_parameter(&self, name: &str, at: ByteSpan) -> Term {
        let key = term(&self.s, Term::text(name), at);
        proof_decl! { let ghost key_term = key; }
        let args = vec![Argument::Named("name".to_owned(), key)];
        proof_decl! { let ghost given = args@; }
        let r = self.asked_box("a parameter's value", args, at);
        proof! {
            assert forall|w: World, s: Scope| #![trigger worth(w, r, s, parameter_said(w.env, name@))]
                admits(w.module, w.env) && vendors(w.env) implies worth(w, r, s, parameter_said(w.env, name@)) by {
                let values = seq![Value::Str(name@)];
                lemma_text_worth(w, key_term, s, name@);
                assert forall|i: int| #![trigger given[i]] 0 <= i < given.len() implies (given[i] matches Argument::Named(_, t) && worth(w, t, s, values[i])) by {}
                assert(worth(w, r, s, one(answer(w.env, "a parameter's value"@, values))));
                let x = parameter_said(w.env, name@);
                assert(x is Str || x is Missing);
                reveal_with_fuel(one, 1);
            }
        }
        r
    }
}
