//! `beta:param()` (functions-beta-param): the value that a parameter of the query has when it
//! runs.
//!
//! What is proved: it is worth what `param_given` says of the call, the value the run has for
//! the profile's `parameter_value`, and the vendor's answer where that says nothing: a
//! parameter that a saved search's `?p` names.

use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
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
        if arg.literal().is_none() {
            return boxed;
        }
        self.s.leave_out(
            arg.at,
            "the value of a parameter is open, whatever it is called",
        );
        let made = Term::any(&self.unknown("parameter_value"));
        proof_decl! { let ghost asked = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v0: Value|
                #![trigger old(self).place(*_cols).sees(q, w, s), worth(w, boxed, s, v0)]
                old(self).place(*_cols).sees(q, w, s) && worth(w, boxed, s, v0) && one_string(v0) implies ({
                    let v = match param_given(q, args_of(*call)) { Some(v) => v, None => v0 };
                    worth(w, r, s, v) && one_string(v)
                }) by {
                let x = (w.env.opened)(open_name("parameter_value"@)).value;
                assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(w, t, s, x) by {
                    assert(says_term(asked.formal(), t));
                    lemma_any_value(w, t->Open_0, s);
                }
            }
        }
        r
    }
}
