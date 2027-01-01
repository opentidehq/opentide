//! A value that is no boolean, for what reads a number.
//!
//! LogScale has no booleans in its fields: "values are basically strings"
//! (syntax-expressions). A field that an event sends as `true` holds the text `true`,
//! which is no number. The rows keep it as a boolean, and their conversion to a number
//! reads that as 1, so a term is asked for its type before it is converted.
//!
//! What is proved: the term has no value where the value is a boolean, and the value
//! elsewhere.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::type_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Term};
use crate::index;
#[cfg(verus_keep_ghost)]
use crate::made::{each, says};
use crate::placed::{put, term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, tests, true_when, type_said, worth};

#[cfg(verus_keep_ghost)]
use super::super::flow::sort_number::{lemma_is_bool, lemma_type_worth};
#[cfg(verus_keep_ghost)]
use super::super::meaning::numbers::no_bool;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, field, is_number};
#[cfg(verus_keep_ghost)]
use super::super::seen::lemma_field_seen;
use super::super::texts::chosen_if;
use super::super::{Columns, Lowerer};

#[verus_verify]
impl Lowerer<'_> {
    /// The field of a name for what reads a number, and no value where it is a boolean. One
    /// that is known to hold a number is not asked.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, no_bool(field(q, name@))),
    )]
    pub(in crate::cql) fn countable(
        &self,
        name: &str,
        cols: &Columns,
        place: ByteSpan,
        at: ByteSpan,
    ) -> Term {
        let (read, numeric) = self.read(name, cols, place);
        proof_decl! { let ghost given = read; }
        let r = if numeric {
            read
        } else {
            self.no_bool(read, at)
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies
                worth(w, r, s, no_bool(field(q, name@))) by {
                lemma_field_seen(self.place(*cols), q, w, s, name@);
                assert(is_number(q, name@) == numeric);
                assert(worth(w, given, s, field(q, name@)));
            }
        }
        r
    }

    /// A value, and none where it is a boolean, which is a text to LogScale.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value|
                #![trigger worth(w, value, s, v)]
                worth(w, value, s, v) ==> worth(w, r, s, no_bool(v)),
    )]
    pub(in crate::cql) fn no_bool(&self, value: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = value; }
        let args = vec![value.again()];
        proof! {
            assert(args@.len() == 1);
            assert(args@[0].formal() == given.formal());
            assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
        }
        let kind = Term::call("type_of", args);
        proof_decl! { let ghost kind_first = kind; }
        let kind = term(&self.s, kind, at);
        let name = Term::text("bool");
        proof_decl! { let ghost name_first = name; }
        let name = term(&self.s, name, at);
        proof_decl! { let ghost (kind_of, name_of) = (kind, name); }
        let names = vec![name];
        proof! { assert(names@ =~= seq![name_of]); }
        let boolean = index::test(kind, Op::Eq(None), names);
        proof_decl! { let ghost tested = boolean; }
        let boolean = put(&self.s, boolean, at);
        proof_decl! { let ghost boolean_of = boolean; }
        let none = Term::constant(Constant::Missing);
        proof_decl! { let ghost none_first = none; }
        let none = term(&self.s, none, at);
        proof_decl! { let ghost none_of = none; }
        let r = term(&self.s, chosen_if(boolean, none, value), at);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(boolean_of.formal(), p)
                implies tests(p, kind_of, Op::Eq(None), seq![name_of]) by {
                assert(says(tested.formal(), p));
            }
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, given, s, v)]
                worth(w, given, s, v) implies worth(w, r, s, no_bool(v)) by {
                lemma_type_worth(w, kind_first, given, s, v);
                assert(worth(w, kind_of, s, type_said(v)));
                lemma_text_worth(w, name_first, s, "bool"@);
                assert(worth(w, name_of, s, Value::Str("bool"@)));
                let u = lemma_same_type(v);
                lemma_is_bool(w, boolean_of, kind_of, name_of, Op::Eq(None), s, u);
                assert(true_when(w, boolean_of, s, v is Bool));
                lemma_constant_worth(w, Constant::Missing, none_first, s);
                assert(worth(w, none_of, s, Value::Missing));
            }
        }
        r
    }
}

verus! {

/// A value of the same type that is not a list of one, which is read as what it holds.
proof fn lemma_same_type(v: Value) -> (u: Value)
    ensures
        type_said(u) == type_said(v),
        one(u) == u,
        one(u) is Bool <==> v is Bool,
{
    match v {
        Value::List(_) => Value::List(Seq::empty()),
        _ => v,
    }
}

} // verus!
