//! A value that an expression reads several times.
//!
//! What is proved: it is worth the same however it is written.
use opentide_core::ByteSpan;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::place::Lower;
use crate::form::{Constant, Json, Term};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::worth;

/// The most parts a value has that is written several times. A larger one is written
/// once, with a name.
const MOST_COPIED: usize = 24;

/// A value that is read several times.
#[verus_verify]
pub struct Shared {
    /// What reads it.
    pub read: Term,
    /// The value itself, where `read` reads it by its name.
    pub once: Option<Term>,
    /// That name: one that no query can write.
    pub name: &'static str,
}

/// Whether a value is small enough to be written several times.
// unproved(no-decision): either way the value is the same
#[verus_verify(external_body)]
fn is_small(of: &Term) -> bool {
    let mut count = 0;
    let mut open: Vec<&Json> = vec![of.draft()];
    while let Some(next) = open.pop() {
        count += 1;
        if count > MOST_COPIED {
            return false;
        }
        match &next.kind {
            Is::List(items) => open.extend(items),
            Is::Object(members) => open.extend(members.iter().map(|(_, v)| v)),
            _ => {}
        }
    }
    true
}

verus! {

impl Shared {
    /// The value it has where nothing is named yet.
    pub open spec fn whole(self) -> Term {
        match self.once {
            Some(of) => of,
            None => self.read,
        }
    }
}

/// Where a part is read that a shared value is around: it has its name there.
pub open spec fn inner(of: Shared, here: Scope, v: Value) -> Scope {
    match of.once {
        // The value alone in a list, so that a missing one is there too.
        Some(_) => Scope {
            elements: here.elements.insert(
                of.name@,
                Value::List(
                    if v is Missing {
                        Seq::empty()
                    } else {
                        seq![v]
                    },
                ),
            ),
            ..here
        },
        None => here,
    }
}

} // verus!

#[verus_verify]
impl Lower<'_, '_> {
    /// A value to read several times.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r.name@ == name@,
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r.whole(), here, v) && worth(w, r.read, inner(r, here, v), v),
    )]
    pub fn share(&self, of: Term, name: &'static str, at: ByteSpan) -> Shared {
        if is_small(&of) {
            return Shared {
                read: of,
                once: None,
                name,
            };
        }
        let element = term(self.s, Term::element(name), at);
        let first = self.constant(Constant::Int(0), at);
        let read = term(self.s, Term::call("get", vec![element, first]), at);
        Shared {
            read,
            once: Some(of),
            name,
        }
    }

    /// What is made of a shared value, with the value around it: a list of one list,
    /// which has the value or nothing, whose one element is what is made of it.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, u: Value|
                #![trigger worth(w, of.whole(), here, v), worth(w, made, inner(of, here, v), u)]
                worth(w, of.whole(), here, v) && worth(w, made, inner(of, here, v), u) ==> worth(w, r, here, u),
    )]
    pub fn unshare(&self, of: Shared, made: Term, at: ByteSpan) -> Term {
        let Some(value) = of.once else { return made };
        let list = term(self.s, Term::call("list", vec![value]), at);
        let list = term(self.s, Term::call("list", vec![list]), at);
        let mapped = Term::call("list_map", vec![list])
            .with("as", of.name)
            .with("do", made);
        let mapped = term(self.s, mapped, at);
        let first = Term::constant(Constant::Int(0));
        term(self.s, Term::call("get", vec![mapped, first]), at)
    }
}
