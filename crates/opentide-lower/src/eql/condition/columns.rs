//! The columns a condition's fields are read from, and whether an index has
//! them.

use super::Lower;
#[cfg(verus_keep_ghost)]
use super::renamed;
#[cfg(verus_keep_ghost)]
use super::shape::any_mapped;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{anywhere, scaled_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, column_of, is_float, is_scaled, kind, read_as};
use crate::esql::value::{Ty, stored};
use crate::form::{Predicate, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::index::lemma_either;
#[cfg(verus_keep_ghost)]
use crate::made::{each_says, opens, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_any_tells, lemma_literal_tells, lemma_plain_gives, lemma_present_tells, second,
    tells, there, true_when, worth,
};
use crate::words::Truth;
use opentide_eql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as MeansValue;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;

verus! {

/// The open value of a field that may have no mapping takes one of its two.
proof fn lemma_by_mapping(
    of: Lower<'_>,
    r: Predicate,
    why: Unknown,
    a: Predicate,
    b: Predicate,
    moved: Seq<(Seq<char>, Seq<char>)>,
    name: Seq<char>,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(open) && opens(
                open,
                why,
                a.formal(),
                b.formal(),
            )),
        why.name() == meaning::undecided("unmapped"@, read_as(moved, name)),
        moved == renamed(of.renamed),
    ensures
        forall|q: Asked, w: World, at: Scope, one: bool, other: bool|
            #![trigger of.fits(q, w, at), true_when(w, a, at, one), true_when(w, b, at, other)]
            of.fits(q, w, at) && true_when(w, a, at, one) && true_when(w, b, at, other)
                ==> true_when(
                w,
                r,
                at,
                if second(
                    q.env,
                    meaning::undecided("unmapped"@, read_as(renamed(of.renamed), name)),
                ) {
                    other
                } else {
                    one
                },
            ),
{
    assert forall|q: Asked, w: World, at: Scope, one: bool, other: bool|
        #![trigger of.fits(q, w, at), true_when(w, a, at, one), true_when(w, b, at, other)]
        of.fits(q, w, at) && true_when(w, a, at, one) && true_when(
            w,
            b,
            at,
            other,
        ) implies true_when(
        w,
        r,
        at,
        if second(q.env, why.name()) {
            other
        } else {
            one
        },
    ) by {
        assert(q.env == w.env);
        lemma_either(w, r, at, why, a, b, one, other);
    }
}

/// What `mapped` has made of the first `n` fields: whether each has a value,
/// and whether it has a mapping.
pub(super) open spec fn mapped_pairs(
    of: Lower<'_>,
    each: Seq<Predicate>,
    fields: Seq<String>,
    n: int,
) -> bool {
    forall|q: Asked, w: World, at: Scope, i: int|
        #![trigger of.fits(q, w, at), each[2 * i]]
        #![trigger of.fits(q, w, at), each[2 * i + 1]]
        of.fits(q, w, at) && 0 <= i < n ==> true_when(
            w,
            each[2 * i],
            at,
            there(meaning::value_of(q, fields[i]@)),
        ) && true_when(
            w,
            each[2 * i + 1],
            at,
            !second(
                q.env,
                meaning::undecided("unmapped"@, read_as(renamed(of.renamed), fields[i]@)),
            ),
        )
}

/// One field more: `present` of its column, and the answer of its mapping.
proof fn lemma_mapped_pair(
    of: Lower<'_>,
    before: Seq<Predicate>,
    each: Seq<Predicate>,
    fields: Seq<String>,
    n: int,
    column: Term,
    yes: Predicate,
    no: Predicate,
)
    requires
        0 <= n < fields.len(),
        before.len() == 2 * n,
        each.len() == 2 * n + 2,
        each.take(2 * n) == before,
        mapped_pairs(of, before, fields, n),
        forall|p: means::Predicate| #[trigger]
            says(each[2 * n].formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(column.formal(), x) && empty == means::Choice::Set(false)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger of.fits(q, w, at)]
            of.fits(q, w, at) ==> worth(w, column, at, meaning::value_of(q, fields[n]@)),
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> p == means::Predicate::Lit(Truth::False),
        forall|q: Asked, w: World, at: Scope, one: bool, other: bool|
            #![trigger of.fits(q, w, at), true_when(w, yes, at, one), true_when(w, no, at, other)]
            of.fits(q, w, at) && true_when(w, yes, at, one) && true_when(w, no, at, other)
                ==> true_when(
                w,
                each[2 * n + 1],
                at,
                if second(
                    q.env,
                    meaning::undecided("unmapped"@, read_as(renamed(of.renamed), fields[n]@)),
                ) {
                    other
                } else {
                    one
                },
            ),
    ensures
        mapped_pairs(of, each, fields, n + 1),
{
    assert forall|q: Asked, w: World, at: Scope, i: int|
        #![trigger of.fits(q, w, at), each[2 * i]]
        #![trigger of.fits(q, w, at), each[2 * i + 1]]
        of.fits(q, w, at) && 0 <= i < n + 1 implies true_when(
        w,
        each[2 * i],
        at,
        there(meaning::value_of(q, fields[i]@)),
    ) && true_when(
        w,
        each[2 * i + 1],
        at,
        !second(q.env, meaning::undecided("unmapped"@, read_as(renamed(of.renamed), fields[i]@))),
    ) by {
        if i < n {
            assert(each[2 * i] == each.take(2 * n)[2 * i]);
            assert(each[2 * i + 1] == each.take(2 * n)[2 * i + 1]);
        } else {
            lemma_column_there(w, each[2 * i], column, at, meaning::value_of(q, fields[i]@));
            lemma_constant_truths(w, yes, no, at);
            assert(true_when(w, yes, at, true) && true_when(w, no, at, false));
        }
    }
}

/// `present` of a column tells whether it has a value.
proof fn lemma_column_there(w: World, r: Predicate, of: Term, at: Scope, v: MeansValue)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        worth(w, of, at, v),
    ensures
        true_when(w, r, at, there(v)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        there(v),
    ) by {
        lemma_present_tells(w, p->Present_0, at, v);
    }
}

/// What is always the same tells it.
proof fn lemma_constant_truths(w: World, yes: Predicate, no: Predicate, at: Scope)
    requires
        forall|p: means::Predicate| #[trigger]
            says(yes.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
        forall|p: means::Predicate| #[trigger]
            says(no.formal(), p) ==> p == means::Predicate::Lit(Truth::False),
    ensures
        true_when(w, yes, at, true),
        true_when(w, no, at, false),
{
    assert forall|p: means::Predicate| #[trigger] says(yes.formal(), p) implies tells(
        w,
        p,
        at,
        true,
    ) by {
        lemma_literal_tells(w, Truth::True, at);
    }
    assert forall|p: means::Predicate| #[trigger] says(no.formal(), p) implies tells(
        w,
        p,
        at,
        false,
    ) by {
        lemma_literal_tells(w, Truth::False, at);
    }
}

/// `any` of predicates holds when one of them does.
proof fn lemma_any_of(w: World, r: Predicate, of: Seq<Predicate>, at: Scope, hold: Seq<bool>)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(of, ps)),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        true_when(w, r, at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        exists|i: int| 0 <= i < hold.len() && hold[i],
    ) by {
        let ps = p->Any_0;
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(true_when(w, of[i], at, hold[i]));
        }
        lemma_any_tells(w, ps, at, hold);
    }
}

} // verus!

/// What the profile says of a value it leaves open.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    crate::eql::profile().unknown(name).reason
}

#[verus_verify]
impl Lower<'_> {
    /// Why a value is open, for one field where the answer goes by it.
    #[verus_spec(r =>
        ensures
            r.name() == match field {
                Some(field) => meaning::undecided(name@, field@),
                None => meaning::open_name(name@),
            },
    )]
    pub(in crate::eql) fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut id = "eql:".to_owned();
        id.push_str(name);
        proof! { assert(id@ =~= meaning::open_name(name@)); }
        if let Some(field) = field {
            id.push(':');
            id.push_str(field);
            proof! {
                reveal_strlit(":");
                assert(id@ =~= meaning::undecided(name@, field@));
            }
        }
        Unknown::new(&id, &because(name))
    }

    /// A field as a column of the event.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at), worth(w, r, at, meaning::value_of(q, name@))]
                self.fits(q, w, at) ==> worth(w, r, at, meaning::value_of(q, name@)),
    )]
    pub(in crate::eql) fn column(&self, name: &str) -> Term {
        let r = Term::field(&self.stored(name), None);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at), worth(w, r, at, meaning::value_of(q, name@))]
                self.fits(q, w, at) implies worth(w, r, at, meaning::value_of(q, name@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, meaning::value_of(q, name@)) by {
                    lemma_plain_gives(w, x, at, meaning::value_of(q, name@));
                }
            }
        }
        r
    }

    /// The name a field is read by: a key of this step's, in the place of another's.
    #[verus_spec(r => ensures r@ == read_as(renamed(self.renamed), name@))]
    pub(super) fn stands_for<'n>(&'n self, name: &'n str) -> &'n str {
        proof! { reveal_with_fuel(read_as, 2); }
        match &self.renamed {
            Some((from, to)) if from.as_str() == name => to.as_str(),
            _ => name,
        }
    }

    #[verus_spec(r =>
        ensures
            r@ == column_of(read_as(renamed(self.renamed), name@)),
    )]
    pub(super) fn stored(&self, name: &str) -> String {
        let name = self.stands_for(name);
        if name == "@timestamp" {
            "$time".to_owned()
        } else {
            stored(name)
        }
    }

    /// Whether the index holds a field as a `float`.
    // unproved(vendor): what ECS maps a name to is Elastic's data
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == is_float(name@, self.of_ecs()))]
    pub(super) fn is_float(&self, name: &str) -> bool {
        let known = self.ecs.then(|| opentide_ecs::field(name)).flatten();
        known.is_some_and(|field| field.type_name == "float")
    }

    /// Whether the index holds a field as a `scaled_float`, which rounds a number beside it
    /// to the scaling factor of the index.
    // unproved(vendor): what ECS maps a name to is Elastic's data
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == is_scaled(name@, self.of_ecs()))]
    pub(super) fn is_scaled(&self, name: &str) -> bool {
        let known = self.ecs.then(|| opentide_ecs::field(name)).flatten();
        known.is_some_and(|field| field.type_name == "scaled_float")
    }

    /// Whether an expression reads a field that the index holds as a `scaled_float`, or has
    /// arithmetic that Java does otherwise.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> r == anywhere(*node, scaled_field(q)),
        decreases node,
    )]
    pub(super) fn reads_scaled(&self, node: &Expr) -> bool {
        if let Says::Field { name, .. } = &node.says {
            if self.is_scaled(self.stands_for(name)) {
                return true;
            }
        } else if self.is_unlike_java(node) {
            return true;
        }
        let parts = node.parts();
        proof! { lemma_parts_smaller(*node); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                parts@.len() == parts_of(*node).len(),
                forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
                forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
                forall|q: Asked, w: World, at: Scope|
                    #![trigger self.fits(q, w, at)]
                    self.fits(q, w, at) ==> forall|i: int|
                        0 <= i < n ==> !anywhere(#[trigger] parts_of(*node)[i], scaled_field(q)),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
            if self.reads_scaled(parts[n]) {
                proof! {
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger self.fits(q, w, at)]
                        self.fits(q, w, at) implies anywhere(*node, scaled_field(q)) by {
                        assert(anywhere(parts_of(*node)[n as int], scaled_field(q)));
                    }
                }
                return true;
            }
            n += 1;
        }
        false
    }

    // unproved(vendor): what ECS maps a name to is Elastic's data
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == kind(name@, self.of_ecs()))]
    pub(super) fn ty(&self, name: &str) -> Ty {
        if name == "@timestamp" {
            return Ty::Time;
        }
        let known = self.ecs.then(|| opentide_ecs::field(name)).flatten();
        known.map_or(Ty::Unknown, |field| Ty::mapped(&field.type_name))
    }

    /// Whether an index has one of these fields. One an event has is in an index.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> true_when(w, r, at, any_mapped(q, fields@)),
    )]
    pub(super) fn mapped(&self, fields: &[String]) -> Predicate {
        let mut each = Vec::new();
        let mut n: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= fields@.len(),
                each@.len() == 2 * n,
                mapped_pairs(*self, each@, fields@, n as int),
            decreases fields@.len() - n,
        ))]
        while n < fields.len() {
            proof_decl! { let ghost before = each@; }
            let name = fields[n].as_str();
            let column = self.column(name);
            proof_decl! { let ghost term = column; }
            each.push(Predicate::present(column));
            let (yes, no) = (
                Predicate::literal(Truth::True),
                Predicate::literal(Truth::False),
            );
            proof_decl! { let ghost (first, last) = (yes, no); }
            each.push(self.by_mapping(name, yes, no));
            proof! { assert(each@.take(2 * n as int) =~= before); }
            proof! {
                lemma_mapped_pair(*self, before, each@, fields@, n as int, term, first, last);
            }
            n += 1;
        }
        proof_decl! { let ghost all = each@; }
        let r = Predicate::some_of(each);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) implies true_when(w, r, at, any_mapped(q, fields@)) by {
                assert(q.renamed == renamed(self.renamed) && q.env == w.env);
                let hold = Seq::new(
                    all.len(),
                    |k: int|
                        if k % 2 == 0 {
                            there(meaning::value_of(q, fields@[k / 2]@))
                        } else {
                            !second(q.env, meaning::undecided("unmapped"@, read_as(q.renamed, fields@[k / 2]@)))
                        },
                );
                assert forall|k: int| 0 <= k < all.len() implies true_when(w, #[trigger] all[k], at, hold[k]) by {
                    let i = k / 2;
                    assert(self.fits(q, w, at));
                    assert(k == 2 * i || k == 2 * i + 1);
                    if k == 2 * i {
                        assert(all[2 * i] == all[k]);
                    } else {
                        assert(all[2 * i + 1] == all[k]);
                    }
                }
                lemma_any_of(w, r, all, at, hold);
                assert((exists|k: int| 0 <= k < hold.len() && hold[k]) == any_mapped(q, fields@)) by {
                    if exists|k: int| 0 <= k < hold.len() && hold[k] {
                        let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                        assert(meaning::is_mapped(q, fields@[k / 2]@));
                    }
                    if any_mapped(q, fields@) {
                        let i = choose|i: int| 0 <= i < fields@.len() && meaning::is_mapped(q, #[trigger] fields@[i]@);
                        assert(hold[2 * i] || hold[2 * i + 1]);
                    }
                }
            }
        }
        r
    }
}

impl Lower<'_> {
    /// One predicate where an index has a field, and another where none has.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope, one: bool, other: bool|
                #![trigger self.fits(q, w, at), true_when(w, mapped, at, one), true_when(w, not, at, other)]
                self.fits(q, w, at) && true_when(w, mapped, at, one) && true_when(w, not, at, other)
                    ==> true_when(
                    w,
                    r,
                    at,
                    if second(q.env, meaning::undecided("unmapped"@, read_as(renamed(self.renamed), name@))) {
                        other
                    } else {
                        one
                    },
                ),
    )]
    pub(super) fn by_mapping(&self, name: &str, mapped: Predicate, not: Predicate) -> Predicate {
        let why = self.unknown("unmapped", Some(self.stands_for(name)));
        proof_decl! { let ghost (a, b, named) = (mapped, not, why); }
        let r = Predicate::open(&why, mapped, not);
        proof! {
            lemma_by_mapping(*self, r, named, a, b, renamed(self.renamed), name@);
        }
        r
    }
}
