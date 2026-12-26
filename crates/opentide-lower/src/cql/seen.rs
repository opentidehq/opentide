//! What a condition or a value is asked of at a place of a module, also inside a list
//! function.
//!
//! [`seen`] is `held::fits` with what the proofs know of the run and of the row: the
//! session's plans, the vendor's answers, and fields that hold what a field may hold.
//! The four contracts of `asks` are `seen` where no list function is around.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::flow::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::flow::{asked, sound, vendors};
#[cfg(verus_keep_ghost)]
use super::held::{fits, numeral};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Layout, field, is_number};

verus! {

/// A layout without the elements that list functions look at.
pub open spec fn bare(cols: Layout) -> Layout {
    Layout { elements: Map::empty(), around: Seq::empty(), ..cols }
}

/// Whether `q` is what something with these columns is asked of at a place of a module.
pub open spec fn seen(
    names: Names,
    query: Text,
    cols: Layout,
    q: Asked,
    w: World,
    s: Scope,
) -> bool {
    &&& has_plans(w, names)
    &&& vendors(ground(w))
    &&& q.query == query
    &&& q.cols == cols
    &&& fits(q, w, s)
    &&& sound(ground(w), query, bare(cols), s.row)
    &&& forall|name: Text| #[trigger]
        cols.elements.contains_key(name) ==> settled(q.held[cols.elements[name]])
}

/// Where a condition or a value stands: the plans that have names, the text of the
/// query, and what the pipeline has made of the columns.
pub ghost struct Place {
    pub names: Names,
    pub query: Text,
    pub cols: Layout,
}

impl Place {
    /// Whether something is asked of the row at a place of a module.
    pub open spec fn sees(self, q: Asked, w: World, s: Scope) -> bool {
        seen(self.names, self.query, self.cols, q, w, s)
    }
}

/// What it says of the module, the row and the elements.
pub proof fn lemma_seen(of: Place, q: Asked, w: World, s: Scope)
    requires
        of.sees(q, w, s),
    ensures
        admits(w.module, w.env),
        q.env == w.env,
        q.row == s.row,
{
}

/// An element has the value that the meaning gives its name.
pub proof fn lemma_element(of: Place, q: Asked, w: World, s: Scope, name: Text)
    requires
        of.sees(q, w, s),
        of.cols.elements.contains_key(name),
    ensures
        s.elements.contains_key(of.cols.elements[name]),
        s.elements[of.cols.elements[name]] == field(q, name),
        settled(field(q, name)),
{
}

/// What LogScale answers of one event is what a field may hold.
pub proof fn lemma_answer_settled(
    of: Place,
    q: Asked,
    w: World,
    s: Scope,
    name: Text,
    args: Seq<Value>,
)
    requires
        of.sees(q, w, s),
    ensures
        settled(answer(w.env, name, args)),
        one(answer(w.env, name, args)) == answer(w.env, name, args),
{
}

/// What a field holds, also where it is an element, is what a field may hold.
pub proof fn lemma_field_seen(of: Place, q: Asked, w: World, s: Scope, name: Text)
    requires
        of.sees(q, w, s),
        name.len() > 0,
    ensures
        settled(field(q, name)),
        is_number(q, name) ==> numeral(field(q, name)) || field(q, name) is Missing,
{
    if q.cols.elements.contains_key(name) {
        lemma_element(of, q, w, s, name);
    } else {
        let plain = asked(ground(w), q.query, bare(q.cols), s.row);
        lemma_field_settled(ground(w), q.query, bare(q.cols), s.row, name);
        assert(field(q, name) == field(plain, name));
        assert(is_number(q, name) == is_number(plain, name));
    }
}

/// A row that no list function looks into is seen as what it is asked of.
pub proof fn lemma_sound_seen(names: Names, query: Text, cols: Layout, w: World, s: Scope)
    requires
        has_plans(w, names),
        vendors(ground(w)),
        cols.around.len() == 0,
        sound(ground(w), query, cols, s.row),
    ensures
        seen(names, query, cols, asked(ground(w), query, cols, s.row), w, s),
{
    assert(bare(cols) == cols) by {
        assert(cols.around =~= Seq::empty());
    }
}

} // verus!
