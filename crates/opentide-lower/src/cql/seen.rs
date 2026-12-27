//! What a condition or a value is asked of at a place of a module, also inside a list
//! function.
//!
//! [`seen`] is `held::fits` with what the proofs know of the run and of the row: the
//! vendor's answers, and fields that hold what a field may hold.
//!
//! What is proved: there, an element and a field have what a field may hold, and so has
//! an answer of LogScale's about the event.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::answer;

#[cfg(verus_keep_ghost)]
use super::columns::lemma_field_settled;
#[cfg(verus_keep_ghost)]
use super::held::{fits, laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Layout, column_of, field, is_number};

verus! {

/// Whether a value is one that a field or an array of LogScale's may be: "a field
/// holds one string", and "an array is several fields" (profile, "lists").
pub open spec fn flat(v: Value) -> bool {
    !(v is Map) && (v matches Value::List(items) ==> forall|i: int|
        0 <= i < items.len() ==> !(#[trigger] items[i] is Map) && !(items[i] is List))
}

/// Whether a value is one that a field holds: no map, and not a list of one.
pub open spec fn settled(v: Value) -> bool {
    flat(v) && one(v) == v
}

/// Whether a value is a time, or nothing.
pub open spec fn a_time(v: Value) -> bool {
    v is Time || v is Missing
}

/// What is taken for granted of LogScale's answers about one event: it always answers,
/// with what a field may hold.
pub open spec fn vendors(e: Env) -> bool {
    &&& forall|ask: Ask| #[trigger] (e.boxes)(ask) is Gives
    &&& forall|ask: Ask| #[trigger]
        (e.boxes)(ask) matches Reply::Gives(v) ==> (ask.inputs.len() == 0 ==> settled(v))
    &&& forall|id: Text| settled((#[trigger] (e.opened)(id)).value)
}

/// What is known of the row: its columns hold what the layout says, and what a field
/// may hold.
pub open spec fn sound(q: Asked) -> bool {
    &&& laid_out(q)
    &&& forall|name: Text| #[trigger] q.cols.numbers.contains(name) ==> !own(name)
    &&& forall|name: Text| !own(name) ==> flat(#[trigger] value_at(q.row, name))
    &&& !q.cols.changed ==> flat(value_at(q.row, "$id"@))
    &&& a_time(value_at(q.row, "$time"@))
    &&& a_time(value_at(q.row, "$arrived"@))
}

/// The query writes no field whose name begins with `$`. A stage gives such a field
/// the column of its bare name today, and not that of `column_of`. This goes when the
/// stages are proved.
pub open spec fn no_dollar_written(cols: Layout) -> bool {
    forall|name: Text|
        name.len() > 0 && name[0] == '$' ==> !cols.made.contains(#[trigger] column_of(name))
            && !cols.lists.contains(column_of(name))
}

/// Whether `q` is what something with these columns is asked of at a place of a module.
pub open spec fn seen(query: Text, cols: Layout, q: Asked, w: World, s: Scope) -> bool {
    &&& admits(w.module, w.env)
    &&& vendors(w.env)
    &&& q.query == query
    &&& q.cols == cols
    &&& fits(q, w, s)
    &&& sound(q)
    &&& no_dollar_written(cols)
    &&& forall|name: Text| #[trigger]
        cols.elements.contains_key(name) ==> settled(q.held[cols.elements[name]])
}

/// Where a condition or a value stands: the text of the query, and what the pipeline
/// has made of the columns.
pub ghost struct Place {
    pub query: Text,
    pub cols: Layout,
}

impl Place {
    /// Whether something is asked of the row at a place of a module.
    pub open spec fn sees(self, q: Asked, w: World, s: Scope) -> bool {
        seen(self.query, self.cols, q, w, s)
    }
}

/// What it says of the module, the row and the answers.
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
        lemma_field_settled(q, name);
    }
}

} // verus!
