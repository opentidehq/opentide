//! What a node of a tidy template is once it is filled: the keys it has, what
//! stays as it is written, and what each of its parts is.

use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::form::{self, Readers, only, readers};
use opentide_semantics::json as formal;
use opentide_semantics::module as means;
use vstd::prelude::*;

use super::shape::{
    Source, is_source, lemma_clean, lemma_filled_object, lemma_member_at, lemma_sources,
    lemma_unspliced, sources, taken_from,
};
use super::{
    Shape, Spot, filled_items, filled_with, fits_shape, inside, reference, referred, spot_of,
    tidy_at,
};
use crate::fill::{Hole, breadth, hole_of, lemma_more, part, parts, parts_to};
use crate::made::{lemma_one, one, plainly};

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether an object is a node of this shape that is tidy inside the elements
/// `bound`.
pub open spec fn node_is(t: formal::Json, shape: Shape, bound: Seq<Seq<char>>) -> bool {
    &&& t is Object
    &&& hole_of(t) is None
    &&& fits_shape(t, shape, bound)
    &&& forall|i: int|
        0 <= i < t->Object_0.len() ==> tidy_at(
            (#[trigger] t->Object_0[i]).1,
            spot_of(shape, t->Object_0[i].0),
            inside(t, shape, t->Object_0[i].0, bound),
        )
}

/// A value that stands directly in another is made of fewer values: what a walk
/// into the parts of a template ends by.
pub proof fn lemma_smaller(t: formal::Json, i: int)
    requires
        0 <= i < breadth(t),
    ensures
        parts(part(t, i)) < parts(t),
{
    reveal_with_fuel(parts, 1);
    reveal_with_fuel(parts_to, 1);
    lemma_more(t, (i + 1) as nat, breadth(t));
}

/// What is under a key of a node stands where the shape says.
pub proof fn lemma_part(t: formal::Json, shape: Shape, bound: Seq<Seq<char>>, key: Seq<char>)
    requires
        node_is(t, shape, bound),
        get(t, key) is Some,
    ensures
        tidy_at(get(t, key)->0, spot_of(shape, key), inside(t, shape, key, bound)),
        parts(get(t, key)->0) < parts(t),
{
    let i = lemma_member_at(t->Object_0, key);
    assert(part(t, i) == get(t, key)->0);
    lemma_smaller(t, i);
}

/// A node filled with anything has its keys, each with its value filled; what
/// holds no term is as it is written, and so is whether it has no other key.
pub proof fn lemma_node(t: formal::Json, shape: Shape, bound: Seq<Seq<char>>, of: Seq<formal::Json>)
    requires
        node_is(t, shape, bound),
    ensures
        filled_with(t, of) is Object,
        forall|key: Seq<char>| #[trigger]
            get(filled_with(t, of), key) == match get(t, key) {
                Some(v) => Some(filled_with(v, of)),
                None => None,
            },
        forall|key: Seq<char>|
            spot_of(shape, key) is Fixed ==> #[trigger] get(filled_with(t, of), key) == get(t, key),
        forall|keys: Seq<Seq<char>>| #[trigger] only(filled_with(t, of), keys) == only(t, keys),
{
    lemma_filled_object(t, of);
    assert forall|key: Seq<char>| spot_of(shape, key) is Fixed implies #[trigger] get(
        filled_with(t, of),
        key,
    ) == get(t, key) by {
        if get(t, key) is Some {
            lemma_part(t, shape, bound, key);
            lemma_clean(get(t, key)->0, of);
        }
    }
    assert forall|keys: Seq<Seq<char>>| #[trigger]
        only(filled_with(t, of), keys) == only(t, keys) by {
        reveal(form::only);
        lemma_marks_fixed(shape);
        assert(get(filled_with(t, of), "at"@) == get(t, "at"@));
        assert(get(filled_with(t, of), "via"@) == get(t, "via"@));
        assert(get(filled_with(t, of), "written"@) == get(t, "written"@));
    }
}

/// No shape has a term where a node says where it was written.
#[verifier::spinoff_prover]
proof fn lemma_marks_fixed(shape: Shape)
    ensures
        spot_of(shape, "at"@) is Fixed,
        spot_of(shape, "via"@) is Fixed,
        spot_of(shape, "written"@) is Fixed,
{
    letters!["at" "via" "written" "args" "do" "origin" "where" "choose" "else" "bool" "all" "any"
        "not" "settle" "present" "truth" "some" "every" "test" "values"];
}

/// The readers of some depth read a term and a predicate by the forms of one
/// depth less.
pub proof fn lemma_readers(deep: nat, j: formal::Json)
    ensures
        deep == 0 ==> (readers(deep).term)(j) is None && (readers(deep).predicate)(j) is None,
        deep > 0 ==> (readers(deep).term)(j) == form::term_form(readers((deep - 1) as nat), j) && (
        readers(deep).predicate)(j) == form::predicate_form(readers((deep - 1) as nat), j),
{
    reveal(form::readers);
}

/// An element of a module is read by its name.
#[verifier::spinoff_prover]
pub proof fn lemma_element_read(r: Readers, name: Seq<char>)
    requires
        name.len() > 0,
    ensures
        form::term_form(r, one("element"@, formal::Json::Str(name))) == Some(
            means::Term::Element(name),
        ),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "at" "via"
        "written"];
    let j = one("element"@, formal::Json::Str(name));
    lemma_one("element"@, formal::Json::Str(name));
    reveal(form::term_form);
    reveal(form::only);
    reveal(form::exactly);
    let keys = seq!["element"@] + seq!["at"@, "via"@, "written"@];
    assert(keys[0] == "element"@);
    assert(keys.contains("element"@));
    assert(form::only(j, seq!["element"@]));
}

/// A reference is read as the element with its name.
pub proof fn lemma_referred(r: Readers, m: int)
    requires
        0 <= m,
    ensures
        form::term_form(r, referred(m)) == Some(means::Term::Element(reference(m))),
{
    assert(referred(m) == one("element"@, formal::Json::Str(reference(m))));
    assert(reference(m).len() > 0);
    lemma_element_read(r, reference(m));
}

/// Whether a value can be an argument of a box: it is neither the word for the
/// whole row nor a list, which names its argument.
pub open spec fn unnamed(j: formal::Json) -> bool {
    !(j is List) && j != formal::Json::Object(seq![("row"@, formal::Json::Bool(true))])
}

/// What has the shape of a term is such a value.
pub proof fn lemma_plain_unnamed(j: formal::Json)
    requires
        plainly(j),
    ensures
        unnamed(j),
{
    let row = seq![("row"@, formal::Json::Bool(true))];
    lemma_one("row"@, formal::Json::Bool(true));
    assert(one("row"@, formal::Json::Bool(true)) == formal::Json::Object(row));
}

/// A tidy term filled with what has the shape of a term is no name and no row,
/// where a term is read from it at all.
#[verifier::spinoff_prover]
pub proof fn lemma_tidy_unnamed(t: formal::Json, bound: Seq<Seq<char>>, of: Seq<formal::Json>)
    requires
        tidy_at(t, Spot::Term, bound),
        forall|i: int| 0 <= i < of.len() ==> plainly(#[trigger] of[i]),
    ensures
        unnamed(filled_with(t, of)),
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row" "box"];
    let row = seq![("row"@, formal::Json::Bool(true))];
    match hole_of(t) {
        Some(Hole::Term(n)) => {
            if n < of.len() {
                lemma_plain_unnamed(of[n as int]);
            }
        },
        _ => {
            let shape = super::term_shape(t)->0;
            lemma_filled_object(t, of);
            if filled_with(t, of) == formal::Json::Object(row) {
                lemma_one("row"@, formal::Json::Bool(true));
                assert(formal::Json::Object(row) == one("row"@, formal::Json::Bool(true)));
                assert forall|key: Seq<char>| key != "row"@ implies #[trigger] get(
                    t,
                    key,
                ) is None by {
                    assert(get(filled_with(t, of), key) is None);
                }
                assert(super::term_shape(t) is None);
            }
        },
    }
}

/// A tidy row that is a term and has no key `row`, filled with what has the shape
/// of a term, has it too.
#[verifier::spinoff_prover]
pub proof fn lemma_tidy_plainly(t: formal::Json, of: Seq<formal::Json>)
    requires
        tidy_at(t, Spot::Term, Seq::empty()),
        get(t, "row"@) is None,
        hole_of(t) matches Some(Hole::Term(n)) ==> n < of.len(),
        hole_of(t) is Some ==> forall|i: int| 0 <= i < of.len() ==> plainly(#[trigger] of[i]),
    ensures
        plainly(filled_with(t, of)),
{
    if hole_of(t) is None {
        lemma_filled_object(t, of);
        assert(get(filled_with(t, of), "row"@) is None);
    }
}

/// Where each item of a list of terms comes from, for any arguments: a tidy
/// term of the list, or one of the arguments.
pub proof fn lemma_items(l: formal::Json, bound: Seq<Seq<char>>, of: Seq<formal::Json>)
    requires
        tidy_at(l, Spot::Terms, bound),
    ensures
        l is List,
        filled_with(l, of) == formal::Json::List(filled_items(l, l->List_0.len(), of)),
        ({
            let from = sources(l->List_0, l->List_0.len(), of.len());
            let made = filled_items(l, l->List_0.len(), of);
            &&& made.len() == from.len()
            &&& forall|k: int|
                0 <= k < made.len() ==> #[trigger] made[k] == taken_from(from[k], l->List_0, of)
            &&& forall|k: int|
                0 <= k < from.len() ==> match #[trigger] from[k] {
                    Source::Arg(m) => 0 <= m < of.len(),
                    Source::Item(i) => 0 <= i < l->List_0.len() && tidy_at(
                        l->List_0[i],
                        Spot::Term,
                        bound,
                    ) && parts(l->List_0[i]) < parts(l),
                }
        }),
{
    assert(hole_of(l) is None);
    lemma_sources(l, l->List_0.len(), of);
    let items = l->List_0;
    let from = sources(items, items.len(), of.len());
    assert forall|k: int| 0 <= k < from.len() implies match #[trigger] from[k] {
        Source::Arg(m) => 0 <= m < of.len(),
        Source::Item(i) => 0 <= i < items.len() && tidy_at(items[i], Spot::Term, bound) && parts(
            l->List_0[i],
        ) < parts(l),
    } by {
        assert(is_source(from[k], items, of.len()));
        if let Source::Item(i) = from[k] {
            assert(!(hole_of(items[i]) matches Some(Hole::Rest(_))));
            assert(part(l, i) == l->List_0[i]);
            lemma_smaller(l, i);
        }
    }
}

/// A list of predicates is filled item by item.
pub proof fn lemma_pred_items(l: formal::Json, bound: Seq<Seq<char>>, of: Seq<formal::Json>)
    requires
        tidy_at(l, Spot::Preds, bound),
    ensures
        l is List,
        filled_with(l, of) == formal::Json::List(
            Seq::new(l->List_0.len(), |i: int| filled_with(l->List_0[i], of)),
        ),
        forall|i: int|
            0 <= i < l->List_0.len() ==> tidy_at(#[trigger] l->List_0[i], Spot::Pred, bound)
                && parts(l->List_0[i]) < parts(l),
{
    assert(hole_of(l) is None);
    let items = l->List_0;
    assert forall|i: int| 0 <= i < items.len() implies !(hole_of(#[trigger] items[i]) matches Some(
        Hole::Rest(_),
    )) by {
        assert(tidy_at(items[i], Spot::Pred, bound));
    }
    lemma_unspliced(l, items.len(), of);
    assert forall|i: int| 0 <= i < items.len() implies tidy_at(
        #[trigger] items[i],
        Spot::Pred,
        bound,
    ) && parts(l->List_0[i]) < parts(l) by {
        assert(part(l, i) == l->List_0[i]);
        lemma_smaller(l, i);
    }
}

/// The same of the cases of a `choose`, each of them a predicate and a term.
pub proof fn lemma_case_items(l: formal::Json, bound: Seq<Seq<char>>, of: Seq<formal::Json>)
    requires
        tidy_at(l, Spot::Cases, bound),
    ensures
        l is List,
        filled_with(l, of) is List,
        filled_with(l, of)->List_0.len() == l->List_0.len(),
        forall|i: int|
            #![trigger l->List_0[i]]
            0 <= i < l->List_0.len() ==> {
                let pair = l->List_0[i];
                &&& pair is List
                &&& pair->List_0.len() == 2
                &&& tidy_at(pair->List_0[0], Spot::Pred, bound)
                &&& tidy_at(pair->List_0[1], Spot::Term, bound)
                &&& parts(pair->List_0[0]) < parts(l)
                &&& parts(pair->List_0[1]) < parts(l)
                &&& filled_with(l, of)->List_0[i] == formal::Json::List(
                    seq![filled_with(pair->List_0[0], of), filled_with(pair->List_0[1], of)],
                )
            },
{
    assert(hole_of(l) is None);
    let items = l->List_0;
    assert forall|i: int| 0 <= i < items.len() implies !(hole_of(#[trigger] items[i]) matches Some(
        Hole::Rest(_),
    )) by {
        assert(items[i] is List);
    }
    lemma_unspliced(l, items.len(), of);
    assert forall|i: int| #![trigger l->List_0[i]] 0 <= i < items.len() implies {
        let pair = l->List_0[i];
        &&& pair is List
        &&& pair->List_0.len() == 2
        &&& tidy_at(pair->List_0[0], Spot::Pred, bound)
        &&& tidy_at(pair->List_0[1], Spot::Term, bound)
        &&& parts(pair->List_0[0]) < parts(l)
        &&& parts(pair->List_0[1]) < parts(l)
        &&& filled_with(l, of)->List_0[i] == formal::Json::List(
            seq![filled_with(pair->List_0[0], of), filled_with(pair->List_0[1], of)],
        )
    } by {
        let pair = items[i];
        let both = pair->List_0;
        assert(pair is List && both.len() == 2);
        assert(hole_of(pair) is None);
        assert(tidy_at(both[0], Spot::Pred, bound));
        assert(tidy_at(both[1], Spot::Term, bound));
        assert(!(hole_of(both[0]) matches Some(Hole::Rest(_))));
        assert(!(hole_of(both[1]) matches Some(Hole::Rest(_))));
        assert forall|k: int| 0 <= k < 2 implies !(hole_of(#[trigger] both[k]) matches Some(
            Hole::Rest(_),
        )) by {
            assert(k == 0 || k == 1);
        }
        lemma_unspliced(pair, 2, of);
        assert(filled_items(pair, 2, of) =~= seq![
            filled_with(both[0], of),
            filled_with(both[1], of),
        ]);
        assert(part(l, i) == pair);
        lemma_smaller(l, i);
        assert(part(pair, 0) == both[0]);
        lemma_smaller(pair, 0);
        assert(part(pair, 1) == both[1]);
        lemma_smaller(pair, 1);
    }
}

} // verus!
