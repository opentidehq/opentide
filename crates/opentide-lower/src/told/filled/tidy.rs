//! Whether a row's expression is tidy: the rows whose value depends on nothing
//! but their arguments ([`super`]). It is decided from the template alone.
//!
//! In a tidy template a hole asks for an argument as it is (`arg`, or `args` in
//! a list) and stands only where a term stands. No part of it reads the row, an
//! event, a parameter or an open term or predicate, names an element that it
//! does not bind itself, or can stop its row or the run.
//!
//! What is proved: [`is_tidy`] and [`is_tidy_test`] say what [`tidy`] and
//! [`tidy_test`] say.

use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_mir::{json, sized};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use vstd::prelude::*;

use crate::fill::{Hole, Template, hole, holes};
#[cfg(verus_keep_ghost)]
use crate::fill::{count, count_to, hole_of};
use crate::form::{Json, under};
#[cfg(verus_keep_ghost)]
use crate::made::lemma_json;

/// Where a part of a template stands, by what reads it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub enum Spot {
    /// A term.
    Term,
    /// A predicate.
    Pred,
    /// A list of terms.
    Terms,
    /// A list of predicates.
    Preds,
    /// The cases of a `choose`, `[predicate, term]` each.
    Cases,
    /// Anything else: an option, a word, a name.
    Fixed,
}

/// The kind of term or predicate an object writes, of those a tidy template
/// has.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub enum Shape {
    /// `const`.
    Constant,
    /// `call`.
    Call,
    /// `choose`.
    Choose,
    /// `bool`.
    AsValue,
    /// `{"run": "now"}`.
    Time,
    /// `element`.
    Element,
    /// `box`.
    Asks,
    /// `all`.
    All,
    /// `any`.
    Any,
    /// `not`.
    Not,
    /// `settle`.
    Settle,
    /// `lit`.
    Literal,
    /// `present`.
    Present,
    /// `truth`.
    Truth,
    /// `some`.
    Some,
    /// `every`.
    Every,
    /// `test`.
    Test,
}

verus! {

/// The kind of term an object writes, told by its keys in the reader's order.
/// `None` for `field`, `scalar`, `param`, `row` and `open`.
pub open spec fn term_shape(t: formal::Json) -> Option<Shape> {
    if has_key(t, "field"@) {
        None
    } else if has_key(t, "const"@) {
        Some(Shape::Constant)
    } else if has_key(t, "call"@) {
        Some(Shape::Call)
    } else if has_key(t, "choose"@) {
        Some(Shape::Choose)
    } else if has_key(t, "bool"@) {
        Some(Shape::AsValue)
    } else if has_key(t, "scalar"@) {
        None
    } else if has_key(t, "run"@) {
        Some(Shape::Time)
    } else if has_key(t, "param"@) {
        None
    } else if has_key(t, "element"@) {
        Some(Shape::Element)
    } else if has_key(t, "row"@) {
        None
    } else if has_key(t, "box"@) {
        Some(Shape::Asks)
    } else {
        None
    }
}

/// The kind of predicate, likewise. `None` for `open`.
pub open spec fn pred_shape(t: formal::Json) -> Option<Shape> {
    if has_key(t, "all"@) {
        Some(Shape::All)
    } else if has_key(t, "any"@) {
        Some(Shape::Any)
    } else if has_key(t, "not"@) {
        Some(Shape::Not)
    } else if has_key(t, "settle"@) {
        Some(Shape::Settle)
    } else if has_key(t, "lit"@) {
        Some(Shape::Literal)
    } else if has_key(t, "present"@) {
        Some(Shape::Present)
    } else if has_key(t, "truth"@) {
        Some(Shape::Truth)
    } else if has_key(t, "some"@) {
        Some(Shape::Some)
    } else if has_key(t, "every"@) {
        Some(Shape::Every)
    } else if has_key(t, "test"@) {
        Some(Shape::Test)
    } else {
        None
    }
}

/// Where the value under a key of such an object stands.
pub open spec fn spot_of(shape: Shape, key: Seq<char>) -> Spot {
    match shape {
        Shape::Call => if key == "args"@ {
            Spot::Terms
        } else if key == "do"@ || key == "origin"@ {
            Spot::Term
        } else if key == "where"@ {
            Spot::Pred
        } else {
            Spot::Fixed
        },
        Shape::Choose => if key == "choose"@ {
            Spot::Cases
        } else if key == "else"@ {
            Spot::Term
        } else {
            Spot::Fixed
        },
        Shape::AsValue => if key == "bool"@ {
            Spot::Pred
        } else {
            Spot::Fixed
        },
        Shape::Asks => if key == "args"@ {
            Spot::Terms
        } else {
            Spot::Fixed
        },
        Shape::All => if key == "all"@ {
            Spot::Preds
        } else {
            Spot::Fixed
        },
        Shape::Any => if key == "any"@ {
            Spot::Preds
        } else {
            Spot::Fixed
        },
        Shape::Not => if key == "not"@ {
            Spot::Pred
        } else {
            Spot::Fixed
        },
        Shape::Settle => if key == "settle"@ {
            Spot::Pred
        } else {
            Spot::Fixed
        },
        Shape::Present => if key == "present"@ {
            Spot::Term
        } else {
            Spot::Fixed
        },
        Shape::Truth => if key == "truth"@ {
            Spot::Term
        } else {
            Spot::Fixed
        },
        Shape::Some => if key == "some"@ {
            Spot::Term
        } else if key == "where"@ {
            Spot::Pred
        } else {
            Spot::Fixed
        },
        Shape::Every => if key == "every"@ {
            Spot::Term
        } else if key == "where"@ {
            Spot::Pred
        } else {
            Spot::Fixed
        },
        Shape::Test => if key == "test"@ {
            Spot::Term
        } else if key == "values"@ {
            Spot::Terms
        } else {
            Spot::Fixed
        },
        Shape::Constant | Shape::Time | Shape::Element | Shape::Literal => Spot::Fixed,
    }
}

/// Whether the object names elements under `as`.
pub open spec fn binds(shape: Shape) -> bool {
    shape is Call || shape is Some || shape is Every
}

/// Whether a name begins as the names of the elements that hold a large argument
/// do: `once`, and a number.
pub open spec fn held_name(name: Seq<char>) -> bool {
    name.len() >= 4 && name[0] == 'o' && name[1] == 'n' && name[2] == 'c' && name[3] == 'e'
}

/// Whether a template may give an element this name: not one that begins as the
/// names of the arguments do, not the one of an argument written once, and not
/// one that holds a large argument.
pub open spec fn may_bind(name: Seq<char>) -> bool {
    name.len() > 0 && name[0] != '\0' && name != "it"@ && !held_name(name)
}

/// What an object of this kind has to be, besides its parts: it says nothing of
/// failing, it names no element it may not, its time is `now`, its element is
/// one it is inside of, and its box is answered by its arguments alone and
/// never fails.
pub open spec fn fits_shape(t: formal::Json, shape: Shape, bound: Seq<Seq<char>>) -> bool {
    &&& binds(shape) ==> (get(t, "as"@) matches Some(formal::Json::Str(name)) ==> may_bind(name))
    &&& shape is Call ==> get(t, "on_fail"@) is None
    &&& shape is Time ==> get(t, "run"@) == Some(formal::Json::Str("now"@))
    &&& shape is Element ==> (get(t, "element"@) matches Some(formal::Json::Str(name))
        && bound.contains(name))
    &&& shape is Asks ==> get(t, "reads"@) == Some(formal::Json::Str("args"@)) && get(
        t,
        "same_answer"@,
    ) == Some(formal::Json::Str("always"@)) && get(t, "on_failure"@) == Some(
        formal::Json::Str("missing"@),
    ) && get(t, "holds"@) is None
}

/// The elements that the value under a key is inside of.
pub open spec fn inside(
    t: formal::Json,
    shape: Shape,
    key: Seq<char>,
    bound: Seq<Seq<char>>,
) -> Seq<Seq<char>> {
    if binds(shape) && (key == "do"@ || key == "where"@) {
        match get(t, "as"@) {
            Some(formal::Json::Str(name)) => bound.push(name),
            _ => bound,
        }
    } else {
        bound
    }
}

/// Whether a part of a template is tidy where it stands, inside the elements
/// `bound`.
pub open spec fn tidy_at(t: formal::Json, spot: Spot, bound: Seq<Seq<char>>) -> bool
    decreases t,
{
    match spot {
        Spot::Fixed => count(t) == 0,
        Spot::Term | Spot::Pred => match hole_of(t) {
            Some(hole) => spot is Term && hole is Term,
            None => match t {
                formal::Json::Object(of) => {
                    let found = if spot is Term {
                        term_shape(t)
                    } else {
                        pred_shape(t)
                    };
                    found matches Some(shape) && fits_shape(t, shape, bound) && forall|i: int|
                        0 <= i < of.len() ==> tidy_at(
                            (#[trigger] of[i]).1,
                            spot_of(shape, of[i].0),
                            inside(t, shape, of[i].0, bound),
                        )
                },
                _ => false,
            },
        },
        Spot::Terms => match t {
            formal::Json::List(of) => forall|i: int|
                0 <= i < of.len() ==> (hole_of(#[trigger] of[i]) matches Some(Hole::Rest(_)))
                    || tidy_at(of[i], Spot::Term, bound),
            _ => false,
        },
        Spot::Preds => match t {
            formal::Json::List(of) => forall|i: int|
                0 <= i < of.len() ==> tidy_at(#[trigger] of[i], Spot::Pred, bound),
            _ => false,
        },
        Spot::Cases => match t {
            formal::Json::List(of) => forall|i: int|
                0 <= i < of.len() ==> ((#[trigger] of[i]) matches formal::Json::List(pair)
                    && pair.len() == 2 && tidy_at(pair[0], Spot::Pred, bound) && tidy_at(
                    pair[1],
                    Spot::Term,
                    bound,
                )),
            _ => false,
        },
    }
}

/// Whether a row that is a term is tidy.
pub open spec fn tidy(t: formal::Json) -> bool {
    tidy_at(t, Spot::Term, Seq::empty())
}

/// Whether a row that is a test is tidy.
pub open spec fn tidy_test(t: formal::Json) -> bool {
    tidy_at(t, Spot::Pred, Seq::empty())
}

} // verus!
/// Whether a row that is a term is tidy.
#[must_use]
#[verus_spec(r =>
    ensures
        r == tidy(template.formal()),
)]
pub fn is_tidy(template: &Template) -> bool {
    let of = template.as_json();
    let mut bound = Vec::new();
    proof! { assert(texts(bound@) =~= Seq::empty()); }
    is_tidy_at(of, Spot::Term, &mut bound)
}

/// Whether a row that is a test is tidy.
#[must_use]
#[verus_spec(r =>
    ensures
        r == tidy_test(template.formal()),
)]
pub fn is_tidy_test(template: &Template) -> bool {
    let of = template.as_json();
    let mut bound = Vec::new();
    proof! { assert(texts(bound@) =~= Seq::empty()); }
    is_tidy_at(of, Spot::Pred, &mut bound)
}

/// [`term_shape`] of a value.
#[verus_spec(r =>
    ensures
        r == term_shape(json(*t)),
)]
pub(super) fn term_shape_of(t: &Json) -> Option<Shape> {
    if under(t, "field").is_some() {
        None
    } else if under(t, "const").is_some() {
        Some(Shape::Constant)
    } else if under(t, "call").is_some() {
        Some(Shape::Call)
    } else if under(t, "choose").is_some() {
        Some(Shape::Choose)
    } else if under(t, "bool").is_some() {
        Some(Shape::AsValue)
    } else if under(t, "scalar").is_some() {
        None
    } else if under(t, "run").is_some() {
        Some(Shape::Time)
    } else if under(t, "param").is_some() {
        None
    } else if under(t, "element").is_some() {
        Some(Shape::Element)
    } else if under(t, "row").is_some() {
        None
    } else if under(t, "box").is_some() {
        Some(Shape::Asks)
    } else {
        None
    }
}

/// [`pred_shape`] of a value.
#[verus_spec(r =>
    ensures
        r == pred_shape(json(*t)),
)]
pub(super) fn pred_shape_of(t: &Json) -> Option<Shape> {
    if under(t, "all").is_some() {
        Some(Shape::All)
    } else if under(t, "any").is_some() {
        Some(Shape::Any)
    } else if under(t, "not").is_some() {
        Some(Shape::Not)
    } else if under(t, "settle").is_some() {
        Some(Shape::Settle)
    } else if under(t, "lit").is_some() {
        Some(Shape::Literal)
    } else if under(t, "present").is_some() {
        Some(Shape::Present)
    } else if under(t, "truth").is_some() {
        Some(Shape::Truth)
    } else if under(t, "some").is_some() {
        Some(Shape::Some)
    } else if under(t, "every").is_some() {
        Some(Shape::Every)
    } else if under(t, "test").is_some() {
        Some(Shape::Test)
    } else {
        None
    }
}

/// [`spot_of`] a key.
#[verus_spec(r =>
    ensures
        r == spot_of(shape, key@),
)]
fn spot_at(shape: Shape, key: &str) -> Spot {
    let calls = matches!(shape, Shape::Call);
    let quantified = matches!(shape, Shape::Some) && key == "some"
        || matches!(shape, Shape::Every) && key == "every";
    if (calls || matches!(shape, Shape::Asks)) && key == "args"
        || matches!(shape, Shape::Test) && key == "values"
    {
        Spot::Terms
    } else if matches!(shape, Shape::All) && key == "all"
        || matches!(shape, Shape::Any) && key == "any"
    {
        Spot::Preds
    } else if matches!(shape, Shape::Choose) && key == "choose" {
        Spot::Cases
    } else if calls && (key == "do" || key == "origin")
        || matches!(shape, Shape::Choose) && key == "else"
        || matches!(shape, Shape::Present) && key == "present"
        || matches!(shape, Shape::Truth) && key == "truth"
        || matches!(shape, Shape::Test) && key == "test"
        || quantified
    {
        Spot::Term
    } else if (calls || matches!(shape, Shape::Some | Shape::Every)) && key == "where"
        || matches!(shape, Shape::AsValue) && key == "bool"
        || matches!(shape, Shape::Not) && key == "not"
        || matches!(shape, Shape::Settle) && key == "settle"
    {
        Spot::Pred
    } else {
        Spot::Fixed
    }
}

/// The text under a key, where it is one.
#[verus_spec(r =>
    ensures
        r matches Some(s) ==> get(json(*t), key@) == Some(formal::Json::Str(s@)),
        r is None ==> !(get(json(*t), key@) matches Some(formal::Json::Str(_))),
)]
fn text_under<'t>(t: &'t Json, key: &str) -> Option<&'t str> {
    let of = under(t, key)?;
    proof! { lemma_json(*of); }
    match &of.kind {
        Is::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

/// Whether a name is among these.
#[verus_spec(r =>
    ensures
        r == texts(names@).contains(name@),
)]
fn is_among(name: &str, names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            proof! { assert(texts(names@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < texts(names@).len() implies texts(names@)[k] != name@ by {
            assert(names@[k]@ != name@);
        }
    }
    false
}

/// [`fits_shape`] of an object.
#[verus_spec(r =>
    ensures
        r == fits_shape(json(*t), shape, texts(bound@)),
)]
fn fits(t: &Json, shape: Shape, bound: &[String]) -> bool {
    proof! {
        reveal_strlit("it");
    }
    let taken = match text_under(t, "as") {
        Some(name) => {
            name.unicode_len() == 0
                || name.get_char(0) == '\0'
                || name == "it"
                || (name.unicode_len() >= 4
                    && name.get_char(0) == 'o'
                    && name.get_char(1) == 'n'
                    && name.get_char(2) == 'c'
                    && name.get_char(3) == 'e')
        }
        None => false,
    };
    if taken && matches!(shape, Shape::Call | Shape::Some | Shape::Every) {
        return false;
    }
    match shape {
        Shape::Call => under(t, "on_fail").is_none(),
        Shape::Time => match text_under(t, "run") {
            Some(run) => run == "now",
            None => false,
        },
        Shape::Element => match text_under(t, "element") {
            Some(name) => is_among(name, bound),
            None => false,
        },
        Shape::Asks => {
            let reads = match text_under(t, "reads") {
                Some(word) => word == "args",
                None => false,
            };
            let same = match text_under(t, "same_answer") {
                Some(word) => word == "always",
                None => false,
            };
            let fails = match text_under(t, "on_failure") {
                Some(word) => word == "missing",
                None => false,
            };
            reads && same && fails && under(t, "holds").is_none()
        }
        _ => true,
    }
}

/// [`tidy_at`] of a part. The names it is given are as before when it returns.
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each place a part stands, most of it the loops' invariants"
)]
#[verus_spec(r =>
    requires
        sized(*t),
    ensures
        r == tidy_at(json(*t), spot, texts(old(bound)@)),
        final(bound)@ == old(bound)@,
    decreases json(*t),
)]
fn is_tidy_at(t: &Json, spot: Spot, bound: &mut Vec<String>) -> bool {
    proof_decl! { let ghost j = json(*t); }
    proof_decl! { let ghost names = texts(bound@); }
    proof! { lemma_json(*t); }
    match spot {
        Spot::Fixed => holes(t) == 0,
        Spot::Term | Spot::Pred => {
            if let Some(found) = hole(t) {
                return matches!(spot, Spot::Term) && matches!(found, Hole::Term(_));
            }
            let Is::Object(members) = &t.kind else {
                return false;
            };
            let shape = if matches!(spot, Spot::Term) {
                term_shape_of(t)
            } else {
                pred_shape_of(t)
            };
            let Some(shape) = shape else {
                return false;
            };
            if !fits(t, shape, bound) {
                return false;
            }
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j == json(*t),
                    names == texts(bound@),
                    bound@ == old(bound)@,
                    sized(*t),
                    t.kind == Is::Object(*members),
                    spot is Term || spot is Pred,
                    hole_of(j) is None,
                    spot is Term ==> term_shape(j) == Some(shape),
                    spot is Pred ==> pred_shape(j) == Some(shape),
                    fits_shape(j, shape, names),
                    j is Object,
                    j->Object_0.len() == members@.len(),
                    forall|k: int| 0 <= k < members@.len() ==> (#[trigger] j->Object_0[k]).0 == members@[k].0@
                        && j->Object_0[k].1 == json(members@[k].1),
                    i <= members@.len(),
                    forall|k: int| 0 <= k < i ==> tidy_at(
                        (#[trigger] j->Object_0[k]).1,
                        spot_of(shape, j->Object_0[k].0),
                        inside(j, shape, j->Object_0[k].0, names),
                    ),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                let key = members[i].0.as_str();
                let next = spot_at(shape, key);
                let name = if matches!(shape, Shape::Call | Shape::Some | Shape::Every)
                    && (key == "do" || key == "where")
                {
                    text_under(t, "as")
                } else {
                    None
                };
                proof! {
                    assert(sized(members@[i as int].1));
                    assert(j->Object_0[i as int].1 == json(members@[i as int].1));
                }
                let fine = match name {
                    Some(name) => {
                        bound.push(name.to_owned());
                        proof! { assert(texts(bound@) =~= names.push(name@)); }
                        let fine = is_tidy_at(&members[i].1, next, bound);
                        let _ = bound.pop();
                        proof! { assert(bound@ =~= old(bound)@); }
                        fine
                    }
                    None => is_tidy_at(&members[i].1, next, bound),
                };
                proof! {
                    assert(fine == tidy_at(
                        j->Object_0[i as int].1,
                        spot_of(shape, j->Object_0[i as int].0),
                        inside(j, shape, j->Object_0[i as int].0, names),
                    ));
                }
                if !fine {
                    proof! {
                        assert(j->Object_0[i as int].0 == key@);
                        if tidy_at(j, spot, names) {
                            assert(tidy_at(
                                j->Object_0[i as int].1,
                                spot_of(shape, j->Object_0[i as int].0),
                                inside(j, shape, j->Object_0[i as int].0, names),
                            ));
                        }
                    }
                    return false;
                }
                i += 1;
            }
            true
        }
        Spot::Terms | Spot::Preds | Spot::Cases => {
            let Is::List(items) = &t.kind else {
                return false;
            };
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j == json(*t),
                    names == texts(bound@),
                    bound@ == old(bound)@,
                    spot is Terms || spot is Preds || spot is Cases,
                    sized(*t),
                    t.kind == Is::List(*items),
                    j matches formal::Json::List(of) && of.len() == items@.len() && forall|k: int|
                        0 <= k < items@.len() ==> #[trigger] of[k] == json(items@[k]),
                    i <= items@.len(),
                    forall|k: int| 0 <= k < i ==> item_is_tidy(#[trigger] j->List_0[k], spot, names),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                let item = &items[i];
                proof! {
                    assert(sized(items@[i as int]));
                    assert(j->List_0[i as int] == json(items@[i as int]));
                    lemma_json(*item);
                }
                let fine = match spot {
                    Spot::Terms => {
                        matches!(hole(item), Some(Hole::Rest(_)))
                            || is_tidy_at(item, Spot::Term, bound)
                    }
                    Spot::Preds => is_tidy_at(item, Spot::Pred, bound),
                    _ => match &item.kind {
                        Is::List(pair) if pair.len() == 2 => {
                            proof! {
                                lemma_json(pair@[0]);
                                lemma_json(pair@[1]);
                                assert(json(*item)->List_0[0] == json(pair@[0]));
                                assert(json(*item)->List_0[1] == json(pair@[1]));
                                assert(sized(pair@[0]) && sized(pair@[1]));
                            }
                            is_tidy_at(&pair[0], Spot::Pred, bound)
                                && is_tidy_at(&pair[1], Spot::Term, bound)
                        }
                        _ => false,
                    },
                };
                proof! { assert(fine == item_is_tidy(j->List_0[i as int], spot, names)); }
                if !fine {
                    return false;
                }
                i += 1;
            }
            true
        }
    }
}

verus! {

/// Whether an item of a list is tidy where the list stands.
pub open spec fn item_is_tidy(item: formal::Json, spot: Spot, bound: Seq<Seq<char>>) -> bool {
    match spot {
        Spot::Terms => (hole_of(item) matches Some(Hole::Rest(_))) || tidy_at(
            item,
            Spot::Term,
            bound,
        ),
        Spot::Preds => tidy_at(item, Spot::Pred, bound),
        _ => item matches formal::Json::List(pair) && pair.len() == 2 && tidy_at(
            pair[0],
            Spot::Pred,
            bound,
        ) && tidy_at(pair[1], Spot::Term, bound),
    }
}

/// The texts of some names.
pub open spec fn texts(names: Seq<String>) -> Seq<Seq<char>> {
    names.map_values(|name: String| name@)
}

} // verus!
