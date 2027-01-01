//! The last step of every lowering, and the only one that is proved: it takes
//! the draft a lowering made and what the query's tree says of itself, and
//! gives a module only if the one keeps the other.
//!
//! The lowerings read `rowan` trees, which are out of a proof's reach (rule 4 of
//! the Verus skill). So nothing is claimed of how a draft was made: each draft
//! is checked, and what is proved is that the check can be relied on
//! (`specs/mir.md`, M10). A draft that fails it is not given out; the whole
//! query is then one box, which says that much and no more.

mod guide;

use opentide_mir::{Checked, DEEPEST, Json, Kind, Problem};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_mir::{is_form, json};

/// A place in the query's text: from one byte, included, to another, excluded.
pub type Place = (usize, usize);

/// A connective.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Connective {
    /// `and`.
    All,
    /// `or`.
    Any,
    /// `not`.
    Not,
}

/// A connective as the query writes it: where it is, and where each of its
/// parts is. A chain of one connective is one, whatever its parentheses.
#[verus_verify]
#[derive(Debug)]
pub struct Shape {
    /// Where the whole of it is.
    pub at: Place,
    /// Which it is.
    pub what: Connective,
    /// Where its parts are, in their order.
    pub of: Vec<Place>,
}

/// What a query's tree says that its module must keep.
#[verus_verify]
#[derive(Debug, Default)]
pub struct Outline {
    /// Every connective the query writes.
    pub shapes: Vec<Shape>,
    /// Every stage.
    pub stages: Vec<Place>,
    /// What the lowering says it left out, or took apart.
    pub aside: Vec<Place>,
}

/// Where a draft keeps a connective or a stage.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hint {
    /// In the part with this number, of those that say where they are: it is
    /// that part, or in the box that part is.
    Part(usize),
    /// In what the lowering left out: the place with this number.
    Aside(usize),
    /// Nowhere that was found.
    Nowhere,
}

/// Where a draft keeps each connective and each stage ([`Guide::of`]). It is
/// only where [`seal`] looks: one that is wrong has the draft refused, and
/// never lets a loss through.
#[verus_verify]
#[derive(Debug, Default)]
pub struct Guide {
    /// Of each of [`Outline::shapes`].
    pub shapes: Vec<Hint>,
    /// Of each of [`Outline::stages`].
    pub stages: Vec<Hint>,
}

/// Why a draft is not given out.
#[verus_verify]
pub enum Broken {
    /// It is no well-formed module.
    Form(Vec<Problem>),
    /// A part of it says it is where the text is not.
    Span,
    /// The connective there is not in it as written.
    Shape(Place),
    /// The stage there is not in it, nor in a box, nor left out.
    Stage(Place),
}

verus! {

/// Whether a value is a part of another, or the other itself.
pub open spec fn within(p: Json, j: Json) -> bool
    decreases j,
{
    p == j || match j.kind {
        Kind::List(of) => exists|i: int| 0 <= i < of@.len() && within(p, #[trigger] of@[i]),
        Kind::Object(of) => exists|i: int| 0 <= i < of@.len() && within(p, (#[trigger] of@[i]).1),
        _ => false,
    }
}

/// Whether an object has a value under a name.
pub open spec fn has(j: Json, name: Seq<char>, v: Json) -> bool {
    j.kind matches Kind::Object(of) && exists|i: int|
        0 <= i < of@.len() && (#[trigger] of@[i]).0@ == name && of@[i].1 == v
}

/// Whether a value is the span `[from, to]`.
pub open spec fn is_span(v: Json, at: Place) -> bool {
    v.kind matches Kind::List(of) && of@.len() == 2 && of@[0].kind == Kind::Int(at.0 as i64)
        && of@[1].kind == Kind::Int(at.1 as i64) && at.0 <= i64::MAX && at.1 <= i64::MAX
}

/// Whether a part says it is at a place.
pub open spec fn located(p: Json, at: Place) -> bool {
    exists|v: Json| has(p, "at"@, v) && #[trigger] is_span(v, at)
}

/// The names under which stands a constant, which has no place.
pub open spec fn is_constant(name: Seq<char>) -> bool {
    name == "const"@ || name == "example"@ || name == "empty"@
}

/// Whether what stands under `at` is inside a text, if it is a list: a join
/// may give a column that name.
pub open spec fn fits(v: Json, len: nat) -> bool {
    v.kind is List ==> exists|at: Place| #[trigger] is_span(v, at) && at.0 <= at.1 <= len
}

/// Whether every place in a value is inside a text.
pub open spec fn spans_inside(j: Json, len: nat) -> bool
    decreases j,
{
    match j.kind {
        Kind::List(of) => forall|i: int|
            0 <= i < of@.len() ==> spans_inside(#[trigger] of@[i], len),
        Kind::Object(of) => forall|i: int|
            #![trigger of@[i]]
            0 <= i < of@.len() ==> (of@[i].0@ == "at"@ ==> fits(of@[i].1, len)) && (is_constant(
                of@[i].0@,
            ) || spans_inside(of@[i].1, len)),
        _ => true,
    }
}

/// Whether an element of a list is at a place.
pub open spec fn one_is_at(v: Json, at: Place) -> bool {
    v.kind matches Kind::List(of) && exists|i: int|
        0 <= i < of@.len() && located(#[trigger] of@[i], at)
}

/// Whether a part is what a name at a place was expanded to.
pub open spec fn expanded(p: Json, at: Place) -> bool {
    exists|v: Json| #[trigger] has(p, "via"@, v) && one_is_at(v, at)
}

/// Whether a part is what stands at a place, or what the name there stands for,
/// or settles it.
pub open spec fn seen(p: Json, at: Place) -> bool {
    located(p, at) || expanded(p, at) || exists|q: Json|
        has(p, "settle"@, q) && #[trigger] located(q, at)
}

/// The key a connective is written with.
pub open spec fn key_of(what: Connective) -> Seq<char> {
    match what {
        Connective::All => "all"@,
        Connective::Any => "any"@,
        Connective::Not => "not"@,
    }
}

/// Whether what stands under a connective's key is its parts.
pub open spec fn over(v: Json, s: Shape) -> bool {
    match s.what {
        Connective::Not => s.of@.len() == 1 && seen(v, s.of@[0]),
        _ => v.kind matches Kind::List(of) && of@.len() == s.of@.len() && forall|i: int|
            0 <= i < of@.len() ==> seen(#[trigger] of@[i], s.of@[i]),
    }
}

/// Whether a part is a connective of the query, over the same parts in the
/// same order.
pub open spec fn connects(p: Json, s: Shape) -> bool {
    &&& located(p, s.at)
    &&& exists|v: Json| #[trigger] has(p, key_of(s.what), v) && over(v, s)
}

/// Whether one place holds another.
pub open spec fn holds(around: Place, at: Place) -> bool {
    around.0 <= at.0 && at.1 <= around.1
}

/// Whether a part is a box around a place.
pub open spec fn boxes(p: Json, at: Place) -> bool {
    (exists|v: Json| has(p, "box"@, v)) && exists|around: Place| #[trigger]
        located(p, around) && holds(around, at)
}

/// Whether a place is in a box, or in what the lowering says it left out.
pub open spec fn accounted(j: Json, at: Place, aside: Seq<Place>) -> bool {
    (exists|k: int| 0 <= k < aside.len() && holds(#[trigger] aside[k], at)) || exists|p: Json|
     #[trigger]
        within(p, j) && boxes(p, at)
}

/// Whether a module keeps what the query's tree says.
pub open spec fn keeps(j: Json, o: Outline) -> bool {
    &&& forall|k: int|
        0 <= k < o.shapes@.len() ==> accounted(j, (#[trigger] o.shapes@[k]).at, o.aside@) || exists|
            p: Json,
        | #[trigger]
            within(p, j) && connects(p, o.shapes@[k])
    &&& forall|k: int|
        0 <= k < o.stages@.len() ==> accounted(j, #[trigger] o.stages@[k], o.aside@) || exists|
            p: Json,
        | #[trigger]
            within(p, j) && located(p, o.stages@[k])
}

} // verus!

/// The module a draft is, if it is well formed, every place in it is inside the
/// text, every connective is there as written, and every stage is there, in a
/// box, or said to be left out: whatever the guide says.
///
/// # Errors
///
/// The first of these that does not hold.
#[verus_spec(r =>
    ensures
        r matches Ok(it) ==> it.form() == json(draft) && spans_inside(draft, len as nat) && keeps(
            draft,
            *outline,
        ) && is_form(it.form(), it@),
)]
pub fn seal(draft: Json, outline: &Outline, guide: &Guide, len: usize) -> Result<Checked, Broken> {
    if !inside(&draft, len, DEEPEST) {
        return Err(Broken::Span);
    }
    if let Some(broken) = lost(&draft, outline, guide) {
        return Err(broken);
    }
    match Checked::of(draft) {
        Ok(it) => Ok(it),
        Err(problems) => Err(Broken::Form(problems)),
    }
}

/// What a draft does not keep of its query.
#[verus_spec(r =>
    ensures
        r is None ==> keeps(*draft, *o),
)]
fn lost(draft: &Json, o: &Outline, guide: &Guide) -> Option<Broken> {
    let mut parts: Vec<&Json> = Vec::new();
    gather(draft, &mut parts, DEEPEST);
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= o.shapes@.len(),
            forall|i: int| 0 <= i < parts@.len() ==> within(*#[trigger] parts@[i], *draft),
            forall|i: int| 0 <= i < k ==> accounted(*draft, (#[trigger] o.shapes@[i]).at, o.aside@)
                || exists|p: Json| #[trigger] within(p, *draft) && connects(p, o.shapes@[i]),
        decreases o.shapes@.len() - k,
    ))]
    while k < o.shapes.len() {
        let shape = &o.shapes[k];
        let hint = hint_at(guide.shapes.as_slice(), k);
        if !connected(draft, parts.as_slice(), shape, hint)
            && !excused(draft, parts.as_slice(), shape.at, o.aside.as_slice(), hint)
        {
            return Some(Broken::Shape(shape.at));
        }
        k += 1;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= o.stages@.len(),
            forall|i: int| 0 <= i < parts@.len() ==> within(*#[trigger] parts@[i], *draft),
            forall|i: int| 0 <= i < k ==> accounted(*draft, #[trigger] o.stages@[i], o.aside@)
                || exists|p: Json| #[trigger] within(p, *draft) && located(p, o.stages@[i]),
        decreases o.stages@.len() - k,
    ))]
    while k < o.stages.len() {
        let at = o.stages[k];
        let hint = hint_at(guide.stages.as_slice(), k);
        if !placed(draft, parts.as_slice(), at, hint)
            && !excused(draft, parts.as_slice(), at, o.aside.as_slice(), hint)
        {
            return Some(Broken::Stage(at));
        }
        k += 1;
    }
    None
}

/// The hint of one of them, which a guide may not have.
#[verus_verify]
fn hint_at(hints: &[Hint], k: usize) -> Hint {
    if k < hints.len() {
        hints[k]
    } else {
        Hint::Nowhere
    }
}

/// Whether the part a hint names is a connective of the query.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < parts@.len() ==> within(*#[trigger] parts@[i], *draft),
    ensures
        r ==> exists|p: Json| #[trigger] within(p, *draft) && connects(p, *shape),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names the draft")
)]
fn connected(draft: &Json, parts: &[&Json], shape: &Shape, hint: Hint) -> bool {
    let Hint::Part(n) = hint else {
        return false;
    };
    if n >= parts.len() {
        return false;
    }
    let part = parts[n];
    let r = is_at(part, shape.at) && joins(part, shape);
    proof! { assert(within(*part, *draft) && (r ==> connects(*part, *shape))); }
    r
}

/// Whether the part a hint names is at a place.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < parts@.len() ==> within(*#[trigger] parts@[i], *draft),
    ensures
        r ==> exists|p: Json| #[trigger] within(p, *draft) && located(p, at),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names the draft")
)]
fn placed(draft: &Json, parts: &[&Json], at: Place, hint: Hint) -> bool {
    let Hint::Part(n) = hint else {
        return false;
    };
    if n >= parts.len() {
        return false;
    }
    let r = is_at(parts[n], at);
    proof! { assert(within(*parts@[n as int], *draft)); }
    r
}

/// Whether what a hint names was left out, or is a box, and holds a place.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < parts@.len() ==> within(*#[trigger] parts@[i], *draft),
    ensures
        r ==> accounted(*draft, at, aside@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof names the draft")
)]
fn excused(draft: &Json, parts: &[&Json], at: Place, aside: &[Place], hint: Hint) -> bool {
    match hint {
        Hint::Aside(n) => {
            if n >= aside.len() {
                return false;
            }
            let around = aside[n];
            let r = around.0 <= at.0 && at.1 <= around.1;
            proof! { assert(r ==> holds(aside@[n as int], at)); }
            r
        }
        Hint::Part(n) => {
            if n >= parts.len() {
                return false;
            }
            let part = parts[n];
            let r = holds_in_box(part, at);
            proof! { assert(within(*part, *draft) && (r ==> boxes(*part, at))); }
            r
        }
        Hint::Nowhere => false,
    }
}

/// Whether a part is a box around a place.
#[verus_spec(r =>
    ensures
        r ==> boxes(*p, at),
)]
fn holds_in_box(p: &Json, at: Place) -> bool {
    if under(p, "box").is_none() {
        return false;
    }
    match place_of(p) {
        Some(around) => {
            let r = around.0 <= at.0 && at.1 <= around.1;
            proof! { assert(located(*p, around) && (r ==> holds(around, at))); }
            r
        }
        None => false,
    }
}

/// Whether a part has a connective's key over its parts.
#[verus_spec(r =>
    ensures
        r ==> exists|v: Json| #[trigger] has(*p, key_of(s.what), v) && over(v, *s),
)]
fn joins(p: &Json, s: &Shape) -> bool {
    let key = match s.what {
        Connective::All => "all",
        Connective::Any => "any",
        Connective::Not => "not",
    };
    let Some(v) = under(p, key) else {
        return false;
    };
    if matches!(s.what, Connective::Not) {
        let r = s.of.len() == 1 && sees(v, s.of[0]);
        proof! {
            assert(has(*p, key_of(s.what), *v));
            assert(r ==> over(*v, *s));
        }
        return r;
    }
    let Kind::List(of) = &v.kind else {
        return false;
    };
    if of.len() != s.of.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            of@.len() == s.of@.len(),
            forall|k: int| 0 <= k < i ==> seen(#[trigger] of@[k], s.of@[k]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if !sees(&of[i], s.of[i]) {
            return false;
        }
        i += 1;
    }
    proof! {
        assert(has(*p, key_of(s.what), *v));
        assert(over(*v, *s));
    }
    true
}

/// Whether a part is what a name at a place was expanded to.
#[verus_spec(r =>
    ensures
        r ==> expanded(*p, at),
)]
fn expands(p: &Json, at: Place) -> bool {
    let Some(v) = under(p, "via") else {
        return false;
    };
    let Kind::List(of) = &v.kind else {
        return false;
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            v.kind == Kind::List(*of),
            has(*p, "via"@, *v),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if is_at(&of[i], at) {
            proof! {
                assert(located(of@[i as int], at));
                lemma_one_is_at(*v, at, i as int);
            }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a part is what stands at a place, what the name there stands for,
/// or settles it.
#[verus_spec(r =>
    ensures
        r ==> seen(*p, at),
)]
fn sees(p: &Json, at: Place) -> bool {
    if is_at(p, at) || expands(p, at) {
        return true;
    }
    match under(p, "settle") {
        Some(q) => is_at(q, at),
        None => false,
    }
}

/// Whether a part says it is at a place.
#[verus_spec(r =>
    ensures
        r ==> located(*p, at),
)]
fn is_at(p: &Json, at: Place) -> bool {
    match place_of(p) {
        Some(its) => its.0 == at.0 && its.1 == at.1,
        None => false,
    }
}

/// The place a part says it is at.
#[verus_spec(r =>
    ensures
        r matches Some(at) ==> located(*p, at),
)]
fn place_of(p: &Json) -> Option<Place> {
    match under(p, "at") {
        Some(v) => span_of(v),
        None => None,
    }
}

/// The span a value is.
#[verus_spec(r =>
    ensures
        r matches Some(at) ==> is_span(*v, at),
)]
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "compared with what it was"
)]
fn span_of(v: &Json) -> Option<Place> {
    let Kind::List(of) = &v.kind else {
        return None;
    };
    if of.len() != 2 {
        return None;
    }
    match (&of[0].kind, &of[1].kind) {
        (Kind::Int(from), Kind::Int(to)) if *from >= 0 && *to >= 0 => {
            // Neither loses anything: a `usize` that holds less gives no span.
            let at = (*from as usize, *to as usize);
            if at.0 as u64 == *from as u64 && at.1 as u64 == *to as u64 {
                Some(at)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// What an object has under a name.
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> has(*j, name@, *v),
)]
fn under<'a>(j: &'a Json, name: &str) -> Option<&'a Json> {
    let Kind::Object(of) = &j.kind else {
        return None;
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            j.kind == Kind::Object(*of),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].0.as_str() == name {
            let v = &of[i].1;
            proof! {
                assert(of@[i as int].0@ == name@);
                lemma_has(*j, name@, i as int);
            }
            return Some(v);
        }
        i += 1;
    }
    None
}

/// Every part of a value that says where it is, added to a list.
#[verus_spec(
    requires
        forall|i: int| 0 <= i < old(out)@.len() ==> within(*#[trigger] old(out)@[i], *root),
        within(*j, *root),
    ensures
        forall|i: int| 0 <= i < final(out)@.len() ==> within(*#[trigger] final(out)@[i], *root),
    decreases deep,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::only_used_in_recursion, reason = "the proof names the whole")
)]
fn gather_in<'a>(j: &'a Json, out: &mut Vec<&'a Json>, deep: usize, root: &'a Json) {
    if deep == 0 {
        return;
    }
    match &j.kind {
        Kind::List(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    deep > 0,
                    j.kind == Kind::List(*of),
                    within(*j, *root),
                    forall|i: int| 0 <= i < out@.len() ==> within(*#[trigger] out@[i], *root),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! {
                    lemma_part(of@[i as int], *j);
                    lemma_within(of@[i as int], *j, *root);
                }
                gather_in(&of[i], out, deep - 1, root);
                i += 1;
            }
        }
        Kind::Object(of) => {
            if under(j, "at").is_some() {
                out.push(j);
            }
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    deep > 0,
                    j.kind == Kind::Object(*of),
                    within(*j, *root),
                    forall|i: int| 0 <= i < out@.len() ==> within(*#[trigger] out@[i], *root),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof! {
                    lemma_part(of@[i as int].1, *j);
                    lemma_within(of@[i as int].1, *j, *root);
                }
                gather_in(&of[i].1, out, deep - 1, root);
                i += 1;
            }
        }
        _ => {}
    }
}

/// Every part of a value that says where it is.
#[verus_spec(
    requires
        old(out)@.len() == 0,
    ensures
        forall|i: int| 0 <= i < final(out)@.len() ==> within(*#[trigger] final(out)@[i], *j),
)]
fn gather<'a>(j: &'a Json, out: &mut Vec<&'a Json>, deep: usize) {
    gather_in(j, out, deep, j);
}

/// Whether every place in a value is inside a text. One that nests deeper than
/// a module may is not looked through, and is not said to be.
#[verus_spec(r =>
    ensures
        r ==> spans_inside(*j, len as nat),
    decreases deep,
)]
fn inside(j: &Json, len: usize, deep: usize) -> bool {
    if deep == 0 {
        return false;
    }
    match &j.kind {
        Kind::List(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    deep > 0,
                    forall|k: int| 0 <= k < i ==> spans_inside(#[trigger] of@[k], len as nat),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                if !inside(&of[i], len, deep - 1) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Kind::Object(of) => {
            let mut i: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    deep > 0,
                    forall|k: int| #![trigger of@[k]] 0 <= k < i ==> (of@[k].0@ == "at"@ ==> fits(
                        of@[k].1,
                        len as nat,
                    )) && (is_constant(of@[k].0@) || spans_inside(of@[k].1, len as nat)),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                let name = of[i].0.as_str();
                if name == "at" && !in_text(&of[i].1, len) {
                    return false;
                }
                let constant = name == "const" || name == "example" || name == "empty";
                if !constant && !inside(&of[i].1, len, deep - 1) {
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => true,
    }
}

/// Whether what stands under `at` is inside a text.
#[verus_spec(r =>
    ensures
        r ==> fits(*v, len as nat),
)]
fn in_text(v: &Json, len: usize) -> bool {
    if !matches!(v.kind, Kind::List(_)) {
        return true;
    }
    match span_of(v) {
        Some(at) => at.0 <= at.1 && at.1 <= len,
        None => false,
    }
}

verus! {

/// A member stands under its name.
proof fn lemma_has(j: Json, name: Seq<char>, i: int)
    requires
        j.kind matches Kind::Object(of) && 0 <= i < of@.len() && of@[i].0@ == name,
    ensures
        j.kind matches Kind::Object(of) && has(j, name, of@[i].1),
{
}

/// An element at a place is one that is there.
proof fn lemma_one_is_at(v: Json, at: Place, i: int)
    requires
        v.kind matches Kind::List(of) && 0 <= i < of@.len() && located(of@[i], at),
    ensures
        one_is_at(v, at),
{
}

/// A member or an element is a part.
proof fn lemma_part(p: Json, j: Json)
    requires
        match j.kind {
            Kind::List(of) => exists|i: int| 0 <= i < of@.len() && p == #[trigger] of@[i],
            Kind::Object(of) => exists|i: int| 0 <= i < of@.len() && p == (#[trigger] of@[i]).1,
            _ => false,
        },
    ensures
        within(p, j),
{
    match j.kind {
        Kind::List(of) => {
            let i = choose|i: int| 0 <= i < of@.len() && p == #[trigger] of@[i];
            assert(within(p, of@[i]));
        },
        Kind::Object(of) => {
            let i = choose|i: int| 0 <= i < of@.len() && p == (#[trigger] of@[i]).1;
            assert(within(p, of@[i].1));
        },
        _ => {},
    }
}

/// A part of a part is a part.
proof fn lemma_within(p: Json, q: Json, j: Json)
    requires
        within(p, q),
        within(q, j),
    ensures
        within(p, j),
    decreases j,
{
    if q != j {
        match j.kind {
            Kind::List(of) => {
                let i = choose|i: int| 0 <= i < of@.len() && within(q, #[trigger] of@[i]);
                lemma_within(p, q, of@[i]);
            },
            Kind::Object(of) => {
                let i = choose|i: int| 0 <= i < of@.len() && within(q, (#[trigger] of@[i]).1);
                lemma_within(p, q, of@[i].1);
            },
            _ => {},
        }
    }
}

} // verus!
