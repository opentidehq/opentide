//! What the rows of KQL's profile make of arguments that are terms already,
//! proved: the row that the profile names, filled, or a box of its name.
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Json, Kind as Is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_bool;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::convert::numbered;
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{
    Rowed, asks, by_box, by_row, either, expressed, filled, filled_at, given_as, own_constant, passed_on,
    row_for, row_of as kql_row, row_outcome, rowed,
};
use super::own::is_kept;
#[cfg(verus_keep_ghost)]
use super::own::{is_own, lemma_comes_to_its_own};
#[cfg(verus_keep_ghost)]
use crate::fill::row_gives;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Predicate, Term, Why, under};
#[cfg(verus_keep_ghost)]
use crate::made::{box_says, lemma_json, plainly, says, says_term};
use crate::profile::{Given, Lowers, Profile, Row};
#[cfg(verus_keep_ghost)]
use crate::told::alike;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, comes_to, may_be};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    argument_worth, lemma_bool_worth_any, lemma_boxed_worth_any, lemma_constant_worth_any,
    lemma_truth_may_be, lemma_wider_worth_any, unknown_box,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    Comes, as_truth, as_value, comes, just, lemma_truth_again, told_truth, told_value, worth_any,
};

verus! {

/// Whether a term is neither a constant nor the row.
pub(super) open spec fn no_constant(j: opentide_semantics::json::Json) -> bool {
    get(j, "const"@) is None && get(j, "row"@) is None
}

/// A call is neither.
pub(super) proof fn lemma_call_is_no_constant(
    r: Term,
    function: Text,
    args: opentide_semantics::json::Json,
)
    requires
        r.formal() == crate::made::call_json(function, args),
    ensures
        no_constant(r.formal()),
{
    crate::called::lemma_calls(function, args);
    reveal_strlit("const");
    reveal_strlit("row");
    reveal_strlit("call");
    reveal_strlit("args");
}

/// A box is neither.
proof fn lemma_box_is_no_constant(of: Boxed)
    ensures
        no_constant(opentide_semantics::json::Json::Object(of.says())),
{
    reveal_strlit("const");
    reveal_strlit("row");
    reveal_strlit("box");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_with_fuel(opentide_semantics::canonical::member, 7);
}

/// Whether what was looked up in a profile is this row of it.
pub(super) open spec fn is_row(found: Option<&Row>, of: Option<Rowed>) -> bool {
    match (found, of) {
        (Some(row), Some(rowed_as)) => rowed(row.says()) == rowed_as,
        (None, None) => true,
        _ => false,
    }
}

/// Whether a term is one that a box may have as an argument, and comes to what
/// the query's part does wherever that is asked.
pub(super) open spec fn suits_box(given: Seq<Given>) -> bool {
    forall|i: int| 0 <= i < given.len() ==> plainly((#[trigger] given[i]).term.formal())
}

/// Whether each of them that is a constant is read as that constant.
pub(super) open spec fn all_own(given: Seq<Given>) -> bool {
    forall|i: int| 0 <= i < given.len() ==> is_own((#[trigger] given[i]).term.formal())
}

/// Whether these come to what the query's arguments do.
pub(super) open spec fn all_given(
    w: World,
    at: Scope,
    given: Seq<Given>,
    args: Seq<Comes>,
) -> bool {
    &&& given.len() == args.len()
    &&& forall|i: int| 0 <= i < args.len() ==> given_as(w, at, #[trigger] given[i], args[i])
}

} // verus!

/// The row that a profile has for a name.
#[verus_spec(r =>
    ensures
        is_row(r, kql_row(profile.says().rows, of@, name@)),
)]
fn looked_up<'p>(profile: &'p Profile, of: &str, name: &str) -> Option<&'p Row> {
    profile.row(of, name)
}

/// A term as an argument of a row.
#[verus_spec(r =>
    ensures
        r.term == term,
        r.test is None,
)]
pub(super) const fn given(term: Term) -> Given {
    Given { term, test: None }
}

/// A test as an argument of a row that asks for one.
#[verus_spec(r =>
    ensures
        r.test == Some(test),
        plainly(r.term.formal()),
        forall|w: World, at: Scope| #[trigger] worth_any(w, r.term, at, just(Value::Missing)),
)]
pub(super) fn tested(test: Predicate) -> Given {
    let term = Term::constant(Constant::Missing);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth_any(w, term, at, just(Value::Missing)) by {
            lemma_constant_worth_any(w, Constant::Missing, term, at);
        }
    }
    Given {
        term,
        test: Some(test),
    }
}

/// The arguments of a box.
#[verus_spec(r =>
    requires
        suits_box(given@),
    ensures
        r@.len() == given@.len(),
        forall|i: int| 0 <= i < r@.len() ==> as_argument(#[trigger] r@[i], given@[i]),
)]
fn argued(given: Vec<Given>) -> Vec<Argument> {
    let mut out: Vec<Argument> = Vec::with_capacity(given.len());
    proof_decl! { let ghost all = given@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            suits_box(all),
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> as_argument(#[trigger] out@[i], all[i]),
    ))]
    for one in given {
        proof! { assert(one == all[iter.index() as int]); }
        let term = match one.test {
            Some(test) => as_term(test),
            None => one.term,
        };
        out.push(Argument::Of(term));
    }
    out
}

/// A test as the value that it is.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        is_told(r, test),
)]
fn as_term(test: Predicate) -> Term {
    let r = Term::bool(test);
    proof! {
        assert forall|w: World, at: Scope, may: May| #[trigger] may_be(w, test, at, may) implies worth_any(
            w,
            r,
            at,
            told_value(may),
        ) by {
            lemma_bool_worth_any(w, r, test, at, may);
        }
    }
    r
}

/// The row for a name that takes a number of arguments, else the name's row.
#[verus_spec(r =>
    ensures
        is_row(r, row_for(profile.says().rows, of@, name@, count as nat)),
)]
pub(super) fn row_of<'p>(
    profile: &'p Profile,
    of: &str,
    name: &str,
    count: usize,
) -> Option<&'p Row> {
    match looked_up(profile, of, &numbered(name, count)) {
        Some(row) => Some(row),
        None => looked_up(profile, of, name),
    }
}

/// Whether the row of a function splices in all it is given.
// unproved(no-promise): where it is wrong, a call of nothing is written for one
// that KQL refuses, and it comes to what the row's expression gives of nothing.
#[verus_verify]
fn splices(name: &str) -> bool {
    name == "min_of" || name == "max_of" || name == "array_concat" || name == "set_union"
}

/// Whether those of the arguments that are constants are written as a module can
/// hold them.
#[verus_spec(r =>
    ensures
        r ==> all_own(given@),
)]
fn all_kept(given: &[Given]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= given@.len(),
            forall|k: int| 0 <= k < i ==> is_own((#[trigger] given@[k]).term.formal()),
        decreases given@.len() - i,
    ))]
    while i < given.len() {
        if !is_kept(&given[i].term) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the JSON of a row's expression has the shape of a term.
#[verus_spec(r =>
    ensures
        r ==> plainly(json(*of)),
)]
fn is_a_term(of: &Json) -> bool {
    proof! { lemma_json(*of); }
    matches!(of.kind, Is::Object(_))
        && !matches!(
            under(of, "row"),
            Some(Json {
                kind: Is::Bool(true),
                ..
            })
        )
}

/// What a row of the profile makes of arguments; a box of them where it makes
/// nothing, which says `why`.
#[verus_spec(r =>
    requires
        suits_box(given@),
    ensures
        plainly(r.formal()),
        makes_row(r, row, name@, given@),
)]
pub(super) fn of_row(row: Option<&Row>, name: &str, given: Vec<Given>, why: Why) -> Term {
    of_row_or(row, name, given, why, true)
}

/// Whether the JSON of a row's expression is neither a constant nor the row.
#[verus_spec(r =>
    ensures
        r ==> no_constant(json(*of)),
)]
fn is_no_constant(of: &Json) -> bool {
    under(of, "const").is_none() && under(of, "row").is_none()
}

/// [`of_row`], where the row may write a constant or, for a row that computes, may not: a box
/// stands for one that does.
#[verus_spec(r =>
    requires
        suits_box(given@),
    ensures
        plainly(r.formal()),
        makes_row(r, row, name@, given@),
        !constant ==> no_constant(r.formal()),
)]
pub(super) fn of_row_or(
    row: Option<&Row>,
    name: &str,
    given: Vec<Given>,
    why: Why,
    constant: bool,
) -> Term {
    // These would make a call of nothing.
    let empty = given.is_empty() && splices(name);
    if let (Some(row), false, true) = (row, empty, all_kept(&given)) {
        match (&row.lowers, row.fill(&given)) {
            (Lowers::Term(_), Some(made))
                if is_a_term(&made) && (constant || is_no_constant(&made)) =>
            {
                let r = Term::from_json(made);
                proof! { lemma_filled_term(r, *row, name@, given@); }
                return r;
            }
            (Lowers::Test(_), Some(made)) => {
                let test = Predicate::from_json(made);
                let r = Term::bool(test);
                proof! { lemma_filled_test(r, test, *row, name@, given@); }
                return r;
            }
            (Lowers::Box(signature), _) => {
                proof_decl! { let ghost all = given@; }
                let of = signature.of(name, argued(given));
                let r = Term::boxed(of);
                proof! { lemma_box_is_no_constant(of); }
                proof! { lemma_box_of(r, of, Some(row), name@, all); }
                return r;
            }
            _ => {}
        }
    }
    proof_decl! { let ghost all = given@; }
    let of = Boxed::new(name, why, argued(given));
    let r = Term::boxed(of);
    proof! { lemma_box_is_no_constant(of); }
    proof! { lemma_box_of(r, of, row, name@, all); }
    r
}

/// [`made`], by a row that may write a constant or, where it computes, may not.
#[verus_spec(r =>
    requires
        suits_box(given@),
    ensures
        plainly(r.formal()),
        !constant ==> no_constant(r.formal()),
        forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, given@, args)
                ==> worth_any(w, r, at, by_row(q, of@, name@, args)),
)]
pub(super) fn made_or(
    profile: &Profile,
    of: &str,
    name: &str,
    given: Vec<Given>,
    constant: bool,
) -> Term {
    let row = row_of(profile, of, name, given.len());
    proof_decl! { let ghost all = given@; }
    let r = of_row_or(row, name, given, Why::Unsupported, constant);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, all, args)
                implies worth_any(w, r, at, by_row(q, of@, name@, args)) by {
            lemma_by_row(q, w, at, r, row, of@, name@, all, args);
        }
    }
    r
}

/// [`made`] by a row that computes, so what it makes is no constant.
#[verus_spec(r =>
    requires
        suits_box(given@),
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, given@, args)
                ==> worth_any(w, r, at, by_row(q, of@, name@, args)),
)]
pub(super) fn computed(profile: &Profile, of: &str, name: &str, given: Vec<Given>) -> Term {
    made_or(profile, of, name, given, false)
}

/// The test that a row of the profile says of arguments; of a row that says a value, or none,
/// whether that value is true.
#[verus_spec(r =>
    requires
        suits_box(given@),
    ensures
        forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, given@, args)
                ==> may_be(w, r, at, told_truth(by_row(q, of@, name@, args))),
)]
#[expect(
    clippy::collapsible_if,
    reason = "Verus reads no let chains, and the row is needed after"
)]
pub(super) fn test_by(profile: &Profile, of: &str, name: &str, given: Vec<Given>) -> Predicate {
    let row = row_of(profile, of, name, given.len());
    proof_decl! { let ghost all = given@; }
    if let (Some(row), true) = (row, all_kept(&given)) {
        if let (Lowers::Test(_), Some(made)) = (&row.lowers, row.fill(&given)) {
            let test = Predicate::from_json(made);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
                    q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, all, args)
                        implies may_be(w, test, at, told_truth(by_row(q, of@, name@, args))) by {
                    lemma_filled_asked(q, w, at, test, *row, of@, name@, all, args);
                }
            }
            return test;
        }
    }
    let term = of_row_or(row, name, given, Why::Unsupported, true);
    proof_decl! { let ghost made = term; }
    let r = Predicate::truth(term);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, all, args)
                implies may_be(w, r, at, told_truth(by_row(q, of@, name@, args))) by {
            lemma_by_row(q, w, at, made, row, of@, name@, all, args);
            lemma_truth_may_be(w, r, made, at, by_row(q, of@, name@, args));
        }
    }
    r
}

/// The term a row of the profile makes of arguments, for a name that the profile
/// or the catalogue has.
#[verus_spec(r =>
    requires
        suits_box(given@),
    ensures
        plainly(r.formal()),
        forall|q: Asked, w: World, at: Scope, args: Seq<Comes>|
            q.rows == profile.says().rows && #[trigger] asks(q, w, at) && #[trigger] all_given(w, at, given@, args)
                ==> worth_any(w, r, at, by_row(q, of@, name@, args)),
)]
pub(super) fn made(profile: &Profile, of: &str, name: &str, given: Vec<Given>) -> Term {
    made_or(profile, of, name, given, true)
}

verus! {

/// Whether an argument of a box is this one: its term, or its test as a value.
spec fn as_argument(of: Argument, given: Given) -> bool {
    of matches Argument::Of(x) && plainly(x.formal()) && match given.test {
        Some(test) => is_told(x, test),
        None => x == given.term,
    }
}

/// Whether a term comes to the truth values of a test, as values.
spec fn is_told(x: Term, test: Predicate) -> bool {
    forall|w: World, at: Scope, may: May| #[trigger]
        may_be(w, test, at, may) ==> worth_any(w, x, at, told_value(may))
}

/// What a row of this kind makes of these: what its expression gives of them, or
/// the box that stands for it.
pub(super) open spec fn row_makes(
    q: Asked,
    row: Option<Rowed>,
    name: Text,
    args: Seq<Comes>,
) -> Comes {
    match row {
        Some(row) if row.template is Some => either(expressed(q, row, args), by_box(q, name, args)),
        _ => by_box(q, name, args),
    }
}

/// Whether a term is what a row makes of these, of whatever they come to.
pub(super) open spec fn makes_row(
    r: Term,
    row: Option<&Row>,
    name: Text,
    given: Seq<Given>,
) -> bool {
    forall|q: Asked, w: World, at: Scope, args: Seq<Comes>| #[trigger]
        asks(q, w, at) && #[trigger] all_given(w, at, given, args) ==> worth_any(
            w,
            r,
            at,
            row_makes(q, as_rowed(row), name, args),
        )
}

/// A row that may be none, as KQL's meaning reads it.
pub(super) open spec fn as_rowed(row: Option<&Row>) -> Option<Rowed> {
    match row {
        Some(row) => Some(rowed(row.says())),
        None => None,
    }
}

/// The same place elsewhere in the module is asked the same, and an argument
/// comes to the same there.
proof fn lemma_elsewhere(
    q: Asked,
    w: World,
    at: Scope,
    here: Scope,
    given: Seq<Given>,
    args: Seq<Comes>,
)
    requires
        alike(here, at),
        asks(q, w, at),
        all_given(w, at, given, args),
    ensures
        asks(q, w, here),
        all_given(w, here, given, args),
{
    assert(here == Scope { site: here.site, ..at });
    assert forall|i: int| 0 <= i < args.len() implies given_as(
        w,
        here,
        #[trigger] given[i],
        args[i],
    ) by {
        assert(given_as(w, at, given[i], args[i]));
        lemma_worth_here(w, given[i].term, at, here);
        if let Some(p) = given[i].test {
            lemma_may_here(w, p, at, here, told_truth(args[i]));
        }
    }
}

/// Of arguments that are constants, what they come to is those.
proof fn lemma_all_own(w: World, at: Scope, given: Seq<Given>, args: Seq<Comes>)
    requires
        all_own(given),
        all_given(w, at, given, args),
    ensures
        forall|i: int| 0 <= i < args.len() ==> own_constant(#[trigger] given[i], args[i]),
{
    assert forall|i: int| 0 <= i < args.len() implies own_constant(
        #[trigger] given[i],
        args[i],
    ) by {
        assert(given_as(w, at, given[i], args[i]));
        if get(given[i].term.formal(), "const"@) is Some {
            let may = match given[i].test {
                Some(_) => just(Value::Missing),
                None => args[i],
            };
            lemma_comes_to_its_own(w, given[i].term, at, may);
        }
    }
}

/// What a term comes to at a place it does at every like it.
pub(super) proof fn lemma_worth_here(w: World, x: Term, at: Scope, here: Scope)
    requires
        alike(here, at),
    ensures
        forall|may: Comes| worth_any(w, x, at, may) ==> #[trigger] worth_any(w, x, here, may),
{
    reveal(comes);
    assert forall|may: Comes| worth_any(w, x, at, may) implies #[trigger] worth_any(
        w,
        x,
        here,
        may,
    ) by {
        assert forall|y: means::Term| #[trigger] says_term(x.formal(), y) implies comes(
            w,
            y,
            here,
            may,
        ) by {
            assert(comes(w, y, at, may));
            assert forall|there: Scope| #[trigger] alike(there, here) implies may(
                term(w, y, there),
            ) by {
                assert(alike(there, at));
            }
        }
    }
}

/// The same of a predicate.
pub(super) proof fn lemma_may_here(w: World, p: Predicate, at: Scope, here: Scope, may: May)
    requires
        alike(here, at),
        may_be(w, p, at, may),
    ensures
        may_be(w, p, here, may),
{
    reveal(comes_to);
    assert forall|x: means::Predicate| #[trigger] says(p.formal(), x) implies comes_to(
        w,
        x,
        here,
        may,
    ) by {
        assert(comes_to(w, x, at, may));
        assert forall|there: Scope| #[trigger] alike(there, here) implies may(
            pred(w, x, there),
        ) by {
            assert(alike(there, at));
        }
    }
}

/// A term that is a row filled comes to what the row's expression does.
proof fn lemma_filled_term(r: Term, row: Row, name: Text, given: Seq<Given>)
    requires
        all_own(given),
        row.lowers matches Lowers::Term(t) && row_gives(t, row.absent, given, r.formal()),
    ensures
        makes_row(r, Some(&row), name, given),
{
    assert forall|q: Asked, w: World, at: Scope, args: Seq<Comes>| #[trigger]
        asks(q, w, at) && #[trigger] all_given(w, at, given, args) implies worth_any(
        w,
        r,
        at,
        row_makes(q, Some(rowed(row.says())), name, args),
    ) by {
        let of = rowed(row.says());
        let out = row_makes(q, Some(of), name, args);
        reveal(comes);
        assert forall|x: means::Term, here: Scope| #[trigger]
            says_term(r.formal(), x) && #[trigger] alike(here, at) implies out(
            term(w, x, here),
        ) by {
            lemma_elsewhere(q, w, at, here, given, args);
            lemma_all_own(w, here, given, args);
            assert(Asked { row: q.row, ..q } == q);
            assert(filled_at(
                q,
                q.row,
                of.template->0,
                of.absent,
                args,
                w,
                here,
                given,
                r.formal(),
            ));
            assert(row_outcome(of.test, w, here, r.formal(), term(w, x, here)));
        }
    }
}

/// The same of a row that is a test, as a value.
proof fn lemma_filled_test(r: Term, test: Predicate, row: Row, name: Text, given: Seq<Given>)
    requires
        all_own(given),
        row.lowers matches Lowers::Test(t) && row_gives(t, None, given, test.formal()),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Bool(p) && says(
                test.formal(),
                *p,
            )),
    ensures
        makes_row(r, Some(&row), name, given),
{
    assert forall|q: Asked, w: World, at: Scope, args: Seq<Comes>| #[trigger]
        asks(q, w, at) && #[trigger] all_given(w, at, given, args) implies worth_any(
        w,
        r,
        at,
        row_makes(q, Some(rowed(row.says())), name, args),
    ) by {
        let of = rowed(row.says());
        let out = row_makes(q, Some(of), name, args);
        reveal(comes);
        assert forall|x: means::Term, here: Scope| #[trigger]
            says_term(r.formal(), x) && #[trigger] alike(here, at) implies out(
            term(w, x, here),
        ) by {
            lemma_elsewhere(q, w, at, here, given, args);
            lemma_all_own(w, here, given, args);
            assert(Asked { row: q.row, ..q } == q);
            assert(filled_at(
                q,
                q.row,
                of.template->0,
                of.absent,
                args,
                w,
                here,
                given,
                test.formal(),
            ));
            let p = x->Bool_0;
            lemma_bool(w, p, here);
            assert(term(w, x, here) == as_value(pred(w, *p, here)));
            assert(row_outcome(of.test, w, here, test.formal(), term(w, x, here)));
        }
    }
}

/// A row that is a test, filled, comes to what the row says as one.
proof fn lemma_filled_asked(
    q: Asked,
    w: World,
    at: Scope,
    test: Predicate,
    row: Row,
    kind: Text,
    name: Text,
    given: Seq<Given>,
    args: Seq<Comes>,
)
    requires
        is_row(Some(&row), row_for(q.rows, kind, name, given.len())),
        all_own(given),
        row.lowers matches Lowers::Test(t) && row_gives(t, None, given, test.formal()),
        asks(q, w, at),
        all_given(w, at, given, args),
    ensures
        may_be(w, test, at, told_truth(by_row(q, kind, name, args))),
{
    broadcast use lemma_truth_again;

    let of = rowed(row.says());
    let out = by_row(q, kind, name, args);
    reveal(comes_to);
    assert forall|p: means::Predicate, here: Scope| #[trigger]
        says(test.formal(), p) && #[trigger] alike(here, at) implies told_truth(out)(
        pred(w, p, here),
    ) by {
        lemma_elsewhere(q, w, at, here, given, args);
        lemma_all_own(w, here, given, args);
        assert(Asked { row: q.row, ..q } == q);
        assert(filled_at(q, q.row, of.template->0, of.absent, args, w, here, given, test.formal()));
        let f = as_value(pred(w, p, here));
        assert(row_outcome(of.test, w, here, test.formal(), f));
        assert(expressed(q, of, args)(f));
        assert(out(f));
        assert(as_truth(f) == pred(w, p, here));
    }
}

/// A box of the name comes to what the environment answers for one.
proof fn lemma_box_of(r: Term, of: Boxed, row: Option<&Row>, name: Text, given: Seq<Given>)
    requires
        of.name@ == name,
        of.args@.len() == given.len(),
        forall|i: int| 0 <= i < given.len() ==> as_argument(#[trigger] of.args@[i], given[i]),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
    ensures
        makes_row(r, row, name, given),
{
    assert forall|q: Asked, w: World, at: Scope, args: Seq<Comes>| #[trigger]
        asks(q, w, at) && #[trigger] all_given(w, at, given, args) implies worth_any(
        w,
        r,
        at,
        row_makes(q, as_rowed(row), name, args),
    ) by {
        let terms = Seq::new(
            args.len(),
            |i: int|
                match given[i].test {
                    Some(_) => told_value(told_truth(args[i])),
                    None => args[i],
                },
        );
        assert forall|i: int| 0 <= i < terms.len() implies argument_worth(
            w,
            #[trigger] of.args@[i],
            at,
            terms[i],
        ) by {
            assert(as_argument(of.args@[i], given[i]));
            assert(given_as(w, at, given[i], args[i]));
        }
        lemma_boxed_worth_any(w, r, of, at, terms);
        assert forall|i: int| 0 <= i < args.len() implies passed_on(
            args[i],
            #[trigger] terms[i],
        ) by {}
        let boxed = unknown_box(q.env, name, terms);
        let out = row_makes(q, as_rowed(row), name, args);
        assert forall|f: Fate<Value>| #[trigger] boxed(f) implies out(f) by {
            assert(unknown_box(q.env, name, terms)(f));
            assert(by_box(q, name, args)(f));
        }
        lemma_wider_worth_any(w, r, at, boxed, out);
    }
}

/// What the row that KQL has makes of these is what the entry gives.
pub(super) proof fn lemma_by_row(
    q: Asked,
    w: World,
    at: Scope,
    r: Term,
    row: Option<&Row>,
    kind: Text,
    name: Text,
    given: Seq<Given>,
    args: Seq<Comes>,
)
    requires
        is_row(row, row_for(q.rows, kind, name, given.len())),
        makes_row(r, row, name, given),
        asks(q, w, at),
        all_given(w, at, given, args),
    ensures
        worth_any(w, r, at, by_row(q, kind, name, args)),
{
    lemma_wider_worth_any(
        w,
        r,
        at,
        row_makes(q, as_rowed(row), name, args),
        by_row(q, kind, name, args),
    );
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{looked_up, row_of};

    #[test]
    fn a_row_is_looked_up_by_what_it_is_of_and_its_name() {
        let profile = crate::kql::profile().expect("KQL's profile is read");
        assert!(looked_up(profile, "conversion", "dynamic::long").is_some());
        assert!(looked_up(profile, "function", "dynamic::long").is_none());
        assert!(looked_up(profile, "conversion", "dynamic::nothing").is_none());
    }

    #[test]
    fn a_row_for_a_number_of_arguments_goes_before_the_one_for_any() {
        let profile = crate::kql::profile().expect("KQL's profile is read");
        for (name, count, row) in [
            ("startofday", 1, "startofday::1"),
            ("startofday", 2, "startofday::2"),
            ("bin::datetime", 3, "bin::datetime"),
        ] {
            let found = row_of(profile, "function", name, count).expect(row);
            let asked = looked_up(profile, "function", row).expect(row);
            assert!(std::ptr::eq(found, asked), "{name} of {count}");
        }
    }
}
