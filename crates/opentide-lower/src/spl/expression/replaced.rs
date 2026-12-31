//! `replace`: a value with each match of a pattern replaced.
//!
//! Where nothing is matched the value stays what it is, a number too, so a call reads its
//! value three times. Calls within calls would do so at each level, and so all of them are
//! read at once ([`Layers`]): the text that they make of the value within, whether one of
//! them has matched anything, and the value itself.
#[cfg(verus_keep_ghost)]
use super::called::two_hold;
use super::called::{a_text, either, is_there};
#[cfg(verus_keep_ghost)]
use super::called::{is_one, lemma_same_text};
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, is_proved_call, lemma_argument_smaller, lemma_argument_taken};
#[cfg(verus_keep_ghost)]
use super::reach::{
    case_held, lemma_reach_back, lemma_reach_part, lemma_reach_text, reads_back, told_reach,
};
#[cfg(verus_keep_ghost)]
use super::replaced_said::{
    is_replace, lemma_case_of_text, lemma_replace_checked, lemma_replace_known, lemma_replace_made,
    lemma_replaced, lemma_text_replaced, may_take_none, puts, takes_each, takes_one, text_replaced,
};
use super::sides::weighed;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_no_list, lemma_side, side, told_both, typed};
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::swaps::{found_in, is_hit, swapped_in, template};
use super::swaps::{hit, swap, template_of};
#[cfg(verus_keep_ghost)]
use super::texts_said::lemma_text_side;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, asked, compare_holds, cut_free, lemma_cut_free_chain, lemma_uncovered, made_said,
    told_condition, told_covered, told_known, told_made, told_type, told_val, value_said,
};
use super::{Types, Val, is_too_large_a_choice, told_text};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::beyond_ascii_case;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::texts::{read_anew, replaced, taken};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{nothing, text_given};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::plain as as_splunk_has;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::column;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, as_text_of};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{On, can_hold};
use crate::spl::plain::{Expr, Says, Sign};
use crate::spl::stages::goes_on;
use crate::spl::table::{Kind, Table};
use crate::spl::time::characters;
#[cfg(verus_keep_ghost)]
use crate::spl::times::lemma_dressed_worth;
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, tells, there, true_when, worth};
use crate::words::{Case, Dialect};
use crate::worked::only_where;
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};
use opentide_mir::pattern_groups;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// A value and what calls of `replace` make of it, one in the other.
#[verus_verify]
pub(super) struct Layers {
    /// The value within them all.
    base: Val,
    /// The text that they make of it, or its own before the first.
    text: Term,
    /// Whether there is a call.
    made: bool,
    /// Whether one of them has matched anything; none for a value that is a text, which
    /// stays the same where none has.
    changed: Option<Predicate>,
}

verus! {

/// The text of a value, as a value.
pub(super) open spec fn text_of(a: Meant) -> Value {
    match text_given(a) {
        Some(s) => Value::Str(s),
        None => Value::Missing,
    }
}

/// What the text of some layers is worth: before the first call the value itself, where it is
/// one value.
spec fn text_is(of: Layers, a: Meant) -> Value {
    if of.made || of.base.list {
        text_of(a)
    } else {
        side(a)
    }
}

/// What calls that match nothing make of a value.
spec fn kept(b: Meant) -> Meant {
    if text_given(b) is Some {
        Meant { v: as_splunk_has(b.v), ty: b.ty }
    } else {
        nothing(Ty::Str)
    }
}

/// Whether some layers are what the calls give, `b` being the value within, `a` what is made
/// of it, and `c` whether anything was matched.
spec fn layer_at(of: Layers, w: World, at: Scope, b: Meant, a: Meant, c: bool) -> bool {
    &&& told_val(of.base, w, at, b)
    &&& plainly(of.text.formal())
    &&& worth(w, of.text, at, text_is(of, a))
    &&& if of.made {
        if c {
            &&& text_given(a) is Some && a.v == text_of(a)
            &&& a.ty is Str || a.ty is Field && b.ty is Field
            &&& text_given(b) is Some
        } else {
            a == kept(b)
        }
    } else {
        a == b && !c
    }
    &&& of.changed matches Some(p) ==> true_when(w, p, at, c)
}

/// Whether some layers are what the calls give.
spec fn layered(of: Layers, w: World, at: Scope, a: Meant) -> bool {
    exists|b: Meant, c: bool| #[trigger] layer_at(of, w, at, b, a, c)
}

/// What holds of layers whatever they are of.
spec fn fit(of: Layers) -> bool {
    of.changed is None ==> !of.made || of.base.kind is Str
}

/// What is asked of a value for a call to be proved.
spec fn is_held(a: Meant, pattern: Text, new: Text) -> bool {
    &&& !read_anew(pattern)
    &&& new.len() == 0 || takes_each(pattern)
    &&& reads_back(a)
    &&& text_given(a) matches Some(s) ==> !beyond_ascii_case(pattern, s)
}

/// What the layers of an expression are, where nothing was cut or guessed.
spec fn layers_said(me: Lowering, table: Table, of: Expr, r: Layers) -> bool {
    let cols = table.layout(me.elements());
    told_covered(cols, of) ==> {
        &&& !told_condition(of)
        &&& r.base.kind is Str <==> told_known(cols, of).kind is Str
        &&& forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) ==> layered(
                r,
                w,
                at,
                told_made(on, of),
            )
    }
}

/// Whether an expression is a call of `replace` whose pattern and replacement are written.
spec fn is_written(of: Expr, x: Expr, pattern: Text, new: Text) -> bool {
    of.says matches Says::Call(name, args) && name@ == "replace"@ && args@.len() == 3 && args@[0]
        == x && (args@[1].says matches Says::Text(p) && p@ == pattern) && (
    args@[2].says matches Says::Text(q) && q@ == new)
}

/// Whether a value is one that a term may hold for one that is told: no time, no list.
pub(super) open spec fn is_flat(u: Value) -> bool {
    one(u) == u && !(u is List) && !(u is Time) && !(u is Bool) && !(u is Map) && !(u is Duration)
}

// ---- A call more
/// What the text of some layers is.
#[verifier::spinoff_prover]
proof fn lemma_flat(of: Layers, w: World, at: Scope, b: Meant, a: Meant, c: bool)
    requires
        layer_at(of, w, at, b, a, c),
    ensures
        is_flat(text_is(of, a)),
        text_is(of, a) is Missing ==> text_given(a) is None,
        !(text_is(of, a) is Missing) ==> as_text(text_is(of, a)) == text_given(a),
        text_given(a) is None ==> swapped_missing(text_is(of, a)),
{
    lemma_side(of.base, w, at, b);
    lemma_text_side(of.base, w, at, b);
    lemma_no_list(of.base, w, at, b);
}

/// Whether nothing is found in a value because it has no text.
spec fn swapped_missing(u: Value) -> bool {
    u is Missing || as_text(u) is None
}

/// What the module makes of the text of a value: the value's own, or what replaces it.
spec fn now_text(u: Value, pattern: Text, core: Text, guarded: bool) -> Value {
    if guarded && as_text(u) == Some(Seq::<char>::empty()) {
        Value::Str(Seq::empty())
    } else {
        swapped_in(u, pattern, core)
    }
}

/// It is what the meaning puts.
#[verifier::spinoff_prover]
proof fn lemma_now_text(u: Value, s: Text, pattern: Text, new: Text, core: Text, guarded: bool)
    requires
        is_flat(u),
        !(u is Missing),
        as_text(u) == Some(s),
        puts(pattern, new, core, guarded),
        new.len() == 0 || takes_each(pattern),
    ensures
        found_in(pattern, s) is Some,
        now_text(u, pattern, core, guarded) == Value::Str(text_replaced(s, pattern, new)),
        taken(found_in(pattern, s)->0, s.len()).len() == 0 ==> text_replaced(s, pattern, new) == s,
        taken(found_in(pattern, s)->0, s.len()).len() > 0 ==> is_hit(u, pattern),
        is_hit(u, pattern) && taken(found_in(pattern, s)->0, s.len()).len() == 0 ==> s.len() == 0,
{
    hide(puts);
    hide(taken);
    hide(crate::spl::meaning::calls::texts::rewritten);
    lemma_text_replaced(s, pattern, new, core, guarded);
    assert(swapped_in(u, pattern, core) == swapped_in(Value::Str(s), pattern, core));
    if s.len() == 0 {
        assert(s =~= Seq::empty());
    }
}

/// Of what has no text it makes nothing.
proof fn lemma_none_now(u: Value, pattern: Text, core: Text, guarded: bool)
    requires
        swapped_missing(u),
    ensures
        now_text(u, pattern, core, guarded) is Missing,
        !is_hit(u, pattern),
{
}

/// A call more: what it makes of the text.
#[verifier::spinoff_prover]
proof fn lemma_next_text(
    of: Layers,
    r: Layers,
    w: World,
    at: Scope,
    b: Meant,
    a: Meant,
    c: bool,
    pattern: Text,
    new: Text,
    core: Text,
    guarded: bool,
)
    requires
        layer_at(of, w, at, b, a, c),
        is_held(a, pattern, new),
        puts(pattern, new, core, guarded),
        r.base == of.base,
        r.made,
        fit(of),
        plainly(r.text.formal()),
        ({
            let u = text_is(of, a);
            &&& worth(w, r.text, at, now_text(u, pattern, core, guarded))
            &&& match (r.changed, of.changed) {
                (Some(p), Some(_)) => true_when(w, p, at, c || is_hit(u, pattern)),
                (Some(p), None) => !of.made && true_when(w, p, at, is_hit(u, pattern)),
                (None, _) => true,
            }
        }),
    ensures
        replaced(a, pattern, new) is Some,
        layered(r, w, at, replaced(a, pattern, new)->0),
{
    hide(read_anew);
    hide(beyond_ascii_case);
    hide(replaced);
    hide(puts);
    hide(text_replaced);
    hide(taken);
    hide(swapped_in);
    hide(is_hit);
    lemma_flat(of, w, at, b, a, c);
    lemma_side(of.base, w, at, b);
    lemma_text_side(of.base, w, at, b);
    let u = text_is(of, a);
    let now = c || is_hit(u, pattern);
    match text_given(a) {
        None => {
            lemma_replaced(a, pattern, new);
            let made = replaced(a, pattern, new)->0;
            assert(text_given(b) is None);
            lemma_none_now(u, pattern, core, guarded);
            assert(layer_at(r, w, at, b, made, now));
        },
        Some(s) => {
            lemma_now_text(u, s, pattern, new, core, guarded);
            lemma_replaced(a, pattern, new);
            let made = replaced(a, pattern, new)->0;
            if s.len() == 0 {
                assert(s =~= Seq::empty());
            }
            assert(a.v == side(a) || !of.made);
            if taken(found_in(pattern, s)->0, s.len()).len() == 0 {
                assert(made == Meant { v: side(a), ty: a.ty });
                assert(text_given(made) == Some(s));
                if c {
                    assert(made == a);
                } else if is_hit(u, pattern) {
                    assert(made.v == Value::Str(s));
                } else {
                    assert(made == kept(b));
                }
            } else {
                assert(is_hit(u, pattern));
                assert(text_given(b) is Some);
            }
            assert(worth(w, r.text, at, text_is(r, made)));
            assert(layer_at(r, w, at, b, made, now));
        },
    }
}

/// What layers with a call hold is what a column of `replace` can hold.
#[verifier::spinoff_prover]
proof fn lemma_layer_holds(of: Layers, w: World, at: Scope, b: Meant, a: Meant, c: bool)
    requires
        layer_at(of, w, at, b, a, c),
        of.made,
    ensures
        can_hold(
            column(
                if of.base.kind is Str {
                    Kind::Str
                } else {
                    Kind::Text
                },
                false,
            ),
            a.v,
        ),
        one(a.v) == a.v,
        typed(a),
        !(a.ty is Bool),
{
    lemma_kept(of.base, w, at, b);
    if c {
        assert(listed(a.v) =~= seq![a.v]);
    }
}

/// What is kept of a value is one value or nothing.
#[verifier::spinoff_prover]
proof fn lemma_kept(of: Val, w: World, at: Scope, b: Meant)
    requires
        told_val(of, w, at, b),
    ensures
        ({
            let a = kept(b);
            let kind = if of.kind is Str {
                Kind::Str
            } else {
                Kind::Text
            };
            &&& can_hold(column(kind, false), a.v)
            &&& one(a.v) == a.v
            &&& typed(a)
            &&& !(a.ty is Bool)
        }),
        !(b.ty is Bool),
{
    lemma_side(of, w, at, b);
    lemma_text_side(of, w, at, b);
    lemma_no_list(of, w, at, b);
    let a = kept(b);
    if !(a.v is Missing) {
        assert(listed(b.v)[0] == b.v);
        assert(crate::spl::meaning::is_of(of.kind, listed(b.v)[0]));
        assert(listed(a.v) =~= seq![a.v]);
    }
}

} // verus!

/// One value where a condition holds, and another elsewhere.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, holds: bool, v: Value, u: Value| #[trigger] one_case(w, when, then, at, holds, v)
            && #[trigger] worth(w, other, at, u) ==> worth(w, r, at, if holds { v } else { u }),
)]
pub(super) fn one_or(when: Predicate, then: Term, other: Term) -> Term {
    let cases = vec![(when, then)];
    proof_decl! { let ghost given = cases@; }
    let r = Term::choose(cases, Some(other));
    proof! {
        assert forall|w: World, at: Scope, holds: bool, v: Value, u: Value| #[trigger] one_case(w, when, then, at, holds, v)
            && #[trigger] worth(w, other, at, u) implies worth(w, r, at, if holds { v } else { u }) by {
            let own = if holds { v } else { u };
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, own) by {
                let ps = x->Choose_0;
                let last = x->Choose_1;
                assert(given[0] == (when, then));
                assert(says(when.formal(), ps[0].0) && says_term(then.formal(), ps[0].1));
                assert(tells(w, ps[0].0, at, holds));
                assert(gives(w, ps[0].1, at, v));
                assert(gives(w, *last->Some_0, at, u));
                lemma_choose_gives(w, ps, last, at, if holds { 0 } else { 1 }, seq![holds], own);
            }
        }
    }
    r
}

/// The text of a value, or the value itself where it is one value; of several there is none.
#[verus_spec(r =>
    ensures
        plainly(of.term.formal()) ==> plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) ==> worth(w, r, at, text_alone(*of, a)),
)]
pub(super) fn alone(of: &Val) -> Term {
    let own = of.plain();
    proof_decl! { let ghost bare = own; }
    let r = if of.list {
        as_a(own, crate::words::Kind::Str, None)
    } else {
        own
    };
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) implies worth(w, r, at, text_alone(*of, a)) by {
            lemma_side(*of, w, at, a);
            assert(worth(w, of.term, at, a.v));
            assert(worth(w, bare, at, side(a)));
            lemma_text_side(*of, w, at, a);
            assert(as_kind(side(a), crate::words::Kind::Str, None) == text_of(a));
        }
    }
    r
}

verus! {

/// What [`alone`] gives.
pub(super) open spec fn text_alone(of: Val, a: Meant) -> Value {
    if of.list {
        text_of(a)
    } else {
        side(a)
    }
}

/// It is one value or none, whose text is the value's.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_alone(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        is_flat(text_alone(of, a)),
        text_given(a) == as_text(text_alone(of, a)),
{
    lemma_side(of, w, at, a);
    lemma_text_side(of, w, at, a);
    lemma_no_list(of, w, at, a);
}

} // verus!

/// Before the first call.
#[verus_spec(r =>
    ensures
        r.base == of,
        !r.made,
        fit(r),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(of, w, at, a) ==> layered(r, w, at, a),
)]
fn first_layer(of: Val) -> Layers {
    let text = alone(&of);
    let r = Layers {
        base: of,
        text,
        made: false,
        changed: None,
    };
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(of, w, at, a) implies layered(r, w, at, a) by {
            assert(layer_at(r, w, at, a, a, false));
        }
    }
    r
}

/// Whether a text is an empty one.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *text, at, u) && is_flat(u) && plainly(text.formal())
            ==> true_when(w, r, at, as_text(u) == Some(Seq::<char>::empty())),
)]
pub(super) fn is_empty_text(text: &Term) -> Predicate {
    let own = Val {
        term: text.again(),
        kind: Kind::Text,
        list: false,
        types: Types::field_only(),
        check: Check::Field,
        whole: false,
        whole_of: None,
    };
    let none = a_text("");
    let r = weighed(Sign::Eq, &own, &none);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *text, at, u) && is_flat(u) && plainly(text.formal())
            implies true_when(w, r, at, as_text(u) == Some(Seq::<char>::empty())) by {
            let a = Meant { v: u, ty: Ty::Field };
            let e = Meant { v: Value::Str(""@), ty: Ty::Str };
            if !(u is Missing) {
                assert(listed(u) =~= seq![u]);
            }
            assert(told_val(own, w, at, a));
            assert(told_val(none, w, at, e));
            assert(told_both(own, none, w, at, a, e));
            if is_one(a) {
                lemma_same_text(own, w, at, a, ""@);
            }
            assert(compare_holds(Sign::Eq, a, e) == (as_text(u) == Some(Seq::<char>::empty())));
        }
    }
    r
}

/// A text, but for an empty one, which stays.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, u: Value, v: Value| #[trigger] two_worth(w, *text, then, at, u, v) && is_flat(u)
            && plainly(text.formal()) ==> worth(w, r, at, if as_text(u) == Some(Seq::<char>::empty()) { Value::Str(Seq::empty()) } else { v }),
)]
fn but_empty(text: &Term, then: Term) -> Term {
    let empty = is_empty_text(text);
    let nothing = told_text("");
    let r = one_or(empty, nothing, then);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        assert forall|w: World, at: Scope, u: Value, v: Value| #[trigger] two_worth(w, *text, then, at, u, v) && is_flat(u)
            && plainly(text.formal()) implies worth(w, r, at, if as_text(u) == Some(Seq::<char>::empty()) { Value::Str(Seq::empty()) } else { v }) by {
            assert(worth(w, *text, at, u));
            assert(one_case(w, empty, nothing, at, as_text(u) == Some(Seq::<char>::empty()), Value::Str(""@)));
            assert(worth(w, then, at, v));
        }
    }
    r
}

/// The text of a call more.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *text, at, u) && is_flat(u) && plainly(text.formal())
            ==> worth(w, r, at, now_text(u, pattern@, core@, guarded)),
)]
fn next_text(text: &Term, pattern: &str, core: &str, guarded: bool) -> Term {
    let given = text.again();
    proof_decl! { let ghost own = given; }
    let then = swap(given, pattern, core);
    proof_decl! { let ghost swapped = then; }
    let r = if guarded { but_empty(text, then) } else { then };
    proof! {
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *text, at, u) && is_flat(u) && plainly(text.formal())
            implies worth(w, r, at, now_text(u, pattern@, core@, guarded)) by {
            assert(worth(w, own, at, u));
            assert(two_worth(w, *text, swapped, at, u, swapped_in(u, pattern@, core@)));
        }
    }
    r
}

/// Whether a call has matched anything, or one before it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value, c: bool| #[trigger] worth(w, *text, at, u) && is_flat(u)
            && #[trigger] was_changed(w, before, at, c)
            ==> true_when(w, r, at, c || is_hit(u, pattern@)),
)]
fn next_changed(text: &Term, pattern: &str, before: Option<Predicate>) -> Predicate {
    let given = text.again();
    proof_decl! { let ghost own = given; }
    let now = hit(given, pattern);
    proof_decl! { let ghost found = now; }
    let r = match before {
        Some(p) => either(p, now),
        None => now,
    };
    proof! {
        assert forall|w: World, at: Scope, u: Value, c: bool| #[trigger] worth(w, *text, at, u) && is_flat(u)
            && #[trigger] was_changed(w, before, at, c)
            implies true_when(w, r, at, c || is_hit(u, pattern@)) by {
            assert(worth(w, own, at, u));
            if let Some(p) = before {
                assert(two_hold(w, p, found, at, c, is_hit(u, pattern@)));
            }
        }
    }
    r
}

verus! {

/// Whether anything was matched before, as a condition says it; none says that nothing was.
spec fn was_changed(w: World, of: Option<Predicate>, at: Scope, c: bool) -> bool {
    match of {
        Some(p) => true_when(w, p, at, c),
        None => !c,
    }
}

} // verus!

/// A call more.
#[verus_spec(r =>
    requires
        fit(of),
        puts(pattern@, new@, core@, guarded),
    ensures
        fit(r),
        r.made,
        r.base == of.base,
        forall|w: World, at: Scope, a: Meant| #[trigger] layered(of, w, at, a) && is_held(a, pattern@, new@)
            ==> replaced(a, pattern@, new@) is Some && layered(r, w, at, replaced(a, pattern@, new@)->0),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract names the replacement")
)]
fn next_layer(of: Layers, pattern: &str, new: &str, core: &str, guarded: bool) -> Layers {
    let text = next_text(&of.text, pattern, core, guarded);
    let changed = if matches!(of.base.kind, Kind::Str) {
        None
    } else {
        Some(next_changed(&of.text, pattern, of.changed))
    };
    let r = Layers {
        base: of.base,
        text,
        made: true,
        changed,
    };
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] layered(of, w, at, a) && is_held(a, pattern@, new@)
            implies replaced(a, pattern@, new@) is Some && layered(r, w, at, replaced(a, pattern@, new@)->0) by {
            let (b, c) = choose|b: Meant, c: bool| #[trigger] layer_at(of, w, at, b, a, c);
            let u = text_is(of, a);
            lemma_flat(of, w, at, b, a, c);
            assert(worth(w, of.text, at, u));
            if of.changed is Some || !of.made {
                assert(was_changed(w, of.changed, at, c));
            }
            lemma_next_text(of, r, w, at, b, a, c, pattern@, new@, core@, guarded);
        }
    }
    r
}

/// The text that some calls make where one has matched anything, else the value within; of
/// several values there is no text, and none is given.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, c: bool, t: Value, v: Value| #[trigger] one_case(w, changed, text, at, c, t)
            && #[trigger] worth(w, own, at, v) ==> worth(w, r, at, if c { t } else if list && !there(t) { Value::Missing } else { v }),
)]
fn either_text(changed: Predicate, text: Term, own: Term, list: bool) -> Term {
    proof_decl! { let ghost bare = own; }
    let again = text.again();
    proof_decl! { let ghost same = again; }
    let given = is_there(again, true);
    let within = if list { only_where(given, own) } else { own };
    proof_decl! { let ghost other = within; }
    let r = one_or(changed, text, within);
    proof! {
        assert forall|w: World, at: Scope, c: bool, t: Value, v: Value| #[trigger] one_case(w, changed, text, at, c, t)
            && #[trigger] worth(w, own, at, v) implies worth(w, r, at, if c { t } else if list && !there(t) { Value::Missing } else { v }) by {
            assert(worth(w, text, at, t));
            assert(worth(w, same, at, t));
            if list {
                assert(one_case(w, given, bare, at, there(t), v));
            }
            assert(worth(w, other, at, if list && !there(t) { Value::Missing } else { v }));
        }
    }
    r
}

/// What some calls give: the text that they make where one has matched anything, else the
/// value within, as it is.
#[verus_spec(r =>
    requires
        fit(of),
        of.made,
    ensures
        r.kind == (if of.base.kind is Str { Kind::Str } else { Kind::Text }),
        !r.list,
        r.check is Str,
        forall|w: World, at: Scope, a: Meant| #[trigger] layered(of, w, at, a) ==> told_val(r, w, at, a) && !(a.ty is Bool),
)]
fn settle(of: Layers) -> Val {
    let types = of.base.types.or(Types::of(Kind::Str));
    let own = of.base.plain();
    proof_decl! { let ghost bare = own; }
    let (term, kind) = match of.changed {
        Some(changed) if !matches!(of.base.kind, Kind::Str) => {
            (either_text(changed, of.text, own, of.base.list), Kind::Text)
        }
        _ => (of.text, Kind::Str),
    };
    let r = Val {
        term,
        kind,
        list: false,
        types,
        check: Check::Str,
        whole: false,
        whole_of: None,
    };
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] layered(of, w, at, a) implies told_val(r, w, at, a) && !(a.ty is Bool) by {
            let (b, c) = choose|b: Meant, c: bool| #[trigger] layer_at(of, w, at, b, a, c);
            lemma_layer_holds(of, w, at, b, a, c);
            lemma_settled(of, w, at, b, a, c);
            assert(worth(w, of.base.term, at, b.v));
            assert(worth(w, bare, at, side(b)));
            if let Some(changed) = of.changed {
                assert(one_case(w, changed, of.text, at, c, text_of(a)));
            }
            assert(worth(w, r.term, at, a.v));
        }
    }
    r
}

verus! {

/// What is given is one of the two.
#[verifier::spinoff_prover]
proof fn lemma_settled(of: Layers, w: World, at: Scope, b: Meant, a: Meant, c: bool)
    requires
        layer_at(of, w, at, b, a, c),
        of.made,
    ensures
        super::as_tested(of.base.kind, b.v) == side(b),
        c || of.base.kind is Str ==> a.v == text_of(a),
        !c && !of.base.list ==> a.v == side(b),
        !c && of.base.list ==> a.v == if text_of(a) is Missing {
            Value::Missing
        } else {
            side(b)
        },
        super::has(of.base.types, a.ty) || a.ty is Str || a.v is Missing,
{
    lemma_side(of.base, w, at, b);
    lemma_text_side(of.base, w, at, b);
    lemma_no_list(of.base, w, at, b);
    if !(b.v is Missing) && !(b.v is List) {
        assert(listed(b.v)[0] == b.v);
        assert(crate::spl::meaning::is_of(of.base.kind, listed(b.v)[0]));
    }
}

} // verus!

/// Whether every match of a pattern has a character, by what is written.
#[verus_spec(r =>
    ensures
        r ==> takes_one(pattern@),
)]
fn is_never_empty(pattern: &str) -> bool {
    let of = characters(pattern);
    if of.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            of@ == pattern@,
            forall|k: int| 0 <= k < i ==> !may_take_none(#[trigger] of@[k]),
            forall|k: int| 0 < k < i ==> !(of@[k - 1] == '\\' && ((#[trigger] of@[k]) == 'z' || of@[k] == 'Z')),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let c = of[i];
        if c == '*' || c == '?' || c == '|' || c == '^' || c == '$' || c == '{' || c == '(' {
            return false;
        }
        if i > 0 && of[i - 1] == '\\' && (c == 'z' || c == 'Z') {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the module finds the matches that Splunk does. Splunk cuts the text after each
/// match and starts again on the rest ([`goes_on`]). Where nothing is put, what is matched
/// after a match of nothing only differs with a choice (`|b`).
// unproved(no-promise): nothing is claimed of it, so what follows holds for either answer.
#[verus_verify(external_body)]
#[verus_spec]
fn finds_the_same(pattern: &str, new: &str) -> bool {
    let anew = [
        "(?<=", "(?<!", "\\b", "\\B", "\\A", "\\G", "\\K", "*?", "??", "}?", "(?!$", "(|", "(?:|",
        "||",
    ];
    let ahead = pattern.contains("(?=") || pattern.contains("(?!");
    if pattern.starts_with('|')
        || anew.iter().any(|part| pattern.contains(part))
        || (ahead && pattern.contains('|'))
    {
        return !ahead && goes_on(pattern, new);
    }
    // The usual trim: at the start of a text both take the same white space.
    let trims = pattern == r"^\s*|\s*$" || pattern == r"(^\s*)|(\s*$)";
    (new.is_empty() && (trims || !pattern.contains('|'))) || goes_on(pattern, new)
}

/// What the module puts for each match, and whether an empty text has to be kept apart; none
/// for a pattern that it does not read as Splunk does.
#[verus_spec(r =>
    ensures
        r matches Some((core, guarded)) ==> puts(pattern@, new@, core@, guarded),
)]
fn core_of(pattern: &str, new: &str) -> Option<(String, bool)> {
    if !finds_the_same(pattern, new) {
        return None;
    }
    let groups = pattern_groups(Dialect::Pcre, pattern, "", Case::Exact, Asks::Groups)?;
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
    }
    let guarded = !(new.is_empty() || is_never_empty(pattern));
    Some((template_of(new, groups), guarded))
}

/// The value, the pattern and the replacement of a call of `replace` that writes the two.
#[verus_spec(r =>
    ensures
        r matches Some((x, p, q)) ==> is_written(*of, *x, p@, q@),
        r is None ==> !(of.says matches Says::Call(name, args) && is_replace(name@, args@)),
)]
fn written_replace(of: &Expr) -> Option<(&Expr, &str, &str)> {
    let Says::Call(name, args) = &of.says else {
        return None;
    };
    if name.as_str() != "replace" || args.len() != 3 {
        return None;
    }
    let Says::Text(pattern) = &args[1].says else {
        return None;
    };
    let Says::Text(new) = &args[2].says else {
        return None;
    };
    Some((&args[0], pattern.as_str(), new.as_str()))
}

verus! {

/// What a call makes of the layers of its value.
#[verifier::spinoff_prover]
proof fn lemma_layer_said(
    me: Lowering,
    table: Table,
    of: Expr,
    x: Expr,
    p: Text,
    q: Text,
    had: Layers,
    r: Layers,
)
    requires
        is_written(of, x, p, q),
        layers_said(me, table, x, had),
        r.made,
        r.base == had.base,
        forall|w: World, at: Scope, a: Meant| #[trigger]
            layered(had, w, at, a) && is_held(a, p, q) ==> replaced(a, p, q) is Some && layered(
                r,
                w,
                at,
                replaced(a, p, q)->0,
            ),
    ensures
        layers_said(me, table, of, r),
{
    hide(replaced);
    hide(read_anew);
    hide(layer_at);
    hide(beyond_ascii_case);
    hide(case_held);
    hide(reads_back);
    let cols = table.layout(me.elements());
    let args = match of.says {
        Says::Call(_, args) => args@,
        _ => arbitrary(),
    };
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "replace"@, args, 0);
        lemma_only_replace(args);
        lemma_replace_known(cols, of, args);
        lemma_replace_checked(of, args);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies layered(
            r,
            w,
            at,
            told_made(on, of),
        ) by {
            let a = told_made(on, x);
            lemma_reach_part(on, of, 0);
            lemma_reach_text(on, of);
            lemma_reach_back(on, of, 0);
            assert(layered(had, w, at, a));
            let (b, c) = choose|b: Meant, c: bool| #[trigger] layer_at(had, w, at, b, a, c);
            lemma_layer_single(had, w, at, b, a, c);
            if let Some(s) = text_given(a) {
                lemma_case_of_text(a, args[1], p, s);
            }
            assert(is_held(a, p, q));
            let made = replaced(a, p, q)->0;
            assert(layered(r, w, at, made));
            let (b, c) = choose|b: Meant, c: bool| #[trigger] layer_at(r, w, at, b, made, c);
            lemma_layer_holds(r, w, at, b, made, c);
            lemma_replace_made(on, of, args, p, q);
        }
    }
}

/// What layers hold is one value, or a list of several.
proof fn lemma_layer_single(of: Layers, w: World, at: Scope, b: Meant, a: Meant, c: bool)
    requires
        layer_at(of, w, at, b, a, c),
    ensures
        one(a.v) == a.v,
{
    if of.made {
        lemma_layer_holds(of, w, at, b, a, c);
    }
}

/// The calls of `replace` that are proved are those that [`is_replace`] names.
#[verifier::spinoff_prover]
proof fn lemma_only_replace(args: Seq<Expr>)
    requires
        is_proved_call("replace"@, args),
        args.len() == 3,
    ensures
        is_replace("replace"@, args),
{
    hide(is_replace);
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "match" "cidrmatch" "if" "case" "validate"
        "coalesce" "ifnull" "nullif" "null" "true" "false" "len" "length" "lower" "ltrim" "md5"
        "rtrim" "sha1" "sha256" "sha512" "substr" "tostring" "trim" "upper" "replace"];
}

/// Before the first call.
proof fn lemma_first_said(me: Lowering, table: Table, of: Expr, v: Val, r: Layers)
    requires
        value_said(me, table, of, v),
        r.base == v,
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(v, w, at, a) ==> layered(r, w, at, a),
    ensures
        layers_said(me, table, of, r),
{
}

/// What stands where the search writes it is worth the same.
proof fn lemma_dressed_said(me: Lowering, table: Table, of: Expr, bare: Layers, r: Layers)
    requires
        layers_said(me, table, of, bare),
        r == (Layers { text: r.text, ..bare }),
        plainly(bare.text.formal()) ==> plainly(r.text.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, bare.text, at, v) ==> worth(w, r.text, at, v),
    ensures
        layers_said(me, table, of, r),
{
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies layered(
            r,
            w,
            at,
            told_made(on, of),
        ) by {
            let a = told_made(on, of);
            assert(layered(bare, w, at, a));
            let (b, c) = choose|b: Meant, c: bool| #[trigger] layer_at(bare, w, at, b, a, c);
            assert(layer_at(r, w, at, b, a, c));
        }
    }
}

/// What the calls give is what the meaning says of the outermost.
#[verifier::spinoff_prover]
proof fn lemma_replace_said(
    me: Lowering,
    table: Table,
    of: Expr,
    x: Expr,
    p: Text,
    q: Text,
    all: Layers,
    r: Val,
)
    requires
        is_written(of, x, p, q),
        layers_said(me, table, of, all),
        r.kind == (if all.base.kind is Str {
            Kind::Str
        } else {
            Kind::Text
        }),
        !r.list,
        r.check is Str,
        forall|w: World, at: Scope, a: Meant| #[trigger]
            layered(all, w, at, a) ==> told_val(r, w, at, a) && !(a.ty is Bool),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    let cols = table.layout(me.elements());
    let args = match of.says {
        Says::Call(_, args) => args@,
        _ => arbitrary(),
    };
    if told_covered(cols, of) {
        lemma_replace_known(cols, of, args);
        lemma_replace_checked(of, args);
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// The layers of a call.
    #[verus_spec(r =>
        requires
            is_written(*of, *x, pattern@, new@),
            puts(pattern@, new@, core@, guarded),
        ensures
            final(self).stays_but_aside(*old(self)),
            fit(r),
            r.made || !cut_free(*final(self), *old(self)),
            cut_free(*final(self), *old(self)) ==> layers_said(*old(self), *table, *of, r),
        decreases *of, 0int,
    )]
    fn layer_call(
        &mut self,
        of: &Expr,
        x: &Expr,
        (pattern, new): (&str, &str),
        (core, guarded): (&str, bool),
        table: &Table,
    ) -> Layers {
        proof! { lemma_argument_smaller(*of, 0); }
        let had = self.layers(x, table);
        // A text that is kept apart where it is empty is written twice.
        if is_too_large_a_choice(had.text.draft()) {
            proof_decl! { let ghost before = *self; }
            self.session.too_large(of.at.span);
            proof! {
                self.lemma_aside_large(before);
                self.lemma_aside_trans(before, *old(self));
                before.lemma_aside_cuts(*old(self));
            }
            return first_layer(self.unknown(of, table));
        }
        proof_decl! { let ghost within = had; }
        let r = next_layer(had, pattern, new, core, guarded);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_layer_said(*old(self), *table, *of, *x, pattern@, new@, within, r);
            }
        }
        r
    }

    /// The layers of any expression: none but itself for one that is no call of `replace`.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            fit(r),
            cut_free(*final(self), *old(self)) ==> layers_said(*old(self), *table, *of, r),
        decreases *of, 5int,
    )]
    fn layers(&mut self, of: &Expr, table: &Table) -> Layers {
        #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
        if let Some((x, pattern, new)) = written_replace(of) {
            if let Some((core, guarded)) = core_of(pattern, new) {
                let made = self.layer_call(of, x, (pattern, new), (&core, guarded), table);
                proof_decl! { let ghost bare = made; }
                let r = Layers {
                    base: made.base,
                    text: made.text.at(of.outer.span, &of.outer.via),
                    made: made.made,
                    changed: made.changed,
                };
                proof! {
                    assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, bare.text, at, v)
                        implies worth(w, r.text, at, v) by {
                        lemma_dressed_worth(w, r.text, bare.text, at, v);
                    }
                    if cut_free(*self, *old(self)) {
                        lemma_dressed_said(*old(self), *table, *of, bare, r);
                    }
                }
                return r;
            }
        }
        let value = self.value(of, table);
        proof_decl! { let ghost own = value; }
        let r = first_layer(value);
        proof! {
            if cut_free(*self, *old(self)) {
                lemma_first_said(*old(self), *table, *of, own, r);
            }
        }
        r
    }

    /// `replace(x, pattern, new)`; none where the pattern is not written, or is not found by
    /// the module as Splunk finds it.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(name, _) && name@ == "replace"@,
        ensures
            final(self).stays_but_aside(*old(self)),
            r matches Some(r) ==> cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
            r is None && cut_free(*final(self), *old(self)) ==> forall|r: Made| #[trigger] made_said(*old(self), *table, *of, r),
        decreases *of, 1int,
    )]
    pub(super) fn replace_call(&mut self, of: &Expr, table: &Table) -> Option<Val> {
        proof_decl! { let ghost start = *self; }
        proof! { old(self).lemma_aside_self(); }
        let written = written_replace(of);
        proof! {
            if written is None {
                lemma_not_written(start, *table, *of);
            }
        }
        let (x, pattern, new) = written?;
        let Some((core, guarded)) = core_of(pattern, new) else {
            self.guess(of.at.span);
            return None;
        };
        let all = self.layer_call(of, x, (pattern, new), (&core, guarded), table);
        if !all.made {
            // It was too large, and is a box.
            return Some(all.base);
        }
        proof_decl! { let ghost (made, after) = (all, *self); }
        let r = settle(all);
        proof! {
            if cut_free(after, start) {
                lemma_replace_said(start, *table, *of, *x, pattern@, new@, made, r);
            }
        }
        Some(self.if_not_too_large(of, r, table))
    }
}

verus! {

/// Nothing is said of a call that does not write its pattern and its replacement.
#[verifier::spinoff_prover]
proof fn lemma_not_written(me: Lowering, table: Table, of: Expr)
    requires
        of.says matches Says::Call(name, args) && name@ == "replace"@ && !is_replace(name@, args@),
    ensures
        forall|r: Made| #[trigger] made_said(me, table, of, r),
{
    hide(is_replace);
    letters!["isnull" "isnotnull" "isnum" "isstr" "like" "match" "cidrmatch" "if" "case" "validate"
        "coalesce" "ifnull" "nullif" "null" "true" "false" "len" "length" "lower" "ltrim" "md5"
        "rtrim" "sha1" "sha256" "sha512" "substr" "tostring" "trim" "upper" "replace"];
    lemma_uncovered(me, table, of);
}

} // verus!
