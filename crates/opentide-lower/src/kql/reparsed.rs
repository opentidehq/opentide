//! `parse_json(x)` of a text, of a `dynamic` and of `tostring(y)`, proved to be what KQL means by
//! it ([`meaning::calls::parsed`](super::meaning::calls), #5243).
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Kql;
#[cfg(verus_keep_ghost)]
use super::frame::{
    asked, covered, goes_on, is_converted, lemma_ready_at, means, ready, walks, walks_term,
};
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{all_values, is_parse_json, parsed, reparsed as read_again};
#[cfg(verus_keep_ghost)]
use super::meaning::tables::grouped::is_aggregate;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{asks, by_row, either, either_revived};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, constant, loose, own_function, type_of, written_here};
#[cfg(verus_keep_ghost)]
use super::own::constant_in;
#[cfg(verus_keep_ghost)]
use super::rows::{all_given, no_constant};
use super::rows::{computed, given};
#[cfg(verus_keep_ghost)]
use super::scalar::{Expressed, Row};
#[cfg(verus_keep_ghost)]
use super::stands::lemma_tostring_is_of_a_row;
#[cfg(verus_keep_ghost)]
use super::tree::Call;
use super::tree::{Argument, Expr, Says, Stands};
#[cfg(verus_keep_ghost)]
use super::types::Type;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_wider_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, worth_any};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;

verus! {

/// Whether the proof covers reading an expression as JSON: a text, or a `dynamic` that the query
/// does not write.
pub(in crate::kql) open spec fn is_read(q: Asked, a: Expr) -> bool {
    ||| type_of(q, a) == Type::Str
    ||| type_of(q, a) == Type::Dyn && constant(q, a) is None && !written_here(q, a)
}

/// Whether a call reads one value as JSON.
pub(in crate::kql) open spec fn reads_one(c: Call) -> bool {
    is_parse_json(c.name@) && c.args@.len() == 1
}

/// Whether the proof covers such a call.
pub(in crate::kql) open spec fn is_reading(q: Asked, c: Call) -> bool {
    reads_one(c) && (c.args@[0] matches Argument::Of(a) && is_read(q, a))
}

/// Whether an expression is `tostring(x)` of this x.
pub(in crate::kql) open spec fn is_text_of(a: Expr, x: Expr) -> bool {
    a.says matches Says::Call(c) && c.name@ == "tostring"@ && own_function(c) is None
        && c.args@.len() == 1 && c.args@[0] == Argument::Of(x)
}

/// What `parse_json(a)` may come to.
spec fn read_of(q: Asked, a: Expr) -> Comes {
    parsed(q, meaning::value(q, a), type_of(q, a), written_here(q, a))
}

/// Whether what was made is `parse_json(a)`.
spec fn is_json_of(q: Asked, w: World, at: Scope, a: Expr, r: (Term, Type)) -> bool {
    &&& r.1 == Type::Dyn
    &&& get(r.0.formal(), "row"@) is None
    &&& get(r.0.formal(), "const"@) is None
    &&& {
        ||| worth_any(w, r.0, at, read_of(q, a))
        ||| exists|x: Expr| #[trigger]
            is_text_of(a, x) && loose(type_of(q, x)) && worth_any(
                w,
                r.0,
                at,
                read_again(q, meaning::value(q, x)),
            )
    }
}

/// What the step that makes `parse_json(a)` promises of it.
pub(in crate::kql) closed spec fn walks_json(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    a: Expr,
    r: (Term, Type),
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && covered(q, a) && is_read(q, a) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> is_json_of(q, w, at, a, r)
        }
}

/// Whether a term is what reading another as JSON gives: by the row of `parse_json`, or for a
/// value that may be a text by the row of `parse_json(tostring(x))`.
pub(in crate::kql) open spec fn is_made_of(
    rows: crate::profile::RowsSay,
    of: Term,
    r: Term,
    again: bool,
) -> bool {
    &&& plainly(r.formal())
    &&& no_constant(r.formal())
    &&& forall|q: Asked, w: World, at: Scope, may: Comes|
        #![trigger asks(q, w, at), worth_any(w, of, at, may)]
        q.rows == rows && asks(q, w, at) && worth_any(w, of, at, may) ==> worth_any(
            w,
            r,
            at,
            if again {
                by_row(q, "conversion"@, "dynamic::reparsed"@, seq![may])
            } else {
                by_row(q, "function"@, "parse_json"@, seq![may])
            },
        )
}

/// What is covered of `tostring(x)` is so of x.
proof fn lemma_text_covered(q: Asked, a: Expr, x: Expr)
    requires
        is_text_of(a, x),
        covered(q, a),
    ensures
        covered(q, x),
{
    lemma_tostring_is_of_a_row();
    if let Says::Call(c) = a.says {
        assert(c.args@[0] is Of);
    }
}

/// `parse_json(tostring(x))` of an x that may be a text.
pub(in crate::kql) proof fn lemma_read_again(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    a: Expr,
    x: Expr,
    made: (Term, Type),
    r: Term,
)
    requires
        is_text_of(a, x),
        loose(made.1),
        walks_term(k, row0, after, row1, x, made),
        is_made_of(after.s.follows().says().rows, made.0, r, true),
    ensures
        walks_json(k, row0, after, row1, a, (r, Type::Dyn)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, a) && is_read(q, a) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> is_json_of(q, w, at, a, (r, Type::Dyn))) by {
        lemma_text_covered(q, a, x);
        if ready(q, w, k, after) {
            let v = meaning::value(q, x);
            assert(means(Expressed::Value(made.0, made.1), q, w, at, x));
            assert(worth_any(w, made.0, at, v));
            let by = by_row(q, "conversion"@, "dynamic::reparsed"@, seq![v]);
            assert(worth_any(w, r, at, by));
            lemma_wider_worth_any(w, r, at, by, read_again(q, v));
            assert(is_text_of(a, x));
        }
    }
}

/// `parse_json(a)` of any other, after a look at what `tostring` may be given.
pub(in crate::kql) proof fn lemma_read(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    after: Kql,
    row2: Row,
    a: Expr,
    made: (Term, Type),
    r: Term,
)
    requires
        k1 == k && row1 == row0 || exists|x: Expr, one: (Term, Type)|
            is_text_of(a, x) && #[trigger] walks_term(k, row0, k1, row1, x, one),
        walks_term(k1, row1, after, row2, a, made),
        made.1 == Type::Dyn ==> r == made.0,
        made.1 == Type::Str ==> is_made_of(after.s.follows().says().rows, made.0, r, false),
    ensures
        walks_json(k, row0, after, row2, a, (r, Type::Dyn)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, a) && is_read(q, a) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row2 == row0 && (ready(q, w, k, after) ==> is_json_of(q, w, at, a, (r, Type::Dyn))) by {
        if !(k1 == k && row1 == row0) {
            let (x, one) = choose|x: Expr, one: (Term, Type)|
                is_text_of(a, x) && #[trigger] walks_term(k, row0, k1, row1, x, one);
            lemma_text_covered(q, a, x);
        }
        assert(asked(k1, row1, q));
        if ready(q, w, k, after) {
            lemma_ready_at(q, w, k, k1, after);
            let v = meaning::value(q, a);
            assert(means(Expressed::Value(made.0, made.1), q, w, at, a));
            assert(worth_any(w, made.0, at, v));
            if made.1 == Type::Str {
                let by = by_row(q, "function"@, "parse_json"@, seq![v]);
                assert(worth_any(w, r, at, by));
                lemma_wider_worth_any(w, r, at, by, read_of(q, a));
            }
        }
    }
}

/// What these functions are called has no other meaning.
proof fn lemma_apart(name: Seq<char>)
    requires
        is_parse_json(name),
    ensures
        !meaning::calls::is_window(name),
        meaning::calls::conversion_target(name) is None,
        name != "abs"@ && name != "tostring"@,
{
    letters!["tostring" "toint" "tolong" "toreal" "todouble" "todecimal" "tobool" "toboolean"
        "todatetime" "totimespan" "totime" "toguid" "parse_json" "todynamic" "parsejson" "prev"
        "next" "row_number" "row_cumsum" "abs"];
}

/// Nor does a row alone say them.
pub(in crate::kql) proof fn lemma_json_is_no_row(name: Seq<char>)
    ensures
        is_parse_json(name) ==> !super::told_calls::is_a_row(name)
            && meaning::calls::conversion_target(name) is None,
{
    if is_parse_json(name) {
        lemma_apart(name);
        assert(super::calls::is_named(super::calls::Known::ParseJson, name));
    }
}

/// What KQL means by such a call.
proof fn lemma_means(q: Asked, of: Expr, c: Call, a: Expr)
    requires
        of.says matches Says::Call(one) && one == c,
        reads_one(c),
        c.args@[0] == Argument::Of(a),
        own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
    ensures
        type_of(q, of) == Type::Dyn,
        constant(q, of) is None,
        forall|f: Fate<Value>| #[trigger] read_of(q, a)(f) ==> meaning::value(q, of)(f),
        forall|x: Expr, f: Fate<Value>|
            #![trigger is_text_of(a, x), read_again(q, meaning::value(q, x))(f)]
            is_text_of(a, x) && loose(type_of(q, x)) && read_again(q, meaning::value(q, x))(f)
                ==> meaning::value(q, of)(f),
{
    lemma_apart(c.name@);
    assert(all_values(c.args@));
    assert(type_of(q, of) == meaning::call_type(q, of));
    assert(meaning::value(q, of) == meaning::plain(q, of));
    assert(meaning::plain(q, of) == meaning::call(q, of));
    assert(meaning::arguments(q, of)[0] == meaning::value(q, a));
    assert(meaning::argument_types(q, of)[0] == type_of(q, a));
    assert(meaning::writtens(q, c)[0] == written_here(q, a));
    assert(meaning::calls::builtin(
        q,
        c.name@,
        meaning::arguments(q, of),
        meaning::argument_types(q, of),
        meaning::constants(q, c),
        meaning::writtens(q, c),
        meaning::calls::typed_by(c.args@),
    ) == read_of(q, a));
    assert(meaning::calls::typed_by(c.args@) is None);
}

/// A call that reads one value as JSON comes to what KQL means by it.
pub(in crate::kql) proof fn lemma_a_reading(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    a: Expr,
    r: (Term, Type),
)
    requires
        row0.stands is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        reads_one(c),
        c.args@[0] == Argument::Of(a),
        forall|q: Asked| #[trigger]
            covered(q, of) && (q.group is None || !is_aggregate(c.name@)) ==> covered(q, a)
                && is_read(q, a) && own_function(c) is None,
        walks_json(k, row0, after, row1, a, r),
    ensures
        walks(k, row0, after, row1, of, Expressed::Value(r.0, r.1)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(
        Expressed::Value(r.0, r.1),
        q,
        w,
        at,
        of,
    )) by {
        if ready(q, w, k, after) {
            lemma_means(q, of, c, a);
            let all = meaning::value(q, of);
            if worth_any(w, r.0, at, read_of(q, a)) {
                lemma_wider_worth_any(w, r.0, at, read_of(q, a), all);
            } else {
                let x = choose|x: Expr| #[trigger]
                    is_text_of(a, x) && loose(type_of(q, x)) && worth_any(
                        w,
                        r.0,
                        at,
                        read_again(q, meaning::value(q, x)),
                    );
                lemma_wider_worth_any(w, r.0, at, read_again(q, meaning::value(q, x)), all);
            }
            assert(constant_in(r.0) is None);
        }
    }
}

} // verus!

/// What `tostring` is given, where an expression is one call of it with one value.
#[verus_spec(r =>
    ensures
        r matches Some(x) ==> is_text_of(*of, *x) && is_smaller_than(*x, *of),
)]
pub(super) fn written_as_text(of: &Expr) -> Option<&Expr> {
    let Says::Call(call) = &of.says else {
        return None;
    };
    if call.name.as_str() != "tostring" || call.args.len() != 1 {
        return None;
    }
    if !matches!(call.stands, Stands::Nothing) {
        return None;
    }
    match &call.args[0] {
        Argument::Of(inner) => {
            proof! {
                assert(is_smaller_than(call.args@[0], call.args@));
                assert(call.args@[0] == Argument::Of(*inner));
            }
            Some(inner)
        }
        _ => None,
    }
}

/// `parse_json(tostring(x))` of a value that may be a text.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        is_made_of(profile.says().rows, term, r, true),
)]
pub(super) fn again(profile: &Profile, term: Term) -> Term {
    one_by(profile, "conversion", "dynamic::reparsed", term)
}

/// `parse_json` of a text.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        is_made_of(profile.says().rows, term, r, false),
)]
pub(super) fn read(profile: &Profile, term: Term) -> Term {
    one_by(profile, "function", "parse_json", term)
}

/// What `extract_json` follows its path in: of a text that a module does not read nothing, or what
/// the engine is asked.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), worth_any(w, term, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, term, at, may)
                ==> worth_any(w, r, at, by_row(q, "conversion"@, "string::json"@, seq![may])),
)]
pub(super) fn opened(profile: &Profile, term: Term) -> Term {
    one_by(profile, "conversion", "string::json", term)
}

/// What a row that computes makes of one value.
#[verus_spec(r =>
    requires
        plainly(term.formal()),
    ensures
        plainly(r.formal()),
        no_constant(r.formal()),
        forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), worth_any(w, term, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, term, at, may)
                ==> worth_any(w, r, at, by_row(q, of@, name@, seq![may])),
)]
fn one_by(profile: &Profile, of: &str, name: &str, term: Term) -> Term {
    proof_decl! { let ghost was = term; }
    let one = vec![given(term)];
    proof_decl! { let ghost all = one@; }
    let r = computed(profile, of, name, one);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, may: Comes|
            #![trigger asks(q, w, at), worth_any(w, was, at, may)]
            q.rows == profile.says().rows && asks(q, w, at) && worth_any(w, was, at, may)
                implies worth_any(w, r, at, by_row(q, of@, name@, seq![may])) by {
            assert(all_given(w, at, all, seq![may]));
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::{again, read};
    use crate::form::Term;
    use crate::kql::profile;

    #[test]
    fn a_text_is_read_as_json_and_a_value_that_may_be_one_is_read_again() {
        let profile = profile().unwrap();
        let one = || Term::field("d", None);
        let (text, value) = (read(profile, one()), again(profile, one()));
        let (text, value) = (
            format!("{:?}", text.draft()),
            format!("{:?}", value.draft()),
        );
        assert!(text.contains("parse_json"), "{text}");
        assert!(value.contains("parse_json"), "{value}");
        assert_ne!(text, value);
    }
}
