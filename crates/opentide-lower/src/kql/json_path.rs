//! What stands at a path of a text of JSON, `extract_json(path, s)` (#5243).
//!
//! Verus: pending #5243
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::parses;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::arithmetic::{all_worth, constants_in, types_in};
use super::convert::converted;
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::path_said;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{json_held, next_step, path_steps, walked};
#[cfg(verus_keep_ghost)]
use super::meaning::texts::text_of;
#[cfg(verus_keep_ghost)]
use super::meaning::values::{asks, converted as value_converted, mapped};
#[cfg(verus_keep_ghost)]
use super::own::{constant_in, constant_text};
#[cfg(verus_keep_ghost)]
use super::rows::no_constant;
#[cfg(verus_keep_ghost)]
use super::texts::mapped_text;
#[cfg(verus_keep_ghost)]
use super::texts::reads::texts as texts_come;
use super::texts::{self, or_empty};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use super::worded::is_the_word;
#[cfg(verus_keep_ghost)]
use super::worded::{are_read, are_settled, fits_word, texts_said, the_text, word_value};
use super::wording::Worded;
#[cfg(verus_keep_ghost)]
use super::wording::Wording;
#[cfg(verus_keep_ghost)]
use super::wording::{is_text_of, lemma_written_text};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_wider_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::just;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, worth_any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Stop;

verus! {

/// The most steps of a path that are written out, [`super::DEEPEST`].
pub(in crate::kql) open spec fn deepest() -> nat {
    super::DEEPEST as nat
}

/// Whether a number in a text may be beyond the greatest double: it has an exponent, or there is
/// room for more than 308 digits.
pub(in crate::kql) open spec fn may_be_past_double(text: Text) -> bool {
    text.len() > 308 || exists|i: int|
        0 < i < text.len() && (#[trigger] text[i] == 'e' || text[i] == 'E') && '0' <= text[i - 1]
            <= '9'
}

/// Whether `parse_json` reads each text that Kusto does. It does not read one that gives a key
/// twice in a bag, or that has a number beyond the greatest double (#6159). Of a text that is not
/// read, only one that can have no such number is covered.
pub(in crate::kql) open spec fn parsed_alike(may: Comes) -> bool {
    forall|v: Value| #[trigger]
        may(Ok::<Value, Stop>(v)) ==> match read_json(text_of(v)) {
            Some(j) => parses(j),
            None => !may_be_past_double(text_of(v)),
        }
}

/// Whether a step of a path is a name of some characters, or a number of 64 bits.
pub(in crate::kql) open spec fn is_a_step(step: Value) -> bool {
    match step {
        Value::Str(name) => name.len() > 0 && !name.contains(']'),
        Value::Int(n) => fits(n),
        _ => false,
    }
}

/// Whether the code reads a path: one of plain names and numbers that is not too deep, with none
/// of the characters `*`, `?`, `@`, a space and `"`. Some that it reads Kusto refuses, such as
/// `$.a,b`: no rule has those.
pub(in crate::kql) open spec fn reads_path(path: Text) -> bool {
    &&& path.len() > 0 && path[0] == '$'
    &&& forall|i: int|
        0 <= i < path.len() ==> !(#[trigger] path[i] == '*' || path[i] == '?' || path[i] == '@'
            || path[i] == ' ' || path[i] == '"')
    &&& path_steps(path.drop_first()) matches Some(steps) && steps.len() <= deepest() && forall|
        i: int,
    |
        0 <= i < steps.len() ==> is_a_step(#[trigger] steps[i])
}

/// Whether a term is what stands at some steps of a text of JSON, as a text.
pub(in crate::kql) open spec fn is_at_path(
    rows: RowsSay,
    of: Term,
    steps: Seq<Value>,
    r: Term,
) -> bool {
    forall|q: Asked, w: World, at: Scope, s: Comes|
        #![trigger asks(q, w, at), worth_any(w, of, at, s)]
        q.rows == rows && asks(q, w, at) && texts_come(s) && parsed_alike(s) && worth_any(
            w,
            of,
            at,
            s,
        ) ==> worth_any(
            w,
            r,
            at,
            value_converted(q, walked(held_in(s), steps), Type::Dyn, Type::Str),
        )
}

/// What texts of JSON hold.
pub(in crate::kql) open spec fn held_in(s: Comes) -> Comes {
    mapped(s, |v: Value| json_held(text_of(v)))
}

/// `$.a` is a path that the code reads.
pub(in crate::kql) proof fn lemma_reads_a_name()
    ensures
        reads_path(seq!['$', '.', 'a']),
{
    let rest = seq!['.', 'a'];
    assert(seq!['$', '.', 'a'].drop_first() =~= rest);
    reveal_with_fuel(path_steps, 3);
    reveal_with_fuel(next_step, 4);
    assert(next_step(rest, 1) == 2);
    assert(rest.skip(2) =~= Seq::<char>::empty());
    assert(rest.subrange(1, 2) =~= seq!['a']);
    assert(path_steps(rest) == Some(seq![Value::Str(seq!['a'])] + Seq::<Value>::empty()));
}

} // verus!
/// `extract_json(path, of)`.
#[verus_spec(r =>
    requires
        plainly(what.0.formal()),
        plainly(of.0.formal()),
    ensures
        is_the_word(profile.says().rows, Wording::ExtractJson, seq![what, of], r),
)]
pub(super) fn at_a_path(profile: &Profile, what: (Term, Type), of: (Term, Type)) -> Worded {
    proof_decl! { let ghost whole = seq![what, of]; }
    let path = converted(profile, what.0, what.1, Type::Str);
    let text = converted(profile, of.0, of.1, Type::Str);
    proof! {
        lemma_written_text(what, path);
        assert(whole[0] == what && whole[1] == of);
    }
    proof_decl! { let ghost (asked, read) = (path, text); }
    match texts::extract_json(profile, &path, text) {
        Some(x) => {
            proof_decl! { let ghost found = x; }
            let r = or_empty(x);
            proof! { lemma_at_a_path(profile.says().rows, whole, asked, read, found, r); }
            Worded::Is(r)
        }
        None => Worded::Not,
    }
}

verus! {

/// What `at_a_path` makes is what stands at the path.
proof fn lemma_at_a_path(
    rows: RowsSay,
    all: Seq<(Term, Type)>,
    path: Term,
    text: Term,
    x: Term,
    r: Term,
)
    requires
        all.len() == 2,
        is_text_of(rows, all[1], text),
        plainly(r.formal()),
        no_constant(r.formal()),
        the_text(all[0].1, constant_in(all[0].0)) matches Some(s) ==> constant_text(path) == Some(
            s,
        ),
        constant_text(path) matches Some(p) && (reads_path(p) ==> is_at_path(
            rows,
            text,
            path_steps(p.drop_first())->0,
            x,
        )),
        forall|w: World, at: Scope, may: Comes| #[trigger]
            worth_any(w, x, at, may) ==> worth_any(w, r, at, mapped_text(may)),
    ensures
        is_the_word(rows, Wording::ExtractJson, all, Worded::Is(r)),
{
    let word = Wording::ExtractJson;
    let (types, consts) = (types_in(all), constants_in(all));
    assert(types[0] == all[0].1 && consts[0] == constant_in(all[0].0));
    assert forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, at, all, vs)]
        q.rows == rows && asks(q, w, at) && all_worth(w, at, all, vs) && fits_word(
            q,
            word,
            vs,
            types,
            consts,
        ) && are_settled(vs, consts) && are_read(all) implies worth_any(
        w,
        r,
        at,
        word_value(q, word, vs, types, consts),
    ) by {
        let said = texts_said(q, vs, types, consts);
        assert(worth_any(w, all[1].0, at, vs[1]));
        assert(worth_any(w, text, at, said[1]));
        let p = the_text(types[0], consts[0])->0;
        let steps = path_steps(p.drop_first())->0;
        let found = value_converted(q, walked(held_in(said[1]), steps), Type::Dyn, Type::Str);
        assert(worth_any(w, x, at, found));
        assert(worth_any(w, r, at, mapped_text(found)));
        lemma_said_of_nothing(q, said[1], steps);
        lemma_wider_worth_any(w, r, at, mapped_text(found), path_said(q, said[1], steps));
    }
}

/// `path_said` is what stands there, "" for nothing.
proof fn lemma_said_of_nothing(q: Asked, s: Comes, steps: Seq<Value>)
    ensures
        forall|f: Fate<Value>| #[trigger]
            mapped_text(value_converted(q, walked(held_in(s), steps), Type::Dyn, Type::Str))(f)
                ==> path_said(q, s, steps)(f),
{
    let found = value_converted(q, walked(held_in(s), steps), Type::Dyn, Type::Str);
    assert forall|h: spec_fn(Value) -> Value|
        (forall|v: Value| #[trigger] h(v) == json_held(text_of(v))) implies #[trigger] mapped(s, h)
        == held_in(s) by {
        assert(mapped(s, h) =~= held_in(s));
    }
    assert forall|f: Fate<Value>| #[trigger] mapped_text(found)(f) implies path_said(q, s, steps)(
        f,
    ) by {
        let g = choose|g: Fate<Value>| #[trigger]
            found(g) && match g {
                Ok(v) => just(
                    if v is Missing {
                        Value::Str(Seq::empty())
                    } else {
                        v
                    },
                )(f),
                Err(stop) => f == Err::<Value, Stop>(stop),
            };
        assert(found(g));
    }
}

} // verus!
