//! The `capture` that `parse` writes for a column, read as the meaning's.

#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::{Env, Scope, taken};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::{Case, Dialect, NoMatch, Word as _};
use vstd::prelude::*;

use crate::called::{lemma_called, lemma_calls, lemma_option};
use crate::form::{Term, Value as _};
use crate::made::{
    Reads as _, call_json, dressed, each, lemma_dressed_term, put_in, says_term, terms_say,
};
use crate::told::plans::ground;
use crate::told::worth;
use super::super::calls::{comes, lemma_comes};
use super::super::lists::lemma_capture_core;
use super::super::meaning::{self, Asked, case_of, core};
use super::super::place::Lower;
use super::Making;
use super::flows::{carries, hunted, hunting, lemma_asked, names, names_of};
use super::meaning::on;
use super::rows_told::capture_of;

verus! {

/// A text has no more characters than an `i64` counts: its bytes are a slice of the
/// machine's memory.
pub(super) fn lemma_short(of: &String)
    ensures
        of@.len() <= i64::MAX,
{
    let bytes = of.as_str().as_bytes();
    vstd::layout::layout_for_val_is_valid::<[u8]>(Tracked(bytes));
    proof {
        broadcast use {
            vstd::layout::layout_of_slices,
            vstd::layout::layout_of_primitives,
        };

        lemma_encoded_long(of@);
    }
}

/// Each character takes a byte or more.
proof fn lemma_encoded_long(of: Seq<char>)
    ensures
        vstd::utf8::encode_utf8(of).len() >= of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_encoded_long(of.drop_first());
    }
}

/// A `capture` with the options that `parse` writes is read as it.
proof fn lemma_capture_read(
    made: Seq<formal::Json>,
    args: formal::Json,
    pattern: Text,
    case: formal::Json,
    group: int,
    r: formal::Json,
    x: means::Term,
)
    requires
        made.len() == 5,
        made[0] == call_json("capture"@, args),
        put_in(made[0], "pattern"@, formal::Json::Str(pattern), made[1]),
        put_in(made[1], "dialect"@, formal::Json::Str("java"@), made[2]),
        put_in(made[2], "case"@, case, made[3]),
        put_in(made[3], "group"@, formal::Json::Int(group), made[4]),
        r == made[4],
        group >= 0,
        says_term(r, x),
    ensures
        x matches means::Term::Call(f, xs, false) && terms_say(args, xs) && form::option::<Case>(
            case,
        ) is Some && f == (means::Function::Capture {
            pattern,
            flags: Seq::empty(),
            dialect: means::Choice::Set(Dialect::Java),
            case: form::option::<Case>(case)->0,
            group: Some(means::CaptureGroup::Number(group as nat)),
            no_match: means::Choice::Set(NoMatch::Missing),
            all: means::Choice::Set(false),
            max: None,
        }),
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("pattern");
    reveal_strlit("dialect");
    reveal_strlit("flags");
    reveal_strlit("case");
    reveal_strlit("group");
    reveal_strlit("all");
    reveal_strlit("no_match");
    reveal_strlit("max");
    reveal_strlit("java");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    lemma_calls("capture"@, args);
    lemma_option(made[0], "capture"@, args, "pattern"@, formal::Json::Str(pattern), made[1]);
    lemma_option(made[1], "capture"@, args, "dialect"@, formal::Json::Str("java"@), made[2]);
    lemma_option(made[2], "capture"@, args, "case"@, case, made[3]);
    lemma_option(made[3], "capture"@, args, "group"@, formal::Json::Int(group), made[4]);
    let deep = lemma_called(r, "capture"@, args, x);
    reveal(form::function_form);
    reveal(form::capture_form);
    Dialect::Java.lemma_reads();
    assert(get(r, "flags"@) is None);
    assert(get(r, "no_match"@) is None);
    assert(get(r, "all"@) is None);
    assert(get(r, "max"@) is None);
}

/// What is written for a column is the capture of the text that it is given.
pub(super) proof fn lemma_captured(
    me: Making<'_, '_>,
    lower: Lower<'_, '_>,
    r: Term,
    text: Term,
    given: Seq<Term>,
    made: Seq<formal::Json>,
    pattern: Text,
    case: formal::Json,
    group: nat,
)
    requires
        given == seq![text],
        made.len() == 5,
        made[0] == call_json("capture"@, each(given)),
        put_in(made[0], "pattern"@, formal::Json::Str(pattern), made[1]),
        put_in(made[1], "dialect"@, formal::Json::Str("java"@), made[2]),
        put_in(made[2], "case"@, case, made[3]),
        put_in(made[3], "group"@, formal::Json::Int(group as int), made[4]),
        dressed(r.formal(), made[4]),
        names(*lower.s) == names_of(me),
        lower.query@ == hunting(me).query,
        lower.language@ == "powerquery"@,
        lower.found@.len() == 0,
        forall|q: Asked, w: World, here: Scope, c: means::Choice<Case>|
            #![trigger lower.fits(q, w, here), taken(w.env, c)]
            lower.fits(q, w, here) && form::option::<Case>(case) == Some(c) ==> taken(w.env, c)
                == meaning::case_of(q, false),
    ensures
        forall|w: World, here: Scope, v: Value, same: Term|
            carries(w, names_of(me)) && same.formal() == text.formal() && #[trigger] worth(
                w,
                same,
                here,
                v,
            ) ==> worth(w, r, here, capture_of(w, hunting(me), pattern, group, v)),
{
    assert forall|w: World, here: Scope, v: Value, same: Term|
        carries(w, names_of(me)) && same.formal() == text.formal() && #[trigger] worth(
            w,
            same,
            here,
            v,
        ) implies worth(w, r, here, capture_of(w, hunting(me), pattern, group, v)) by {
        let s = hunted(ground(w), hunting(me));
        let bare = Scope { elements: Map::empty(), ..here };
        lemma_asked(lower, hunting(me), w, bare, Seq::empty());
        let q = on(s, bare.row, Seq::empty());
        let cased = case_of(on(s, Seq::empty(), Seq::empty()), false);
        assert(case_of(q, false) == cased);
        let g = means::Function::Capture {
            pattern,
            flags: Seq::empty(),
            dialect: means::Choice::Set(Dialect::Java),
            case: means::Choice::Set(cased),
            group: Some(means::CaptureGroup::Number(group)),
            no_match: means::Choice::Set(NoMatch::Missing),
            all: means::Choice::Set(false),
            max: None,
        };
        let values = seq![v];
        let u = core(w.env, g, values);
        assert(u == capture_of(w, hunting(me), pattern, group, v));
        assert(worth(w, given[0], here, values[0]));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
        x matches means::Term::Call(f, xs, false) && terms_say(each(given), xs) && comes(
            w.env,
            f,
            values,
            u,
        )) by {
            lemma_dressed_term(r.formal(), made[4], x);
            lemma_capture_read(made, each(given), pattern, case, group as int, made[4], x);
            let c = form::option::<Case>(case)->0;
            assert(lower.fits(q, w, bare));
            assert(taken(w.env, c) == cased);
            lemma_capture_core(w.env, x->Call_0, g, values);
        }
        lemma_comes(w, r, given, here, values, u);
    }
}

} // verus!
