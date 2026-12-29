//! What `trim` and `replace_regex` are to a module's `replace`: a pattern that
//! stands at one end of a text and takes the first match away, and every match of
//! a pattern replaced by a rewrite.
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::anchors::{
    has_quote_escape, lemma_anchored_end_plain, lemma_anchored_start_plain,
};
use opentide_semantics::function::{filled, rewritten};
use opentide_semantics::same_case::lemma_regex_flag;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::text::{Asks, Match, regex_matches};
use opentide_semantics::value::{Text, Value, one};
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

use super::reads::{lemma_comes_through, lemma_of_nothing, lemma_of_values, lemma_three};
use crate::kql::meaning::calls::{without_end, without_start};
use crate::kql::meaning::texts::text_of as meant;
use crate::kql::meaning::values::{bind, anything};
use crate::told::outcomes::drafts::lemma_wider_worth_any;
use crate::called::made_call;
use crate::form::Term;
use crate::told::outcomes::{Comes, called, drawn, in_order, just, nothing_own, of_each, worth_any};

verus! {

/// Whether each value that may come is a text or nothing.
pub(in crate::kql) open spec fn strs(may: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger]
        may(f) ==> (f matches Ok(v) ==> (one(v) is Str || one(v) is Missing))
}

/// Which matches of a pattern a `replace` asks for.
pub(in crate::kql) open spec fn asks_of(first: bool) -> Asks {
    if first {
        Asks::First
    } else {
        Asks::Groups
    }
}

/// What a `replace` of a pattern by a rewrite gives of a text: the text with its
/// first match, or every match, replaced; nothing where the pattern is not read,
/// and of nothing.
pub(in crate::kql) open spec fn replaced_by(
    s: Comes,
    case: Case,
    first: bool,
    pattern: Text,
    new: Text,
) -> Comes {
    bind(
        s,
        |v: Value|
            if one(v) is Missing {
                just(Value::Missing)
            } else {
                match regex_matches(
                    Dialect::Re2,
                    pattern,
                    Seq::empty(),
                    case,
                    asks_of(first),
                    meant(v),
                ) {
                    Some(found) => just(Value::Str(rewritten(meant(v), found, new, 0, first))),
                    None => just(Value::Missing),
                }
            },
    )
}

/// A call of `replace` with a pattern and a rewrite comes to what the module's
/// reading of them gives.
pub(in crate::kql) proof fn lemma_regex_step(
    w: World,
    x: Term,
    args: Seq<Term>,
    at: Scope,
    s: Comes,
    case: Case,
    first: bool,
    pattern: Text,
    new: Text,
)
    requires
        made_call(
            x,
            means::Function::Replace {
                dialect: Some((means::Choice::Set(Dialect::Re2), Seq::empty())),
                case: means::Choice::Set(case),
                first: means::Choice::Set(first),
            },
            args,
        ),
        args.len() == 3,
        worth_any(w, args[0], at, s),
        strs(s),
        worth_any(w, args[1], at, just(Value::Str(pattern))),
        worth_any(w, args[2], at, just(Value::Str(new))),
    ensures
        worth_any(w, x, at, replaced_by(s, case, first, pattern, new)),
{
    let fun = means::Function::Replace {
        dialect: Some((means::Choice::Set(Dialect::Re2), Seq::empty())),
        case: means::Choice::Set(case),
        first: means::Choice::Set(first),
    };
    let parts = seq![s, just(Value::Str(pattern)), just(Value::Str(new))];
    let more = replaced_by(s, case, first, pattern, new);
    assert forall|out: Fate<Value>| #[trigger]
        of_each(parts, called(w.env, fun, false))(out) implies more(out) by {
        let module = called(w.env, fun, false);
        let fates = choose|fates: Seq<Fate<Value>>| #[trigger]
            drawn(parts, fates) && out == match in_order(fates) {
                Ok(values) => module(values),
                Err(stop) => Err(stop),
            };
        assert(parts[0](fates[0]) && parts[1](fates[1]) && parts[2](fates[2]));
        lemma_three(fates);
        assert(s(fates[0]));
        assert(fates[1] == Ok::<Value, Stop>(Value::Str(pattern)));
        assert(fates[2] == Ok::<Value, Stop>(Value::Str(new)));
        if let Ok(v) = fates[0] {
            let values = seq![v, Value::Str(pattern), Value::Str(new)];
            let of_one = values.map_values(|v: Value| one(v));
            assert(of_one[0] == one(v));
            assert(of_one[1] == Value::Str(pattern) && of_one[2] == Value::Str(new));
            if one(v) is Missing {
                lemma_of_nothing(w.env, fun, values, nothing_own(), 0);
                assert(just(Value::Missing)(out));
            } else {
                lemma_of_values(w.env, fun, values, nothing_own());
                reveal(opentide_semantics::function::function);
                assert(one(v) is Str);
                assert(opentide_semantics::json::as_text(one(v)) == Some(meant(v)));
                assert(opentide_semantics::json::as_text(Value::Str(pattern)) == Some(pattern));
                assert(opentide_semantics::json::as_text(Value::Str(new)) == Some(new));
            }
        }
    }
    assert forall|i: int| 0 <= i < args.len() implies worth_any(
        w,
        #[trigger] args[i],
        at,
        parts[i],
    ) by {}
    lemma_comes_through(w, x, fun, args, at, parts, more);
}

/// A pattern that `trim` puts in a group of its own: no `)`, no `\Q` and no `\E`, so
/// that the group is the one the pattern's own parenthesis closes.
pub(in crate::kql) open spec fn plain_pattern(p: Text) -> bool {
    (forall|k: int| 0 <= k < p.len() ==> p[k] != ')') && !has_quote_escape(p)
}

/// The pattern that matches at the start of a text only.
pub(in crate::kql) open spec fn at_start(p: Text) -> Text {
    "^(?:"@ + p + ")"@
}

/// The pattern that matches at the end of a text only.
pub(in crate::kql) open spec fn at_end(p: Text) -> Text {
    "(?:"@ + p + ")$"@
}

/// What the anchored lemmas ask of the start pattern of a plain one.
proof fn lemma_plain_start(p: Text)
    requires
        plain_pattern(p),
    ensures
        at_start(p).len() == p.len() + 5,
        at_start(p)[0] == '^' && at_start(p)[1] == '(' && at_start(p)[2] == '?' && at_start(p)[3]
            == ':',
        at_start(p).last() == ')',
        forall|n: int| 0 <= n < at_start(p).len() - 1 ==> #[trigger] at_start(p)[n] != ')',
        !has_quote_escape(at_start(p)),
{
    reveal_strlit("^(?:");
    reveal_strlit(")");
    let w = at_start(p);
    assert("^(?:"@ =~= seq!['^', '(', '?', ':']);
    assert(")"@ =~= seq![')']);
    assert forall|n: int| 0 <= n < w.len() - 1 implies #[trigger] w[n] != ')' by {
        if n >= 4 {
            assert(w[n] == p[n - 4]);
        }
    }
    if has_quote_escape(w) {
        let i = choose|i: int|
            0 <= i < w.len() - 1 && #[trigger] w[i] == '\\' && (w[i + 1] == 'Q' || w[i + 1] == 'E');
        assert(i >= 4);
        assert(i + 1 < w.len() - 1);
        assert(w[i] == p[i - 4] && w[i + 1] == p[i - 3]);
        assert(0 <= i - 4 < p.len() - 1 && p[i - 4] == '\\' && (p[i - 3] == 'Q' || p[i - 3] == 'E'));
        assert(has_quote_escape(p));
    }
}

/// The same of the end pattern.
proof fn lemma_plain_end(p: Text)
    requires
        plain_pattern(p),
    ensures
        at_end(p).len() == p.len() + 5,
        at_end(p)[0] == '(' && at_end(p)[1] == '?' && at_end(p)[2] == ':',
        at_end(p)[at_end(p).len() - 2] == ')' && at_end(p)[at_end(p).len() - 1] == '$',
        forall|n: int| 0 <= n < at_end(p).len() - 2 ==> #[trigger] at_end(p)[n] != ')',
        !has_quote_escape(at_end(p)),
{
    reveal_strlit("(?:");
    reveal_strlit(")$");
    let w = at_end(p);
    assert("(?:"@ =~= seq!['(', '?', ':']);
    assert(")$"@ =~= seq![')', '$']);
    assert forall|n: int| 0 <= n < w.len() - 2 implies #[trigger] w[n] != ')' by {
        if n >= 3 {
            assert(w[n] == p[n - 3]);
        }
    }
    if has_quote_escape(w) {
        let i = choose|i: int|
            0 <= i < w.len() - 1 && #[trigger] w[i] == '\\' && (w[i + 1] == 'Q' || w[i + 1] == 'E');
        assert(i >= 3);
        assert(i + 1 < w.len() - 2);
        assert(w[i] == p[i - 3] && w[i + 1] == p[i - 2]);
        assert(0 <= i - 3 < p.len() - 1 && p[i - 3] == '\\' && (p[i - 2] == 'Q' || p[i - 2] == 'E'));
        assert(has_quote_escape(p));
    }
}

/// Nothing is what a rewrite of no text puts in a place.
proof fn lemma_filled_nothing(m: Match)
    ensures
        filled(""@, m) == Seq::<char>::empty(),
{
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
}

/// The first match of a pattern at the start, taken away, is what the meaning has.
pub(in crate::kql) proof fn lemma_start_text(p: Text, t: Text)
    requires
        plain_pattern(p),
    ensures
        match regex_matches(Dialect::Re2, at_start(p), Seq::empty(), Case::Exact, Asks::First, t) {
            Some(found) => without_start(p, t) == Some(rewritten(t, found, ""@, 0, true)),
            None => without_start(p, t) is None,
        },
{
    lemma_plain_start(p);
    assert(!Seq::<char>::empty().contains('m'));
    lemma_anchored_start_plain(at_start(p), Seq::empty(), Case::Exact, Asks::First, t);
    if let Some(found) = regex_matches(
        Dialect::Re2,
        at_start(p),
        Seq::empty(),
        Case::Exact,
        Asks::First,
        t,
    ) {
        reveal_with_fuel(rewritten, 2);
        if found.len() > 0 {
            let m = found[0];
            assert(m.start == 0);
            lemma_filled_nothing(m);
            if m.end <= t.len() {
                assert(t.subrange(0, 0) =~= Seq::<char>::empty());
                assert(Seq::<char>::empty() + Seq::<char>::empty() + t.skip(m.end as int) =~= t.skip(
                    m.end as int,
                ));
            }
        } else {
            assert(t.skip(0) =~= t);
        }
    }
}

/// The first match of a pattern at the end, taken away, is what the meaning has.
pub(in crate::kql) proof fn lemma_end_text(p: Text, t: Text)
    requires
        plain_pattern(p),
    ensures
        match regex_matches(Dialect::Re2, at_end(p), Seq::empty(), Case::Exact, Asks::First, t) {
            Some(found) => without_end(p, t) == Some(rewritten(t, found, ""@, 0, true)),
            None => without_end(p, t) is None,
        },
{
    lemma_plain_end(p);
    assert(!Seq::<char>::empty().contains('m'));
    lemma_anchored_end_plain(at_end(p), Seq::empty(), Case::Exact, Asks::First, t);
    if let Some(found) = regex_matches(
        Dialect::Re2,
        at_end(p),
        Seq::empty(),
        Case::Exact,
        Asks::First,
        t,
    ) {
        reveal_with_fuel(rewritten, 2);
        if found.len() > 0 {
            let m = found[0];
            assert(m.end == t.len());
            lemma_filled_nothing(m);
            if m.start <= t.len() {
                assert(t.skip(m.end as int) =~= Seq::<char>::empty());
                assert(t.subrange(0, m.start as int) + Seq::<char>::empty() + Seq::<char>::empty()
                    =~= t.take(m.start as int));
            }
        } else {
            assert(t.skip(0) =~= t);
        }
    }
}

} // verus!
