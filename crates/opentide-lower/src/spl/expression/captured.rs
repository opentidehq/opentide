//! What a named group of a pattern holds in the values of a field, as `rex` reads it.
//!
//! A match is Perl's. Of each value the first match counts, or every one; what the group holds in
//! each where it took part comes out in their order.
#[cfg(verus_keep_ghost)]
use super::finds::is_case_of;
use super::finds::pattern;
#[cfg(verus_keep_ghost)]
use super::sides::lemma_side;
#[cfg(verus_keep_ghost)]
use super::texted::{has_text, in_order, lemma_read, reads_as, text_at};
#[cfg(verus_keep_ghost)]
use super::{Meant, Val, as_tested, told_val};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_arguments_give, lemma_calls, lemma_has_text};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::stages::rows::{found, group_names, group_of};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_call_gives, lemma_plain_names, lemma_together, together};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_present_tells, tells, there, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    self, call, captured, function, present, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::same_case::lemma_regex_flag_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, read_pattern, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use vstd::prelude::*;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What is caught
/// The matches of a pattern that count in a text.
pub(in crate::spl) open spec fn caught(p: Text, all: bool, s: Text) -> Seq<Match> {
    match found(p, Asks::Groups, s) {
        Some(m) => if all || m.len() == 0 {
            m
        } else {
            m.take(1)
        },
        None => Seq::empty(),
    }
}

/// Those in each of some values.
pub(in crate::spl) open spec fn caught_in(p: Text, all: bool, items: Seq<Value>) -> Seq<Match>
    decreases items.len(),
{
    if items.len() == 0 {
        Seq::empty()
    } else {
        caught(p, all, text_at(items[0])) + caught_in(p, all, items.skip(1))
    }
}

/// What a group holds in some matches, where it took part.
pub(in crate::spl) open spec fn held_in(ms: Seq<Match>, name: Text) -> Seq<Value> {
    ms.filter(|m: Match| group_of(m, name) is Some).map_values(
        |m: Match| Value::Str(group_of(m, name)->0),
    )
}

/// Whether no two groups of a pattern have one name.
pub(in crate::spl) open spec fn names_apart(p: Text) -> bool {
    forall|i: int, j: int|
        0 <= i < j < group_names(p).len() ==> #[trigger] group_names(p)[i]
            != #[trigger] group_names(p)[j]
}

/// What the module's call gives of a value.
pub(in crate::spl) open spec fn took(
    p: Text,
    name: Text,
    all: bool,
    lists: bool,
    v: Value,
) -> Value {
    match v {
        Value::Missing => Value::Missing,
        Value::List(items) => if lists {
            Value::List(held_in(caught_in(p, all, items), name))
        } else {
            Value::Missing
        },
        _ => of_one(held_in(caught(p, all, text_at(v)), name), all),
    }
}

/// What it gives of one text.
pub(in crate::spl) open spec fn of_one(held: Seq<Value>, all: bool) -> Value {
    if held.len() == 0 {
        Value::Missing
    } else if all {
        Value::List(held)
    } else {
        held[0]
    }
}

} // verus!

// ---- The code
/// What a named group holds in the first match, or in every match; of each value of a list, or of
/// one value alone.
#[verus_spec(r =>
    ensures
        name@ != "named"@ && names_apart(regex@) ==> forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && in_order(v)
            ==> worth(w, r, at, took(regex@, name@, all, lists, v)),
)]
pub(in crate::spl) fn capture(of: Term, regex: &str, name: &str, all: bool, lists: bool) -> Term {
    let (bare, case) = pattern(regex);
    let args = vec![of];
    proof! { assert(args@ =~= seq![of]); }
    let first = Term::call("capture", args);
    proof_decl! { let ghost t0 = first; }
    let with_pattern = first.with("pattern", bare);
    proof_decl! { let ghost t1 = with_pattern; }
    let with_dialect = with_pattern.with("dialect", Dialect::Pcre);
    proof_decl! { let ghost t2 = with_dialect; }
    let with_case = with_dialect.with("case", case);
    proof_decl! { let ghost t3 = with_case; }
    let with_group = with_case.with("group", name);
    proof_decl! { let ghost t4 = with_group; }
    let with_lists = if lists {
        with_group.with("lists", "each")
    } else {
        with_group
    };
    proof_decl! { let ghost t5 = with_lists; }
    let r = if all {
        with_lists.with("all", true)
    } else {
        with_lists
    };
    proof! {
        letters!["call" "args" "lists" "field" "const" "pattern" "dialect" "case" "group" "all" "each" "flags" "no_match" "max" "row"];
        lemma_calls("capture"@, each(seq![of]));
        if name@ != "named"@ && names_apart(regex@) {
            let f = capture_call(bare@, case, name@, all);
            lemma_capture_read(r.formal(), bare@, case, name@, all);
            lemma_read(r.formal(), "capture"@, each(seq![of]), lists, f);
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && in_order(v)
                implies worth(w, r, at, took(regex@, name@, all, lists, v)) by {
                lemma_capture_worth(w, at, of, r, regex@, bare@, case, name@, all, lists, v);
            }
        }
    }
    r
}

/// What a column has after `rex` wrote a group in it. `old` is what the column had, where the rows
/// may have it. `lists` is whether the field may hold several values.
#[verus_spec(r =>
    ensures
        name@ != "named"@ && names_apart(regex@) ==> forall|w: World, at: Scope, v: Value, u: Value| #![trigger worth(w, *of, at, v), had(w, old, at, u)]
            worth(w, *of, at, v) && in_order(v) && (v is List ==> lists) && had(w, old, at, u)
                ==> worth(w, r, at, written(regex@, name@, all, lists, v, u, old is Some)),
)]
pub(in crate::spl) fn group(
    of: &Term,
    regex: &str,
    name: &str,
    all: bool,
    lists: bool,
    old: Option<Term>,
) -> Term {
    let copy = of.again();
    proof_decl! { let ghost read = copy; }
    let now = capture(copy, regex, name, all, lists);
    proof_decl! { let ghost (caught, before) = (now, old); }
    let Some(old) = old else {
        let copy = now.again();
        proof_decl! { let ghost again = copy; }
        let r = if lists {
            when_there(copy, now, None)
        } else {
            now
        };
        proof! {
            if name@ != "named"@ && names_apart(regex@) {
                assert forall|w: World, at: Scope, v: Value, u: Value| #![trigger worth(w, *of, at, v), had(w, before, at, u)]
                    worth(w, *of, at, v) && in_order(v) && (v is List ==> lists) && had(w, before, at, u)
                    implies worth(w, r, at, written(regex@, name@, all, lists, v, u, false)) by {
                    let n = took(regex@, name@, all, lists, v);
                    assert(worth(w, read, at, v));
                    assert(worth(w, caught, at, n));
                    assert(worth(w, again, at, n));
                    assert(had(w, None, at, Value::Missing));
                    assert(worth(w, r, at, written(regex@, name@, all, lists, v, u, false)));
                }
            }
        }
        return r;
    };
    proof_decl! { let ghost own = old; }
    let r = if !all && !lists {
        let r = super::choose::or_else(now, old);
        proof! {
            assert forall|w: World, at: Scope, a: Value, b: Value| #![trigger worth(w, caught, at, a), worth(w, own, at, b)]
                worth(w, caught, at, a) && worth(w, own, at, b) implies worth(w, r, at, if a is Missing { b } else { a }) by {}
        }
        r
    } else {
        let again = of.again();
        proof_decl! { let ghost reread = again; }
        let one = capture(again, regex, name, false, false);
        let r = one_or_more(one, now, old);
        proof! {
            if name@ != "named"@ && names_apart(regex@) {
                assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, read, at, v) && in_order(v)
                    implies worth(w, one, at, took(regex@, name@, false, false, v)) by {
                    assert(worth(w, reread, at, v));
                }
            }
        }
        r
    };
    proof! {
        if name@ != "named"@ && names_apart(regex@) {
            assert forall|w: World, at: Scope, v: Value, u: Value| #![trigger worth(w, *of, at, v), had(w, before, at, u)]
                worth(w, *of, at, v) && in_order(v) && (v is List ==> lists) && had(w, before, at, u)
                implies worth(w, r, at, written(regex@, name@, all, lists, v, u, true)) by {
                let n = took(regex@, name@, all, lists, v);
                assert(worth(w, read, at, v));
                assert(worth(w, caught, at, n));
                assert(worth(w, own, at, u));
                if all || lists {
                    assert(worth(w, r, at, first_or_joined(took(regex@, name@, false, false, v), n, u)));
                }
                assert(worth(w, r, at, written(regex@, name@, all, lists, v, u, true)));
            }
        }
    }
    r
}

/// What is caught where the first match has the group; what the column had, and that after it,
/// where only a later one has; and what the column had where none has.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value, c: Value| #![trigger worth(w, first, at, a), worth(w, now, at, b), worth(w, old, at, c)]
            worth(w, first, at, a) && worth(w, now, at, b) && worth(w, old, at, c)
                ==> worth(w, r, at, first_or_joined(a, b, c)),
)]
fn one_or_more(first: Term, now: Term, old: Term) -> Term {
    let (before, more) = (old.again(), now.again());
    let (left, right) = (old.again(), now.again());
    proof_decl! { let ghost (g0, g1, g2, g3) = (before, more, left, right); }
    let both = joined(left, right);
    let rest = when_there(more, both, Some(before));
    let r = when_there(first, now, Some(rest));
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value, c: Value| #![trigger worth(w, first, at, a), worth(w, now, at, b), worth(w, old, at, c)]
            worth(w, first, at, a) && worth(w, now, at, b) && worth(w, old, at, c)
            implies worth(w, r, at, first_or_joined(a, b, c)) by {
            assert(worth(w, g0, at, c) && worth(w, g1, at, b) && worth(w, g2, at, c) && worth(w, g3, at, b));
            assert(worth(w, both, at, together(seq![c, b])));
            assert(had(w, Some(g0), at, c));
            let d = if there(b) { together(seq![c, b]) } else { c };
            assert(worth(w, rest, at, d));
            assert(had(w, Some(rest), at, d));
        }
    }
    r
}

/// One term where another has a value, and else a third.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value, c: Value| #![trigger worth(w, test, at, a), worth(w, then, at, b), had(w, other, at, c)]
            worth(w, test, at, a) && worth(w, then, at, b) && had(w, other, at, c)
                ==> worth(w, r, at, if there(a) { b } else { c }),
)]
fn when_there(test: Term, then: Term, other: Option<Term>) -> Term {
    let some = Predicate::present(test);
    proof_decl! { let ghost (t, last) = (some, other); }
    let cases = vec![(some, then)];
    proof_decl! { let ghost given = cases@; }
    let r = Term::choose(cases, other);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value, c: Value| #![trigger worth(w, test, at, a), worth(w, then, at, b), had(w, last, at, c)]
            worth(w, test, at, a) && worth(w, then, at, b) && had(w, last, at, c)
            implies worth(w, r, at, if there(a) { b } else { c }) by {
            let u = if there(a) { b } else { c };
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, u) by {
                let ps = x->Choose_0;
                assert(crate::made::cases_say(given, ps));
                assert(given[0] == (t, then));
                assert(says(t.formal(), ps[0].0));
                let y = ps[0].0->Present_0;
                assert(says_term(test.formal(), y));
                assert(gives(w, y, at, a));
                lemma_present_tells(w, y, at, a);
                assert(tells(w, ps[0].0, at, there(a)));
                assert(says_term(then.formal(), ps[0].1));
                let holds = seq![there(a)];
                lemma_choose_gives(w, ps, x->Choose_1, at, if there(a) { 0 } else { 1 }, holds, u);
            }
        }
    }
    r
}

/// The values of two terms in one list.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value| #![trigger worth(w, one, at, a), worth(w, other, at, b)]
            worth(w, one, at, a) && worth(w, other, at, b) ==> worth(w, r, at, together(seq![a, b])),
)]
fn joined(one: Term, other: Term) -> Term {
    proof_decl! { let ghost terms = seq![one, other]; }
    let args = vec![one, other];
    proof! { assert(args@ =~= terms); }
    let r = Term::call("list_concat", args);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value| #![trigger worth(w, one, at, a), worth(w, other, at, b)]
            worth(w, one, at, a) && worth(w, other, at, b) implies worth(w, r, at, together(seq![a, b])) by {
            let values = seq![a, b];
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, together(values)) by {
                let f = x->Call_0;
                lemma_plain_names("list_concat"@, each(terms), f);
                assert forall|i: int| 0 <= i < terms.len() implies worth(w, #[trigger] terms[i], at, values[i]) by {
                    assert(i == 0 || i == 1);
                }
                lemma_arguments_give(w, terms, x->Call_1, at, values);
                lemma_together(w.env, values);
                lemma_call_gives(w, f, x->Call_1, false, at, values, together(values));
            }
        }
    }
    r
}

verus! {

/// What a term that may not be there is worth.
pub(in crate::spl) open spec fn had(w: World, of: Option<Term>, at: Scope, v: Value) -> bool {
    match of {
        Some(of) => worth(w, of, at, v),
        None => v is Missing,
    }
}

/// What the code's term has: [`rexed`], but that one value may be a list of it.
pub(in crate::spl) open spec fn written(
    p: Text,
    name: Text,
    all: bool,
    lists: bool,
    v: Value,
    old: Value,
    held: bool,
) -> Value {
    let now = took(p, name, all, lists, v);
    if !held {
        if lists && !there(now) {
            Value::Missing
        } else {
            now
        }
    } else if !all && !lists {
        if now is Missing {
            old
        } else {
            now
        }
    } else {
        first_or_joined(took(p, name, false, false, v), now, old)
    }
}

/// What is caught, or that after what the column had.
pub(in crate::spl) open spec fn first_or_joined(first: Value, now: Value, old: Value) -> Value {
    if there(first) {
        now
    } else if there(now) {
        together(seq![old, now])
    } else {
        old
    }
}

// ---- The call
/// `capture` with these options, as the module says it.
spec fn capture_call(bare: Text, case: Case, name: Text, all: bool) -> means::Function {
    means::Function::Capture {
        pattern: bare,
        dialect: means::Choice::Set(Dialect::Pcre),
        case: means::Choice::Set(case),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Name(name)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(all),
        max: None,
    }
}

/// It is read as that.
#[verifier::spinoff_prover]
proof fn lemma_capture_read(j: formal::Json, bare: Text, case: Case, name: Text, all: bool)
    requires
        get(j, "call"@) == Some(formal::Json::Str("capture"@)),
        get(j, "pattern"@) == Some(formal::Json::Str(bare)),
        get(j, "dialect"@) == Some(Dialect::Pcre.formal()),
        get(j, "case"@) == Some(case.formal()),
        get(j, "group"@) == Some(formal::Json::Str(name)),
        get(j, "all"@) == if all {
            Some(formal::Json::Bool(true))
        } else {
            None
        },
        get(j, "flags"@) is None,
        get(j, "no_match"@) is None,
        get(j, "max"@) is None,
        name != "named"@,
    ensures
        reads_as(j, capture_call(bare, case, name, all)),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture"];
    Dialect::Pcre.lemma_reads();
    case.lemma_reads();
    lemma_word(true, formal::Json::Bool(true));
    reveal(form::function_form);
    reveal(form::capture_form);
}

/// The first match is that of all, and each has the names of the pattern's groups.
proof fn lemma_asks(p: Text, bare: Text, case: Case, s: Text)
    requires
        is_case_of(p, bare, case),
    ensures
        regex_matches(Dialect::Pcre, bare, Seq::empty(), case, Asks::Groups, s) == found(
            p,
            Asks::Groups,
            s,
        ),
        regex_matches(Dialect::Pcre, bare, Seq::empty(), case, Asks::First, s) == found(
            p,
            Asks::Groups,
            s,
        ),
        found(p, Asks::Groups, s) matches Some(ms) ==> forall|i: int|
            0 <= i < ms.len() ==> (#[trigger] ms[i]).names.map_values(|n: (Text, nat)| n.0)
                == group_names(p),
{
    if case == Case::Simple {
        lemma_regex_flag_in(Dialect::Pcre, bare, Seq::empty(), Asks::Groups, s);
    }
    reveal(read_pattern);
    reveal(regex_matches);
}

/// What a group of a match is called has one place among the names.
proof fn lemma_group(m: Match, name: Text)
    requires
        forall|i: int, j: int|
            0 <= i < j < m.names.len() ==> (#[trigger] m.names[i]).0 != (#[trigger] m.names[j]).0,
    ensures
        function::named_group(m, name) == group_of(m, name),
{
    lemma_number_of(m.names, name);
}

proof fn lemma_number_of(names: Seq<(Text, nat)>, name: Text)
    ensures
        match opentide_semantics::perl::number_of(names, name) {
            Some(n) => exists|i: int|
                0 <= i < names.len() && (#[trigger] names[i]).0 == name && names[i].1 == n,
            None => forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).0 != name,
        },
    decreases names.len(),
{
    if names.len() > 0 && names[0].0 != name {
        let rest = names.skip(1);
        lemma_number_of(rest, name);
        if let Some(n) = opentide_semantics::perl::number_of(rest, name) {
            let i = choose|i: int|
                0 <= i < rest.len() && (#[trigger] rest[i]).0 == name && rest[i].1 == n;
            assert(names[i + 1] == rest[i]);
        } else {
            assert forall|i: int| 0 <= i < names.len() implies (#[trigger] names[i]).0 != name by {
                if i > 0 {
                    assert(rest[i - 1] == names[i]);
                }
            }
        }
    } else if names.len() > 0 {
        assert(names[0].0 == name);
    }
}

/// What the module takes of some matches is what the group holds in them.
proof fn lemma_captured(ms: Seq<Match>, name: Text)
    requires
        forall|i: int|
            0 <= i < ms.len() ==> function::named_group(#[trigger] ms[i], name) == group_of(
                ms[i],
                name,
            ),
    ensures
        captured(ms, CaptureGroup::Name(name)) == held_in(ms, name),
    decreases ms.len(),
{
    reveal(Seq::filter);
    if ms.len() > 0 {
        let less = ms.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies function::named_group(
            #[trigger] less[i],
            name,
        ) == group_of(less[i], name) by {
            assert(less[i] == ms[i]);
        }
        lemma_captured(less, name);
        assert(ms[ms.len() - 1] == ms.last());
        assert(captured(ms, CaptureGroup::Name(name)) =~= held_in(ms, name));
    } else {
        assert(captured(ms, CaptureGroup::Name(name)) =~= held_in(ms, name));
    }
}

/// What the call gives of one text.
#[verifier::spinoff_prover]
proof fn lemma_capture_of(
    e: Env,
    p: Text,
    bare: Text,
    case: Case,
    name: Text,
    all: bool,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        is_case_of(p, bare, case),
        names_apart(p),
        args.len() == 1,
        has_text(args[0]),
    ensures
        function(e, capture_call(bare, case, name, all), args, inner) == Ok::<Value, Stop>(
            of_one(held_in(caught(p, all, text_at(args[0])), name), all),
        ),
{
    let s = text_at(args[0]);
    lemma_asks(p, bare, case, s);
    reveal(function);
    if let Some(ms) = found(p, Asks::Groups, s) {
        assert forall|i: int| 0 <= i < ms.len() implies function::named_group(
            #[trigger] ms[i],
            name,
        ) == group_of(ms[i], name) by {
            let names = ms[i].names;
            let own = group_names(p);
            assert(own == names.map_values(|n: (Text, nat)| n.0));
            assert forall|a: int, b: int| 0 <= a < b < names.len() implies (#[trigger] names[a]).0
                != (#[trigger] names[b]).0 by {
                assert(own[a] != own[b]);
            }
            lemma_group(ms[i], name);
        }
        if all {
            lemma_captured(ms, name);
        } else if ms.len() > 0 {
            let first = ms.take(1);
            assert(first[0] == ms[0]);
            lemma_captured(first, name);
            reveal_with_fuel(captured, 2);
            assert(first.drop_last() =~= Seq::empty());
        }
    }
}

/// Some values one after the other, without those that are none.
pub(in crate::spl) proof fn lemma_present_add(a: Seq<Value>, b: Seq<Value>)
    ensures
        present(a + b) == present(a) + present(b),
{
    Seq::filter_distributes_over_add(a, b, |v: Value| !(v is Missing));
}

/// None of them is none.
pub(in crate::spl) proof fn lemma_all_present(a: Seq<Value>)
    requires
        forall|i: int| 0 <= i < a.len() ==> !(#[trigger] a[i] is Missing),
    ensures
        present(a) == a,
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_last().len() implies !(
        #[trigger] a.drop_last()[i] is Missing) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_all_present(a.drop_last());
        assert(a[a.len() - 1] == a.last());
        assert(a.drop_last().push(a.last()) =~= a);
    } else {
        assert(present(a) =~= a);
    }
}

/// What a group holds are texts, one after the other.
pub(in crate::spl) proof fn lemma_held_add(a: Seq<Match>, b: Seq<Match>, name: Text)
    ensures
        held_in(a + b, name) == held_in(a, name) + held_in(b, name),
{
    let took = |m: Match| group_of(m, name) is Some;
    Seq::filter_distributes_over_add(a, b, took);
    let text = |m: Match| Value::Str(group_of(m, name)->0);
    assert((a.filter(took) + b.filter(took)).map_values(text) =~= a.filter(took).map_values(text)
        + b.filter(took).map_values(text));
}

/// What it gives of each of several values, in one list.
#[verifier::spinoff_prover]
proof fn lemma_flat_held(p: Text, name: Text, all: bool, items: Seq<Value>, out: Seq<Value>)
    requires
        out.len() == items.len(),
        forall|i: int|
            0 <= i < out.len() ==> #[trigger] out[i] == of_one(
                held_in(caught(p, all, text_at(items[i])), name),
                all,
            ),
    ensures
        present(out.map_values(|v: Value| listed(v)).flatten()) == held_in(
            caught_in(p, all, items),
            name,
        ),
    decreases items.len(),
{
    let parts = out.map_values(|v: Value| listed(v));
    if items.len() == 0 {
        assert(parts =~= Seq::empty());
        assert(parts.flatten() =~= Seq::empty());
        reveal(Seq::filter);
        assert(present(parts.flatten()) =~= Seq::empty());
        assert(held_in(caught_in(p, all, items), name) =~= Seq::empty());
    } else {
        let (rest, less) = (items.skip(1), out.skip(1));
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] == of_one(
            held_in(caught(p, all, text_at(rest[i])), name),
            all,
        ) by {
            assert(less[i] == out[i + 1]);
        }
        lemma_flat_held(p, name, all, rest, less);
        assert(parts.drop_first() =~= less.map_values(|v: Value| listed(v)));
        assert(parts.first() == listed(out[0]));
        lemma_present_add(listed(out[0]), parts.drop_first().flatten());
        let ms = caught(p, all, text_at(items[0]));
        lemma_held_add(ms, caught_in(p, all, rest), name);
        assert(present(listed(out[0])) == held_in(ms, name)) by {
            let held = held_in(ms, name);
            if held.len() == 0 {
                reveal_with_fuel(Seq::filter, 2);
                let none = seq![Value::Missing];
                assert(listed(out[0]) =~= none);
                assert(none.drop_last() =~= Seq::<Value>::empty());
                assert(none.last() is Missing);
                assert(present(none) =~= Seq::<Value>::empty());
                assert(held =~= Seq::<Value>::empty());
            } else {
                if !all {
                    lemma_one_held(p, text_at(items[0]), name);
                    assert(listed(out[0]) =~= held);
                }
                lemma_all_present(held);
            }
        }
    }
}

/// Of the first match a group holds one text at most.
pub(in crate::spl) proof fn lemma_one_held(p: Text, s: Text, name: Text)
    ensures
        held_in(caught(p, false, s), name).len() <= 1,
{
    let ms = caught(p, false, s);
    ms.lemma_filter_len(|m: Match| group_of(m, name) is Some);
}

/// What the call gives.
#[verifier::spinoff_prover]
proof fn lemma_capture_called(
    e: Env,
    p: Text,
    bare: Text,
    case: Case,
    name: Text,
    all: bool,
    lists: bool,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        is_case_of(p, bare, case),
        names_apart(p),
        in_order(v),
    ensures
        call(e, capture_call(bare, case, name, all), seq![v], lists, inner) == Ok::<Value, Stop>(
            took(p, name, all, lists, v),
        ),
{
    hide(held_in);
    hide(caught);
    reveal(call);
    let f = capture_call(bare, case, name, all);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(one(v) == v);
    assert(own[0] == v);
    match v {
        Value::List(items) => {
            if lists {
                let h = |i: int|
                    if one(items[i]) is Missing || one(items[i]) is List {
                        Ok(Value::Missing)
                    } else {
                        function(e, f, own.update(0, one(items[i])), inner)
                    };
                let out = items.map_values(
                    |x: Value| of_one(held_in(caught(p, all, text_at(x)), name), all),
                );
                assert forall|i: int| 0 <= i < items.len() implies #[trigger] h(i) == Ok::<
                    Value,
                    Stop,
                >(out[i]) by {
                    assert(super::sides::of_a_list(items[i]));
                    assert(one(items[i]) == items[i]);
                    let args = own.update(0, items[i]);
                    assert(args.len() == 1 && args[0] == items[i]);
                    lemma_capture_of(e, p, bare, case, name, all, args, inner);
                }
                crate::told::lemma_each(items.len(), h);
                if let Ok(all_of) = each_fate(items.len(), h) {
                    assert forall|i: int| 0 <= i < all_of.len() implies all_of[i] == out[i] by {
                        assert(h(i) == Ok::<Value, Stop>(all_of[i]));
                    }
                    assert(all_of =~= out);
                }
                lemma_flat_held(p, name, all, items, out);
            }
        },
        Value::Missing => {
            assert(some_missing(own));
        },
        _ => {
            assert(!some_missing(own));
            assert(!some_list(own, 0));
            lemma_has_text(v);
            lemma_capture_of(e, p, bare, case, name, all, own, inner);
        },
    }
}

/// So the term is worth it.
#[verifier::spinoff_prover]
proof fn lemma_capture_worth(
    w: World,
    at: Scope,
    of: Term,
    r: Term,
    p: Text,
    bare: Text,
    case: Case,
    name: Text,
    all: bool,
    lists: bool,
    v: Value,
)
    requires
        is_case_of(p, bare, case),
        names_apart(p),
        worth(w, of, at, v),
        in_order(v),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(g, xs, to) && g
                == capture_call(bare, case, name, all) && to == lists && crate::made::terms_say(
                each(seq![of]),
                xs,
            )),
    ensures
        worth(w, r, at, took(p, name, all, lists, v)),
{
    let u = took(p, name, all, lists, v);
    let f = capture_call(bare, case, name, all);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        u,
    ) by {
        lemma_arguments_give(w, seq![of], x->Call_1, at, seq![v]);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, seq![v], lists, inner) == Ok::<Value, Stop>(u) by {
            lemma_capture_called(w.env, p, bare, case, name, all, lists, v, inner);
        }
        lemma_call_gives(w, f, x->Call_1, lists, at, seq![v], u);
    }
}

/// A field, read as Splunk has it, is what it holds as Splunk has it.
pub(in crate::spl) proof fn lemma_plain_field(of: Val, w: World, at: Scope, v: Value)
    requires
        told_val(of, w, at, Meant { v, ty: Ty::Field }),
    ensures
        as_tested(of.kind, v) == crate::spl::meaning::plain(v),
{
    lemma_side(of, w, at, Meant { v, ty: Ty::Field });
}

} // verus!
