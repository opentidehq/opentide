//! The values of a field as numbers are read of them: a text without the blanks around it.
//!
//! What is proved: Splunk reads ` 7` as 7, and a module as no number. Of a field whose values may
//! be texts an aggregate reads each text without the blanks at its ends, and every other value as
//! it is ([`amounts`]). The numbers among those are Splunk's ([`lemma_amounts`]).
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::cast::number;
#[cfg(verus_keep_ghost)]
use crate::told::doubles::lemma_small;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{present, trimmed_end, trimmed_start, type_name};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::nearest;
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{is_number, leading, read_number, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::cells::lemma_same_filter;
#[cfg(verus_keep_ghost)]
use super::counted_flow::lemma_all_kept;
#[cfg(verus_keep_ghost)]
use super::counted_sums::{are_bare, are_unclocked, is_bare};
use super::expression::texted::without;
#[cfg(verus_keep_ghost)]
use super::expression::texted::{cut_at, per_each, text_at};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    amount, is_blank, numbers_in, tidy, unblanked, values_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, calls::texts::cut_ends};
#[cfg(verus_keep_ghost)]
use super::pins::is_held;
#[cfg(verus_keep_ghost)]
use super::table::Column;
use super::table::Kind;
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_mapped_worth, over_each};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::{each, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::repeated::pieces;
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_known, lemma_plain_gives, lemma_present_tells, lemma_tests_tell, lemma_text_worth,
    lemma_type_gives, one_meets, plain, tells, true_when, type_said, worth,
};
use crate::worked::{first_there, only_where};
#[cfg(verus_keep_ghost)]
use crate::worked::{one_case, two_worth};

verus! {

/// A value without the blanks around it, where it is a text.
pub(in crate::spl) open spec fn tidied() -> spec_fn(Value) -> Value {
    |x: Value|
        match x {
            Value::Str(t) => Value::Str(tidy(t)),
            _ => x,
        }
}

/// What an aggregate of numbers reads of a field of a kind.
pub(in crate::spl) open spec fn amounts_of(kind: Kind, v: Value) -> Value {
    match kind {
        Kind::Num | Kind::Time => v,
        Kind::Str => match v {
            Value::List(items) => Value::List(items.map_values(tidied())),
            _ => tidied()(v),
        },
        Kind::Text => over_each(v, tidied()),
    }
}

// ---- What a percentile reads
/// A value where the module reads a number of it, else nothing.
pub(in crate::spl) open spec fn numbered() -> spec_fn(Value) -> Value {
    |x: Value|
        if as_kind(x, crate::words::Kind::Real, None) is Missing {
            Value::Missing
        } else {
            x
        }
}

/// What a percentile reads of a field of a kind: of one whose values may be texts, those that
/// are numbers as they stand, without those with a blank before or after them.
pub(in crate::spl) open spec fn numbers_of_kind(kind: Kind, v: Value) -> Value {
    match kind {
        Kind::Num | Kind::Time => v,
        _ => over_each(v, numbered()),
    }
}

/// Whether the whole numbers among some values are small enough to be doubles.
pub(in crate::spl) open spec fn small_numbers(items: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < items.len() ==> (#[trigger] amount(items[i]) matches Some(Value::Int(n))
            ==> -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000)
}

/// The digits at the start of a text.
proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
        forall|i: int| 0 <= i < leading(s) ==> '0' <= #[trigger] s[i] <= '9',
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] && s[0] <= '9' {
        let rest = s.skip(1);
        lemma_leading(rest);
        assert forall|i: int| 0 <= i < leading(s) implies '0' <= #[trigger] s[i] <= '9' by {
            if i > 0 {
                assert(s[i] == rest[i - 1]);
            }
        }
    }
}

/// A text that writes a number has no blank before or after it.
proof fn lemma_number_unblanked(t: Text)
    requires
        is_number(t),
    ensures
        tidy(t) == t,
{
    let body = unsigned(t);
    lemma_leading(body);
    let whole = leading(body);
    let rest = body.skip(whole as int);
    assert(body.len() > 0) by {
        if body.len() == 0 {
            assert(rest.len() == 0);
        }
    }
    assert(t.len() > 0 && t.last() == body.last());
    if is_blank(t[0]) {
        assert(body == t);
        assert(whole == 0);
        assert(rest =~= t);
    }
    let tail = if rest.len() > 0 && rest[0] == '.' {
        let after = rest.skip(1);
        lemma_leading(after);
        let tail = after.skip(leading(after) as int);
        if tail.len() == 0 {
            if after.len() > 0 {
                assert(body.last() == after[after.len() - 1]);
            } else {
                assert(body.last() == rest[0]);
            }
        }
        tail
    } else {
        if rest.len() == 0 {
            assert(body.last() == body[body.len() - 1]);
        }
        rest
    };
    if tail.len() > 0 {
        let digits = unsigned(tail.skip(1));
        lemma_leading(digits);
        assert(body.last() == digits[digits.len() - 1]);
    }
    assert(!is_blank(t.last()));
}

/// The module reads a number of a value that has no blank beside it, and of no other.
proof fn lemma_numbered(x: Value)
    requires
        !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration),
    ensures
        !(numbered()(x) is Missing) ==> numbered()(x) == x && unblanked()(x),
        unblanked()(x) && amount(x) is Some && (amount(x) matches Some(Value::Int(n))
            ==> -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000) ==> numbered()(x) == x,
{
    reveal_with_fuel(one, 2);
    assert(one(x) == x);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    if let Value::Str(t) = x {
        if read_number(t) is Some {
            lemma_number_unblanked(t);
        }
        lemma_finite(t);
    }
    if unblanked()(x) && amount(x) is Some {
        if let Some(Value::Int(n)) = amount(x) {
            if -0x20_0000_0000_0000 < n < 0x20_0000_0000_0000 {
                lemma_small(
                    (if n < 0 {
                        -n
                    } else {
                        n
                    }) as nat,
                );
                assert(nearest(n, 1) is Some);
            }
        }
    }
}

// ---- Blanks
/// The blanks are cut at both ends.
proof fn lemma_tidy(t: Text, of: spec_fn(char) -> bool)
    requires
        forall|c: char| #[trigger] of(c) == is_blank(c),
    ensures
        tidy(t) == trimmed_end(trimmed_start(t, of), of),
    decreases t.len(),
{
    if t.len() > 0 {
        assert(of(t[0]) == is_blank(t[0]));
        assert(of(t.last()) == is_blank(t.last()));
        if is_blank(t[0]) {
            lemma_tidy(t.skip(1), of);
        } else if is_blank(t.last()) {
            let front = t.drop_last();
            assert(t.len() > 1);
            assert(front[0] == t[0]);
            lemma_tidy(front, of);
            assert(trimmed_start(front, of) == front);
        }
    }
}

/// So does the module.
proof fn lemma_cuts(s: Text)
    ensures
        cut_at(true, true, " \t\n\u{b}\u{c}\r"@)(s) == Value::Str(tidy(s)),
{
    reveal(cut_at);
    reveal_strlit(" \t\n\u{b}\u{c}\r");
    let chars = " \t\n\u{b}\u{c}\r"@;
    let of = |c: char| chars.contains(c);
    assert forall|c: char| #[trigger] of(c) == is_blank(c) by {
        assert(chars[0] == ' ' && chars[1] == '\t' && chars[2] == '\n');
        assert(chars[3] == '\u{b}' && chars[4] == '\u{c}' && chars[5] == '\r');
    }
    lemma_tidy(s, of);
    assert(cut_ends(true, true, chars, s) == trimmed_end(trimmed_start(s, of), of));
}

// ---- Texts
/// A text alone has the type of one.
proof fn lemma_text_named(v: Value)
    ensures
        (type_name(v) == "string"@) == (v is Str),
{
    reveal_strlit("missing");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    assert("string"@.len() == 6);
}

/// To be a text is to have its name.
proof fn lemma_text_met(e: Env, own: Map<Text, Text>, v: Value)
    ensures
        one_meets(e, own, means::Op::Eq, Case::Exact, type_said(v), seq![Value::Str("string"@)])
            == (v is Str),
{
    lemma_text_named(v);
    reveal_with_fuel(one, 2);
    let (said, values) = (type_said(v), seq![Value::Str("string"@)]);
    let p = plain(means::Op::Eq, Case::Exact);
    assert(listed(one(said)) =~= seq![said]);
    assert((compare(e, own, p, said, values[0]) is True) == (v is Str)) by {
        reveal(compare);
    }
    assert(listed(one(said))[0] == said);
    if v is Str {
        assert(compare(e, own, p, listed(one(said))[0], values[0]) is True);
    }
}

} // verus!

/// Whether a value is a text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, v is Str),
)]
fn is_text(of: &Term) -> Predicate {
    let args = vec![of.again()];
    proof_decl! { let ghost given = args@; }
    let kind = Term::call("type_of", args);
    proof_decl! { let ghost said = kind; }
    let name = Term::text("string");
    let own = vec![name];
    proof_decl! { let ghost words = own@; }
    let r = test(kind, Op::Eq(None), own);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, v is Str) by {
            assert(given[0].formal() == of.formal());
            assert forall|x: means::Term| #[trigger] says_term(said.formal(), x) implies gives(w, x, at, type_said(v)) by {
                let (f, xs) = (x->Call_0, x->Call_1);
                lemma_known("type_of"@, each(given), f);
                assert(each(given)->List_0[0] == given[0].formal());
                assert(says_term(of.formal(), xs[0]));
                lemma_type_gives(w, xs, at, v);
            }
            assert(words[0] == name);
            lemma_text_worth(w, name, at, "string"@);
            let values = seq![Value::Str("string"@)];
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, v is Str) by {
                lemma_tests_tell(w, p, said, Op::Eq(None), words, at, type_said(v), values);
                lemma_text_met(w.env, w.module.tokenizers, v);
            }
        }
    }
    r
}

/// One value without the blanks around it, where it is a text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && !(v is List) ==> worth(w, r, at, tidied()(v)),
)]
pub(super) fn one_amount(of: Term) -> Term {
    let (when, text) = (is_text(&of), of.again());
    proof_decl! { let ghost again = text; }
    let cut = without(text, " \t\n\u{b}\u{c}\r", true, true);
    let short = only_where(when, cut);
    let r = first_there(short, of);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && !(v is List) implies worth(w, r, at, tidied()(v)) by {
            assert(worth(w, again, at, v));
            let u = per_each(true, v, cut_at(true, true, " \t\n\u{b}\u{c}\r"@));
            assert(worth(w, cut, at, u));
            assert(one_case(w, when, cut, at, v is Str, u));
            if let Value::Str(t) = v {
                lemma_cuts(t);
                assert(text_at(v) == t);
            }
            let first = if v is Str { u } else { Value::Missing };
            assert(two_worth(w, short, of, at, first, v));
        }
    }
    r
}

/// A value where it is a number as it stands, else nothing.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && !(v is List) ==> worth(w, r, at, numbered()(v)),
)]
fn one_number(of: Term) -> Term {
    let again = of.again();
    proof_decl! { let ghost given = again; }
    let read = number(again);
    proof_decl! { let ghost seen = read; }
    let when = Predicate::present(read);
    proof_decl! { let ghost told = when; }
    let r = only_where(when, of);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && !(v is List) implies worth(w, r, at, numbered()(v)) by {
            assert(worth(w, given, at, v));
            let u = as_kind(v, crate::words::Kind::Real, None);
            assert(worth(w, seen, at, u));
            let holds = !(u is Missing);
            assert(true_when(w, told, at, holds)) by {
                assert forall|p: means::Predicate| #[trigger] says(told.formal(), p) implies tells(w, p, at, holds) by {
                    let x = p->Present_0;
                    assert(says_term(seen.formal(), x));
                    assert(gives(w, x, at, u));
                    lemma_present_tells(w, x, at, u);
                }
            }
            assert(one_case(w, told, of, at, holds, v));
        }
    }
    r
}

/// The values of a field as a percentile reads them.
#[verus_spec(r =>
    ensures
        forall|known: Column, w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v), is_held(known, v)]
            worth(w, of, at, v) && known.kind == kind && is_held(known, v) ==> worth(w, r, at, numbers_of_kind(kind, v)),
)]
pub(super) fn numbers_of(of: Term, kind: Kind) -> Term {
    match kind {
        Kind::Num | Kind::Time => of,
        Kind::Str | Kind::Text => {
            let it = Term::element("it");
            proof_decl! { let ghost element = it; }
            let make = one_number(it);
            let r = mapped(of, "it", make);
            proof! {
                assert forall|known: Column, w: World, at: Scope, v: Value|
                    #![trigger worth(w, of, at, v), is_held(known, v)]
                    worth(w, of, at, v) && known.kind == kind && is_held(known, v) implies worth(w, r, at, numbers_of_kind(kind, v)) by {
                    let f = numbered();
                    assert forall|i: int| 0 <= i < listed(v).len() implies worth(w, make, at.element(0, "it"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                        let x = listed(v)[i];
                        let there = at.element(0, "it"@, x);
                        assert(worth(w, element, there, x)) by {
                            assert forall|t: means::Term| #[trigger] says_term(element.formal(), t) implies gives(w, t, there, x) by {
                                lemma_plain_gives(w, t, there, x);
                            }
                        }
                        assert(!(x is List));
                    }
                    lemma_mapped_worth(w, r, of, "it"@, make, at, v, f);
                }
            }
            r
        }
    }
}

verus! {

/// What a percentile reads of a field that is no time are the numbers that Splunk's reads.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_numbers(known: Column, v: Value)
    requires
        !(known.kind is Time),
        is_held(known, v),
    ensures
        ({
            let read = present(pieces(true, numbers_of_kind(known.kind, v)));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& read.len() <= values_of(v).len()
            &&& small_numbers(values_of(v)) ==> numbers_in(read, false) == numbers_in(
                values_of(v).filter(unblanked()),
                false,
            )
        }),
{
    hide(amount);
    hide(is_bare);
    hide(numbers_in);
    hide(numbered);
    hide(unblanked);
    let items = values_of(v);
    if known.kind is Num {
        lemma_amounts(known, v);
        assert forall|i: int| 0 <= i < items.len() implies unblanked()(#[trigger] items[i]) by {
            reveal(unblanked);
            assert(meaning::is_of(known.kind, items[i]));
        }
        assert(items.filter(unblanked()) == items) by {
            lemma_all_kept(items, unblanked());
        }
    } else {
        let there = |x: Value| !(x is Missing);
        let f = numbered();
        let read = pieces(true, numbers_of_kind(known.kind, v));
        lemma_same_filter(read, there, |v: Value| !(v is Missing));
        if v is Missing {
            reveal_with_fuel(Seq::filter, 2);
            reveal(numbered);
            assert(read =~= seq![Value::Missing]);
            assert(seq![Value::Missing].drop_last() =~= Seq::empty());
            assert(present(read) =~= Seq::empty());
            assert(items =~= Seq::empty());
            assert(items.filter(unblanked()) =~= Seq::empty()) by {
                reveal(Seq::filter);
            }
        } else {
            assert(items == listed(v));
            assert forall|i: int| 0 <= i < items.len() implies {
                let x = #[trigger] items[i];
                !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration)
            } by {
                let x = items[i];
                assert(meaning::is_of(known.kind, x));
                if v is List {
                    assert(!(v->List_0[i] is Duration));
                }
            }
            let made = items.map_values(f);
            let some = present(made);
            assert forall|i: int| 0 <= i < some.len() implies there(#[trigger] some[i]) && one(
                some[i],
            ) == some[i] by {
                made.lemma_filter_pred(|x: Value| !(x is Missing), i);
                lemma_same_filter(made, there, |v: Value| !(v is Missing));
                made.lemma_filter_contains_rev(there, some[i]);
                assert(some.contains(some[i]));
                let k = choose|k: int| 0 <= k < made.len() && made[k] == some[i];
                reveal(numbered);
                assert(made[k] == f(items[k]));
                reveal_with_fuel(one, 2);
            }
            assert(read =~= some);
            lemma_all_kept(some, there);
            lemma_numbered_all(items);
        }
    }
}

/// Of some values, those that the module reads numbers of are Splunk's.
#[verifier::spinoff_prover]
proof fn lemma_numbered_all(items: Seq<Value>)
    requires
        forall|i: int|
            0 <= i < items.len() ==> {
                let x = #[trigger] items[i];
                !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration)
            },
    ensures
        ({
            let read = present(items.map_values(numbered()));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& read.len() <= items.len()
            &&& small_numbers(items) ==> numbers_in(read, false) == numbers_in(
                items.filter(unblanked()),
                false,
            )
        }),
    decreases items.len(),
{
    hide(amount);
    hide(is_bare);
    hide(numbered);
    hide(unblanked);
    hide(opentide_semantics::number::clocked);
    let there = |v: Value| !(v is Missing);
    let made = items.map_values(numbered());
    lemma_same_filter(made, there, |v: Value| !(v is Missing));
    if items.len() == 0 {
        assert(made =~= Seq::empty());
        reveal(Seq::filter);
        assert(present(made) =~= Seq::empty());
        assert(items.filter(unblanked()) =~= Seq::empty());
    } else {
        let (front, x) = (items.drop_last(), items.last());
        assert(x == items[items.len() - 1]);
        assert forall|i: int| 0 <= i < front.len() implies {
            let x = #[trigger] front[i];
            !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration)
        } by {
            assert(front[i] == items[i]);
        }
        lemma_numbered_all(front);
        let (y, before) = (numbered()(x), front.map_values(numbered()));
        assert(made =~= before.push(y));
        lemma_same_filter(before, there, |v: Value| !(v is Missing));
        lemma_filter_push(before, y, there);
        assert(front.push(x) =~= items);
        lemma_filter_push(front, x, unblanked());
        lemma_numbered(x);
        lemma_kept_bare(x);
        let (a, read) = (present(before), present(made));
        assert(read =~= if y is Missing {
            a
        } else {
            a.push(y)
        });
        assert forall|i: int| 0 <= i < read.len() implies is_bare(#[trigger] read[i])
            && !opentide_semantics::number::clocked(one(read[i])) by {
            if i < a.len() {
                assert(read[i] == a[i]);
            }
        }
        if small_numbers(items) {
            assert(small_numbers(front)) by {
                assert forall|i: int| 0 <= i < front.len() implies (#[trigger] amount(
                    front[i],
                ) matches Some(Value::Int(n)) ==> -0x20_0000_0000_0000 < n
                    < 0x20_0000_0000_0000) by {
                    assert(front[i] == items[i]);
                }
            }
            assert(amount(items[items.len() - 1]) == amount(x));
            let kept = front.filter(unblanked());
            lemma_numbers_push(a, x);
            lemma_numbers_push(kept, x);
        }
    }
}

/// A value that the module reads a number of is as bare as it stands.
proof fn lemma_kept_bare(x: Value)
    requires
        !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration),
    ensures
        unblanked()(x) ==> is_bare(x) && !opentide_semantics::number::clocked(one(x)),
{
    lemma_one_amount(x);
    if unblanked()(x) {
        assert(tidied()(x) == x);
    }
}

proof fn lemma_filter_push(a: Seq<Value>, x: Value, keep: spec_fn(Value) -> bool)
    ensures
        a.push(x).filter(keep) == if keep(x) {
            a.filter(keep).push(x)
        } else {
            a.filter(keep)
        },
{
    reveal(Seq::filter);
    assert(a.push(x).drop_last() =~= a);
}

/// The numbers of one value more.
proof fn lemma_numbers_push(a: Seq<Value>, x: Value)
    ensures
        numbers_in(a.push(x), false) == match amount(x) {
            Some(n) => numbers_in(a, false).push(n),
            None => numbers_in(a, false),
        },
{
    hide(amount);
    let has = |x: Value| amount(x) is Some;
    let of = |x: Value| amount(x)->0;
    let more = a.push(x);
    lemma_same_filter(a, has, |x: Value| amount(x) is Some);
    lemma_same_filter(more, has, |x: Value| amount(x) is Some);
    assert(numbers_in(a, false) =~= a.filter(has).map_values(of));
    assert(numbers_in(more, false) =~= more.filter(has).map_values(of));
    lemma_filter_push(a, x, has);
    if has(x) {
        assert(numbers_in(more, false) =~= numbers_in(a, false).push(of(x)));
    } else {
        assert(numbers_in(more, false) =~= numbers_in(a, false));
    }
}

} // verus!

/// The values of a field as numbers are read of them.
#[verus_spec(r =>
    ensures
        forall|known: Column, w: World, at: Scope, v: Value|
            #![trigger worth(w, of, at, v), is_held(known, v)]
            worth(w, of, at, v) && known.kind == kind && is_held(known, v) ==> worth(w, r, at, amounts_of(kind, v)),
)]
pub(super) fn amounts(of: Term, kind: Kind) -> Term {
    match kind {
        Kind::Num | Kind::Time => of,
        Kind::Str => {
            let r = without(of, " \t\n\u{b}\u{c}\r", true, true);
            proof! {
                assert forall|known: Column, w: World, at: Scope, v: Value|
                    #![trigger worth(w, of, at, v), is_held(known, v)]
                    worth(w, of, at, v) && known.kind == kind && is_held(known, v) implies worth(w, r, at, amounts_of(kind, v)) by {
                    lemma_held_text(known, v);
                    assert(worth(w, r, at, per_each(true, v, cut_at(true, true, " \t\n\u{b}\u{c}\r"@))));
                }
            }
            r
        }
        Kind::Text => {
            let it = Term::element("it");
            proof_decl! { let ghost element = it; }
            let make = one_amount(it);
            let r = mapped(of, "it", make);
            proof! {
                assert forall|known: Column, w: World, at: Scope, v: Value|
                    #![trigger worth(w, of, at, v), is_held(known, v)]
                    worth(w, of, at, v) && known.kind == kind && is_held(known, v) implies worth(w, r, at, amounts_of(kind, v)) by {
                    let f = tidied();
                    assert forall|i: int| 0 <= i < listed(v).len() implies worth(w, make, at.element(0, "it"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                        let x = listed(v)[i];
                        let there = at.element(0, "it"@, x);
                        assert(worth(w, element, there, x)) by {
                            assert forall|t: means::Term| #[trigger] says_term(element.formal(), t) implies gives(w, t, there, x) by {
                                lemma_plain_gives(w, t, there, x);
                            }
                        }
                        assert(!(x is List));
                    }
                    lemma_mapped_worth(w, r, of, "it"@, make, at, v, f);
                }
            }
            r
        }
    }
}

verus! {

/// What a text column holds is cut text by text.
proof fn lemma_held_text(known: Column, v: Value)
    requires
        known.kind is Str,
        is_held(known, v),
    ensures
        super::expression::texted::in_order(v),
        per_each(true, v, cut_at(true, true, " \t\n\u{b}\u{c}\r"@)) == amounts_of(Kind::Str, v),
{
    let f = cut_at(true, true, " \t\n\u{b}\u{c}\r"@);
    assert forall|i: int| 0 <= i < listed(v).len() && !(v is Missing) implies {
        let x = #[trigger] listed(v)[i];
        x is Str && f(text_at(x)) == tidied()(x)
    } by {
        let x = listed(v)[i];
        assert(meaning::is_of(known.kind, x));
        lemma_cuts(x->Str_0);
        assert(text_at(x) == x->Str_0);
    }
    if let Value::List(items) = v {
        assert(listed(v) == items);
        if items.len() == 1 {
            reveal_with_fuel(one, 2);
            assert(!(items[0] is List));
            assert(one(v) == items[0]);
        }
        assert(items.map_values(|x: Value| f(text_at(x))) =~= items.map_values(tidied()));
    } else if !(v is Missing) {
        assert(listed(v)[0] == v);
    }
}

// ---- The numbers
/// A text without blanks around it has none.
proof fn lemma_tidy_again(t: Text)
    ensures
        tidy(tidy(t)) == tidy(t),
    decreases t.len(),
{
    if t.len() > 0 && is_blank(t[0]) {
        lemma_tidy_again(t.skip(1));
    } else if t.len() > 0 && is_blank(t.last()) {
        lemma_tidy_again(t.drop_last());
    }
}

/// One value is the number that the module reads of it.
proof fn lemma_one_amount(x: Value)
    requires
        !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration),
    ensures
        is_bare(tidied()(x)),
        amount(tidied()(x)) == amount(x),
        !opentide_semantics::number::clocked(one(tidied()(x))),
        !(tidied()(x) is Missing) && !(tidied()(x) is List),
{
    if let Value::Str(t) = x {
        lemma_tidy_again(t);
        lemma_finite(tidy(t));
    }
}

/// A number that a text writes is finite.
proof fn lemma_finite(t: Text)
    ensures
        meaning::terms::written_number(t) == opentide_semantics::text::read_number(t),
{
}

/// The same numbers are among values that are the same numbers.
proof fn lemma_numbers_kept(items: Seq<Value>, f: spec_fn(Value) -> Value)
    requires
        forall|i: int| 0 <= i < items.len() ==> amount(f(#[trigger] items[i])) == amount(items[i]),
    ensures
        numbers_in(items.map_values(f), false) == numbers_in(items, false),
    decreases items.len(),
{
    hide(amount);
    reveal(Seq::filter);
    let has = |x: Value| amount(x) is Some;
    let of = |x: Value| amount(x)->0;
    let made = items.map_values(f);
    lemma_same_filter(items, has, |x: Value| amount(x) is Some);
    lemma_same_filter(made, has, |x: Value| amount(x) is Some);
    assert(numbers_in(items, false) =~= items.filter(has).map_values(of));
    assert(numbers_in(made, false) =~= made.filter(has).map_values(of));
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert forall|i: int| 0 <= i < front.len() implies amount(f(#[trigger] front[i])) == amount(
            front[i],
        ) by {
            assert(front[i] == items[i]);
        }
        lemma_numbers_kept(front, f);
        let before = front.map_values(f);
        assert(made.drop_last() =~= before);
        assert(made.last() == f(x));
        assert(amount(f(items[items.len() - 1])) == amount(x));
        lemma_same_filter(front, has, |x: Value| amount(x) is Some);
        lemma_same_filter(before, has, |x: Value| amount(x) is Some);
        assert(numbers_in(front, false) =~= front.filter(has).map_values(of));
        assert(numbers_in(before, false) =~= before.filter(has).map_values(of));
        if has(x) {
            assert(front.filter(has).push(x).map_values(of) =~= front.filter(has).map_values(
                of,
            ).push(of(x)));
            assert(before.filter(has).push(f(x)).map_values(of) =~= before.filter(has).map_values(
                of,
            ).push(of(x)));
        }
    } else {
        assert(made =~= items);
    }
}

/// What is read of a field that is no time are Splunk's numbers, each as the module reads it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_amounts(known: Column, v: Value)
    requires
        !(known.kind is Time),
        is_held(known, v),
    ensures
        ({
            let read = present(pieces(true, amounts_of(known.kind, v)));
            &&& are_bare(read)
            &&& are_unclocked(read)
            &&& numbers_in(read, false) == numbers_in(values_of(v), false)
            &&& read.len() == values_of(v).len()
        }),
{
    hide(amount);
    hide(is_bare);
    hide(numbers_in);
    let there = |x: Value| !(x is Missing);
    let (f, items) = (tidied(), values_of(v));
    let read = pieces(true, amounts_of(known.kind, v));
    lemma_same_filter(read, there, |v: Value| !(v is Missing));
    if v is Missing {
        reveal_with_fuel(Seq::filter, 2);
        assert(read =~= seq![Value::Missing]);
        assert(seq![Value::Missing].drop_last() =~= Seq::empty());
        assert(present(read) =~= Seq::empty());
        assert(items =~= Seq::empty());
    } else {
        assert(items == listed(v));
        assert forall|i: int| 0 <= i < items.len() implies {
            let x = #[trigger] items[i];
            &&& !(x is Missing) && !(x is List) && !(x is Time) && !(x is Duration)
            &&& is_bare(f(x)) && amount(f(x)) == amount(x)
            &&& !opentide_semantics::number::clocked(one(f(x)))
            &&& !(f(x) is Missing) && !(f(x) is List)
            &&& known.kind is Num ==> f(x) == x
        } by {
            let x = items[i];
            assert(meaning::is_of(known.kind, x));
            if v is List {
                assert(!(v->List_0[i] is Duration));
            }
            lemma_one_amount(x);
        }
        let made = items.map_values(f);
        assert forall|i: int| 0 <= i < made.len() implies there(#[trigger] made[i]) by {
            assert(made[i] == f(items[i]));
        }
        lemma_all_kept(made, there);
        lemma_same_filter(made, there, |v: Value| !(v is Missing));
        assert(present(made) == made);
        assert(read =~= made) by {
            assert(listed(amounts_of(known.kind, v)) =~= made);
            assert forall|i: int| 0 <= i < made.len() implies one(#[trigger] made[i])
                == made[i] by {
                assert(made[i] == f(items[i]));
            }
        }
        assert(present(read) == made);
        lemma_numbers_kept(items, f);
        assert forall|i: int| 0 <= i < made.len() implies is_bare(#[trigger] made[i])
            && !opentide_semantics::number::clocked(one(made[i])) by {
            assert(made[i] == f(items[i]));
        }
    }
}

} // verus!
