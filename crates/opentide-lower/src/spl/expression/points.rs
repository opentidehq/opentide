//! A name without quotes that has points: `a.b` is the fields `a` and `b` put together, and
//! `n.2.5` the field `n` and the number 2.5.
use super::{Val, written};
use crate::called::concat;
use crate::form::Term;
use crate::spl::Lowering;
use crate::spl::table::{Kind, Table};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side};
#[cfg(verus_keep_ghost)]
use super::{Meant, as_tested, asked, number_of, told_val};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_find, together};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{concatenated, is_single};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, as_text_of, name_made, pointed as as_splunk_points};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{On, field};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::all_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, joined, read_number, split, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed};

verus! {

/// Whether no part of a name from a point on reads as a number past every double, which no
/// module has: `n.1e999`.
pub(in crate::spl) open spec fn has_no_infinite(name: Text) -> bool {
    let parts = split(name, "."@);
    forall|i: int|
        0 < i < parts.len() ==> read_number(joined(#[trigger] parts.skip(i), "."@)) == number_of(
            joined(parts.skip(i), "."@),
        )
}

// ---- The parts of a name
/// A text without a point is one part, and one with a point is what stands before it and the
/// parts of the rest.
#[verifier::spinoff_prover]
proof fn lemma_split_point(head: Text, rest: Text)
    requires
        !head.contains('.'),
    ensures
        split(head, "."@) == seq![head],
        split(head.push('.') + rest, "."@) == seq![head] + split(rest, "."@),
{
    reveal_strlit(".");
    let dot = "."@;
    assert(dot =~= seq!['.']);
    lemma_find(head, '.', 0);
    if let Some(n) = find(head, dot, 0) {
        assert(head[n as int] == '.');
    }
    let all = head.push('.') + rest;
    lemma_find(all, '.', 0);
    assert(all[head.len() as int] == '.');
    match find(all, dot, 0) {
        Some(n) => {
            if n < head.len() {
                assert(all[n as int] == head[n as int]);
            }
            assert(n == head.len());
            assert(all.take(n as int) =~= head);
            assert(all.skip(n as int + 1) =~= rest);
        },
        None => {},
    }
}

} // verus!

/// The parts of a name between its points.
#[verus_spec(r =>
    ensures
        views(r@) == split(name@, "."@),
        r@.len() > 0,
)]
fn parts_of(name: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut now = String::new();
    proof! {
        assert(now@ + name@.skip(0) =~= name@);
        assert(views(out@) + split(name@, "."@) =~= split(name@, "."@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == name@,
            !now@.contains('.'),
            views(out@) + split(now@ + name@.skip(iter.index() as int), "."@) == split(name@, "."@),
    ))]
    for c in name.chars() {
        proof_decl! { let ghost (all, last, n) = (views(out@), now@, iter.index() as int); }
        proof! {
            assert(name@.skip(n) =~= seq![c] + name@.skip(n + 1));
        }
        if c == '.' {
            out.push(now);
            now = String::new();
            proof! {
                let rest = name@.skip(n + 1);
                lemma_split_point(last, rest);
                assert(last + name@.skip(n) =~= last.push('.') + rest);
                assert(views(out@) =~= all.push(last));
                assert(now@ + rest =~= rest);
                assert(all + (seq![last] + split(rest, "."@)) =~= all.push(last) + split(rest, "."@));
            }
        } else {
            now.push(c);
            proof! {
                assert(last + name@.skip(n) =~= last.push(c) + name@.skip(n + 1));
                assert forall|i: int| 0 <= i < last.push(c).len() implies last.push(c)[i] != '.' by {
                    if i < last.len() {
                        assert(last.contains(last[i]));
                    }
                }
            }
        }
    }
    proof_decl! { let ghost (all, last) = (views(out@), now@); }
    proof! {
        assert(last + name@.skip(name@.len() as int) =~= last);
        lemma_split_point(last, Seq::empty());
    }
    out.push(now);
    proof! { assert(views(out@) =~= all + seq![last]); }
    out
}

/// The parts from a place on, as they are written.
#[verus_spec(r =>
    requires
        from < parts@.len(),
    ensures
        r@ == joined(views(parts@).skip(from as int), "."@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::single_char_add_str,
        reason = "a text is added, which has a contract"
    )
)]
fn from_point(parts: &[String], from: usize) -> String {
    let mut out = parts[from].clone();
    let mut i = from + 1;
    proof! {
        assert(views(parts@).subrange(from as int, i as int) =~= seq![parts@[from as int]@]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from < i <= parts@.len(),
            out@ == joined(views(parts@).subrange(from as int, i as int), "."@),
        decreases parts@.len() - i,
    ))]
    while i < parts.len() {
        proof! {
            let more = views(parts@).subrange(from as int, i + 1);
            assert(more.drop_last() =~= views(parts@).subrange(from as int, i as int));
            assert(more.last() == parts@[i as int]@);
        }
        out.push_str(".");
        out.push_str(&parts[i]);
        i += 1;
    }
    proof! {
        assert(views(parts@).subrange(from as int, i as int) =~= views(parts@).skip(from as int));
    }
    out
}

verus! {

// ---- What they are put together
/// What a field is to the meaning.
spec fn held(on: On, name: Text) -> Meant {
    Meant { v: field(on, name), ty: Ty::Field }
}

/// Whether some values put together are the text that the meaning's `a` is.
spec fn joins_to(values: Seq<Value>, a: Meant) -> bool {
    values.len() > 0 && match all_texts(values) {
        Some(texts) => is_single(a) && as_text_of(a) == Some(joined(texts, Seq::empty())),
        None => !is_single(a) || as_text_of(a) is None,
    }
}

/// One value is the text it is.
#[verifier::spinoff_prover]
proof fn lemma_joins_one(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        joins_to(seq![side(a)], a),
{
    lemma_side(of, w, at, a);
    let values = seq![side(a)];
    assert(values.drop_last() =~= Seq::empty());
    reveal_with_fuel(all_texts, 2);
    if let Some(text) = as_text(side(a)) {
        assert(all_texts(values)->0 =~= seq![text]);
    }
}

/// One more is put behind them.
#[verifier::spinoff_prover]
proof fn lemma_joins_more(values: Seq<Value>, a: Meant, of: Val, w: World, at: Scope, b: Meant)
    requires
        joins_to(values, a),
        told_val(of, w, at, b),
    ensures
        joins_to(values.push(side(b)), concatenated(a, b)),
        together(values.push(side(b)), Seq::empty()) == concatenated(a, b).v,
{
    lemma_side(of, w, at, b);
    let more = values.push(side(b));
    assert(more.drop_last() =~= values);
    if let (Some(texts), Some(text)) = (all_texts(values), as_text(side(b))) {
        lemma_texts_len(values);
        let all = texts.push(text);
        assert(all.drop_last() =~= texts);
        let none = Seq::<char>::empty();
        assert(joined(all, none) =~= joined(texts, none) + text);
        let made = concatenated(a, b);
        assert(opentide_semantics::value::one(made.v) == made.v);
    }
}

/// As many texts as values.
proof fn lemma_texts_len(values: Seq<Value>)
    ensures
        all_texts(values) matches Some(texts) ==> texts.len() == values.len(),
    decreases values.len(),
{
    if values.len() > 0 {
        lemma_texts_len(values.drop_last());
    }
}

/// What is so far put together of a name is what the meaning has, and what is left of it.
spec fn so_far(
    on: On,
    w: World,
    at: Scope,
    terms: Seq<Term>,
    whole: Meant,
    rest: Seq<Text>,
) -> bool {
    exists|values: Seq<Value>, a: Meant|
        {
            &&& #[trigger] all_worth(w, terms, at, values)
            &&& #[trigger] joins_to(values, a)
            &&& terms.len() >= 2 ==> together(values, Seq::empty()) == a.v && (a.v is Str
                || a.v is Missing) && a.ty is Str
            &&& as_splunk_points(on, a, rest) == whole
        }
}

/// The first field.
#[verifier::spinoff_prover]
proof fn lemma_first_part(on: On, w: World, at: Scope, first: Val, term: Term, parts: Seq<Text>)
    requires
        parts.len() > 0,
        told_val(first, w, at, held(on, parts[0])),
        forall|v: Value| #[trigger]
            worth(w, first.term, at, v) ==> worth(w, term, at, as_tested(first.kind, v)),
    ensures
        so_far(
            on,
            w,
            at,
            seq![term],
            as_splunk_points(on, held(on, parts[0]), parts.skip(1)),
            parts.skip(1),
        ),
{
    let a = held(on, parts[0]);
    lemma_side(first, w, at, a);
    lemma_joins_one(first, w, at, a);
    let values = seq![side(a)];
    assert(worth(w, term, at, side(a)));
    assert(all_worth(w, seq![term], at, values));
}

/// One more part: a field, or the number that all that is left reads as.
#[verifier::spinoff_prover]
proof fn lemma_next_part(
    on: On,
    w: World,
    at: Scope,
    terms: Seq<Term>,
    whole: Meant,
    rest: Seq<Text>,
    of: Val,
    term: Term,
)
    requires
        rest.len() > 0,
        terms.len() > 0,
        so_far(on, w, at, terms, whole, rest),
        match read_number(joined(rest, "."@)) {
            Some(n) => told_val(of, w, at, Meant { v: n, ty: Ty::Num }),
            None => told_val(of, w, at, held(on, rest[0])),
        },
        forall|v: Value| #[trigger]
            worth(w, of.term, at, v) ==> worth(w, term, at, as_tested(of.kind, v)),
    ensures
        so_far(
            on,
            w,
            at,
            terms.push(term),
            whole,
            if read_number(joined(rest, "."@)) is Some {
                Seq::empty()
            } else {
                rest.skip(1)
            },
        ),
{
    let (values, a) = choose|values: Seq<Value>, a: Meant|
        {
            &&& #[trigger] all_worth(w, terms, at, values)
            &&& #[trigger] joins_to(values, a)
            &&& terms.len() >= 2 ==> together(values, Seq::empty()) == a.v && (a.v is Str
                || a.v is Missing) && a.ty is Str
            &&& as_splunk_points(on, a, rest) == whole
        };
    let b = match read_number(joined(rest, "."@)) {
        Some(n) => Meant { v: n, ty: Ty::Num },
        None => held(on, rest[0]),
    };
    lemma_side(of, w, at, b);
    lemma_joins_more(values, a, of, w, at, b);
    assert(worth(w, term, at, side(b)));
    let more = values.push(side(b));
    assert(all_worth(w, terms.push(term), at, more)) by {
        assert forall|i: int| 0 <= i < terms.push(term).len() implies worth(
            w,
            #[trigger] terms.push(term)[i],
            at,
            more[i],
        ) by {
            if i < terms.len() {
                assert(worth(w, terms[i], at, values[i]));
            }
        }
    }
}

/// All of them.
#[verifier::spinoff_prover]
proof fn lemma_all_parts(on: On, w: World, at: Scope, terms: Seq<Term>, whole: Meant, r: Val)
    requires
        terms.len() >= 2,
        so_far(on, w, at, terms, whole, Seq::empty()),
        plainly(r.term.formal()),
        forall|values: Seq<Value>| #[trigger]
            all_worth(w, terms, at, values) ==> worth(
                w,
                r.term,
                at,
                together(values, Seq::empty()),
            ),
        r.kind is Str && !r.list && r.types.text && r.whole_of is None,
    ensures
        told_val(r, w, at, whole),
        whole.ty is Str,
{
    assert(listed(whole.v) == seq![whole.v] || whole.v is List);
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// The fields that the points of a name put together. What follows a point is a number
    /// where the whole rest reads as one: Splunk puts `n` and `2.5` together for `n.2.5`,
    /// never `n`, `2` and `5`.
    #[verus_spec(r =>
        requires
            name@.contains('.'),
        ensures
            r.kind is Str && !r.list && r.check is Str,
            has_no_infinite(name@) ==> forall|on: On, w: World, at: Scope| #[trigger] asked(*self, *table, on, w, at)
                ==> told_val(r, w, at, name_made(on, name@)) && name_made(on, name@).ty is Str,
    )]
    pub(super) fn pointed(&self, name: &str, table: &Table) -> Val {
        let parts = parts_of(name);
        proof_decl! { let ghost all = views(parts@); }
        let first = self.field(&parts[0], table);
        let mut terms = vec![first.plain()];
        proof! {
            lemma_two_parts(name@);
            assert(terms@ =~= seq![terms@[0]]);
            assert forall|on: On, w: World, at: Scope| #[trigger] asked(*self, *table, on, w, at)
                implies so_far(on, w, at, terms@, name_made(on, name@), all.skip(1)) by {
                lemma_field_told(*self, *table, on, w, at, all[0], first);
                lemma_first_part(on, w, at, first, terms@[0], all);
            }
        }
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all == views(parts@),
                all == split(name@, "."@),
                1 <= i <= parts@.len(),
                terms@.len() == i,
                parts@.len() >= 2,
                has_no_infinite(name@) ==> forall|on: On, w: World, at: Scope| #[trigger] asked(*self, *table, on, w, at)
                    ==> so_far(on, w, at, terms@, name_made(on, name@), all.skip(i as int)),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            proof_decl! { let ghost before = terms@; }
            let rest = from_point(&parts, i);
            let number = written(&rest);
            let last = matches!(number.kind, Kind::Num);
            let next = if last {
                number
            } else {
                self.field(&parts[i], table)
            };
            terms.push(next.plain());
            proof! {
                let left = all.skip(i as int);
                assert(left.skip(1) =~= all.skip(i + 1));
                assert(left[0] == all[i as int]);
                assert forall|on: On, w: World, at: Scope| #[trigger] asked(*self, *table, on, w, at) && has_no_infinite(name@)
                    implies so_far(on, w, at, terms@, name_made(on, name@), if last { Seq::empty() } else { all.skip(i + 1) }) by {
                    assert(read_number(joined(left, "."@)) == number_of(joined(left, "."@)));
                    if last {
                        let v = number_of(joined(left, "."@))->0;
                        assert(worth(w, next.term, at, v));
                        assert(listed(v) == seq![v]);
                        assert(told_val(next, w, at, Meant { v, ty: Ty::Num }));
                    } else {
                        lemma_field_told(*self, *table, on, w, at, all[i as int], next);
                    }
                    lemma_next_part(on, w, at, before, name_made(on, name@), left, next, terms@.last());
                }
            }
            if last {
                return self.all_parts(terms, name, table);
            }
            i += 1;
        }
        proof! { assert(all.skip(i as int) =~= Seq::empty()); }
        self.all_parts(terms, name, table)
    }

    /// The text of all its parts.
    #[verus_spec(r =>
        requires
            terms@.len() >= 2,
            has_no_infinite(name@) ==> forall|on: On, w: World, at: Scope| #[trigger] asked(*self, *table, on, w, at)
                ==> so_far(on, w, at, terms@, name_made(on, name@), Seq::empty()),
        ensures
            r.kind is Str && !r.list && r.check is Str,
            has_no_infinite(name@) ==> forall|on: On, w: World, at: Scope| #[trigger] asked(*self, *table, on, w, at)
                ==> told_val(r, w, at, name_made(on, name@)) && name_made(on, name@).ty is Str,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            clippy::unused_self,
            reason = "the contract names them"
        )
    )]
    fn all_parts(&self, terms: Vec<Term>, name: &str, table: &Table) -> Val {
        proof_decl! { let ghost given = terms@; }
        let r = Val::made(concat(terms), Kind::Str);
        proof! {
            assert forall|on: On, w: World, at: Scope| #[trigger] asked(*self, *table, on, w, at) && has_no_infinite(name@)
                implies told_val(r, w, at, name_made(on, name@)) && name_made(on, name@).ty is Str by {
                lemma_all_parts(on, w, at, given, name_made(on, name@), r);
            }
        }
        r
    }
}

verus! {

/// A name with a point has two parts at least.
#[verifier::spinoff_prover]
proof fn lemma_two_parts(name: Text)
    requires
        name.contains('.'),
    ensures
        split(name, "."@).len() >= 2,
{
    reveal_strlit(".");
    assert("."@ =~= seq!['.']);
    lemma_find(name, '.', 0);
    let i = choose|i: int| 0 <= i < name.len() && name[i] == '.';
    let n = find(name, "."@, 0)->0;
    lemma_split_some(name.skip(n as int + 1));
}

proof fn lemma_split_some(s: Text)
    ensures
        split(s, "."@).len() >= 1,
{
}

} // verus!
