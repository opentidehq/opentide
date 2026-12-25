//! What every part of a filter is made with: what the query says of the rows at
//! hand, the names of what is open, and the box of what no page gives a meaning.
//!
//! What is proved: each of these is true of a row exactly when `meaning` says so,
//! in every world a module is read in.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{column, lemma_one_is_settled};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::names_of;
use super::column::{Column, Holds, Shown};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Cut, Named, open_name, other, some_value, source_at, unsaid, unsaid_of, value_of,
    word_of,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, argument_says, box_says, case_says, compares, each, lemma_plain_options,
    lemma_test, op_says, plainly, put_in, says, says_term, terms_say,
};
use crate::placed::{plain_term, put, term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::fields::{
    held, hits, lemma_any_value, lemma_held_tells, lemma_open_option, lemma_open_taken,
    lemma_open_term_taken, lemma_param_gives, usual_but_lists,
};
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_event_box_gives, lemma_field_box_gives};
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, gives, lemma_plain_gives, lemma_settle_tells, lemma_text_worth, lemma_truth_tells,
    meets, second, tells, true_when, worth,
};
use crate::words::{As, Depends, Elements, OnFailure, Repeats, Truth};

/// The parameter that a `FOREACH` gives its value by.
#[verus_verify]
pub const GIVEN: &str = "v";

/// What lowers a filter.
#[verus_verify]
pub struct Lower<'l, 'q> {
    /// What it is told and asks for places.
    pub s: &'l Session<'q>,
    /// The text of the query.
    pub query: &'q str,
    /// The field of the `FOREACH` around it.
    pub each: Option<&'l str>,
    /// The names that a statement before this one gave the rows.
    pub shown: &'l Shown,
}

verus! {

/// The three ways to cut a text into words, as a module names them.
pub open spec fn cut_name(of: Cut) -> Text {
    match of {
        Cut::Joined => "exabeam_joined"@,
        Cut::Split => "exabeam_split"@,
        Cut::Underscore => "exabeam_underscore"@,
    }
}

/// Whether a module declares all three.
pub open spec fn declared(own: Map<Text, Text>) -> bool {
    forall|of: Cut| #[trigger] own.contains_pair(cut_name(of), word_of(of))
}

impl Lower<'_, '_> {
    /// Whether a filter is asked of the row that a module reads there.
    pub open spec fn fits(self, q: Asked, w: World, at: Scope) -> bool {
        &&& q.env == w.env
        &&& admits(w.module, w.env)
        &&& declared(w.module.tokenizers)
        &&& q.query == self.query@
        &&& q.row == at.row
        &&& q.shown == names_of(self.shown.names@)
        &&& q.closed == self.shown.closed
        &&& match (self.each, q.each) {
            (None, None) => true,
            // A list is given one element at a time.
            (Some(field), Some((name, v))) => name == field@ && is_given(at, v) && !(one(
                v,
            ) is List),
            _ => false,
        }
    }
}

/// The value of the `FOREACH` around a filter.
pub open spec fn value_given(q: Asked) -> Value {
    match q.each {
        Some((_, v)) => v,
        None => Value::Missing,
    }
}

/// Whether the parameter has this value there.
pub open spec fn is_given(at: Scope, v: Value) -> bool {
    at.params.contains_pair("v"@, v)
}

/// Whether a test asks this, before anything is said of what puts it together.
pub open spec fn asks_so(p: means::Test, op: Op, to: Option<As>) -> bool {
    &&& op_says(op, p.op)
    &&& case_says(op, p.case)
    &&& p.convert == match to {
        Some(to) => Some(means::Choice::Set(to)),
        None => None,
    }
}

/// Whether a value is so beside one of some others.
pub open spec fn beside_one(w: World, p: means::Test, v: Value, of: Seq<Value>) -> bool {
    exists|i: int|
        0 <= i < of.len() && compare(w.env, w.module.tokenizers, p, v, #[trigger] of[i]) is True
}

/// Whether some terms have these values, none of them a list.
pub open spec fn each_worth(w: World, of: Seq<Term>, at: Scope, values: Seq<Value>) -> bool {
    &&& of.len() == values.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> worth(w, #[trigger] of[i], at, values[i]) && !(one(values[i]) is List)
}

/// The value a term of a field has, a list of one being its element.
pub open spec fn reads(w: World, of: Term, at: Scope, v: Value) -> bool {
    exists|own: Value| #[trigger] worth(w, of, at, own) && one(own) == v
}

/// A test to which a conversion and a way with lists are added has them, and
/// for the others what a test has that names none.
proof fn lemma_made(
    parts: Seq<formal::Json>,
    of: formal::Json,
    op: Op,
    values: formal::Json,
    to: Option<As>,
    lists: formal::Json,
    p: means::Predicate,
)
    requires
        parts.len() == 3,
        compares(parts[0], of, op, values, Truth::False.formal()),
        match to {
            Some(to) => put_in(parts[0], "as"@, to.formal(), parts[1]),
            None => parts[1] == parts[0],
        },
        put_in(parts[1], "elements"@, lists, parts[2]),
        says(parts[2], p),
    ensures
        p matches means::Predicate::Test(t) && asks_so(t, op, to) && usual_but_lists(t)
            && says_term(of, t.test) && terms_say(values, t.values)
            && form::option::<Elements>(lists) == Some(t.elements),
{
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let (first, last, missing) = (parts[0], parts[2], Truth::False.formal());
    lemma_plain_options(first, of, op, values, missing);
    lemma_test(first, last, of, op, values, missing, p);
    Truth::False.lemma_reads();
    if let Some(to) = to {
        to.lemma_reads();
    }
}

/// Two tests that ask the same compare alike.
proof fn lemma_same_asked(w: World, p: means::Test, t: means::Test, op: Op, to: Option<As>)
    requires
        asks_so(p, op, to),
        asks_so(t, op, to),
    ensures
        forall|a: Value, b: Value| #[trigger]
            compare(w.env, w.module.tokenizers, p, a, b) == compare(
                w.env,
                w.module.tokenizers,
                t,
                a,
                b,
            ),
{
    assert(p.op == t.op);
    assert(p.case == t.case);
}

/// What is beside one of some values is what meets one of them.
proof fn lemma_beside_hits(
    w: World,
    p: means::Test,
    t: means::Test,
    of: Seq<Value>,
    values: Seq<Value>,
)
    requires
        forall|a: Value, b: Value| #[trigger]
            compare(w.env, w.module.tokenizers, p, a, b) == compare(
                w.env,
                w.module.tokenizers,
                t,
                a,
                b,
            ),
    ensures
        (exists|i: int| 0 <= i < of.len() && beside_one(w, p, #[trigger] of[i], values)) == (exists|
            i: int,
        |
            0 <= i < of.len() && hits(w, t, #[trigger] of[i], values)),
{
    assert forall|a: Value| #[trigger] beside_one(w, p, a, values) == hits(w, t, a, values) by {
        if beside_one(w, p, a, values) {
            let j = choose|j: int|
                0 <= j < values.len() && compare(
                    w.env,
                    w.module.tokenizers,
                    p,
                    a,
                    #[trigger] values[j],
                ) is True;
            assert(meets(w, t, a, values[j]));
        }
        if hits(w, t, a, values) {
            let j = choose|j: int| 0 <= j < values.len() && #[trigger] meets(w, t, a, values[j]);
            assert(compare(w.env, w.module.tokenizers, p, a, values[j]) is True);
        }
    }
    if exists|i: int| 0 <= i < of.len() && beside_one(w, p, #[trigger] of[i], values) {
        let i = choose|i: int| 0 <= i < of.len() && beside_one(w, p, #[trigger] of[i], values);
        assert(hits(w, t, of[i], values));
    }
    if exists|i: int| 0 <= i < of.len() && hits(w, t, #[trigger] of[i], values) {
        let i = choose|i: int| 0 <= i < of.len() && hits(w, t, #[trigger] of[i], values);
        assert(beside_one(w, p, of[i], values));
    }
}

/// A test made of these terms tells what [`held`] says of their values.
proof fn lemma_made_tells(
    w: World,
    t: means::Test,
    at: Scope,
    of: Term,
    own: Value,
    given: Seq<Term>,
    values: Seq<Value>,
)
    requires
        usual_but_lists(t),
        taken(w.env, t.elements) is Any || taken(w.env, t.elements) is Whole,
        says_term(of.formal(), t.test),
        terms_say(each(given), t.values),
        worth(w, of, at, own),
        each_worth(w, given, at, values),
    ensures
        tells(w, means::Predicate::Test(t), at, held(w, t, own, values)),
{
    assert forall|i: int| 0 <= i < values.len() implies gives(
        w,
        #[trigger] t.values[i],
        at,
        values[i],
    ) by {
        assert(each(given)->List_0[i] == given[i].formal());
        assert(worth(w, given[i], at, values[i]));
    }
    assert forall|i: int| 0 <= i < values.len() implies !(one(#[trigger] values[i]) is List) by {
        assert(worth(w, given[i], at, values[i]));
    }
    lemma_held_tells(w, t, at, own, values);
}

} // verus!

/// Declares the three ways to cut a text into words.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
        final(s).set_aside() == old(s).set_aside(),
        old(s).cuts() == Map::<Seq<char>, Seq<char>>::empty() || declared(old(s).cuts())
            ==> declared(final(s).cuts()),
)]
pub fn cuts(s: &mut Session<'_>) {
    s.tokenizer(
        "exabeam_joined",
        r"[^\x00-\x2c\x2e\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+",
    );
    s.tokenizer("exabeam_split", r"[^\x00-\x2f\x3a-\x40\x5b-\x60\x7b-\x7f]+");
    s.tokenizer(
        "exabeam_underscore",
        r"[^\x00-\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+",
    );
    proof! {
        reveal_strlit("exabeam_joined");
        reveal_strlit("exabeam_split");
        reveal_strlit("exabeam_underscore");
        let (first, last) = (old(s).cuts(), s.cuts());
        if first == Map::<Seq<char>, Seq<char>>::empty() || declared(first) {
            assert forall|of: Cut| #[trigger] last.contains_pair(cut_name(of), word_of(of)) by {
                if declared(first) {
                    assert(first.contains_pair(cut_name(Cut::Joined), word_of(Cut::Joined)));
                    assert(first.contains_pair(cut_name(Cut::Split), word_of(Cut::Split)));
                    assert(first.contains_pair(cut_name(Cut::Underscore), word_of(Cut::Underscore)));
                    assert(first.contains_pair(cut_name(of), word_of(of)));
                }
            }
        }
    }
}

/// Why a value is open.
#[verus_spec(r => ensures r.name() == open_name(name@))]
pub fn unknown(name: &str) -> Unknown {
    let mut id = "exabeam:".to_owned();
    id.push_str(name);
    proof! { assert(id@ =~= open_name(name@)); }
    Unknown::new(&id, &because(name))
}

/// What the profile says of it.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    super::profile().map_or_else(|wrong| wrong.0.clone(), |of| of.unknown(name).reason)
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A field.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> reads(w, r, s, value_of(q, of.means())),
            // A column's value is no list of one already.
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && of.unsaid is None ==> worth(w, r, s, value_of(q, of.means())),
    )]
    pub fn read(&self, of: &Column, at: ByteSpan) -> Term {
        let written = of.term();
        proof_decl! { let ghost made = written; }
        let r = term(self.s, written, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies reads(w, r, s, value_of(q, of.means())) by {
                let own = match of.unsaid {
                    Some(why) => (w.env.opened)(why.name()).value,
                    None => one(column(Value::Map(s.row), of.name@)),
                };
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, own) by {
                    assert(says_term(made.formal(), x));
                    if of.unsaid is Some {
                        lemma_any_value(w, x->Open_0, s);
                    } else {
                        lemma_plain_gives(w, x, s, own);
                    }
                }
                lemma_one_is_settled(column(Value::Map(s.row), of.name@));
                assert(worth(w, r, s, own));
            }
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && of.unsaid is None implies worth(w, r, s, value_of(q, of.means())) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, value_of(q, of.means())) by {
                    assert(says_term(made.formal(), x));
                    lemma_plain_gives(w, x, s, value_of(q, of.means()));
                }
            }
        }
        r
    }

    /// A test of what a term gives against some values, with what a tested list
    /// does.
    #[verus_spec(r =>
        ensures
            forall|x: means::Predicate| #[trigger] says(r.formal(), x) ==> (x matches means::Predicate::Test(t)
                && asks_so(t, op, to) && usual_but_lists(t) && says_term(of.formal(), t.test)
                && terms_say(each(values@), t.values) && form::option::<Elements>(lists.formal()) == Some(t.elements)),
    )]
    pub fn compared(
        &self,
        of: Term,
        op: Op,
        to: Option<As>,
        values: Vec<Term>,
        lists: Choice<Elements>,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost (tested, asked, given, how) = (of, op, values@, lists); }
        let first = Predicate::test(of, op, values, Truth::False);
        proof_decl! { let ghost start = first.formal(); }
        let second = match to {
            Some(to) => first.converted(to),
            None => first,
        };
        proof_decl! { let ghost middle = second.formal(); }
        let made = second.elements(lists);
        let r = put(self.s, made, at);
        proof! {
            assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies (x matches means::Predicate::Test(t)
                && asks_so(t, asked, to) && usual_but_lists(t) && says_term(tested.formal(), t.test)
                && terms_say(each(given), t.values) && form::option::<Elements>(how.formal()) == Some(t.elements)) by {
                assert(says(made.formal(), x));
                lemma_made(seq![start, middle, made.formal()], tested.formal(), asked, each(given), to, how.formal(), x);
            }
        }
        r
    }

    /// A test of a field against one of some values, true of what is so for one of
    /// its own.
    #[verus_spec(r =>
        ensures
            forall|x: means::Predicate| #[trigger] says(r.formal(), x) ==> (x matches means::Predicate::Test(t) && asks_so(t, op, to)),
            forall|q: Asked, w: World, s: Scope, p: means::Test, vs: Seq<Value>|
                #![trigger self.fits(q, w, s), each_worth(w, values@, s, vs), asks_so(p, op, to)]
                self.fits(q, w, s) && each_worth(w, values@, s, vs) && asks_so(p, op, to) ==> true_when(w, r, s, some_value(q, of.means(), |v: Value| beside_one(w, p, v, vs))),
    )]
    pub fn test(
        &self,
        of: &Column,
        op: Op,
        to: Option<As>,
        values: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        let read = self.read(of, at);
        let list = matches!(of.holds, Holds::List);
        proof_decl! { let ghost mut why: Option<Unknown> = None; }
        let lists = if list {
            let open = unknown("list_elements");
            proof! { why = Some(open); }
            Choice::open(&open, Elements::Any, Elements::Whole)
        } else {
            Choice::of(Elements::Any)
        };
        proof_decl! { let ghost (tested, asked, given, how) = (read, op, values@, lists); }
        let r = self.compared(read, op, to, values, lists, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, p: means::Test, vs: Seq<Value>|
                #![trigger self.fits(q, w, s), each_worth(w, given, s, vs), asks_so(p, asked, to)]
                self.fits(q, w, s) && each_worth(w, given, s, vs) && asks_so(p, asked, to) implies true_when(w, r, s, some_value(q, of.means(), |v: Value| beside_one(w, p, v, vs))) by {
                let holds = some_value(q, of.means(), |v: Value| beside_one(w, p, v, vs));
                let value = value_of(q, of.means());
                assert(reads(w, tested, s, value));
                let own = choose|own: Value| #[trigger] worth(w, tested, s, own) && one(own) == value;
                assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    let whole = list && other(q, "list_elements"@);
                    if list {
                        lemma_open_option(why->0, Elements::Any, Elements::Whole, t.elements);
                        assert(taken(w.env, t.elements) == if whole { Elements::Whole } else { Elements::Any });
                    } else {
                        Elements::Any.lemma_reads();
                    }
                    lemma_made_tells(w, t, s, tested, own, given, vs);
                    lemma_same_asked(w, p, t, asked, to);
                    if whole {
                        if beside_one(w, p, value, vs) {
                            let j = choose|j: int| 0 <= j < vs.len() && compare(w.env, w.module.tokenizers, p, value, #[trigger] vs[j]) is True;
                            assert(meets(w, t, value, vs[j]));
                        }
                        if hits(w, t, value, vs) {
                            let j = choose|j: int| 0 <= j < vs.len() && #[trigger] meets(w, t, value, vs[j]);
                            assert(compare(w.env, w.module.tokenizers, p, value, vs[j]) is True);
                        }
                    } else {
                        lemma_beside_hits(w, p, t, listed(value), vs);
                    }
                    assert(held(w, t, own, vs) == holds);
                }
            }
        }
        r
    }

    /// The same of what a term gives: some element of it.
    #[verus_spec(r =>
        ensures
            forall|x: means::Predicate| #[trigger] says(r.formal(), x) ==> (x matches means::Predicate::Test(t) && asks_so(t, op, to)),
            forall|w: World, s: Scope, own: Value, p: means::Test, vs: Seq<Value>|
                #![trigger worth(w, of, s, own), each_worth(w, values@, s, vs), asks_so(p, op, to)]
                worth(w, of, s, own) && each_worth(w, values@, s, vs) && asks_so(p, op, to) ==> true_when(w, r, s, exists|i: int| 0 <= i < listed(one(own)).len() && beside_one(w, p, #[trigger] listed(one(own))[i], vs)),
    )]
    pub fn test_of(
        &self,
        of: Term,
        op: Op,
        to: Option<As>,
        values: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        let lists = Choice::of(Elements::Any);
        proof_decl! { let ghost (tested, asked, given) = (of, op, values@); }
        let r = self.compared(of, op, to, values, lists, at);
        proof! {
            assert forall|w: World, s: Scope, own: Value, p: means::Test, vs: Seq<Value>|
                #![trigger worth(w, tested, s, own), each_worth(w, given, s, vs), asks_so(p, asked, to)]
                worth(w, tested, s, own) && each_worth(w, given, s, vs) && asks_so(p, asked, to) implies true_when(w, r, s, exists|i: int| 0 <= i < listed(one(own)).len() && beside_one(w, p, #[trigger] listed(one(own))[i], vs)) by {
                let holds = exists|i: int| 0 <= i < listed(one(own)).len() && beside_one(w, p, #[trigger] listed(one(own))[i], vs);
                assert forall|x: means::Predicate| #[trigger] says(r.formal(), x) implies tells(w, x, s, holds) by {
                    let t = x->Test_0;
                    Elements::Any.lemma_reads();
                    lemma_made_tells(w, t, s, tested, own, given, vs);
                    lemma_same_asked(w, p, t, asked, to);
                    lemma_beside_hits(w, p, t, listed(one(own)), vs);
                    assert(held(w, t, own, vs) == holds);
                }
            }
        }
        r
    }

    /// The value of the `FOREACH`.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && q.each is Some ==> worth(w, r, s, value_given(q)),
    )]
    pub fn given(&self, at: ByteSpan) -> Term {
        let param = Term::param(GIVEN);
        proof_decl! { let ghost made = param; }
        let r = plain_term(self.s, param, at);
        proof! {
            reveal_strlit("v");
            assert(GIVEN@ =~= "v"@);
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && q.each is Some implies worth(w, r, s, value_given(q)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, value_given(q)) by {
                    assert(says_term(made.formal(), x));
                    lemma_param_gives(w, "v"@, s, value_given(q));
                }
            }
        }
        r
    }

    /// A form nobody lowers: whether it finds the event is for Exabeam to say, from
    /// the event, the query's own text and the value of the `FOREACH`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, unsaid(q, name@, at)),
    )]
    pub fn boxed(&self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        self.boxed_of(name, why, source(self.query, at), at)
    }

    /// The same from a part of the form.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, unsaid_of(q, name@, form@)),
    )]
    pub fn boxed_of(&self, name: &str, why: Why, form: &str, at: ByteSpan) -> Predicate {
        let written = Term::text(form);
        let text = plain_term(self.s, written, at);
        proof_decl! { let ghost said = text; }
        let mut args = vec![Argument::Row, Argument::Of(text)];
        let each = self.each.is_some();
        proof_decl! { let ghost mut passed: Option<Term> = None; }
        if each {
            let value = self.given(at);
            proof! { passed = Some(value); }
            args.push(Argument::Of(value));
        }
        let mut of = Boxed::new(name, why, args);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let call = term(self.s, Term::boxed(of), at);
        let truth = Predicate::truth(call);
        let settled = Predicate::settle(truth);
        let r = put(self.s, settled, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, unsaid_of(q, name@, form@)) by {
                let row = Value::Map(visible(s.row));
                let v = Value::Str(form@);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, unsaid_of(q, name@, form@)) by {
                    let inner = *p->Settle_0;
                    let x = inner->Truth_0;
                    let call = x->Opaque_0;
                    assert(says(truth.formal(), inner));
                    assert(box_says(asked, call));
                    assert(argument_says(asked.args@[0], call.args[0]));
                    assert(argument_says(asked.args@[1], call.args[1]));
                    lemma_text_worth(w, said, s, form@);
                    let args = match q.each {
                        Some((_, given)) => seq![row, v].push(given),
                        None => seq![row, v],
                    };
                    if each {
                        let u = value_given(q);
                        assert(argument_says(asked.args@[2], call.args[2]));
                        assert(worth(w, passed->0, s, u));
                        lemma_field_box_gives(w, call, s, v, u);
                        assert(args =~= seq![row, v, u]);
                    } else {
                        lemma_event_box_gives(w, call, s, v);
                    }
                    lemma_truth_tells(w, x, s, answer(w.env, name@, args));
                    lemma_settle_tells(w, inner, s, unsaid_of(q, name@, form@));
                }
            }
        }
        r
    }

    /// One of two, nobody says which. Of the one that is not meant nothing is asked.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, x: bool|
                #![trigger self.fits(q, w, s), true_when(w, a, s, x)]
                self.fits(q, w, s) && !other(q, name@) && true_when(w, a, s, x) ==> true_when(w, r, s, x),
            forall|q: Asked, w: World, s: Scope, y: bool|
                #![trigger self.fits(q, w, s), true_when(w, b, s, y)]
                self.fits(q, w, s) && other(q, name@) && true_when(w, b, s, y) ==> true_when(w, r, s, y),
    )]
    pub fn either(&self, name: &str, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        let why = unknown(name);
        let of = Predicate::open(&why, a, b);
        let r = put(self.s, of, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, x: bool|
                #![trigger self.fits(q, w, s), true_when(w, a, s, x)]
                self.fits(q, w, s) && !other(q, name@) && true_when(w, a, s, x) implies true_when(w, r, s, x) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, x) by {
                    assert(says(of.formal(), p));
                    let open = p->Open_0;
                    assert(says(a.formal(), open.candidates->0[0]));
                    lemma_open_taken(w, open, s, x);
                }
            }
            assert forall|q: Asked, w: World, s: Scope, y: bool|
                #![trigger self.fits(q, w, s), true_when(w, b, s, y)]
                self.fits(q, w, s) && other(q, name@) && true_when(w, b, s, y) implies true_when(w, r, s, y) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, y) by {
                    assert(says(of.formal(), p));
                    let open = p->Open_0;
                    assert(says(b.formal(), open.candidates->0[1]));
                    lemma_open_taken(w, open, s, y);
                }
            }
        }
        r
    }

    /// The same of two terms.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.fits(q, w, s), worth(w, a, s, v)]
                self.fits(q, w, s) && !other(q, name@) && worth(w, a, s, v) ==> worth(w, r, s, v),
            forall|q: Asked, w: World, s: Scope, u: Value|
                #![trigger self.fits(q, w, s), worth(w, b, s, u)]
                self.fits(q, w, s) && other(q, name@) && worth(w, b, s, u) ==> worth(w, r, s, u),
    )]
    pub fn either_term(&self, name: &str, a: Term, b: Term, at: ByteSpan) -> Term {
        let why = unknown(name);
        proof_decl! { let ghost (first, other_one) = (a, b); }
        let of = Term::open(&why, a, b);
        proof_decl! { let ghost made = of; }
        let r = term(self.s, of, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.fits(q, w, s), worth(w, first, s, v)]
                self.fits(q, w, s) && !other(q, name@) && worth(w, first, s, v) implies worth(w, r, s, v) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                    assert(says_term(made.formal(), x));
                    let open = x->Open_0;
                    assert(says_term(first.formal(), open.candidates->0[0]));
                    lemma_open_term_taken(w, open, s, v);
                }
            }
            assert forall|q: Asked, w: World, s: Scope, u: Value|
                #![trigger self.fits(q, w, s), worth(w, other_one, s, u)]
                self.fits(q, w, s) && other(q, name@) && worth(w, other_one, s, u) implies worth(w, r, s, u) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, u) by {
                    assert(says_term(made.formal(), x));
                    let open = x->Open_0;
                    assert(says_term(other_one.formal(), open.candidates->0[1]));
                    lemma_open_term_taken(w, open, s, u);
                }
            }
        }
        r
    }
}

/// The text of a place of a query.
// unproved(library): it cuts the text at bytes, which the parser gave
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == source_at(query@, at))]
pub fn source(query: &str, at: ByteSpan) -> &str {
    query.get(at.start..at.end).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reason_is_the_profiles() {
        let of = super::super::profile().unwrap();
        for name in ["list_elements", "folding", "field_words", "text_underscore"] {
            assert_eq!(because(name), of.unknown(name).reason);
        }
    }

    #[test]
    fn the_text_of_a_place_is_the_querys() {
        assert_eq!(source("a:é b", ByteSpan::new(2, 4)), "é");
        // A place that no parser gives: past the end, or inside a character.
        assert_eq!(source("a:é b", ByteSpan::new(2, 9)), "");
        assert_eq!(source("a:é b", ByteSpan::new(3, 4)), "");
    }
}
