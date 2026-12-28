//! What every part of a filter is made with: what the query says of an event, the names
//! of what is open, and the box of what no page gives a meaning.
//!
//! What is proved: each of these is true of an event exactly when `meaning` says so, in
//! every world a module is read in.
use opentide_core::ByteSpan;
use opentide_mir::Json;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Ask, Env, Fate, Reply, RunId, Scope, Site, each as each_fate, taken,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term as value_of_term, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_arguments, lemma_box, nth_argument};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, duration_text, in_units, int_text, units};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, OnFail};
use vstd::prelude::*;

use super::calls::characters;
use super::kind::Kind;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, open_name, other, source_at, steady, unsaid, unsaid_so};
#[cfg(verus_keep_ghost)]
use crate::called::{
    all_worth, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::clock::lemma_length;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Predicate, Term, Unknown, Why, under};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, argument_says, arguments_say, box_says, call_json, each, lemma_json, plainly, says,
    says_term, terms_say,
};
use crate::placed::{put, term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::fields::{lemma_open_option, lemma_open_taken, lemma_open_term_taken};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_event_box_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, answer, gives, lemma_box_gives, lemma_constant_worth, lemma_each, lemma_plain_gives,
    lemma_text_worth, lemma_truth_tells, tells, true_when, value_in, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Kind as Type;
use crate::words::{Case, Depends, OnFailure, Repeats};

/// What lowers a filter.
#[verus_verify]
pub struct Lower<'l, 'q> {
    /// What it is told and asks for places.
    pub s: &'l Session<'q>,
    /// The text of the query.
    pub query: &'q str,
    /// The language that the names of what is open begin with.
    pub language: &'static str,
    /// What gives the values that each subquery of a hunt found.
    pub found: &'l [Term],
}

verus! {

/// Whether a name is one the lowering gives a value it reads twice: a query writes no
/// name that begins with `$`.
pub open spec fn hidden(name: Seq<char>) -> bool {
    name.len() > 0 && name[0] == '$'
}

/// The elements of a scope that a query can name.
pub open spec fn nameable(here: Map<Seq<char>, Value>) -> Map<Seq<char>, Value> {
    here.restrict(here.dom().filter(|k: Seq<char>| !hidden(k)))
}

/// Whether what is asked has the elements of a scope that a query can name, and no others.
pub open spec fn asked_of(of: Map<Seq<char>, Value>, here: Map<Seq<char>, Value>) -> bool {
    &&& forall|k: Seq<char>| #[trigger] of.contains_key(k) <==> here.contains_key(k) && !hidden(k)
    &&& forall|k: Seq<char>| #[trigger] of.contains_key(k) ==> of[k] == here[k]
}

/// Whether two scopes have the same elements that a query can name.
pub open spec fn same_named(a: Map<Seq<char>, Value>, b: Map<Seq<char>, Value>) -> bool {
    forall|k: Seq<char>|
        #![trigger a.contains_key(k)]
        #![trigger b.contains_key(k)]
        !hidden(k) ==> (a.contains_key(k) <==> b.contains_key(k)) && (a.contains_key(k) ==> a[k]
            == b[k])
}

/// What is asked of a scope is asked of one with the same elements that a query can name.
pub proof fn lemma_same_named(
    of: Map<Seq<char>, Value>,
    a: Map<Seq<char>, Value>,
    b: Map<Seq<char>, Value>,
)
    requires
        asked_of(of, a),
        same_named(a, b),
    ensures
        asked_of(of, b),
{
    assert forall|k: Seq<char>| #[trigger]
        of.contains_key(k) <==> b.contains_key(k) && !hidden(k) by {
        if !hidden(k) {
            assert(a.contains_key(k) <==> b.contains_key(k));
        }
    }
    assert forall|k: Seq<char>| #[trigger] of.contains_key(k) implies of[k] == b[k] by {
        assert(a.contains_key(k) && !hidden(k));
    }
}

impl Lower<'_, '_> {
    /// Whether a filter is asked of the row that a module reads there.
    pub open spec fn fits(self, q: Asked, w: World, here: Scope) -> bool {
        &&& q.env == w.env
        &&& q.own == w.module.tokenizers
        &&& admits(w.module, w.env)
        &&& steady(w.env)
        &&& q.query == self.query@
        &&& q.language == self.language@
        &&& q.row == here.row
        &&& q.run == w.run
        &&& asked_of(q.elements, here.elements)
        &&& q.found.len() == self.found@.len()
        &&& forall|i: int, there: Scope|
            0 <= i < q.found.len() ==> #[trigger] worth(w, self.found@[i], there, q.found[i])
    }

    /// Whether a term has this value, of every event.
    pub open spec fn gives(self, r: Term, v: spec_fn(Asked) -> Value) -> bool {
        forall|q: Asked, w: World, here: Scope| #[trigger]
            self.fits(q, w, here) ==> worth(w, r, here, v(q))
    }

    /// Whether a predicate is true of just these events.
    pub open spec fn finds(self, r: Predicate, so: spec_fn(Asked) -> bool) -> bool {
        forall|q: Asked, w: World, here: Scope| #[trigger]
            self.fits(q, w, here) ==> true_when(w, r, here, so(q))
    }
}

/// The function that makes a time the number of its nanoseconds.
spec fn counting() -> means::Function {
    means::Function::Cast {
        to: Type::Int,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: Some(1),
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// Its value is the one `meaning` names.
proof fn lemma_counting(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, counting(), seq![v], false, inner) == Fate::<Value>::Ok(meaning::counted(e, v)),
{
    reveal(call);
    reveal(opentide_semantics::function::function);
}

/// An element is its value, and nothing where none is at hand.
proof fn lemma_element_gives(w: World, name: Seq<char>, at: Scope, v: Value)
    requires
        v == (if at.elements.contains_key(name) {
            at.elements[name]
        } else {
            Value::Missing
        }),
    ensures
        gives(w, means::Term::Element(name), at, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (value_of_term(
        w,
        means::Term::Element(name),
        here,
    ) matches Ok(u) && u == v) by {
        reveal(value_of_term);
    }
}

/// The call of it, as it is written, is read as it.
proof fn lemma_counting_made(of: Term, first: Term, second: Term, r: Term)
    requires
        first.formal() == call_json("cast"@, each(seq![of])),
        crate::made::put_in(first.formal(), "to"@, Type::Int.formal(), second.formal()),
        crate::made::put_in(second.formal(), "unit"@, formal::Json::Str("1ns"@), r.formal()),
    ensures
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && f
                == counting() && terms_say(each(seq![of]), xs)),
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("to");
    reveal_strlit("unit");
    reveal_strlit("on_fail");
    reveal_strlit("fraction");
    let args = each(seq![of]);
    lemma_calls("cast"@, args);
    lemma_option(first.formal(), "cast"@, args, "to"@, Type::Int.formal(), second.formal());
    lemma_option(second.formal(), "cast"@, args, "unit"@, formal::Json::Str("1ns"@), r.formal());
    Type::Int.lemma_reads();
    lemma_nanosecond();
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(f, xs, false) && f == counting() && terms_say(args, xs)) by {
        let deep = lemma_called(r.formal(), "cast"@, args, x);
        reveal(form::function_form);
        reveal(form::cast_form);
    }
}

/// `1ns` is one nanosecond.
proof fn lemma_nanosecond()
    ensures
        form::a_duration(formal::Json::Str("1ns"@)) == Some(1int),
{
    lemma_length(1);
    lemma_nanosecond_written();
    reveal(form::a_duration);
}

/// And is written so.
proof fn lemma_nanosecond_written()
    ensures
        duration_text(1) == "1ns"@,
{
    reveal_strlit("1ns");
    reveal_strlit("ns");
    reveal_with_fuel(in_units, 2);
    reveal_with_fuel(decimal, 2);
    assert(units().len() == 7);
    assert(units()[0].1 == 86_400_000_000_000int) by (compute);
    assert(units()[1].1 == 3_600_000_000_000int) by (compute);
    assert(units()[2].1 == 60_000_000_000int) by (compute);
    assert(units()[3].1 == 1_000_000_000int) by (compute);
    assert(units()[4].1 == 1_000_000int) by (compute);
    assert(units()[5].1 == 1_000int) by (compute);
    assert(units()[6].1 == 1int) by (compute);
    assert(int_text(1) =~= seq!['1']);
    assert(in_units(1, 7) =~= Seq::empty());
    assert(in_units(1, 6) =~= "1ns"@);
    assert(in_units(1, 5) =~= "1ns"@);
    assert(in_units(1, 4) =~= "1ns"@);
    assert(in_units(1, 3) =~= "1ns"@);
    assert(in_units(1, 2) =~= "1ns"@);
    assert(in_units(1, 1) =~= "1ns"@);
    assert(in_units(1, 0) =~= "1ns"@);
    assert(duration_text(1) =~= "1ns"@);
}

/// A box of what is outside of the query has SentinelOne's answer for the values
/// of its arguments.
proof fn lemma_outside_gives(w: World, asked: means::Opaque, at: Scope, args: Seq<Value>)
    requires
        steady(w.env),
        asked.reads is Outside,
        asked.on_failure == Some(OnFailure::Missing),
        asked.holds is None,
        asked.args.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> ((#[trigger] asked.args[i]) matches means::Argument::Term(_, x)
                && gives(w, x, at, args[i])),
    ensures
        gives(w, means::Term::Opaque(asked), at, meaning::located(w.env, asked.name, args)),
{
    reveal(gives);
    let x = means::Term::Opaque(asked);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (value_of_term(
        w,
        x,
        here,
    ) matches Ok(u) && u == meaning::located(w.env, asked.name, args)) by {
        let f = nth_argument(w, asked.args, here);
        lemma_box(w, asked, here);
        lemma_each(args.len(), f);
        reveal(value_of_term);
        reveal(opentide_semantics::meaning::reply);
        lemma_arguments(w, asked.args, here);
        assert forall|i: int| 0 <= i < args.len() implies (#[trigger] f(i)) is Ok by {
            assert(asked.args[i] is Term);
            assert(alike(here.part(i as nat), at));
        }
        if let Ok(of) = each_fate(args.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == args[i] by {
                assert(f(i) == Fate::<Value>::Ok(of[i]));
                assert(asked.args[i] is Term);
                assert(alike(here.part(i as nat), at));
            }
            assert(of =~= args);
            let plain = means::Opaque {
                name: asked.name,
                args: Seq::empty(),
                reads: opentide_semantics::words::Depends::Outside,
                repeats: opentide_semantics::words::Repeats::Always,
                on_failure: Some(OnFailure::Missing),
                holds: None,
            };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call: asked, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

} // verus!

/// What the profile says of an open value.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(language: &str, name: &str) -> String {
    let profile = if language == "powerquery" {
        super::search_profile()
    } else {
        super::profile()
    };
    profile.map_or_else(|wrong| wrong.0.clone(), |of| of.unknown(name).reason)
}

/// The text of a place of a query.
// unproved(library): it cuts the text at bytes, which the parser gave
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == source_at(query@, at))]
pub fn source(query: &str, at: ByteSpan) -> &str {
    query.get(at.start..at.end).unwrap_or_default()
}

#[verus_verify]
impl Lower<'_, '_> {
    /// Why a value is open.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) ==> r.name() == open_name(q, name@),
    )]
    pub fn unknown(&self, name: &str) -> Unknown {
        let mut id = self.language.to_owned();
        id.push(':');
        id.push_str(name);
        proof! {
            reveal_strlit(":");
            assert(":"@ =~= seq![':']);
            assert(id@ =~= self.language@ + ":"@ + name@);
        }
        Unknown::new(&id, &because(self.language, name))
    }

    /// Letter case as written, or ignored by a folding no page names.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, c: means::Choice<Case>|
                #![trigger self.fits(q, w, here), taken(w.env, c)]
                self.fits(q, w, here) && form::option::<Case>(r.formal()) == Some(c) ==> taken(w.env, c) == meaning::case_of(q, exact),
    )]
    pub fn folding(&self, exact: bool) -> Choice<Case> {
        if exact {
            let r = Choice::of(Case::Exact);
            proof! { Case::Exact.lemma_reads(); }
            r
        } else {
            let why = self.unknown("fold");
            let r = Choice::open(&why, Case::Ascii, Case::Simple);
            proof! {
                assert forall|q: Asked, w: World, here: Scope, c: means::Choice<Case>|
                    #![trigger self.fits(q, w, here), taken(w.env, c)]
                    self.fits(q, w, here) && form::option::<Case>(r.formal()) == Some(c) implies taken(w.env, c) == meaning::case_of(q, exact) by {
                    Case::Ascii.lemma_reads();
                    Case::Simple.lemma_reads();
                    lemma_open_option(why, Case::Ascii, Case::Simple, c);
                }
            }
            r
        }
    }

    /// A constant.
    #[verus_spec(r =>
        ensures
            value_in(of) matches Some(v) ==> self.gives(r, |q: Asked| v),
    )]
    pub fn constant(&self, of: Constant, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = of; }
        let written = Term::constant(of);
        proof_decl! { let ghost made = written; }
        let r = term(self.s, written, at);
        proof! {
            if value_in(given) is Some {
                let v = value_in(given)->0;
                assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, v) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Const(u)
                        && crate::made::constant_says(given.says(), u)) by {
                        assert(says_term(made.formal(), x));
                    }
                    lemma_constant_worth(w, given, r, here);
                }
            }
        }
        r
    }

    /// A text.
    #[verus_spec(r => ensures self.gives(r, |q: Asked| Value::Str(of@)))]
    pub fn text(&self, of: &str, at: ByteSpan) -> Term {
        let written = Term::text(of);
        proof_decl! { let ghost made = written; }
        let r = term(self.s, written, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, Value::Str(of@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x == means::Term::Const(Value::Str(of@)) by {
                    assert(says_term(made.formal(), x));
                }
                lemma_text_worth(w, r, here, of@);
            }
        }
        r
    }

    /// A field of the event.
    #[verus_spec(r => ensures self.gives(r, |q: Asked| meaning::read(q, name@)))]
    pub fn read(&self, name: &str, at: ByteSpan) -> Term {
        let column = if name == "timestamp" { "$time" } else { name };
        let written = Term::field(column, None);
        proof_decl! { let ghost made = written; }
        let r = term(self.s, written, at);
        proof! {
            assert(column@ == meaning::column_of(name@));
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::read(q, name@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, meaning::read(q, name@)) by {
                    assert(says_term(made.formal(), x));
                    lemma_plain_gives(w, x, here, meaning::read(q, name@));
                }
            }
        }
        r
    }

    /// A column that a command of a hunt made.
    #[verus_spec(r => ensures self.gives(r, |q: Asked| meaning::read_column(q, name@)))]
    pub fn column(&self, name: &str, at: ByteSpan) -> Term {
        let written = Term::field(name, None);
        proof_decl! { let ghost made = written; }
        let r = term(self.s, written, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::read_column(q, name@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, meaning::read_column(q, name@)) by {
                    assert(says_term(made.formal(), x));
                    lemma_plain_gives(w, x, here, meaning::read_column(q, name@));
                }
            }
        }
        r
    }

    /// What the function of one element has at hand under a name.
    #[verus_spec(r => ensures self.gives(r, |q: Asked| meaning::element(q, name@)))]
    pub fn element(&self, name: &str, at: ByteSpan) -> Term {
        let letters = characters(name);
        if !letters.is_empty() && letters[0] == '$' {
            return self.constant(Constant::Missing, at);
        }
        let written = Term::element(name);
        proof_decl! { let ghost made = written; }
        let r = term(self.s, written, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::element(q, name@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, meaning::element(q, name@)) by {
                    assert(says_term(made.formal(), x));
                    lemma_element_gives(w, name@, here, meaning::element(q, name@));
                }
            }
        }
        r
    }

    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::computed(w.env, kind, v)),
    )]
    pub fn computed(&self, kind: Option<Kind>, of: Term, at: ByteSpan) -> Term {
        if matches!(kind, Some(Kind::Time)) {
            proof_decl! { let ghost given = of; }
            let of = vec![of];
            proof! { assert(of@ =~= seq![given]); }
            let first = Term::call("cast", of);
            proof_decl! { let ghost start = first; }
            let second = first.with("to", "int");
            proof_decl! { let ghost middle = second; }
            let made = second.with("unit", "1ns");
            proof_decl! { let ghost written = made; }
            let r = term(self.s, made, at);
            proof! {
                reveal_strlit("int");
                assert("int".formal() == Type::Int.formal());
                lemma_counting_made(given, start, middle, written);
                assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies worth(w, r, here, meaning::counted(w.env, v)) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, meaning::counted(w.env, v)) by {
                        assert(says_term(written.formal(), x));
                        let xs = x->Call_1;
                        lemma_arguments_give(w, seq![given], xs, here, seq![v]);
                        assert forall|there: Scope| #[trigger] alike(there, here) implies call(w.env, counting(), seq![v], false, opentide_semantics::spelled::inner_of(w, counting(), there)) == Fate::<Value>::Ok(meaning::counted(w.env, v)) by {
                            lemma_counting(w.env, v, opentide_semantics::spelled::inner_of(w, counting(), there));
                        }
                        lemma_call_gives(w, counting(), xs, here, seq![v], meaning::counted(w.env, v));
                    }
                }
            }
            r
        } else {
            of
        }
    }

    /// A form that a module does not say: what it gives is for SentinelOne to say, from
    /// the event and the query's own text.
    #[verus_spec(r => ensures self.gives(r, |q: Asked| unsaid(q, name@, at)))]
    pub fn boxed(&self, name: &str, why: Why, at: ByteSpan) -> Term {
        let text = self.text(source(self.query, at), at);
        proof_decl! { let ghost said = text; }
        let args = vec![Argument::Row, argument_of(text)];
        proof_decl! { let ghost given = args@; }
        let r = self.opaque(name, why, Depends::Args, args, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, unsaid(q, name@, at)) by {
                let v = Value::Str(source_at(q.query, at));
                assert(worth(w, said, here, v));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, unsaid(q, name@, at)) by {
                    let asked = x->Opaque_0;
                    assert(argument_says(given[0], asked.args[0]));
                    assert(argument_says(given[1], asked.args[1]));
                    lemma_event_box_gives(w, asked, here, v);
                }
            }
        }
        r
    }

    /// What a function that a module does not compute gives for these: its arguments
    /// decide it, or what is outside of the query.
    #[verus_spec(r =>
        requires
            reads is Args || reads is Outside,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, args@, here, vs)]
                self.fits(q, w, here) && all_worth(w, args@, here, vs) ==> worth(
                    w, r, here,
                    if reads is Args { answer(q.env, name@, vs) } else { meaning::located(q.env, name@, vs) },
                ),
    )]
    pub fn answered(
        &self,
        name: &str,
        why: Why,
        reads: Depends,
        args: Vec<Term>,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost given = args@; }
        let mut of: Vec<Argument> = Vec::with_capacity(args.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == given,
                of@.len() == iter.index(),
                forall|i: int, x: means::Argument| 0 <= i < of@.len() && #[trigger] argument_says(of@[i], x)
                    ==> (x matches means::Argument::Term(_, t) && says_term(given[i].formal(), t)),
        ))]
        for one in args {
            of.push(argument_of(one));
        }
        proof_decl! { let ghost passed = of@; }
        let r = self.opaque(name, why, reads, of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, given, here, vs)]
                self.fits(q, w, here) && all_worth(w, given, here, vs) implies worth(
                    w, r, here,
                    if reads is Args { answer(q.env, name@, vs) } else { meaning::located(q.env, name@, vs) },
                ) by {
                let v = if reads is Args { answer(q.env, name@, vs) } else { meaning::located(q.env, name@, vs) };
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, v) by {
                    let asked = x->Opaque_0;
                    assert forall|i: int| 0 <= i < vs.len() implies ((#[trigger] asked.args[i]) matches means::Argument::Term(_, t)
                        && gives(w, t, here, vs[i])) by {
                        assert(argument_says(passed[i], asked.args[i]));
                        assert(worth(w, given[i], here, vs[i]));
                    }
                    if reads is Args {
                        lemma_box_gives(w, asked, here, vs);
                    } else {
                        lemma_outside_gives(w, asked, here, vs);
                    }
                }
            }
        }
        r
    }

    /// A box, which gives the same for the same.
    #[verus_spec(r =>
        ensures
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (x matches means::Term::Opaque(asked)
                && asked.name == name@ && asked.reads == reads && asked.repeats is Always
                && asked.on_failure == Some(OnFailure::Missing) && asked.holds is None
                && arguments_say(args@, asked.args)),
    )]
    fn opaque(
        &self,
        name: &str,
        why: Why,
        reads: Depends,
        args: Vec<Argument>,
        at: ByteSpan,
    ) -> Term {
        let mut of = Boxed::new(name, why, args);
        of.reads = Some(reads);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let written = Term::boxed(of);
        proof_decl! { let ghost made = written; }
        let r = term(self.s, written, at);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Opaque(call)
                && box_says(asked, call)) by {
                assert(says_term(made.formal(), x));
            }
        }
        r
    }

    /// Whether a value is `true`.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, one(v) == Value::Bool(true)),
    )]
    pub fn so(&self, of: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of; }
        let truth = Predicate::truth(of);
        proof_decl! { let ghost made = truth; }
        let r = put(self.s, truth, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies true_when(w, r, here, one(v) == Value::Bool(true)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, one(v) == Value::Bool(true)) by {
                    assert(says(made.formal(), p));
                    lemma_truth_tells(w, p->Truth_0, here, v);
                }
            }
        }
        r
    }

    /// A condition that a module does not say.
    #[verus_spec(r => ensures self.finds(r, |q: Asked| unsaid_so(q, name@, at)))]
    pub fn boxed_so(&self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        let of = self.boxed(name, why, at);
        proof_decl! { let ghost made = of; }
        let r = self.so(of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, unsaid_so(q, name@, at)) by {
                assert(worth(w, made, here, unsaid(q, name@, at)));
            }
        }
        r
    }

    /// One of two, nobody says which. Of the one that is not meant nothing is asked.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, x: bool|
                #![trigger self.fits(q, w, here), true_when(w, a, here, x)]
                self.fits(q, w, here) && !other(q, name@) && true_when(w, a, here, x) ==> true_when(w, r, here, x),
            forall|q: Asked, w: World, here: Scope, y: bool|
                #![trigger self.fits(q, w, here), true_when(w, b, here, y)]
                self.fits(q, w, here) && other(q, name@) && true_when(w, b, here, y) ==> true_when(w, r, here, y),
    )]
    pub fn either(&self, name: &str, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        let why = self.unknown(name);
        proof_decl! { let ghost (first, last) = (a, b); }
        let of = Predicate::open(&why, a, b);
        proof_decl! { let ghost made = of; }
        let r = put(self.s, of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, x: bool|
                #![trigger self.fits(q, w, here), true_when(w, first, here, x)]
                self.fits(q, w, here) && !other(q, name@) && true_when(w, first, here, x) implies true_when(w, r, here, x) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, x) by {
                    assert(says(made.formal(), p));
                    let open = p->Open_0;
                    assert(says(first.formal(), open.candidates->0[0]));
                    lemma_open_taken(w, open, here, x);
                }
            }
            assert forall|q: Asked, w: World, here: Scope, y: bool|
                #![trigger self.fits(q, w, here), true_when(w, last, here, y)]
                self.fits(q, w, here) && other(q, name@) && true_when(w, last, here, y) implies true_when(w, r, here, y) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, y) by {
                    assert(says(made.formal(), p));
                    let open = p->Open_0;
                    assert(says(last.formal(), open.candidates->0[1]));
                    lemma_open_taken(w, open, here, y);
                }
            }
        }
        r
    }

    /// The same of two terms.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, a, here, v)]
                self.fits(q, w, here) && !other(q, name@) && worth(w, a, here, v) ==> worth(w, r, here, v),
            forall|q: Asked, w: World, here: Scope, u: Value|
                #![trigger self.fits(q, w, here), worth(w, b, here, u)]
                self.fits(q, w, here) && other(q, name@) && worth(w, b, here, u) ==> worth(w, r, here, u),
    )]
    pub fn either_term(&self, name: &str, a: Term, b: Term, at: ByteSpan) -> Term {
        let why = self.unknown(name);
        proof_decl! { let ghost (first, last) = (a, b); }
        let of = Term::open(&why, a, b);
        proof_decl! { let ghost made = of; }
        let r = term(self.s, of, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, first, here, v)]
                self.fits(q, w, here) && !other(q, name@) && worth(w, first, here, v) implies worth(w, r, here, v) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, v) by {
                    assert(says_term(made.formal(), x));
                    let open = x->Open_0;
                    assert(says_term(first.formal(), open.candidates->0[0]));
                    lemma_open_term_taken(w, open, here, v);
                }
            }
            assert forall|q: Asked, w: World, here: Scope, u: Value|
                #![trigger self.fits(q, w, here), worth(w, last, here, u)]
                self.fits(q, w, here) && other(q, name@) && worth(w, last, here, u) implies worth(w, r, here, u) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, u) by {
                    assert(says_term(made.formal(), x));
                    let open = x->Open_0;
                    assert(says_term(last.formal(), open.candidates->0[1]));
                    lemma_open_term_taken(w, open, here, u);
                }
            }
        }
        r
    }
}

/// Whether a term is read as one where it is an argument of a box.
#[verus_spec(r => ensures r == plainly(of.formal()))]
fn is_plain(of: &Term) -> bool {
    let json = of.draft();
    let row = under(json, "row");
    proof! { lemma_json(*json); }
    matches!(json.kind, Is::Object(_))
        && !matches!(
            row,
            Some(Json {
                kind: Is::Bool(true),
                ..
            })
        )
}

/// A term as an argument of a box. One that has the shape of the row takes a name,
/// so that it is never read as the row: no term that the lowering makes is one.
#[verus_spec(r =>
    ensures
        forall|x: means::Argument| #[trigger] argument_says(r, x) ==> (x matches means::Argument::Term(_, t)
            && says_term(of.formal(), t)),
        plainly(of.formal()) ==> r == Argument::Of(of),
)]
fn argument_of(of: Term) -> Argument {
    if is_plain(&of) {
        Argument::Of(of)
    } else {
        Argument::Named(String::new(), of)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_text_of_a_place_is_the_querys() {
        assert_eq!(source("a:é b", ByteSpan::new(2, 4)), "é");
        // A place that no parser gives: past the end, or inside a character.
        assert_eq!(source("a:é b", ByteSpan::new(2, 9)), "");
        assert_eq!(source("a:é b", ByteSpan::new(3, 4)), "");
    }
    #[test]
    fn an_open_value_has_the_reason_of_the_profile() {
        for (language, name) in [
            ("s1ql", "number-against-text"),
            ("powerquery", "number-against-text"),
            ("powerquery", "same-command-name"),
        ] {
            let known = because(language, name);
            assert!(known.contains("No page"), "{language} {name}: {known}");
        }
    }
}
