//! The value of a column of `parseFixedWidth()`: a part of the text of a field.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    between, call, function, group_text, length, some_list, some_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{fraction, int_value, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextSide;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, lemma_several, open_json, put_in, says, says_term, several, terms_say,
};
use crate::placed::term;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_tests_tell, second, tells, worth};
use crate::words::TextUnit;

#[cfg(verus_keep_ghost)]
use super::super::chooses::lemma_above;
#[cfg(verus_keep_ghost)]
use super::super::edits::characters::{
    bare, lemma_same_end, lemma_same_start, lemma_trim_node, lemma_trim_out, side_word,
};
#[cfg(verus_keep_ghost)]
use super::super::edits::made::lemma_one_string;
#[cfg(verus_keep_ghost)]
use super::super::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_field_settled;
#[cfg(verus_keep_ghost)]
use super::super::flow::widths::part_says;
#[cfg(verus_keep_ghost)]
use super::super::flow::{asked, holds_field, sound, vendors, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field, open_name};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::cut;
#[cfg(verus_keep_ghost)]
use super::super::stages::{text_of, there};
use super::super::{Columns, Lowerer};

/// The names of all functions.
#[cfg(verus_keep_ghost)]
#[allow(unused_macros, reason = "the erased proofs are its only users")]
macro_rules! names {
    () => {
        letters![
            "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
            "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil"
            "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
            "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
            "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and"
            "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of"
        ]
    };
}

verus! {

// ---- The unit
/// The two units a text may be counted in, by the name of why it is open.
spec fn either_unit(why: Unknown) -> means::Choice<TextUnit> {
    several(why, seq![TextUnit::Char, TextUnit::Utf16])
}

/// The two as a module writes them.
spec fn units(why: Unknown) -> formal::Json {
    open_json(why, formal::Json::List(seq![TextUnit::Char.formal(), TextUnit::Utf16.formal()]))
}

/// They are read as the two.
proof fn lemma_units(why: Unknown)
    ensures
        forall|c: means::Choice<TextUnit>| #[trigger]
            form::option::<TextUnit>(units(why)) == Some(c) ==> c == either_unit(why),
{
    let of = seq![TextUnit::Char, TextUnit::Utf16];
    assert(each(of)->List_0 =~= seq![TextUnit::Char.formal(), TextUnit::Utf16.formal()]);
    assert forall|c: means::Choice<TextUnit>| #[trigger]
        form::option::<TextUnit>(units(why)) == Some(c) implies c == either_unit(why) by {
        lemma_several(why, of, c);
    }
}

/// The unit an environment takes of the two.
spec fn unit_in(e: Env, why: Unknown) -> TextUnit {
    if second(e, why.name()) {
        TextUnit::Utf16
    } else {
        TextUnit::Char
    }
}

proof fn lemma_unit_in(e: Env, why: Unknown)
    ensures
        taken(e, either_unit(why)) == unit_in(e, why),
{
}

// ---- The length
/// The length of a value's text in the unit an environment takes.
spec fn long(e: Env, why: Unknown, v: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        int_value(length(as_text(v)->0, unit_in(e, why)) as int)
    }
}

/// A `length` in one of the two units is that function of its argument.
proof fn lemma_length_node(first: formal::Json, r: Term, args: Seq<Term>, why: Unknown)
    requires
        first == call_json("length"@, each(args)),
        put_in(first, "unit"@, units(why), r.formal()),
    ensures
        made_call(r, means::Function::Length { unit: either_unit(why) }, args),
{
    letters!["unit" "call" "args" "lists" "field" "const" "row" "length"];
    lemma_units(why);
    lemma_calls("length"@, each(args));
    lemma_option(first, "length"@, each(args), "unit"@, units(why), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Length {
        unit: either_unit(why),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "length"@, each(args), x);
        reveal(form::function_form);
        reveal(form::length_form);
    }
}

/// And of one term it is worth the length of its value.
proof fn lemma_length_worth(
    first: formal::Json,
    r: Term,
    arg: Term,
    why: Unknown,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        first == call_json("length"@, each(seq![arg])),
        put_in(first, "unit"@, units(why), r.formal()),
        worth(w, arg, at, v),
        one_string(v),
    ensures
        worth(w, r, at, long(w.env, why, v)),
{
    let f = means::Function::Length { unit: either_unit(why) };
    lemma_length_node(first, r, seq![arg], why);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, seq![v], false, inner) == Ok::<Value, Stop>(long(w.env, why, v)) by {
        lemma_one_string(w.env, f, v, inner);
        if !(v is Missing) {
            reveal(function);
            lemma_unit_in(w.env, why);
            assert(as_text(v) is Some);
            assert(group_text(as_text(seq![v][0])) == as_text(v)->0);
        }
    }
    assert(comes_out(w.env, f, seq![v], long(w.env, why, v)));
    assert forall|i: int| 0 <= i < seq![arg].len() implies worth(
        w,
        #[trigger] seq![arg][i],
        at,
        seq![v][i],
    ) by {}
    lemma_call_worth(w, r, f, seq![arg], at, seq![v], long(w.env, why, v));
}

// ---- The part
/// So many units of a value's text from a place on.
spec fn taken_out(e: Env, why: Unknown, v: Value, start: int, count: int) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::Str(between(as_text(v)->0, unit_in(e, why), start, start + count))
    }
}

/// A `substring` in one of the two units is that function of its arguments.
proof fn lemma_part_node(first: formal::Json, r: Term, args: Seq<Term>, why: Unknown)
    requires
        first == call_json("substring"@, each(args)),
        put_in(first, "unit"@, units(why), r.formal()),
    ensures
        made_call(r, means::Function::Substring { unit: either_unit(why) }, args),
{
    letters!["unit" "call" "args" "lists" "field" "const" "row" "substring"];
    lemma_units(why);
    lemma_calls("substring"@, each(args));
    lemma_option(first, "substring"@, each(args), "unit"@, units(why), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Substring {
        unit: either_unit(why),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "substring"@, each(args), x);
        names!();
        reveal(form::function_form);
        reveal(form::substring_form);
    }
}

/// What it gives of a string and two whole numbers.
proof fn lemma_part_out(e: Env, why: Unknown, v: Value, start: int, count: int)
    requires
        one_string(v),
        fits(start),
        fits(count),
    ensures
        comes_out(
            e,
            means::Function::Substring { unit: either_unit(why) },
            seq![v, Value::Int(start), Value::Int(count)],
            taken_out(e, why, v, start, count),
        ),
{
    let f = means::Function::Substring { unit: either_unit(why) };
    let args = seq![v, Value::Int(start), Value::Int(count)];
    lemma_unit_in(e, why);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, f, args, false, inner) == Ok::<Value, Stop>(taken_out(e, why, v, start, count)) by {
        reveal(call);
        let own = args.map_values(|v: Value| one(v));
        assert(own =~= args);
        if v is Missing {
            assert(own[0] is Missing);
            assert(some_missing(own));
        } else {
            assert(!some_missing(own));
            assert(!some_list(own, 0));
            reveal(function);
            assert(group_text(as_text(args[0])) == as_text(v)->0);
            assert(whole(args[1]) == Some(start)) by {
                assert(fraction(Value::Int(start)) == (start, 1int));
            }
            assert(whole(args[2]) == Some(count)) by {
                assert(fraction(Value::Int(count)) == (count, 1int));
            }
        }
    }
}

/// The part without the space around it is the one the meaning has.
proof fn lemma_cut(e: Env, why: Unknown, v: Value, start: int, count: int, trim: bool)
    requires
        there(v),
        one_string(v),
    ensures
        ({
            let part = taken_out(e, why, v, start, count);
            let is = Value::Str(cut(text_of(v), unit_in(e, why), start, count, trim));
            is == if trim {
                bare(part, TextSide::Both)
            } else {
                part
            }
        }),
{
    let part = between(text_of(v), unit_in(e, why), start, start + count);
    assert(as_text(v) is Some);
    if trim {
        let space = |c: char| unicode_space(c);
        assert(as_text(Value::Str(part)) == Some(part));
    }
}

// ---- The column
/// A column is the part where the text is long enough, and nothing where not.
proof fn lemma_column(
    w: World,
    s: Scope,
    r: Term,
    chosen: Term,
    cases: Seq<(crate::form::Predicate, Term)>,
    n: Value,
    start: int,
    size: Term,
    bound: Term,
    v: Value,
)
    requires
        cases.len() == 1,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> says_term(chosen.formal(), x),
        forall|x: means::Term| #[trigger]
            says_term(chosen.formal(), x) ==> (x matches means::Term::Choose(ps, None)
                && crate::made::cases_say(cases, ps)),
        forall|p: means::Predicate| #[trigger]
            says(cases[0].0.formal(), p) ==> crate::told::tests(p, size, Op::Gt, seq![bound]),
        worth(w, size, s, n),
        worth(w, bound, s, Value::Int(start)),
        n is Int || n is Missing,
        worth(w, cases[0].1, s, v),
    ensures
        worth(
            w,
            r,
            s,
            if n is Int && n->Int_0 > start {
                v
            } else {
                Value::Missing
            },
        ),
{
    let over = n is Int && n->Int_0 > start;
    let is = if over {
        v
    } else {
        Value::Missing
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        is,
    ) by {
        assert(says_term(chosen.formal(), x));
        let ps = x->Choose_0;
        assert(says(cases[0].0.formal(), ps[0].0) && says_term(cases[0].1.formal(), ps[0].1));
        let values = seq![Value::Int(start)];
        lemma_tests_tell(w, ps[0].0, size, Op::Gt, seq![bound], s, n, values);
        if n is Int {
            lemma_above(w.env, w.module.tokenizers, n->Int_0, start);
        }
        assert(tells(w, ps[0].0, s, over));
        let holds = seq![over];
        let k: int = if over {
            0
        } else {
            1
        };
        crate::told::algebra::lemma_choose_gives(w, ps, None, s, k, holds, is);
    }
}

/// The terms of a column: what is read, how long it is, its part, the part without the
/// space around it, and the one of these that the column gets.
#[cfg(verus_keep_ghost)]
ghost struct Terms {
    read: Term,
    size: Term,
    part: Term,
    last: Term,
    made: Term,
}

/// Whether the terms are made one from the other, each as its function says.
spec fn built(t: Terms, why: Unknown, start: int, width: int, trim: bool) -> bool {
    &&& forall|w: World, s: Scope, v: Value| #[trigger]
        worth(w, t.read, s, v) && one_string(v) ==> worth(w, t.size, s, long(w.env, why, v))
            && worth(w, t.part, s, taken_out(w.env, why, v, start, width))
    &&& forall|w: World, s: Scope, v: Value| #[trigger]
        worth(w, t.part, s, v) && one_string(v) ==> worth(
            w,
            t.last,
            s,
            if trim {
                bare(v, TextSide::Both)
            } else {
                v
            },
        )
    &&& forall|w: World, s: Scope, n: Value, v: Value|
        #![trigger worth(w, t.size, s, n), worth(w, t.last, s, v)]
        worth(w, t.size, s, n) && (n is Int || n is Missing) && worth(w, t.last, s, v) ==> worth(
            w,
            t.made,
            s,
            if n is Int && n->Int_0 > start {
                v
            } else {
                Value::Missing
            },
        )
}

/// For one row, whose field has this value.
proof fn lemma_row(
    w: World,
    s: Scope,
    q: Asked,
    t: Terms,
    why: Unknown,
    number: Seq<char>,
    start: int,
    width: int,
    trim: bool,
)
    requires
        built(t, why, start, width, trim),
        why.name() == "cql:fixed_width_unit"@,
        q.env == w.env,
        worth(w, t.read, s, field(q, number)),
        one_string(field(q, number)),
    ensures
        worth(w, t.made, s, part_says(number, start, width, trim)(q)),
{
    let v = field(q, number);
    let n = long(w.env, why, v);
    let p = taken_out(w.env, why, v, start, width);
    let last = if trim {
        bare(p, TextSide::Both)
    } else {
        p
    };
    assert(worth(w, t.size, s, n) && worth(w, t.part, s, p));
    assert(worth(w, t.last, s, last));
    if there(v) {
        assert(as_text(v) is Some);
        assert(text_of(v) == as_text(v)->0);
        lemma_cut(w.env, why, v, start, width, trim);
    }
}

/// And for each row that fits the columns.
proof fn lemma_rows(
    names: Names,
    query: Seq<char>,
    cols: Layout,
    t: Terms,
    why: Unknown,
    number: Seq<char>,
    start: int,
    width: int,
    trim: bool,
)
    requires
        built(t, why, start, width, trim),
        why.name() == "cql:fixed_width_unit"@,
        number.len() > 0,
        worth_there(names, query, cols, t.read, |q: Asked| field(q, number)),
    ensures
        worth_there(names, query, cols, t.made, part_says(number, start, width, trim)),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies worth(
        w,
        t.made,
        here,
        part_says(number, start, width, trim)(asked(ground(w), query, cols, here.row)),
    ) by {
        let q = asked(ground(w), query, cols, here.row);
        lemma_field_settled(ground(w), query, cols, here.row, number);
        assert(worth(w, t.read, here, (|q: Asked| field(q, number))(q)));
        lemma_row(w, here, q, t, why, number, start, width, trim);
    }
}

/// A part of a text is what a field may hold.
proof fn lemma_part_holds(
    names: Names,
    query: Seq<char>,
    cols: Layout,
    number: Seq<char>,
    start: int,
    width: int,
    trim: bool,
)
    ensures
        holds_field(names, query, cols, part_says(number, start, width, trim), false),
{
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The length of a value's text in the unit that the profile leaves open.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, text, s, v)]
                worth(w, text, s, v) && one_string(v) ==> worth(w, r, s, long(w.env, *why, v)),
    )]
    fn open_length(&self, text: Term, why: &Unknown, at: ByteSpan) -> Term {
        proof_decl! { let ghost text_ = text; }
        let args = vec![text];
        proof! { assert(args@ =~= seq![text_]); }
        let first = Term::call("length", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", Choice::open(why, TextUnit::Char, TextUnit::Utf16));
        proof_decl! { let ghost counted = made; }
        let r = term(&self.s, made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, text_, s, v)]
                worth(w, text_, s, v) && one_string(v) implies worth(w, r, s, long(w.env, *why, v)) by {
                lemma_length_worth(before, counted, text_, *why, w, s, v);
            }
        }
        r
    }

    /// So many units of a value's text from a place on, in the same unit.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, text, s, v)]
                worth(w, text, s, v) && one_string(v) ==> worth(w, r, s, taken_out(w.env, *why, v, start as int, width as int)),
    )]
    fn open_part(&self, text: Term, why: &Unknown, start: i64, width: i64, at: ByteSpan) -> Term {
        let from = self.whole(start, at);
        let many = self.whole(width, at);
        proof_decl! { let ghost (text_, from_, many_) = (text, from, many); }
        let args = vec![text, from, many];
        proof_decl! { let ghost given = args@; }
        proof! { assert(given =~= seq![text_, from_, many_]); }
        let first = Term::call("substring", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("unit", Choice::open(why, TextUnit::Char, TextUnit::Utf16));
        proof_decl! { let ghost part = made; }
        let r = term(&self.s, made, at);
        proof! {
            lemma_part_node(before, part, given, *why);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, text_, s, v)]
                worth(w, text_, s, v) && one_string(v) implies worth(w, r, s, taken_out(w.env, *why, v, start as int, width as int)) by {
                let values = seq![v, Value::Int(start as int), Value::Int(width as int)];
                lemma_part_out(w.env, *why, v, start as int, width as int);
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {
                    assert(worth(w, from_, s, values[1]) && worth(w, many_, s, values[2]));
                }
                lemma_call_worth(w, part, means::Function::Substring { unit: either_unit(*why) }, given, s, values, taken_out(w.env, *why, v, start as int, width as int));
            }
        }
        r
    }

    /// A value's text without the space around it.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #![trigger worth(w, text, s, v)]
                worth(w, text, s, v) && one_string(v) ==> worth(w, r, s, bare(v, TextSide::Both)),
    )]
    fn without_space(&self, text: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost text_ = text; }
        let args = vec![text];
        proof! { assert(args@ =~= seq![text_]); }
        let first = Term::call("trim", args);
        proof_decl! { let ghost before = first.formal(); }
        let made = first.with("side", "both");
        proof_decl! { let ghost trimmed = made; }
        let r = term(&self.s, made, at);
        proof! {
            let given = seq![text_];
            lemma_trim_node(before, trimmed, given, TextSide::Both, "both"@);
            assert forall|w: World, s: Scope, v: Value| #![trigger worth(w, text_, s, v)]
                worth(w, text_, s, v) && one_string(v) implies worth(w, r, s, bare(v, TextSide::Both)) by {
                lemma_trim_out(w.env, TextSide::Both, v);
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, seq![v][i]) by {}
                lemma_call_worth(w, trimmed, means::Function::Trim { chars: None, side: means::Choice::Set(TextSide::Both) }, given, s, seq![v], bare(v, TextSide::Both));
            }
        }
        r
    }

    /// The part of a text where it is longer than the place the part begins at.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, n: Value, v: Value| #![trigger worth(w, size, s, n), worth(w, part, s, v)]
                worth(w, size, s, n) && (n is Int || n is Missing) && worth(w, part, s, v) ==> worth(w, r, s,
                    if n is Int && n->Int_0 > start { v } else { Value::Missing }),
    )]
    fn where_reached(&self, size: Term, start: i64, part: Term, at: ByteSpan) -> Term {
        let bound = self.whole(start, at);
        proof_decl! { let ghost (size_, bound_, part_) = (size, bound, part); }
        let reaches = self.holds(size, Op::Gt, bound, at);
        proof_decl! { let ghost reaches_ = reaches; }
        let cases = vec![(reaches, part)];
        proof_decl! { let ghost cases_ = cases@; }
        let chosen = Term::choose(cases, None);
        proof_decl! { let ghost chosen_ = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            assert(cases_[0] == (reaches_, part_));
            assert forall|w: World, s: Scope, n: Value, v: Value| #![trigger worth(w, size_, s, n), worth(w, part_, s, v)]
                worth(w, size_, s, n) && (n is Int || n is Missing) && worth(w, part_, s, v) implies worth(w, r, s,
                    if n is Int && n->Int_0 > start { v } else { Value::Missing }) by {
                assert(worth(w, bound_, s, Value::Int(start as int)));
                lemma_column(w, s, r, chosen_, cases_, n, start as int, size_, bound_, v);
            }
        }
        r
    }

    /// The value of a column of `parseFixedWidth()`: `width` characters of the text of
    /// a field from `start` on, trimmed if asked, and nothing where the text ends
    /// before them.
    #[verus_spec(r =>
        requires
            number@.len() > 0,
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, part_says(number@, start as int, width as int, trim)),
            holds_field(self.plans(), self.query@, cols.layout(), part_says(number@, start as int, width as int, trim), false),
    )]
    pub(in crate::cql) fn fixed_part(
        &self,
        number: &str,
        cols: &Columns,
        (start, width, trim): (i64, i64, bool),
        at: ByteSpan,
    ) -> Term {
        let why = self.unknown("fixed_width_unit");
        let (read, _) = self.read(number, cols, at);
        let text = read.again();
        proof_decl! { let ghost (read_, text_) = (read, text); }
        let size = self.open_length(text, &why, at);
        proof_decl! { let ghost size_ = size; }
        let part = self.open_part(read, &why, start, width, at);
        proof_decl! { let ghost whole_part = part; }
        let part = if trim {
            self.without_space(part, at)
        } else {
            part
        };
        proof_decl! { let ghost part_ = part; }
        let r = self.where_reached(size, start, part, at);
        proof! {
            let (query, layout, names) = (self.query@, cols.layout(), self.plans());
            assert(why.name() == "cql:fixed_width_unit"@) by {
                reveal_strlit("fixed_width_unit");
                reveal_strlit("cql:fixed_width_unit");
                reveal_strlit("cql:");
                assert(open_name("fixed_width_unit"@) =~= "cql:fixed_width_unit"@);
            }
            lemma_plans_vendors(*self);
            lemma_worth_there(names, query, layout, read_, |q: Asked| field(q, number@));
            let t = Terms { read: read_, size: size_, part: whole_part, last: part_, made: r };
            assert(built(t, why, start as int, width as int, trim)) by {
                assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, read_, s, v) implies worth(w, text_, s, v) by {}
            }
            lemma_rows(names, query, layout, t, why, number@, start as int, width as int, trim);
            lemma_part_holds(names, query, layout, number@, start as int, width as int, trim);
        }
        r
    }
}
