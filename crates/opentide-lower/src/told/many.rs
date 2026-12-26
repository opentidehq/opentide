//! What a term tells that is one of several nobody chooses between, every match
//! in a text, or some values in one list; and a box that reads the whole event.
//!
//! What is proved: each is read as what it was made of, and has the value that is
//! stated here in every place of a module.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, captured, group_of, group_text, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_open_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, joined, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{leaves_of, leaves_under, lemma_one_is_settled};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::made::{each as each_term, lemma_read, lemma_read_term, put_in, terms_say};
#[cfg(verus_keep_ghost)]
use crate::words::Dialect;

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! spelled {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- One of several
/// Which of so many an environment takes.
pub open spec fn picked(e: Env, id: Text, of: nat) -> int {
    let nth = (e.opened)(id).nth;
    if nth < of {
        nth as int
    } else {
        0
    }
}

/// Whether a value is what nobody chooses between: some parts, under a name.
pub open spec fn is_open(j: formal::Json, id: Text, of: Seq<formal::Json>) -> bool {
    &&& canonical_get(j, "open"@) == Some(formal::Json::List(of))
    &&& canonical_get(j, "id"@) == Some(formal::Json::Str(id))
}

/// A predicate that is one of several is read as that.
pub proof fn lemma_one_of_several(
    j: formal::Json,
    id: Text,
    of: Seq<Predicate>,
    p: means::Predicate,
)
    requires
        is_open(j, id, of.map_values(|one: Predicate| one.formal())),
        forall|k: Text|
            k != "open"@ && k != "id"@ && k != "reason"@ ==> #[trigger] canonical_get(j, k) is None,
        says(j, p),
    ensures
        p matches means::Predicate::Open(o) && o.id == id && (o.candidates matches Some(ps)
            && each_says(of, ps)),
{
    spelled!["all" "any" "not" "settle" "lit" "present" "truth" "some" "every" "test" "open" "id" "reason"];
    let deep = lemma_read(j, p);
    reveal(form::predicate_form);
    reveal(says);
    let all = of.map_values(|one: Predicate| one.formal());
    let ps = p->Open_0.candidates->0;
    assert forall|i: int| 0 <= i < of.len() implies says((#[trigger] of[i]).formal(), ps[i]) by {
        assert(all[i] == of[i].formal());
    }
}

/// It tells what the one that is taken tells.
pub proof fn lemma_several_tell(w: World, p: means::Predicate, id: Text, at: Scope, hold: Seq<bool>)
    requires
        p matches means::Predicate::Open(o) && o.id == id && (o.candidates matches Some(ps)
            && ps.len() == hold.len() && ps.len() > 0 && forall|i: int|
            0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i])),
    ensures
        tells(w, p, at, hold[picked(w.env, id, hold.len())]),
{
    reveal(tells);
    broadcast use lemma_open_pred;

    let ps = p->Open_0.candidates->0;
    let n = picked(w.env, id, hold.len());
    assert(tells(w, ps[n], at, hold[n]));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> hold[n])) by {
        assert(pred(w, p, here) == pred(w, ps[n], here));
    }
}

/// A term that is one of several is read as that.
pub proof fn lemma_one_term_of_several(j: formal::Json, id: Text, of: Seq<Term>, x: means::Term)
    requires
        is_open(j, id, of.map_values(|one: Term| one.formal())),
        forall|k: Text|
            k != "open"@ && k != "id"@ && k != "reason"@ ==> #[trigger] canonical_get(j, k) is None,
        says_term(j, x),
    ensures
        x matches means::Term::Open(o) && o.id == id && (o.candidates matches Some(xs) && xs.len()
            == of.len() && forall|i: int|
            0 <= i < of.len() ==> says_term((#[trigger] of[i]).formal(), xs[i])),
{
    spelled!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row"
        "box" "open" "id" "reason"];
    let deep = lemma_read_term(j, x);
    reveal(form::term_form);
    reveal(says_term);
    let all = of.map_values(|one: Term| one.formal());
    let xs = x->Open_0.candidates->0;
    assert forall|i: int| 0 <= i < of.len() implies says_term(
        (#[trigger] of[i]).formal(),
        xs[i],
    ) by {
        assert(all[i] == of[i].formal());
    }
}

/// It has the value of the one that is taken.
pub proof fn lemma_several_give(w: World, x: means::Term, id: Text, at: Scope, values: Seq<Value>)
    requires
        x matches means::Term::Open(o) && o.id == id && (o.candidates matches Some(xs) && xs.len()
            == values.len() && xs.len() > 0 && forall|i: int|
            0 <= i < xs.len() ==> gives(w, #[trigger] xs[i], at, values[i])),
    ensures
        gives(w, x, at, values[picked(w.env, id, values.len())]),
{
    reveal(gives);
    broadcast use lemma_open_term;

    let xs = x->Open_0.candidates->0;
    let n = picked(w.env, id, values.len());
    assert(gives(w, xs[n], at, values[n]));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == values[n]) by {
        assert(term(w, x, here) == term(w, xs[n], here));
    }
}

// ---- A box of the whole event
/// A box that reads the event and one term has the vendor's answer for them.
pub proof fn lemma_event_box_gives(w: World, call: means::Opaque, at: Scope, v: Value)
    requires
        admits(w.module, w.env),
        call.reads is Args,
        call.repeats is Always,
        call.on_failure == Some(OnFailure::Missing),
        call.holds is None,
        call.args.len() == 2,
        call.args[0] is Row,
        call.args[1] matches means::Argument::Term(_, x) && gives(w, x, at, v),
    ensures
        gives(
            w,
            means::Term::Opaque(call),
            at,
            answer(w.env, call.name, seq![Value::Map(visible(at.row)), v]),
        ),
{
    reveal(gives);
    let x = means::Term::Opaque(call);
    let args = seq![Value::Map(visible(at.row)), v];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == answer(w.env, call.name, args)) by {
        let f = nth_argument(w, call.args, here);
        lemma_box(w, call, here);
        lemma_each(2, f);
        reveal(term);
        reveal(reply);
        lemma_arguments(w, call.args, here);
        assert(alike(here.part(1), at));
        assert(f(0) is Ok && f(1) is Ok);
        if let Ok(of) = each(2, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(f(1) == Ok::<Value, Stop>(of[1]));
            assert(of =~= args);
            let plain = means::Opaque { args: Seq::empty(), ..call };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert(must_agree(a, b));
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

/// The same of a box that reads the event and two terms: it has the vendor's answer for them.
pub proof fn lemma_field_box_gives(w: World, call: means::Opaque, at: Scope, v: Value, u: Value)
    requires
        admits(w.module, w.env),
        call.reads is Args,
        call.repeats is Always,
        call.on_failure == Some(OnFailure::Missing),
        call.holds is None,
        call.args.len() == 3,
        call.args[0] is Row,
        call.args[1] matches means::Argument::Term(_, x) && gives(w, x, at, v),
        call.args[2] matches means::Argument::Term(_, y) && gives(w, y, at, u),
    ensures
        gives(
            w,
            means::Term::Opaque(call),
            at,
            answer(w.env, call.name, seq![Value::Map(visible(at.row)), v, u]),
        ),
{
    reveal(gives);
    let x = means::Term::Opaque(call);
    let args = seq![Value::Map(visible(at.row)), v, u];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(got)
        && got == answer(w.env, call.name, args)) by {
        let f = nth_argument(w, call.args, here);
        lemma_box(w, call, here);
        lemma_each(3, f);
        reveal(term);
        reveal(reply);
        lemma_arguments(w, call.args, here);
        assert(alike(here.part(1), at));
        assert(alike(here.part(2), at));
        assert(f(0) is Ok && f(1) is Ok && f(2) is Ok);
        if let Ok(of) = each(3, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(f(1) == Ok::<Value, Stop>(of[1]));
            assert(f(2) == Ok::<Value, Stop>(of[2]));
            assert(of =~= args);
            let plain = means::Opaque { args: Seq::empty(), ..call };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert(must_agree(a, b));
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

/// The same of a box that reads the event and any number of terms.
pub proof fn lemma_form_box_gives(w: World, call: means::Opaque, at: Scope, args: Seq<Value>)
    requires
        admits(w.module, w.env),
        call.reads is Args,
        call.repeats is Always,
        call.on_failure == Some(OnFailure::Missing),
        call.holds is None,
        call.args.len() == args.len(),
        args.len() > 0,
        call.args[0] is Row,
        args[0] == Value::Map(visible(at.row)),
        forall|i: int|
            1 <= i < args.len() ==> ((#[trigger] call.args[i]) matches means::Argument::Term(_, x)
                && gives(w, x, at, args[i])),
    ensures
        gives(w, means::Term::Opaque(call), at, answer(w.env, call.name, args)),
{
    reveal(gives);
    let x = means::Term::Opaque(call);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == answer(w.env, call.name, args)) by {
        let f = nth_argument(w, call.args, here);
        lemma_box(w, call, here);
        lemma_each(args.len(), f);
        reveal(term);
        reveal(reply);
        lemma_arguments(w, call.args, here);
        assert forall|i: int| 0 <= i < args.len() implies (#[trigger] f(i)) == Ok::<Value, Stop>(
            args[i],
        ) by {
            if i > 0 {
                assert(call.args[i] is Term);
                assert(alike(here.part(i as nat), at));
            }
        }
        if let Ok(of) = each(args.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == args[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= args);
            let plain = means::Opaque { args: Seq::empty(), ..call };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert(must_agree(a, b));
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

// ---- Calls
/// Whether a value is a call: of a name, on these arguments, and on each element
/// of the first where `lists`.
pub open spec fn is_call(j: formal::Json, name: Text, args: Seq<Term>, lists: bool) -> bool {
    &&& canonical_get(j, "call"@) == Some(formal::Json::Str(name))
    &&& canonical_get(j, "args"@) == Some(each_term(args))
    &&& canonical_get(j, "lists"@) == if lists {
        Some(formal::Json::Str("each"@))
    } else {
        None
    }
    &&& canonical_get(j, "field"@) is None
    &&& canonical_get(j, "const"@) is None
}

/// Such a value is read as that call.
pub proof fn lemma_is_call(
    j: formal::Json,
    name: Text,
    args: Seq<Term>,
    lists: bool,
    x: means::Term,
)
    requires
        is_call(j, name, args, lists),
        says_term(j, x),
    ensures
        x matches means::Term::Call(f, xs, l) && l == lists && terms_say(each_term(args), xs)
            && says_function(j, f),
{
    spelled!["field" "const" "call" "args" "lists" "each"];
    let deep = lemma_read_term(j, x);
    reveal(form::term_form);
    reveal(says_term);
    reveal(says_function);
}

/// A call has the value the function gives for those of its arguments.
pub proof fn lemma_call_gives(
    w: World,
    f: means::Function,
    xs: Seq<means::Term>,
    lists: bool,
    at: Scope,
    values: Seq<Value>,
    v: Value,
)
    requires
        xs.len() == values.len(),
        forall|i: int| 0 <= i < xs.len() ==> gives(w, #[trigger] xs[i], at, values[i]),
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, lists, inner) == Ok::<Value, Stop>(v),
    ensures
        gives(w, means::Term::Call(f, xs, lists), at, v),
{
    reveal(gives);
    let x = means::Term::Call(f, xs, lists);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        lemma_call(w, f, xs, lists, here);
        let g = nth_term(w, xs, here);
        lemma_each(xs.len(), g);
        assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] g(i)) == Ok::<Value, Stop>(
            values[i],
        ) by {
            assert(gives(w, xs[i], at, values[i]));
            assert(alike(here.part(i as nat), at));
        }
        if let Ok(of) = each(xs.len(), g) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(g(i) == Ok::<Value, Stop>(of[i]));
            }
            assert(of =~= values);
        }
    }
}

/// The function `list_concat` is read as itself, and so is `join`.
pub proof fn lemma_plain_names(name: Text, args: formal::Json, f: means::Function)
    requires
        name == "list_concat"@ || name == "join"@,
        says_function(call_json(name, args), f),
    ensures
        name == "list_concat"@ ==> f is ListConcat,
        name == "join"@ ==> f is Join,
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "args"];
    reveal(says_function);
    reveal(form::function_form);
    reveal_with_fuel(member, 3);
    let j = call_json(name, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(canonical_get(j, "call"@) == Some(formal::Json::Str(name)));
}

/// The elements of some values in one list.
pub open spec fn together(values: Seq<Value>) -> Value {
    Value::List(present(values.map_values(|v: Value| listed(v)).flatten()))
}

/// What `list_concat` gives.
pub proof fn lemma_together(e: Env, values: Seq<Value>)
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, means::Function::ListConcat, values, false, inner) == Ok::<Value, Stop>(
                together(values),
            ),
{
    reveal(call);
}

// ---- Every match
/// The function that gives every match of a pattern of PCRE.
pub open spec fn every_match(pattern: Text) -> means::Function {
    means::Function::Capture {
        pattern,
        dialect: means::Choice::Set(Dialect::Pcre),
        case: means::Choice::Set(Case::Exact),
        flags: Seq::empty(),
        group: None,
        no_match: means::Choice::Set(opentide_semantics::words::NoMatch::Missing),
        all: means::Choice::Set(true),
        max: None,
    }
}

/// Whether a value writes that call.
pub open spec fn writes_every_match(j: formal::Json, pattern: Text) -> bool {
    &&& canonical_get(j, "call"@) == Some(formal::Json::Str("capture"@))
    &&& canonical_get(j, "pattern"@) == Some(formal::Json::Str(pattern))
    &&& canonical_get(j, "dialect"@) == Some(formal::Json::Str("pcre"@))
    &&& canonical_get(j, "case"@) == Some(formal::Json::Str("exact"@))
    &&& canonical_get(j, "all"@) == Some(formal::Json::Bool(true))
    &&& canonical_get(j, "flags"@) is None
    &&& canonical_get(j, "group"@) is None
    &&& canonical_get(j, "no_match"@) is None
    &&& canonical_get(j, "max"@) is None
}

/// It is read as it.
pub proof fn lemma_every_match(j: formal::Json, pattern: Text, f: means::Function)
    requires
        writes_every_match(j, pattern),
        says_function(j, f),
    ensures
        f == every_match(pattern),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "pattern" "dialect" "case" "all" "flags" "group" "no_match" "max" "pcre" "exact"];
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::capture_form);
    Dialect::Pcre.lemma_reads();
    Case::Exact.lemma_reads();
    lemma_bool_reads();
}

/// `true` is read as an option that is set.
proof fn lemma_bool_reads()
    ensures
        form::option::<bool>(formal::Json::Bool(true)) == Some(means::Choice::Set(true)),
{
    opentide_semantics::alike::lemma_word(true, formal::Json::Bool(true));
}

/// The matches of a pattern in a text.
pub open spec fn matches_in(pattern: Text, s: Text) -> Seq<Value> {
    match regex_matches(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Groups, s) {
        Some(found) => captured(found, CaptureGroup::Number(0)),
        None => Seq::empty(),
    }
}

/// Those of one value: of its text, and none where it has none.
pub open spec fn own_matches(pattern: Text, v: Value) -> Value {
    match as_text(v) {
        Some(s) => if matches_in(pattern, s).len() > 0 {
            Value::List(matches_in(pattern, s))
        } else {
            Value::Missing
        },
        None => Value::Missing,
    }
}

/// Those of each element of a value, in one list.
pub open spec fn all_matches(pattern: Text, v: Value) -> Value {
    match one(v) {
        Value::List(items) => Value::List(
            present(items.map_values(|v: Value| listed(own_matches(pattern, v))).flatten()),
        ),
        v => own_matches(pattern, v),
    }
}

/// Every match is a text.
pub proof fn lemma_matches_are_texts(pattern: Text, s: Text)
    ensures
        forall|i: int|
            0 <= i < matches_in(pattern, s).len() ==> (#[trigger] matches_in(pattern, s)[i]) is Str,
{
    if let Some(found) = regex_matches(
        Dialect::Pcre,
        pattern,
        Seq::empty(),
        Case::Exact,
        Asks::Groups,
        s,
    ) {
        lemma_captured_are_texts(found);
    }
}

proof fn lemma_captured_are_texts(found: Seq<opentide_semantics::text::Match>)
    ensures
        forall|i: int|
            0 <= i < captured(found, CaptureGroup::Number(0)).len() ==> (#[trigger] captured(
                found,
                CaptureGroup::Number(0),
            )[i]) is Str,
    decreases found.len(),
{
    if found.len() > 0 {
        lemma_captured_are_texts(found.drop_last());
    }
}

/// What the function gives for one value.
proof fn lemma_function_matches(
    e: Env,
    pattern: Text,
    of: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        of.len() == 1,
        one(of[0]) == of[0],
        !(of[0] is Missing) && !(of[0] is List),
    ensures
        function(e, every_match(pattern), of, inner) == Ok::<Value, Stop>(
            own_matches(pattern, of[0]),
        ),
{
    reveal(function);
}

/// What the call gives for a value that is no list of several.
pub proof fn lemma_one_matched(e: Env, pattern: Text, v: Value, given: Seq<Value>)
    requires
        given == seq![v],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, every_match(pattern), given, false, inner) == Ok::<Value, Stop>(
                own_matches(pattern, v),
            ),
{
    reveal(call);
    lemma_one_is_settled(v);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, every_match(pattern), given, false, inner) == Ok::<Value, Stop>(
            own_matches(pattern, v),
        ) by {
        let args = given.map_values(|v: Value| one(v));
        assert(args =~= seq![one(v)]);
        assert(args[0] == one(v));
        if one(v) is Missing {
            assert(some_missing(args));
        } else if one(v) is List {
            assert(some_list(args, 0));
        } else {
            lemma_function_matches(e, pattern, args, inner);
        }
    }
}

/// And for each element of one.
pub proof fn lemma_each_matched(e: Env, pattern: Text, v: Value, given: Seq<Value>)
    requires
        given == seq![v],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, every_match(pattern), given, true, inner) == Ok::<Value, Stop>(
                all_matches(pattern, v),
            ),
{
    reveal(call);
    lemma_one_is_settled(v);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, every_match(pattern), given, true, inner) == Ok::<Value, Stop>(
            all_matches(pattern, v),
        ) by {
        let f = every_match(pattern);
        let args = given.map_values(|v: Value| one(v));
        assert(args =~= seq![one(v)]);
        assert(args[0] == one(v));
        if one(v) is Missing {
            assert(some_missing(args));
        } else if one(v) is List {
            assert(some_list(args, 0));
            assert(!some_list(args, 1));
            assert(!some_missing(args));
            let items = one(v)->List_0;
            let g = |i: int|
                if one(items[i]) is Missing || one(items[i]) is List {
                    Ok(Value::Missing)
                } else {
                    function(e, f, args.update(0, one(items[i])), inner)
                };
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] g(i) == Ok::<Value, Stop>(
                own_matches(pattern, items[i]),
            ) by {
                lemma_one_is_settled(items[i]);
                if !(one(items[i]) is Missing || one(items[i]) is List) {
                    lemma_function_matches(e, pattern, args.update(0, one(items[i])), inner);
                }
            }
            lemma_each(items.len(), g);
            if let Ok(found) = each(items.len(), g) {
                assert forall|i: int| 0 <= i < items.len() implies #[trigger] found[i]
                    == own_matches(pattern, items[i]) by {
                    assert(g(i) == Ok::<Value, Stop>(found[i]));
                }
                assert(found.map_values(|v: Value| listed(v)) =~= items.map_values(
                    |v: Value| listed(own_matches(pattern, v)),
                ));
            }
        } else {
            lemma_function_matches(e, pattern, args, inner);
        }
    }
}

// ---- Those with a space between them
/// The matches of a value as one text.
pub open spec fn matches_joined(pattern: Text, v: Value, by: Text) -> Value {
    match own_matches(pattern, v) {
        Value::List(all) => Value::Str(joined(all.map_values(|v: Value| v->Str_0), by)),
        _ => Value::Missing,
    }
}

/// Some texts are the texts they are.
proof fn lemma_all_texts(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Str,
    ensures
        all_texts(of) == Some(of.map_values(|v: Value| v->Str_0)),
    decreases of.len(),
{
    let texts = of.map_values(|v: Value| v->Str_0);
    if of.len() == 0 {
        assert(texts =~= Seq::empty());
    } else {
        lemma_all_texts(of.drop_last());
        assert(of.last() is Str);
        assert(texts =~= of.drop_last().map_values(|v: Value| v->Str_0).push(of.last()->Str_0));
    }
}

/// What `join` gives for them.
pub proof fn lemma_joined(e: Env, pattern: Text, v: Value, by: Text, args: Seq<Value>)
    requires
        args == seq![own_matches(pattern, v), Value::Str(by)],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(e, means::Function::Join, args, false, inner) == Ok::<Value, Stop>(
                matches_joined(pattern, v, by),
            ),
{
    reveal(call);
    reveal(function);
    let own = own_matches(pattern, v);
    assert(args[0] == own && args[1] == Value::Str(by));
    if own is Missing {
        assert(some_missing(args));
    } else {
        assert(!some_missing(args));
        lemma_matches_are_texts(pattern, as_text(v)->0);
        lemma_all_texts(own->List_0);
    }
}

// ---- What is among several
/// An element of some lists put together is one of theirs.
pub proof fn lemma_flattened(of: Seq<Seq<Value>>, is: spec_fn(Value) -> bool)
    ensures
        (exists|i: int| 0 <= i < of.flatten().len() && is(#[trigger] of.flatten()[i])) == (exists|
            i: int,
            j: int,
        |
            0 <= i < of.len() && 0 <= j < of[i].len() && is(#[trigger] of[i][j])),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::empty());
    } else {
        let (first, rest) = (of[0], of.skip(1));
        lemma_flattened(rest, is);
        assert(of.flatten() =~= first + rest.flatten());
        let all = of.flatten();
        if exists|i: int| 0 <= i < all.len() && is(#[trigger] all[i]) {
            let i = choose|i: int| 0 <= i < all.len() && is(#[trigger] all[i]);
            if i < first.len() {
                assert(is(of[0][i]));
            } else {
                assert(is(rest.flatten()[i - first.len()]));
                let (k, j) = choose|k: int, j: int|
                    0 <= k < rest.len() && 0 <= j < rest[k].len() && is(#[trigger] rest[k][j]);
                assert(is(of[k + 1][j]));
            }
        }
        if exists|i: int, j: int|
            0 <= i < of.len() && 0 <= j < of[i].len() && is(#[trigger] of[i][j]) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < of.len() && 0 <= j < of[i].len() && is(#[trigger] of[i][j]);
            if i == 0 {
                assert(is(all[j]));
            } else {
                assert(is(rest[i - 1][j]));
                let k = choose|k: int|
                    0 <= k < rest.flatten().len() && is(#[trigger] rest.flatten()[k]);
                assert(is(all[k + first.len()]));
            }
        }
    }
}

/// What is so of an element that is no missing one, is so of one that is left.
pub proof fn lemma_present_has(of: Seq<Value>, so: spec_fn(Value) -> bool)
    requires
        !so(Value::Missing),
    ensures
        (exists|i: int| 0 <= i < present(of).len() && so(#[trigger] present(of)[i])) == (exists|
            i: int,
        |
            0 <= i < of.len() && so(#[trigger] of[i])),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let (before, last) = (of.drop_last(), of.last());
        lemma_present_has(before, so);
        let left = present(of);
        if exists|i: int| 0 <= i < of.len() && so(#[trigger] of[i]) {
            let i = choose|i: int| 0 <= i < of.len() && so(#[trigger] of[i]);
            if i == of.len() - 1 {
                assert(so(left[left.len() - 1]));
            } else {
                assert(so(before[i]));
                let k = choose|k: int|
                    0 <= k < present(before).len() && so(#[trigger] present(before)[k]);
                assert(so(left[k]));
            }
        }
        if exists|i: int| 0 <= i < left.len() && so(#[trigger] left[i]) {
            let i = choose|i: int| 0 <= i < left.len() && so(#[trigger] left[i]);
            if i < present(before).len() {
                assert(so(present(before)[i]));
                let k = choose|k: int| 0 <= k < before.len() && so(#[trigger] before[k]);
                assert(so(of[k]));
            } else {
                assert(so(of[of.len() - 1]));
            }
        }
    }
}

/// Whether some element of a value has a text that is so.
pub open spec fn has_text(v: Value, is: spec_fn(Text) -> bool) -> bool {
    exists|i: int|
        0 <= i < listed(one(v)).len() && (as_text(#[trigger] listed(one(v))[i]) matches Some(s)
            && is(s))
}

/// Whether a match in a text is so.
pub open spec fn some_match(pattern: Text, s: Text, is: spec_fn(Text) -> bool) -> bool {
    exists|k: int|
        0 <= k < matches_in(pattern, s).len() && is((#[trigger] matches_in(pattern, s)[k])->Str_0)
}

/// A match of a value is so when one in a text of it is.
pub proof fn lemma_some_match(pattern: Text, v: Value, is: spec_fn(Text) -> bool)
    ensures
        has_text(all_matches(pattern, v), is) == has_text(v, |s: Text| some_match(pattern, s, is)),
{
    let so = |x: Value| as_text(x) matches Some(s) && is(s);
    let inner = |s: Text| some_match(pattern, s, is);
    let all = all_matches(pattern, v);
    lemma_one_is_settled(v);
    if let Value::List(items) = one(v) {
        let lists = items.map_values(|v: Value| listed(own_matches(pattern, v)));
        let flat = lists.flatten();
        lemma_flattened(lists, so);
        lemma_present_has(flat, so);
        let list = |x: Value| x is List;
        assert forall|i: int, j: int| 0 <= i < lists.len() && 0 <= j < lists[i].len() implies !list(
            #[trigger] lists[i][j],
        ) by {
            if let Some(s) = as_text(items[i]) {
                lemma_matches_are_texts(pattern, s);
            }
        }
        lemma_flattened(lists, list);
        lemma_present_has(flat, list);
        let left = present(flat);
        assert forall|i: int| 0 <= i < left.len() implies !((#[trigger] left[i]) is List) by {
            assert(!list(left[i]));
        }
        lemma_flat(left);
        assert(has_text(all, is) == exists|i: int| 0 <= i < left.len() && so(#[trigger] left[i]))
            by {
            if has_text(all, is) {
                let i = choose|i: int|
                    0 <= i < listed(one(all)).len() && (as_text(
                        #[trigger] listed(one(all))[i],
                    ) matches Some(s) && is(s));
                assert(so(left[i]));
            }
            if exists|i: int| 0 <= i < left.len() && so(#[trigger] left[i]) {
                let i = choose|i: int| 0 <= i < left.len() && so(#[trigger] left[i]);
                assert(as_text(listed(one(all))[i]) matches Some(s) && is(s));
            }
        }
        if exists|i: int, j: int|
            0 <= i < lists.len() && 0 <= j < lists[i].len() && so(#[trigger] lists[i][j]) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < lists.len() && 0 <= j < lists[i].len() && so(#[trigger] lists[i][j]);
            lemma_own_match(pattern, items[i], is, j);
            assert(inner(as_text(items[i])->0));
        }
        if has_text(v, inner) {
            let i = choose|i: int|
                0 <= i < items.len() && (as_text(#[trigger] items[i]) matches Some(s) && inner(s));
            let s = as_text(items[i])->0;
            let k = choose|k: int|
                0 <= k < matches_in(pattern, s).len() && is(
                    (#[trigger] matches_in(pattern, s)[k])->Str_0,
                );
            lemma_matches_are_texts(pattern, s);
            assert(so(lists[i][k]));
        }
    } else {
        let own = one(v);
        assert(as_text(own) == as_text(v));
        assert(listed(one(v)) == seq![own]);
        assert(all == own_matches(pattern, own));
        if let Value::List(found) = all {
            let s = as_text(own)->0;
            lemma_matches_are_texts(pattern, s);
            lemma_flat(found);
            if exists|i: int| 0 <= i < found.len() && so(#[trigger] found[i]) {
                let i = choose|i: int| 0 <= i < found.len() && so(#[trigger] found[i]);
                assert(is(matches_in(pattern, s)[i]->Str_0));
                assert(inner(s));
                assert(as_text(listed(one(v))[0]) == Some(s));
            }
            if inner(s) {
                let k = choose|k: int|
                    0 <= k < matches_in(pattern, s).len() && is(
                        (#[trigger] matches_in(pattern, s)[k])->Str_0,
                    );
                assert(so(found[k]));
            }
        } else {
            assert(listed(one(all))[0] is Missing);
        }
    }
}

/// A match of one value is so.
proof fn lemma_own_match(pattern: Text, v: Value, is: spec_fn(Text) -> bool, j: int)
    requires
        0 <= j < listed(own_matches(pattern, v)).len(),
        as_text(listed(own_matches(pattern, v))[j]) matches Some(s) && is(s),
    ensures
        as_text(v) matches Some(s) && some_match(pattern, s, is),
{
    if let Some(s) = as_text(v) {
        lemma_matches_are_texts(pattern, s);
        if matches_in(pattern, s).len() > 0 {
            assert(is(matches_in(pattern, s)[j]->Str_0));
        }
    }
}

/// The elements of a list that has none in it are its items, also where it is a
/// list of one.
pub proof fn lemma_flat(items: Seq<Value>)
    requires
        forall|i: int| 0 <= i < items.len() ==> !((#[trigger] items[i]) is List),
    ensures
        listed(one(Value::List(items))) =~= items,
{
    if items.len() == 1 {
        assert(one(items[0]) == items[0]);
        assert(one(Value::List(items)) == items[0]);
    }
}

// ---- The values of an event
/// No value of an event is a list.
pub proof fn lemma_leaves_are_flat(v: Value)
    ensures
        forall|i: int| 0 <= i < leaves(v).len() ==> !((#[trigger] leaves(v)[i]) is List),
    decreases v,
{
    let list = |x: Value| x is List;
    match v {
        Value::List(items) => {
            let all = leaves_of(items);
            assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all[i].len() implies !((
            #[trigger] all[i][j]) is List) by {
                lemma_leaves_are_flat(items[i]);
            }
            lemma_flattened(all, list);
        },
        Value::Map(items) => {
            let all = leaves_under(items);
            assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all[i].len() implies !((
            #[trigger] all[i][j]) is List) by {
                lemma_leaves_are_flat(items[i].1);
            }
            lemma_flattened(all, list);
        },
        _ => {},
    }
}

} // verus!
