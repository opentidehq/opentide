//! `group(..)` of a search: the column that holds the values of several fields of one
//! event, in the order written, and what a copy of the event for one of them has.
//!
//! What is proved: the list that `Input::gathered` sets is that of the values that each
//! path's column holds ([`gathered_items`]), each once where the environment takes it so,
//! which for the paths of [`gathers`] are the values that the meaning gathers
//! ([`lemma_gathered_told`]); and the value of a copy is the one unnested, or the zero value
//! of the first field.
//!
//! Verus: proved in #5246
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, different, function, present, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::has_key;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, key, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind, Part, Path as WrittenPath, Step as Raw};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::boxes::simple;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
#[cfg(verus_keep_ghost)]
use super::fields::{Input, Path, Step as Typed};
#[cfg(verus_keep_ghost)]
use super::fits::{
    comes_from, has, here, input_grows, input_of, lemma_same_input, lemma_same_located,
    lemma_same_plain, located, plain, read_term, read_typing, source_root, steps_at, widens,
};
#[cfg(verus_keep_ghost)]
use super::laid::{sets_at, sets_term, unnests_as};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Defined, Root, Seen, Step, Typing, defined};
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{
    list_at, or_zero, prefix, reached, record, repeats, root_of, seen, start, step_of, steps_of,
    typed_after, unspecified, whole, zero,
};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{
    distinct, group, group_key, group_values, has_metric_argument, metric_argument,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{depth_limit, value_in as meant};
#[cfg(verus_keep_ghost)]
use super::own::{
    all_fields, cell_of, filled, last_repeated, lemma_fields_are, lemma_first_steps,
    lemma_list_reached, lemma_value_reached, lemma_walked_repeats, lemma_zero_is, names_only,
    of_a_time, or_none, told_of, typed_as,
};
#[cfg(verus_keep_ghost)]
use super::spelled::unique::spelled;
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, below_root, own_name, written_as};
#[cfg(verus_keep_ghost)]
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, comes_out, lemma_call_worth, lemma_calls, made_call};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, plainly, says_function, says_term, term_opens, terms_say};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, second, worth};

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

/// The functions that gather lists.
pub(super) open spec fn gathering(name: Text) -> Option<means::Function> {
    if name == "list"@ {
        Some(means::Function::List)
    } else if name == "list_concat"@ {
        Some(means::Function::ListConcat)
    } else if name == "list_distinct"@ {
        Some(means::Function::ListDistinct)
    } else {
        None
    }
}

/// A call of one of them is one.
#[verifier::spinoff_prover]
proof fn lemma_read_as(name: Text, args: formal::Json, f: means::Function)
    requires
        gathering(name) is Some,
        says_function(call_json(name, args), f),
    ensures
        Some(f) == gathering(name),
{
    names!();
    reveal(says_function);
    reveal(form::function_form);
    lemma_calls(name, args);
}

/// The values of several lists, one behind the other, without those that are missing.
pub(super) open spec fn all_in(values: Seq<Value>) -> Seq<Value> {
    present(values.map_values(|v: Value| listed(v)).flatten())
}

/// `list`.
#[verifier::spinoff_prover]
proof fn lemma_list(e: Env, values: Seq<Value>)
    ensures
        comes_out(e, means::Function::List, values, Value::List(present(values))),
{
    hide(different);
    reveal(call);
    reveal(function);
}

/// `list_concat`.
#[verifier::spinoff_prover]
proof fn lemma_list_concat(e: Env, values: Seq<Value>)
    ensures
        comes_out(e, means::Function::ListConcat, values, Value::List(all_in(values))),
{
    hide(different);
    reveal(call);
    reveal(function);
}

/// `list_distinct`.
#[verifier::spinoff_prover]
proof fn lemma_list_distinct(e: Env, values: Seq<Value>)
    requires
        values.len() == 1,
        values[0] is List,
    ensures
        comes_out(
            e,
            means::Function::ListDistinct,
            values,
            Value::List(different(listed(values[0]))),
        ),
{
    hide(different);
    reveal(call);
    reveal(function);
    assert(!some_missing(values));
}

/// The three of them.
pub(super) proof fn lemma_gathering(e: Env, values: Seq<Value>)
    ensures
        comes_out(e, means::Function::List, values, Value::List(present(values))),
        comes_out(e, means::Function::ListConcat, values, Value::List(all_in(values))),
        values.len() == 1 && values[0] is List ==> comes_out(
            e,
            means::Function::ListDistinct,
            values,
            Value::List(different(listed(values[0]))),
        ),
{
    lemma_list(e, values);
    lemma_list_concat(e, values);
    if values.len() == 1 && values[0] is List {
        lemma_list_distinct(e, values);
    }
}

/// What gathering lists gives: all their values, or each once where the environment takes
/// it so.
pub(super) open spec fn once_if(e: Env, all: Seq<Value>) -> Seq<Value> {
    if second(e, "yaral:group_twice"@) {
        different(all)
    } else {
        all
    }
}

} // verus!

/// A call of `list`, `list_concat` or `list_distinct`.
#[verus_spec(r =>
    requires
        gathering(name@) is Some,
    ensures
        plainly(r.formal()),
        made_call(r, gathering(name@)->0, args@),
)]
pub(super) fn list_call(name: &str, args: Vec<Term>) -> Term {
    proof_decl! { let ghost given = args@; }
    let r = Term::call(name, args);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (x matches means::Term::Call(g, xs, false) && g == gathering(name@)->0 && terms_say(each(given), xs)) by {
            lemma_read_as(name@, each(given), x->Call_0);
        }
    }
    r
}

/// A list of one value, or of none where it is missing.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) ==> worth(w, r, s, Value::List(present(seq![v]))),
)]
pub(super) fn list_of(of: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = of; }
    let args = vec![of];
    proof! {
        letters!["list" "list_concat" "list_distinct"];
        assert(args@ =~= seq![given]);
    }
    let made = list_call("list", args);
    proof_decl! { let ghost bare = made; }
    let r = made.at(at, &[]);
    proof! {
        assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, given, s, v) implies worth(w, r, s, Value::List(present(seq![v]))) by {
            lemma_gathering(w.env, seq![v]);
            lemma_call_worth(w, bare, means::Function::List, seq![given], s, seq![v], Value::List(present(seq![v])));
            lemma_placed_worth(w, r, bare, s, Value::List(present(seq![v])));
        }
    }
    r
}

/// The values of several lists in one, each once or not: no page says which.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        profile.says().language == "yaral"@ ==> forall|w: World, s: Scope, values: Seq<Value>|
            #[trigger] all_worth(w, lists@, s, values) ==> worth(w, r, s, Value::List(once_if(w.env, all_in(values)))),
)]
pub(super) fn all_once(profile: &Profile, lists: Vec<Term>, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = lists@; }
    proof! { letters!["list" "list_concat" "list_distinct"]; }
    let made = list_call("list_concat", lists);
    proof_decl! { let ghost bare_all = made; }
    let all = made.at(at, &[]);
    let args = vec![all.again()];
    proof_decl! { let ghost again = args@[0]; }
    proof! { assert(args@ =~= seq![again]); }
    let made = list_call("list_distinct", args);
    proof_decl! { let ghost bare_once = made; }
    let once = made.at(at, &[]);
    let why = profile.unknown("group_twice");
    proof_decl! { let ghost (twice, one_each) = (all, once); }
    let made = Term::open(&why, all, once);
    proof_decl! { let ghost bare = made; }
    let r = made.at(at, &[]);
    proof! {
        letters!["yaral" "group_twice" "yaral:group_twice"];
        if profile.says().language == "yaral"@ {
            assert(why.name() =~= "yaral:group_twice"@);
            assert forall|w: World, s: Scope, values: Seq<Value>| #[trigger] all_worth(w, given, s, values)
                implies worth(w, r, s, Value::List(once_if(w.env, all_in(values)))) by {
                let both = Value::List(all_in(values));
                let some = Value::List(different(all_in(values)));
                lemma_gathering(w.env, values);
                lemma_call_worth(w, bare_all, means::Function::ListConcat, given, s, values, both);
                lemma_placed_worth(w, twice, bare_all, s, both);
                assert(worth(w, again, s, both));
                lemma_gathering(w.env, seq![both]);
                lemma_call_worth(w, bare_once, means::Function::ListDistinct, seq![again], s, seq![both], some);
                lemma_placed_worth(w, one_each, bare_once, s, some);
                let v = Value::List(once_if(w.env, all_in(values)));
                let n = if second(w.env, "yaral:group_twice"@) { 1int } else { 0int };
                assert forall|x: means::Term| #[trigger] says_term(bare.formal(), x) implies crate::told::gives(w, x, s, v) by {
                    let open = x->Open_0;
                    assert(term_opens(open, why, twice.formal(), one_each.formal()));
                    let chosen = if n == 0 { twice } else { one_each };
                    assert(says_term(chosen.formal(), open.candidates->0[n]));
                    assert(worth(w, chosen, s, v));
                    lemma_open_term_taken(w, open, s, v);
                }
                lemma_placed_worth(w, r, bare, s, v);
            }
        }
    }
    r
}

verus! {

/// Whether a repeated field is among the steps of a path.
pub(super) open spec fn repeats_in(steps: Seq<Typed>) -> bool {
    exists|k: int|
        0 <= k < steps.len() && ((#[trigger] steps[k]) matches Typed::Field { repeated, .. }
            && repeated)
}

/// The paths whose values in a column are proved: of fields alone, no seconds of a time, and
/// `named` where the source names the event's id and time itself, none of these.
pub(super) open spec fn reads_fields(path: Path, named: bool) -> bool {
    &&& all_fields(path.steps@)
    &&& !path.timed
    &&& !(named && own_name(written_as(all_said(path.steps@))) is Some)
}

/// The list that one path of `group` gives, by what its column holds: the values of a
/// repeated field, of any other the one value, or the zero value of its type.
pub(super) open spec fn given_by(w: World, s: Scope, path: Path) -> Value {
    let cell = cell_of(s, written_as(all_said(path.steps@)));
    if repeats_in(path.steps@) {
        or_none(cell)
    } else {
        Value::List(present(seq![filled(w, false, path.zero, cell)]))
    }
}

/// The list of all of them, in the order written.
pub(super) open spec fn gathered_items(w: World, s: Scope, of: Seq<Path>) -> Seq<Value> {
    once_if(w.env, all_in(Seq::new(of.len(), |i: int| given_by(w, s, of[i]))))
}

/// The texts of some paths with `, ` between them.
pub(super) open spec fn between(names: Seq<Text>) -> Text
    decreases names.len(),
{
    if names.len() == 0 {
        Seq::empty()
    } else if names.len() == 1 {
        names[0]
    } else {
        between(names.drop_last()) + ", "@ + names.last()
    }
}

/// What the columns of a `group` are named by.
pub(super) open spec fn group_text_of(names: Seq<Text>) -> Text {
    "group("@ + between(names) + ")"@
}

/// The texts of the paths.
pub(super) open spec fn names_of(of: Seq<Path>) -> Seq<Text> {
    Seq::new(of.len(), |i: int| written_as(all_said(of[i].steps@)))
}

/// Whether a term is the list of the values of these paths, in the row of the event.
pub(super) open spec fn lists_all(term: Term, of: Seq<Path>) -> bool {
    forall|w: World, s: Scope| #[trigger] worth(w, term, s, Value::List(gathered_items(w, s, of)))
}

/// Whether a term is what is unnested in a column, or the zero value of a type.
pub(super) open spec fn one_or_zero(term: Term, column: Text, zero: super::fields::Zero) -> bool {
    forall|w: World, s: Scope| #[trigger]
        worth(w, term, s, filled(w, false, zero, cell_of(s, column)))
}

/// What `Input::gathered` leaves in an input: the list of all values of the paths, set before
/// anything is unnested, its elements unnested, and in each copy the element, or the zero
/// value of the first path. A column that the input had is what it was.
pub(super) open spec fn gathered_right(
    was: Input,
    is: Input,
    language: Text,
    of: Seq<Path>,
) -> bool {
    let shown = group_text_of(names_of(of));
    let (list, element) = ("$list."@ + shown, "$element."@ + shown);
    language == "yaral"@ && (forall|i: int|
        0 <= i < of.len() ==> reads_fields(#[trigger] of[i], was.source is Events)) ==> {
        &&& !sets_at(was.depths@, 0, list) ==> exists|term: Term| #[trigger]
            sets_term(is.depths@, 0, list, term) && lists_all(term, of)
        &&& (forall|e: Text| !#[trigger] unnests_as(was.depths@, 0, list, e)) ==> unnests_as(
            is.depths@,
            0,
            list,
            element,
        )
        &&& !sets_at(was.depths@, 1, element) && of.len() > 0 && !(of[0].zero is Message) && !(
        of[0].zero is EnumOpen) ==> exists|term: Term| #[trigger]
            sets_term(is.depths@, 1, element, term) && one_or_zero(term, element, of[0].zero)
    }
}

/// Values none of which is missing are all there.
proof fn lemma_all_present(items: Seq<Value>)
    requires
        forall|k: int| 0 <= k < items.len() ==> !((#[trigger] items[k]) is Missing),
    ensures
        present(items) == items,
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let less = items.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies !((#[trigger] less[k]) is Missing) by {
            assert(less[k] == items[k]);
        }
        lemma_all_present(less);
        assert(!(items[items.len() - 1] is Missing));
        assert(less.push(items.last()) =~= items);
    } else {
        assert(present(items) =~= items);
    }
}

/// Nor is one of several lists' where none is in a list.
proof fn lemma_none_missing(lists: Seq<Seq<Value>>)
    requires
        forall|i: int, k: int|
            0 <= i < lists.len() && 0 <= k < lists[i].len() ==> !((
            #[trigger] lists[i][k]) is Missing),
    ensures
        forall|k: int|
            0 <= k < lists.flatten().len() ==> !((#[trigger] lists.flatten()[k]) is Missing),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        assert forall|i: int, k: int| 0 <= i < rest.len() && 0 <= k < rest[i].len() implies !((
        #[trigger] rest[i][k]) is Missing) by {
            assert(rest[i][k] == lists[i + 1][k]);
        }
        lemma_none_missing(rest);
        let first = lists.first();
        assert(lists.flatten() == first + rest.flatten());
        assert forall|k: int| 0 <= k < lists.flatten().len() implies !((
        #[trigger] lists.flatten()[k]) is Missing) by {
            if k < first.len() {
                assert(lists.flatten()[k] == lists[0][k]);
            } else {
                assert(lists.flatten()[k] == rest.flatten()[k - first.len()]);
            }
        }
    }
}

/// Whether values that compare as equal are the same, as texts are, and numbers of one type.
pub(super) open spec fn apart(items: Seq<Value>) -> bool {
    forall|i: int, k: int|
        0 <= i < items.len() && 0 <= k < items.len() && key(#[trigger] items[i]) == key(
            #[trigger] items[k],
        ) ==> items[i] == items[k]
}

/// The module and the meaning keep the same of them.
proof fn lemma_same_once(items: Seq<Value>)
    requires
        apart(items),
    ensures
        different(items) == distinct(items),
        forall|v: Value| #[trigger] distinct(items).contains(v) ==> items.contains(v),
    decreases items.len(),
{
    if items.len() > 0 {
        let less = items.drop_last();
        assert forall|i: int, k: int|
            0 <= i < less.len() && 0 <= k < less.len() && key(#[trigger] less[i]) == key(
                #[trigger] less[k],
            ) implies less[i] == less[k] by {
            assert(less[i] == items[i] && less[k] == items[k]);
        }
        lemma_same_once(less);
        let before = distinct(less);
        let v = items.last();
        assert(items[items.len() - 1] == v);
        assert(has_key(before, v) == before.contains(v)) by {
            if has_key(before, v) {
                let i = choose|i: int| 0 <= i < before.len() && key(#[trigger] before[i]) == key(v);
                assert(before.contains(before[i]));
                let k = choose|k: int| 0 <= k < less.len() && less[k] == before[i];
                assert(items[k] == before[i]);
            }
            if before.contains(v) {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == v;
                assert(key(before[i]) == key(v));
            }
        }
        assert forall|x: Value| #[trigger] distinct(items).contains(x) implies items.contains(
            x,
        ) by {
            let i = choose|i: int| 0 <= i < distinct(items).len() && distinct(items)[i] == x;
            if i < before.len() {
                assert(before.contains(x));
                let k = choose|k: int| 0 <= k < less.len() && less[k] == x;
                assert(items[k] == x);
            }
        }
    }
}

/// The paths of which the meaning gathers what the column holds: those of [`told_of`], a
/// repeated field only as the last, and any other with one value, or a zero value.
/// `group(about.hostname, ..)` is outside: an `about` without a `hostname` is `""` to the
/// meaning, and gives nothing to a column read across the elements.
pub(super) open spec fn gathers(q: Asked, of: Seen, root: Root, under: Seq<Step>) -> bool {
    &&& told_of(of, root, under, true)
    &&& !last_repeated(start(root), under) ==> {
        let v = or_zero(
            q,
            typed_after(start(root), under),
            column(Value::Map(of.event), spelled(under)),
        );
        !(v is Missing) && !(v is List)
    }
}

/// One path gives the list that it has in the event.
#[verifier::spinoff_prover]
proof fn lemma_one_told(
    q: Asked,
    w: World,
    s: Scope,
    of: Seen,
    root: Root,
    path: Path,
    raw: Seq<Raw>,
)
    requires
        q.env == w.env,
        s.row == of.event,
        typed_as(path.steps@, path.zero, path.list, path.timed, root, raw),
        gathers(q, of, root, raw.map_values(|step: Raw| step_of(step))),
    ensures
        listed(given_by(w, s, path)) == list_at(
            q,
            of,
            root,
            raw.map_values(|step: Raw| step_of(step)),
        ),
        forall|k: int|
            0 <= k < listed(given_by(w, s, path)).len() ==> !((#[trigger] listed(
                given_by(w, s, path),
            )[k]) is Missing),
{
    let under = raw.map_values(|step: Raw| step_of(step));
    let n = raw.len() as int;
    let steps = path.steps@;
    let all = all_said(steps);
    lemma_first_steps(root, raw, n);
    assert(all.take(n) =~= all);
    assert(under.take(n) =~= under);
    assert(all.len() == steps.len());
    let name = written_as(all);
    assert(name == spelled(under));
    lemma_fields_are(root, steps, raw, n);
    let v = column(Value::Map(of.event), name);
    assert(repeats_in(steps) == last_repeated(start(root), under)) by {
        assert forall|k: int| 0 <= k < n implies ((#[trigger] steps[k]) matches Typed::Field {
            repeated,
            ..
        } && repeated) == super::own::repeated_at(start(root), under, k) by {
            assert(super::own::names_only(under.take(k + 1))) by {
                assert forall|j: int| 0 <= j < k + 1 implies (#[trigger] under.take(
                    k + 1,
                )[j]) is Name by {
                    assert(under[j] is Name);
                }
            }
            lemma_walked_repeats(root, raw, k);
            assert(all[k] == super::spelled::said(steps[k]));
            assert(steps.take(n)[k] == steps[k]);
        }
        if last_repeated(start(root), under) {
            assert(super::own::repeated_at(start(root), under, n - 1));
            assert(steps[n - 1] is Field);
        }
    }
    if last_repeated(start(root), under) {
        lemma_list_reached(q, of, root, under);
    } else {
        lemma_value_reached(q, of, root, under);
        lemma_zero_is(q, w, path.zero, typed_after(start(root), under));
        let u = or_zero(q, typed_after(start(root), under), v);
        lemma_all_present(seq![u]);
        assert(one(v) == v);
    }
}

/// The values of the paths in the event, one path after the other.
pub(super) open spec fn all_told(q: Asked, of: Seen, root: Root, unders: Seq<Seq<Step>>) -> Seq<
    Value,
> {
    Seq::new(unders.len(), |i: int| list_at(q, of, root, unders[i])).flatten()
}

/// What the column gathers of an event is what the meaning gathers of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gathered_told(
    q: Asked,
    w: World,
    s: Scope,
    of: Seen,
    root: Root,
    paths: Seq<Path>,
    raws: Seq<Seq<Raw>>,
)
    requires
        q.env == w.env,
        s.row == of.event,
        paths.len() == raws.len(),
        forall|i: int|
            #![trigger paths[i]]
            #![trigger raws[i]]
            0 <= i < paths.len() ==> typed_as(
                paths[i].steps@,
                paths[i].zero,
                paths[i].list,
                paths[i].timed,
                root,
                raws[i],
            ) && gathers(q, of, root, raws[i].map_values(|step: Raw| step_of(step))),
        apart(
            all_told(
                q,
                of,
                root,
                Seq::new(raws.len(), |i: int| raws[i].map_values(|step: Raw| step_of(step))),
            ),
        ),
    ensures
        ({
            let all = all_told(
                q,
                of,
                root,
                Seq::new(raws.len(), |i: int| raws[i].map_values(|step: Raw| step_of(step))),
            );
            gathered_items(w, s, paths) == if second(q.env, "yaral:group_twice"@) {
                distinct(all)
            } else {
                all
            }
        }),
{
    let unders = Seq::new(raws.len(), |i: int| raws[i].map_values(|step: Raw| step_of(step)));
    let given = Seq::new(paths.len(), |i: int| given_by(w, s, paths[i]));
    let lists = given.map_values(|v: Value| listed(v));
    let told = Seq::new(unders.len(), |i: int| list_at(q, of, root, unders[i]));
    assert forall|i: int| 0 <= i < paths.len() implies #[trigger] lists[i] == told[i] && forall|
        k: int,
    |
        0 <= k < lists[i].len() ==> !((#[trigger] lists[i][k]) is Missing) by {
        lemma_one_told(q, w, s, of, root, paths[i], raws[i]);
        assert(raws[i].len() >= 0);
    }
    assert(lists =~= told);
    lemma_none_missing(lists);
    lemma_all_present(lists.flatten());
    lemma_same_once(told.flatten());
}

} // verus!

verus! {

/// The path of an argument that is a field.
pub(super) open spec fn path_at(call: Call, i: int) -> WrittenPath {
    match call.args@[i].value->0.is {
        Kind::Field(path) => path,
        _ => arbitrary(),
    }
}

/// The call that a part is.
pub(super) open spec fn call_of(part: Part) -> Call {
    match part.is {
        Kind::Call(call) => call,
        _ => arbitrary(),
    }
}

/// Whether a call is `group` of bare fields, and the function of it that is made in code.
pub(super) open spec fn gathers_fields(call: Call) -> bool {
    &&& call.name@ == "group"@
    &&& defined(call.name@) == Some(Defined::Here)
    &&& !call.nocase
    &&& 1 <= call.args@.len() <= 32
    &&& forall|i: int|
        0 <= i < call.args@.len() ==> (#[trigger] call.args@[i]).name is None
            && call.args@[i].value is Some && call.args@[i].value->0.is is Field && path_at(
            call,
            i,
        ).of@.len() == 0
}

/// The same of a part.
pub(super) open spec fn group_call(part: Part) -> bool {
    part.is matches Kind::Call(call) && gathers_fields(call)
}

/// A side of a comparison whose value is proved: a simple part, or a `group`.
pub(super) open spec fn side(part: Part) -> bool {
    simple(part) || group_call(part)
}

/// The column that has the value of a `group` in each copy.
pub(super) open spec fn group_column(l: Lowering, call: Call) -> Text {
    "$element."@ + group_text_of(
        Seq::new(call.args@.len(), |i: int| written_as(steps_at(l, path_at(call, i)))),
    )
}

/// One path of a `group` that is read as the meaning gathers it: of names that the reader
/// makes and the source's own name not before it, no id and no time of the event, which have
/// names of their own, no seconds of a time, and each value one that a column gives too: no
/// list, and none missing that the meaning has a zero value for in the middle of a list.
pub(super) open spec fn path_ready(l: Lowering, q: Asked, path: WrittenPath) -> bool {
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    let root = root_of(of.from, steps);
    let typed = typed_after(start(root), steps);
    let found = reached(start(root), record(of), Seq::empty(), steps);
    &&& path.known
    &&& plain(l, path)
    &&& prefix(steps) is None
    &&& steps.len() > 0 && names_only(steps)
    &&& own_name(written_as(steps_at(l, path))) is None
    &&& !of_a_time(root, steps)
    &&& forall|i: int|
        0 <= i < found.len() ==> !((#[trigger] found[i]) is List) && (if repeats(
            start(root),
            steps,
        ) {
            !(found[i] is Missing)
        } else {
            !(or_zero(q, typed, found[i]) is Missing)
        })
}

/// What a `group` needs: a search, whose events are there; each path as [`path_ready`] says;
/// values that compare as equal only where they are the same; and `""` as the zero value of the
/// first field, where the event has none.
pub(super) open spec fn group_ready(l: Lowering, ctx: Ctx, q: Asked, call: Call) -> bool {
    &&& l.search
    &&& !(ctx is Grouped)
    &&& input_of(l, Seq::empty()) matches Some(i) && here(ctx, i) && l.inputs@[i].source is Events
    &&& seen(q, Seq::empty()).there
    &&& forall|i: int| 0 <= i < call.args@.len() ==> path_ready(l, q, #[trigger] path_at(call, i))
    &&& has_zero(l, path_at(call, 0))
    &&& apart(all_of(q, call))
    &&& group_values(q, call).len() == 0 ==> zero(q, read_typing(l, path_at(call, 0)))
        == Value::Str(Seq::empty())
}

/// Whether the type of a path has a zero value: it is no message, and no enum without one.
pub(super) open spec fn has_zero(l: Lowering, path: WrittenPath) -> bool {
    match read_typing(l, path) {
        Typing::Message(_) => false,
        Typing::Enum(names) => names.len() > 0 && unspecified(names[0]),
        _ => true,
    }
}

/// The row has under the column of a `group` the value of its copy.
pub(super) open spec fn group_fits(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    at: Scope,
    call: Call,
) -> bool {
    gathers_fields(call) && group_ready(l, ctx, q, call) ==> {
        let i = input_of(l, Seq::empty())->0;
        has(l.inputs@[i], group_column(l, call)) ==> gives(
            w,
            read_term(l, i, group_column(l, call), ctx),
            at,
            group(q, call),
        )
    }
}

/// A lowering that has grown has the same `group` as ready, in the same column.
pub(super) proof fn lemma_same_group(was: Lowering, is: Lowering, ctx: Ctx, q: Asked, call: Call)
    requires
        widens(was, is),
        gathers_fields(call),
    ensures
        group_ready(is, ctx, q, call) == group_ready(was, ctx, q, call),
        group_column(is, call) == group_column(was, call),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
        == was.inputs@[i].var && is.inputs@[i].source == was.inputs@[i].source by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    lemma_same_input(was.inputs@, is.inputs@, Seq::empty(), 0);
    assert forall|i: int| 0 <= i < call.args@.len() implies path_ready(
        is,
        q,
        #[trigger] path_at(call, i),
    ) == path_ready(was, q, path_at(call, i)) && steps_at(is, path_at(call, i)) == steps_at(
        was,
        path_at(call, i),
    ) && read_typing(is, path_at(call, i)) == read_typing(was, path_at(call, i)) by {
        let path = path_at(call, i);
        assert(call.args@[i].name is None);
        assert(path.of@ =~= Seq::<char>::empty());
        lemma_same_located(was, is, path);
        lemma_same_plain(was, is, path);
    }
    assert(path_at(call, 0) == path_at(call, 0));
    assert(Seq::new(call.args@.len(), |i: int| written_as(steps_at(is, path_at(call, i))))
        =~= Seq::new(call.args@.len(), |i: int| written_as(steps_at(was, path_at(call, i)))));
}

/// Whether a typed path is what the lowering locates a path of the query as.
pub(super) open spec fn read_as(l: Lowering, path: WrittenPath, typed: Path) -> bool {
    &&& located(l, path) matches Some((_, steps)) && steps == all_said(typed.steps@)
    &&& located(l, path) matches Some((i, _)) && typed_as(
        typed.steps@,
        typed.zero,
        typed.list,
        typed.timed,
        source_root(l.inputs@[i].source, path.steps@),
        below_root(path.steps@),
    )
}

/// A path that has a zero value has the term of one.
pub(super) proof fn lemma_has_zero(l: Lowering, q: Asked, path: WrittenPath, typed: Path)
    requires
        path.of@.len() == 0,
        read_as(l, path, typed),
        path_ready(l, q, path),
        has_zero(l, path),
    ensures
        !(typed.zero is Message) && !(typed.zero is EnumOpen),
{
    let raw = below_root(path.steps@);
    assert(path.steps@.map_values(|step: Raw| step_of(step)) =~= steps_of(path));
    assert(raw.map_values(|step: Raw| step_of(step)) =~= steps_of(path));
}

/// The values of all fields of a `group`, one field after the other.
pub(super) open spec fn all_of(q: Asked, call: Call) -> Seq<Value> {
    Seq::new(call.args@.len(), |i: int| whole(q, path_at(call, i))).flatten()
}

/// `group` takes them all, or each once.
proof fn lemma_group_values(q: Asked, call: Call)
    requires
        gathers_fields(call),
    ensures
        group_values(q, call) == if second(q.env, "yaral:group_twice"@) {
            distinct(all_of(q, call))
        } else {
            all_of(q, call)
        },
{
    let lists = Seq::new(
        call.args@.len(),
        |i: int|
            match call.args@[i].value {
                Some(part) => match part.is {
                    Kind::Field(path) => whole(q, path),
                    _ => Seq::empty(),
                },
                None => Seq::empty(),
            },
    );
    let own = Seq::new(call.args@.len(), |i: int| whole(q, path_at(call, i)));
    assert forall|i: int| 0 <= i < lists.len() implies lists[i] == own[i] by {
        assert(call.args@[i].name is None);
    }
    assert(lists =~= own);
}

/// The list that `Input::gathered` sets for a `group` holds, in the row of the event, the
/// values that the meaning gathers, for the paths of [`gathers`].
pub(super) proof fn lemma_group_listed(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    call: Call,
    typed: Seq<Path>,
)
    requires
        q.env == w.env,
        s.row == seen(q, Seq::empty()).event,
        gathers_fields(call),
        group_ready(l, ctx, q, call),
        comes_from(l.inputs@[input_of(l, Seq::empty())->0].source, seen(q, Seq::empty()).from),
        typed.len() == call.args@.len(),
        forall|k: int| 0 <= k < typed.len() ==> read_as(l, path_at(call, k), #[trigger] typed[k]),
        forall|k: int|
            0 <= k < typed.len() ==> gathers(
                q,
                seen(q, Seq::empty()),
                Root::Udm,
                steps_of(#[trigger] path_at(call, k)),
            ),
    ensures
        gathered_items(w, s, typed) == group_values(q, call),
{
    let of = seen(q, Seq::empty());
    let raws = Seq::new(typed.len(), |i: int| path_at(call, i).steps@);
    let to = |step: Raw| step_of(step);
    let unders = Seq::new(raws.len(), |i: int| raws[i].map_values(to));
    let i = input_of(l, Seq::empty())->0;
    assert forall|k: int| 0 <= k < typed.len() implies #[trigger] whole(q, path_at(call, k))
        == list_at(q, of, Root::Udm, unders[k]) && unders[k] == steps_of(path_at(call, k))
        && typed_as(
        typed[k].steps@,
        typed[k].zero,
        typed[k].list,
        typed[k].timed,
        Root::Udm,
        raws[k],
    ) by {
        let path = path_at(call, k);
        assert(call.args@[k].name is None);
        assert(path.of@ =~= Seq::<char>::empty());
        assert(path_ready(l, q, path));
        assert(read_as(l, path, typed[k]));
        assert(path.steps@.map_values(to) =~= steps_of(path));
    }
    assert forall|k: int|
        #![trigger typed[k]]
        #![trigger raws[k]]
        0 <= k < typed.len() implies typed_as(
        typed[k].steps@,
        typed[k].zero,
        typed[k].list,
        typed[k].timed,
        Root::Udm,
        raws[k],
    ) && gathers(q, of, Root::Udm, raws[k].map_values(to)) by {
        assert(whole(q, path_at(call, k)) == whole(q, path_at(call, k)));
    }
    lemma_group_values(q, call);
    assert(Seq::new(call.args@.len(), |i: int| whole(q, path_at(call, i))) =~= Seq::new(
        unders.len(),
        |i: int| list_at(q, of, Root::Udm, unders[i]),
    )) by {
        assert forall|k: int| 0 <= k < typed.len() implies #[trigger] whole(q, path_at(call, k))
            == list_at(q, of, Root::Udm, unders[k]) by {}
    }
    lemma_gathered_told(q, w, s, of, Root::Udm, typed, raws);
}

/// In the row of a copy, where what is unnested into the column is the element that the copy
/// is of, or nothing where the list is empty, the column has the value of `group`.
pub(super) proof fn lemma_group_copied(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    call: Call,
    typed: Path,
)
    requires
        q.env == w.env,
        gathers_fields(call),
        group_ready(l, ctx, q, call),
        read_as(l, path_at(call, 0), typed),
        ({
            let copy = seen(q, Seq::empty()).copy;
            let at = if copy.dom().contains(group_key(call)) {
                copy[group_key(call)] as int
            } else {
                0
            };
            let values = group_values(q, call);
            if values.len() == 0 {
                cell_of(s, group_column(l, call)) is Missing
            } else {
                at < values.len() && cell_of(s, group_column(l, call)) == values[at] && !(
                values[at] is Missing)
            }
        }),
    ensures
        filled(w, false, typed.zero, cell_of(s, group_column(l, call))) == group(q, call),
{
    let path = path_at(call, 0);
    assert(call.args@[0].name is None);
    assert(path_ready(l, q, path));
    let raw = below_root(path.steps@);
    assert(path.steps@.map_values(|step: Raw| step_of(step)) =~= steps_of(path));
    assert(raw.map_values(|step: Raw| step_of(step)) =~= steps_of(path));
    lemma_zero_is(q, w, typed.zero, read_typing(l, path));
}

/// The column that the lowering makes of its paths is the one that `fits` speaks of.
pub(super) proof fn lemma_group_column(l: Lowering, call: Call, typed: Seq<Path>)
    requires
        typed.len() == call.args@.len(),
        forall|k: int| 0 <= k < typed.len() ==> read_as(l, path_at(call, k), #[trigger] typed[k]),
    ensures
        group_column(l, call) == "$element."@ + group_text_of(names_of(typed)),
{
    assert(Seq::new(call.args@.len(), |i: int| written_as(steps_at(l, path_at(call, i))))
        =~= names_of(typed)) by {
        assert forall|k: int| 0 <= k < typed.len() implies written_as(steps_at(l, path_at(call, k)))
            == #[trigger] names_of(typed)[k] by {
            assert(read_as(l, path_at(call, k), typed[k]));
        }
    }
}

/// The value of a `group` is what `meaning::functions::group` says.
pub(super) proof fn lemma_group_meant(q: Asked, part: Part, depth: nat)
    requires
        group_call(part),
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
    ensures
        part.is matches Kind::Call(call) && meant(q, part, depth, None) == group(q, call),
{
    if let Kind::Call(call) = part.is {
        letters![
            "group" "re.regex" "re.capture" "re.capture_all" "re.replace" "timestamp.get_timestamp"
            "strings.trim" "strings.ltrim" "strings.rtrim" "strings.split" "arrays.min" "math.round"
            "timestamp.as_unix_seconds" "timestamp.get_"
        ];
        assert(!has_metric_argument(call)) by {
            assert forall|i: int| !metric_argument(call, i) by {
                if 0 <= i < call.args@.len() {
                    assert(call.args@[i].name is None);
                }
            }
        }
        assert(!"timestamp.get_"@.is_prefix_of("group"@));
        reveal_with_fuel(meant, 2);
    }
}

} // verus!
