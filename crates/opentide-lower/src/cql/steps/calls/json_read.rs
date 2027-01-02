//! `parseJson()`, where every column that the query reads later
//! under the prefix is a name without an index: the object is put in the module's column,
//! and each of those columns is read from it with `get`, along every way to cut its name
//! into keys.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{can_set, lemma_field_settled, set_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::lemma_sets_elements;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_nulls::{kinded, null_along};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_plain::{
    blanked, column_says, found_of, lemma_plain_nodes, lemma_read_flat, lemma_reads_flat,
    mark_text, marks_of, no_bracket, plain_under, read_along, read_value, reads_of, split_of,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_reads::{
    cuts, dot_joined, got, lemma_cuts_join, lemma_joined_push, no_dots, off_the_way,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_stage::object;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::json_terms::{
    blank_said, bracketed, chosen_of, entries_said, first_of, key_found, lemma_blank_said,
    lemma_blank_test, lemma_bracket_test, lemma_choose_else, lemma_choose_term,
    lemma_coalesce_term, lemma_element_worth, lemma_entries_term, lemma_get_term, lemma_key_there,
    lemma_kind_test, lemma_list_bracketed, lemma_made_worth, lemma_real_meets, lemma_type_term,
    lemma_written_worth, written_value,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::lemma_by_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{self, behind, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, column_of, field, read};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{lists_read, read_behind};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::huge;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::{
    each_zero_or_one, json_args, json_gives, json_means, read_or_outside, said_number, said_value,
    under,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::Nulls;
use super::super::super::{Columns, Flow, Lowerer, names::Names, wide};
use super::super::boxes::settable;
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::json_step::{
    asked_as, asked_some, lemma_meant, lemma_query_alone, object_value, passes_object, puts_object,
};
use super::json_step::{json_asked, plain_call_of_one};
use crate::cql::json::KEYS;
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Op, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads, argument_says, box_says, call_json, cases_say, each, says as says_predicate, says_plan,
    says_term,
};
use crate::placed::{self, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, argument_gives, lemma_box_gives};
#[cfg(verus_keep_ghost)]
use crate::told::{
    child, gives, lemma_any_tells, lemma_constant_worth, lemma_present_tells, lemma_tests_tell,
    lemma_text_worth, tells, true_when, type_said, worth,
};
use crate::words::{Case, Depends, OnFailure, Repeats};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::type_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::quoted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};

verus! {

#[cfg(verus_keep_ghost)]
/// The names that a stage answers for.
type Named = spec_fn(Text) -> bool;

/// What LogScale answers from values alone, of one event, is one string.
pub(in crate::cql) proof fn lemma_flat_answer(e: Env, name: Text, values: Seq<Value>)
    requires
        super::super::super::seen::vendors(e),
    ensures
        one_string(answer(e, name, values)),
        one(answer(e, name, values)) == answer(e, name, values),
{
}

/// What the box of a long number answers is one string.
proof fn lemma_number_flat(e: Env, src: Value, prefix: Text, name: Text)
    requires
        super::super::super::seen::vendors(e),
    ensures
        one_string(said_number(e, src, prefix, name)),
{
    let values = seq![src, Value::Str(prefix), Value::Str(name)];
    lemma_flat_answer(e, "parseJson() number"@, values);
}

/// What the module's column holds, as a term of the row reads it.
pub(super) open spec fn held(q: Asked) -> Value {
    read(q, object())
}

/// What the case of a `real` gives: for one of a size of 2^63 or more, the answer `long`
/// for its member.
pub(super) open spec fn real_said(u: Value, long: Value) -> Value {
    if huge(u) {
        long
    } else {
        written_value(u)
    }
}

/// What a kind test holds of a value.
pub(super) open spec fn of_kind(u: Value, kinds: Seq<Text>) -> bool {
    !(u is Missing) && kinds.contains(type_name(u))
}

/// The first case that holds reads the value of the object.
proof fn lemma_cases_read(w: World, u: Value, off: bool, v: Value)
    requires
        !off ==> !bracketed(u),
        one_string(v),
    ensures
        !off ==> chosen_of(
            seq![
                off,
                of_kind(u, seq!["string"@, "int"@]),
                of_kind(u, seq!["real"@]),
                of_kind(u, seq!["bool"@]),
                of_kind(u, seq!["map"@, "list"@]),
            ],
            seq![
                Value::Missing,
                cast(u, Kind::Str, None, Fraction::Cut),
                real_said(u, v),
                said_value(w.env, u),
                Value::Missing,
            ],
        ) == read_value(w.env, u, v),
        off ==> chosen_of(
            seq![
                off,
                of_kind(u, seq!["string"@, "int"@]),
                of_kind(u, seq!["real"@]),
                of_kind(u, seq!["bool"@]),
                of_kind(u, seq!["map"@, "list"@]),
            ],
            seq![
                Value::Missing,
                cast(u, Kind::Str, None, Fraction::Cut),
                real_said(u, v),
                said_value(w.env, u),
                Value::Missing,
            ],
        ) == Value::Missing,
{
    reveal_strlit("string");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("bool");
    reveal_strlit("map");
    reveal_strlit("list");
    reveal_strlit("missing");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    assert("real"@[0] != "bool"@[0]);
    assert("string"@.len() == 6 && "int"@.len() == 3 && "real"@.len() == 4 && "bool"@.len() == 4);
    let holds = seq![
        off,
        of_kind(u, seq!["string"@, "int"@]),
        of_kind(u, seq!["real"@]),
        of_kind(u, seq!["bool"@]),
        of_kind(u, seq!["map"@, "list"@]),
    ];
    let values = seq![
        Value::Missing,
        cast(u, Kind::Str, None, Fraction::Cut),
        real_said(u, v),
        said_value(w.env, u),
        Value::Missing,
    ];
    let (h1, v1) = (holds.drop_first(), values.drop_first());
    let (h2, v2) = (h1.drop_first(), v1.drop_first());
    let (h3, v3) = (h2.drop_first(), v2.drop_first());
    let (h4, v4) = (h3.drop_first(), v3.drop_first());
    let (h5, v5) = (h4.drop_first(), v4.drop_first());
    assert(h1[0] == holds[1] && v1[0] == values[1]);
    assert(h2[0] == holds[2] && v2[0] == values[2]);
    assert(h3[0] == holds[3] && v3[0] == values[3]);
    assert(h4[0] == holds[4] && v4[0] == values[4]);
    assert(h5.len() == 0);
    assert(chosen_of(h5, v5) == Value::Missing);
    assert(chosen_of(h4, v4) == Value::Missing) by {
        assert(chosen_of(h4, v4) == if h4[0] {
            v4[0]
        } else {
            chosen_of(h5, v5)
        });
    }
    assert(chosen_of(h3, v3) == if h3[0] {
        v3[0]
    } else {
        chosen_of(h4, v4)
    });
    assert(chosen_of(h2, v2) == if h2[0] {
        v2[0]
    } else {
        chosen_of(h3, v3)
    });
    assert(chosen_of(h1, v1) == if h1[0] {
        v1[0]
    } else {
        chosen_of(h2, v2)
    });
    assert(chosen_of(holds, values) == if holds[0] {
        values[0]
    } else {
        chosen_of(h1, v1)
    });
    if !(u is Missing) {
        lemma_kinds(u);
    }
}

/// Which of the kind tests holds, by the kind of the value.
proof fn lemma_kinds(u: Value)
    requires
        !(u is Missing),
    ensures
        of_kind(u, seq!["string"@, "int"@]) == (u is Str || u is Int),
        of_kind(u, seq!["real"@]) == (u is Real),
        of_kind(u, seq!["bool"@]) == (u is Bool),
{
    reveal_strlit("string");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("bool");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    let t = type_name(u);
    assert("string"@.len() == 6 && "int"@.len() == 3 && "real"@.len() == 4 && "bool"@.len() == 4);
    assert("real"@[0] != "bool"@[0] && "real"@[0] != "time"@[0] && "real"@[0] != "list"@[0]);
    assert("bool"@[0] != "time"@[0] && "bool"@[0] != "list"@[0]);
    assert("int"@[0] != "map"@[0]);
    let two = seq!["string"@, "int"@];
    assert(two[0] == "string"@ && two[1] == "int"@);
    assert(two.contains(t) == (t == "string"@ || t == "int"@));
    let only = seq!["real"@];
    assert(only[0] == "real"@);
    assert(only.contains(t) == (t == "real"@));
    let boolean = seq!["bool"@];
    assert(boolean[0] == "bool"@);
    assert(boolean.contains(t) == (t == "bool"@));
}

/// The texts of some strings.
pub(super) open spec fn views(of: Seq<String>) -> Seq<Text> {
    of.map_values(|one: String| one@)
}

/// The text of `handleNull`, if the `null`s are not discarded.
pub(super) open spec fn mark_view(mark: Option<&str>) -> Option<Text> {
    match mark {
        Some(m) => Some(m@),
        None => None,
    }
}

/// What the terms of a column's paths are worth: the choice of the one path, or what is
/// read of each and after it what the null cases give.
pub(super) open spec fn said_of(
    e: Env,
    of: Value,
    paths: Seq<Seq<Text>>,
    ex: bool,
    nulls: Nulls,
    long: Value,
) -> Seq<Value> {
    if paths.len() == 1 {
        seq![first_of(found_of(e, of, paths, ex, nulls, long))]
    } else {
        found_of(e, of, paths, ex, nulls, long)
    }
}

/// The texts of some paths.
pub(super) open spec fn paths_of(of: Seq<Vec<String>>) -> Seq<Seq<Text>> {
    of.map_values(|one: Vec<String>| views(one@))
}

/// Whether the array test of the first `i + 1` keys of a path holds.
spec fn step_says(q: Asked, keys: Seq<Text>, i: int) -> bool {
    bracketed(got(held(q), keys.take(i + 1)))
}

/// The parts of the name that the paths read.
pub(super) open spec fn split_by(prefix: Text, name: Text, paths: Seq<Vec<String>>) -> Seq<Text> {
    choose|parts: Seq<Text>| #[trigger]
        split_of(prefix, name, parts) && paths_of(paths) == cuts(parts)
}

/// Whether some paths are the ways to cut a column's name, without the prefix, into keys.
pub(super) open spec fn read_as(prefix: Text, name: Text, paths: Seq<Vec<String>>) -> bool {
    exists|parts: Seq<Text>| #[trigger]
        split_of(prefix, name, parts) && paths_of(paths) == cuts(parts)
}

proof fn lemma_joined_last(before: Seq<Text>, last: Text, c: char)
    ensures
        dot_joined(before.push(last.push(c))) == dot_joined(before.push(last)).push(c),
{
    if before.len() == 0 {
        assert(before.push(last.push(c)) =~= seq![last.push(c)]);
        assert(before.push(last) =~= seq![last]);
    } else {
        lemma_joined_push(before, last.push(c));
        lemma_joined_push(before, last);
        assert(dot_joined(before.push(last.push(c))) =~= dot_joined(before.push(last)).push(c));
    }
}

proof fn lemma_joined_dot(before: Seq<Text>)
    requires
        before.len() > 0,
    ensures
        dot_joined(before.push(Seq::empty())) == dot_joined(before).push('.'),
{
    lemma_joined_push(before, Seq::empty());
    assert(dot_joined(before.push(Seq::empty())) =~= dot_joined(before).push('.'));
}

/// The `i`th cut behind one more part, of the cuts of the rest.
spec fn cut_at(head: Text, rest: Seq<Seq<Text>>, i: int) -> Seq<Text> {
    if i % 2 == 0 {
        seq![head] + rest[i / 2]
    } else {
        rest[i / 2].update(0, head + seq!['.'] + rest[i / 2][0])
    }
}

/// Where a case of a member holds and what it then gives, of every row.
#[verifier::opaque]
spec fn is_case(
    of: (Predicate, Term),
    holds: spec_fn(Value) -> bool,
    value: spec_fn(Env, Value, Value) -> Value,
    names: crate::told::plans::Names,
    long: Term,
) -> bool {
    forall|w: World, s: Scope, q: Asked, v: Value|
        #![trigger true_when(w, of.0, s, holds(held(q))), worth(w, long, s, v)]
        q.row == s.row && has_plans(w, names) && worth(w, long, s, v) ==> true_when(
            w,
            of.0,
            s,
            holds(held(q)),
        ) && (holds(held(q)) ==> worth(w, of.1, s, value(w.env, held(q), v)))
}

/// A copy of the term that asks for the long numbers says the same of a case.
proof fn lemma_case_copied(
    of: (Predicate, Term),
    holds: spec_fn(Value) -> bool,
    value: spec_fn(Env, Value, Value) -> Value,
    names: crate::told::plans::Names,
    copy: Term,
    long: Term,
)
    requires
        copy.formal() == long.formal(),
        is_case(of, holds, value, names, copy),
    ensures
        is_case(of, holds, value, names, long),
{
    reveal(is_case);
    assert forall|w: World, s: Scope, q: Asked, v: Value|
        #![trigger true_when(w, of.0, s, holds(held(q))), worth(w, long, s, v)]
        q.row == s.row && has_plans(w, names) && worth(w, long, s, v) implies true_when(
        w,
        of.0,
        s,
        holds(held(q)),
    ) && (holds(held(q)) ==> worth(w, of.1, s, value(w.env, held(q), v))) by {
        assert(worth(w, copy, s, v));
        let seen = true_when(w, of.0, s, holds(held(q)));
        assert(seen);
    }
}

/// The same, whichever term asks for the long numbers.
spec fn any_case(
    of: (Predicate, Term),
    holds: spec_fn(Value) -> bool,
    value: spec_fn(Env, Value, Value) -> Value,
    names: crate::told::plans::Names,
) -> bool {
    forall|long: Term| #[trigger] is_case(of, holds, value, names, long)
}

proof fn lemma_case(
    w: World,
    s: Scope,
    q: Asked,
    of: (Predicate, Term),
    holds: spec_fn(Value) -> bool,
    value: spec_fn(Env, Value, Value) -> Value,
    names: crate::told::plans::Names,
    long: Term,
    v: Value,
)
    requires
        is_case(of, holds, value, names, long),
        q.row == s.row,
        has_plans(w, names),
        worth(w, long, s, v),
    ensures
        true_when(w, of.0, s, holds(held(q))),
        holds(held(q)) ==> worth(w, of.1, s, value(w.env, held(q), v)),
{
    reveal(is_case);
    assert(true_when(w, of.0, s, holds(held(q))));
}

/// The five cases of a path are worth what is read along it.
/// Which of the five cases of a path hold.
spec fn case_holds(of: Value, keys: Seq<Text>) -> Seq<bool> {
    let u = got(of, keys);
    seq![
        off_the_way(of, keys),
        of_kind(u, seq!["string"@, "int"@]),
        of_kind(u, seq!["real"@]),
        of_kind(u, seq!["bool"@]),
        of_kind(u, seq!["map"@, "list"@]),
    ]
}

/// What the five cases give.
spec fn case_values(e: Env, of: Value, keys: Seq<Text>, v: Value) -> Seq<Value> {
    let u = got(of, keys);
    seq![
        Value::Missing,
        cast(u, Kind::Str, None, Fraction::Cut),
        real_said(u, v),
        said_value(e, u),
        Value::Missing,
    ]
}

#[verifier::spinoff_prover]
proof fn lemma_rest_cases(
    w: World,
    s: Scope,
    q: Asked,
    keys: Seq<Text>,
    rest: Seq<(Predicate, Term)>,
    names: crate::told::plans::Names,
    long: Term,
    v: Value,
)
    requires
        q.row == s.row,
        has_plans(w, names),
        worth(w, long, s, v),
        rest.len() == 5,
        is_case(
            rest[0],
            |o: Value| off_the_way(o, keys),
            |e: Env, o: Value, v: Value| Value::Missing,
            names,
            long,
        ),
        is_case(
            rest[1],
            |o: Value| of_kind(got(o, keys), seq!["string"@, "int"@]),
            |e: Env, o: Value, v: Value| cast(got(o, keys), Kind::Str, None, Fraction::Cut),
            names,
            long,
        ),
        is_case(
            rest[2],
            |o: Value| of_kind(got(o, keys), seq!["real"@]),
            |e: Env, o: Value, v: Value| real_said(got(o, keys), v),
            names,
            long,
        ),
        is_case(
            rest[3],
            |o: Value| of_kind(got(o, keys), seq!["bool"@]),
            |e: Env, o: Value, v: Value| said_value(e, got(o, keys)),
            names,
            long,
        ),
        is_case(
            rest[4],
            |o: Value| of_kind(got(o, keys), seq!["map"@, "list"@]),
            |e: Env, o: Value, v: Value| Value::Missing,
            names,
            long,
        ),
    ensures
        forall|i: int|
            0 <= i < 5 ==> true_when(w, #[trigger] rest[i].0, s, case_holds(held(q), keys)[i]),
        forall|i: int|
            0 <= i < 5 && case_holds(held(q), keys)[i] ==> worth(
                w,
                (#[trigger] rest[i]).1,
                s,
                case_values(w.env, held(q), keys, v)[i],
            ),
{
    hide(got);
    hide(off_the_way);
    lemma_case(
        w,
        s,
        q,
        rest[0],
        |o: Value| off_the_way(o, keys),
        |e: Env, o: Value, v: Value| Value::Missing,
        names,
        long,
        v,
    );
    lemma_case(
        w,
        s,
        q,
        rest[1],
        |o: Value| of_kind(got(o, keys), seq!["string"@, "int"@]),
        |e: Env, o: Value, v: Value| cast(got(o, keys), Kind::Str, None, Fraction::Cut),
        names,
        long,
        v,
    );
    lemma_case(
        w,
        s,
        q,
        rest[2],
        |o: Value| of_kind(got(o, keys), seq!["real"@]),
        |e: Env, o: Value, v: Value| real_said(got(o, keys), v),
        names,
        long,
        v,
    );
    lemma_case(
        w,
        s,
        q,
        rest[3],
        |o: Value| of_kind(got(o, keys), seq!["bool"@]),
        |e: Env, o: Value, v: Value| said_value(e, got(o, keys)),
        names,
        long,
        v,
    );
    lemma_case(
        w,
        s,
        q,
        rest[4],
        |o: Value| of_kind(got(o, keys), seq!["map"@, "list"@]),
        |e: Env, o: Value, v: Value| Value::Missing,
        names,
        long,
        v,
    );
}

/// A case behind others gives its value where none of them holds.
proof fn lemma_chosen_tail(holds: Seq<bool>, values: Seq<Value>, last: bool, value: Value)
    requires
        holds.len() == values.len(),
    ensures
        chosen_of(holds.push(last), values.push(value)) == if exists|i: int|
            0 <= i < holds.len() && #[trigger] holds[i] {
            chosen_of(holds, values)
        } else if last {
            value
        } else {
            Value::Missing
        },
    decreases holds.len(),
{
    let (h, v) = (holds.push(last), values.push(value));
    if holds.len() == 0 {
        assert(h.drop_first() =~= Seq::<bool>::empty());
        assert(v.drop_first() =~= Seq::<Value>::empty());
        reveal_with_fuel(chosen_of, 2);
    } else {
        assert(h.drop_first() =~= holds.drop_first().push(last));
        assert(v.drop_first() =~= values.drop_first().push(value));
        lemma_chosen_tail(holds.drop_first(), values.drop_first(), last, value);
        if !holds[0] {
            assert((exists|i: int| 0 <= i < holds.len() && #[trigger] holds[i]) == (exists|i: int|
                0 <= i < holds.drop_first().len() && #[trigger] holds.drop_first()[i])) by {
                if exists|i: int| 0 <= i < holds.len() && #[trigger] holds[i] {
                    let i = choose|i: int| 0 <= i < holds.len() && #[trigger] holds[i];
                    assert(holds.drop_first()[i - 1]);
                }
                if exists|i: int|
                    0 <= i < holds.drop_first().len() && #[trigger] holds.drop_first()[i] {
                    let i = choose|i: int|
                        0 <= i < holds.drop_first().len() && #[trigger] holds.drop_first()[i];
                    assert(holds[i + 1]);
                }
            }
        }
    }
}

/// A case holds where the path is off the way, the text is empty and left out, or the
/// value is of a kind of JSON.
proof fn lemma_some_case(w: World, u: Value, off: bool, ex: bool)
    requires
        !off ==> !bracketed(u),
    ensures
        ({
            let holds = with_blank(
                seq![
                    off,
                    of_kind(u, seq!["string"@, "int"@]),
                    of_kind(u, seq!["real"@]),
                    of_kind(u, seq!["bool"@]),
                    of_kind(u, seq!["map"@, "list"@]),
                ],
                ex,
                blank_said(w, u),
            );
            &&& (exists|i: int| 0 <= i < holds.len() && #[trigger] holds[i]) ==> off || kinded(u)
            &&& off || kinded(u) ==> (exists|i: int| 0 <= i < holds.len() && #[trigger] holds[i])
        }),
{
    let plain = seq![
        off,
        of_kind(u, seq!["string"@, "int"@]),
        of_kind(u, seq!["real"@]),
        of_kind(u, seq!["bool"@]),
        of_kind(u, seq!["map"@, "list"@]),
    ];
    let holds = with_blank(plain, ex, blank_said(w, u));
    assert(!(u is Missing) ==> (of_kind(u, seq!["map"@, "list"@]) == (u is Map || u is List))) by {
        if !(u is Missing) {
            lemma_parts_kind(u);
        }
    }
    if !(u is Missing) {
        lemma_kinds(u);
    }
    if !(u is List) {
        lemma_blank_said(w, u);
    } else {
        lemma_list_bracketed(u);
    }
    if off {
        assert(holds[0]);
    } else if kinded(u) {
        let k: int = if u is Str || u is Int {
            1
        } else if u is Real {
            2
        } else if u is Bool {
            3
        } else {
            4
        };
        assert(plain[k]);
        if ex {
            assert(holds[k + 1] == plain[k]);
        }
    }
    if exists|i: int| 0 <= i < holds.len() && #[trigger] holds[i] {
        let i = choose|i: int| 0 <= i < holds.len() && #[trigger] holds[i];
        if ex && i >= 2 {
            assert(holds[i] == plain[i - 1]);
        }
    }
}

proof fn lemma_parts_kind(u: Value)
    requires
        !(u is Missing),
    ensures
        of_kind(u, seq!["map"@, "list"@]) == (u is Map || u is List),
{
    reveal_strlit("string");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("bool");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    let t = type_name(u);
    let two = seq!["map"@, "list"@];
    assert(two[0] == "map"@ && two[1] == "list"@);
    assert(two.contains(t) == (t == "map"@ || t == "list"@));
    assert("string"@[0] != "map"@[0] && "string"@[0] != "list"@[0]);
    assert("int"@[0] != "map"@[0] && "int"@[0] != "list"@[0]);
    assert("real"@[0] != "map"@[0] && "real"@[0] != "list"@[0]);
    assert("bool"@[0] != "map"@[0] && "bool"@[0] != "list"@[0]);
    assert("time"@[0] != "map"@[0] && "time"@[0] != "list"@[0]);
    assert("duration"@[0] != "map"@[0] && "duration"@[0] != "list"@[0]);
    assert("ip"@[0] != "map"@[0] && "ip"@[0] != "list"@[0]);
}

/// What the choice of a path is worth: what is read along it, and with a case of a `null`
/// behind, else what that case gives.
pub(super) open spec fn along(
    e: Env,
    of: Value,
    keys: Seq<Text>,
    ex: bool,
    mark: Option<Text>,
    long: Value,
) -> Value {
    match mark {
        None => read_along(e, of, keys, ex, long),
        Some(m) => first_of(seq![read_along(e, of, keys, ex, long), null_along(of, keys, m, true)]),
    }
}

/// The choice of the cases of a path is worth what is read along it, in every row.
#[verifier::spinoff_prover]
proof fn lemma_value_there(
    names: crate::told::plans::Names,
    keys: Seq<Text>,
    r: Term,
    choice: Term,
    all: Seq<(Predicate, Term)>,
    ex: bool,
    rest: Seq<(Predicate, Term)>,
    blank: (Predicate, Term),
    marked: Seq<(Predicate, Term)>,
    mark: Option<Text>,
    long: Term,
)
    requires
        forall|g: crate::told::plans::Ground| #[trigger] (names.given)(g) ==> flow::vendors(g),
        rest.len() == 5,
        all == if ex {
            seq![rest[0], blank] + rest.drop_first()
        } else {
            rest
        },
        ex ==> forall|w: World, s: Scope, q: Asked|
            #![trigger true_when(w, blank.0, s, blank_said(w, got(held(q), keys)))]
            q.row == s.row ==> true_when(w, blank.0, s, blank_said(w, got(held(q), keys))) && worth(
                w,
                blank.1,
                s,
                Value::Missing,
            ),
        any_case(
            rest[0],
            |o: Value| off_the_way(o, keys),
            |e: Env, o: Value, v: Value| Value::Missing,
            names,
        ),
        any_case(
            rest[1],
            |o: Value| of_kind(got(o, keys), seq!["string"@, "int"@]),
            |e: Env, o: Value, v: Value| cast(got(o, keys), Kind::Str, None, Fraction::Cut),
            names,
        ),
        is_case(
            rest[2],
            |o: Value| of_kind(got(o, keys), seq!["real"@]),
            |e: Env, o: Value, v: Value| real_said(got(o, keys), v),
            names,
            long,
        ),
        any_case(
            rest[3],
            |o: Value| of_kind(got(o, keys), seq!["bool"@]),
            |e: Env, o: Value, v: Value| said_value(e, got(o, keys)),
            names,
        ),
        any_case(
            rest[4],
            |o: Value| of_kind(got(o, keys), seq!["map"@, "list"@]),
            |e: Env, o: Value, v: Value| Value::Missing,
            names,
        ),
        keys.len() > 0,
        forall|x: means::Term| #[trigger]
            says_term(choice.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && cases_say(all + marked, ps) && other is None),
        forall|y: means::Term| #[trigger]
            says_term(r.formal(), y) ==> says_term(choice.formal(), y),
        marked.len() == if mark is Some {
            1int
        } else {
            0int
        },
        mark is Some ==> forall|w: World, s: Scope, q: Asked|
            #![trigger true_when(w, marked[0].0, s, key_found(got(held(q), keys.drop_last()), keys.last()))]
            q.row == s.row ==> true_when(
                w,
                marked[0].0,
                s,
                key_found(got(held(q), keys.drop_last()), keys.last()),
            ) && worth(w, marked[0].1, s, Value::Str(mark->0)),
    ensures
        forall|w: World, s: Scope, q: Asked, v: Value|
            #![trigger worth(w, r, s, along(w.env, held(q), keys, ex, mark, v))]
            has_plans(w, names) && q.row == s.row && q.env == w.env && worth(w, long, s, v)
                && one_string(v) ==> worth(w, r, s, along(w.env, held(q), keys, ex, mark, v)),
{
    hide(along);
    hide(key_found);
    hide(is_case);
    hide(blank_said);
    hide(got);
    hide(off_the_way);
    reveal(any_case);
    assert(is_case(
        rest[0],
        |o: Value| off_the_way(o, keys),
        |e: Env, o: Value, v: Value| Value::Missing,
        names,
        long,
    ));
    assert(is_case(
        rest[1],
        |o: Value| of_kind(got(o, keys), seq!["string"@, "int"@]),
        |e: Env, o: Value, v: Value| cast(got(o, keys), Kind::Str, None, Fraction::Cut),
        names,
        long,
    ));
    assert(is_case(
        rest[3],
        |o: Value| of_kind(got(o, keys), seq!["bool"@]),
        |e: Env, o: Value, v: Value| said_value(e, got(o, keys)),
        names,
        long,
    ));
    assert(is_case(
        rest[4],
        |o: Value| of_kind(got(o, keys), seq!["map"@, "list"@]),
        |e: Env, o: Value, v: Value| Value::Missing,
        names,
        long,
    ));
    assert forall|w: World, s: Scope, q: Asked, v: Value|
        #![trigger worth(w, r, s, along(w.env, held(q), keys, ex, mark, v))]
        has_plans(w, names) && q.row == s.row && q.env == w.env && worth(w, long, s, v)
            && one_string(v) implies worth(w, r, s, along(w.env, held(q), keys, ex, mark, v)) by {
        assert((names.given)(ground(w)));
        assert(crate::cql::seen::vendors(w.env));
        if ex {
            assert(true_when(w, blank.0, s, blank_said(w, got(held(q), keys))));
        }
        if mark is Some {
            assert(true_when(
                w,
                marked[0].0,
                s,
                key_found(got(held(q), keys.drop_last()), keys.last()),
            ));
        }
        lemma_member_value(
            w,
            s,
            q,
            keys,
            r,
            choice,
            all,
            ex,
            rest,
            blank,
            marked,
            mark,
            names,
            long,
            v,
        );
    }
}

/// Two cases in front that give nothing are one.
proof fn lemma_first_two(a: bool, b: bool, holds: Seq<bool>, values: Seq<Value>)
    ensures
        chosen_of(seq![a, b] + holds, seq![Value::Missing, Value::Missing] + values) == chosen_of(
            seq![a || b] + holds,
            seq![Value::Missing] + values,
        ),
{
    let two = (seq![a, b] + holds, seq![Value::Missing, Value::Missing] + values);
    let one = (seq![a || b] + holds, seq![Value::Missing] + values);
    assert(two.0.drop_first() =~= seq![b] + holds);
    assert(two.1.drop_first() =~= seq![Value::Missing] + values);
    assert((seq![b] + holds).drop_first() =~= holds);
    assert((seq![Value::Missing] + values).drop_first() =~= values);
    assert(one.0.drop_first() =~= holds);
    assert(one.1.drop_first() =~= values);
    reveal_with_fuel(chosen_of, 3);
}

#[verifier::spinoff_prover]
proof fn lemma_member_value(
    w: World,
    s: Scope,
    q: Asked,
    keys: Seq<Text>,
    r: Term,
    choice: Term,
    all: Seq<(Predicate, Term)>,
    ex: bool,
    rest: Seq<(Predicate, Term)>,
    blank: (Predicate, Term),
    marked: Seq<(Predicate, Term)>,
    mark: Option<Text>,
    names: crate::told::plans::Names,
    long: Term,
    v: Value,
)
    requires
        has_plans(w, names),
        worth(w, long, s, v),
        one_string(v),
        q.row == s.row,
        rest.len() == 5,
        all == if ex {
            seq![rest[0], blank] + rest.drop_first()
        } else {
            rest
        },
        ex ==> true_when(w, blank.0, s, blank_said(w, got(held(q), keys))),
        ex ==> worth(w, blank.1, s, Value::Missing),
        is_case(
            rest[0],
            |o: Value| off_the_way(o, keys),
            |e: Env, o: Value, v: Value| Value::Missing,
            names,
            long,
        ),
        is_case(
            rest[1],
            |o: Value| of_kind(got(o, keys), seq!["string"@, "int"@]),
            |e: Env, o: Value, v: Value| cast(got(o, keys), Kind::Str, None, Fraction::Cut),
            names,
            long,
        ),
        is_case(
            rest[2],
            |o: Value| of_kind(got(o, keys), seq!["real"@]),
            |e: Env, o: Value, v: Value| real_said(got(o, keys), v),
            names,
            long,
        ),
        is_case(
            rest[3],
            |o: Value| of_kind(got(o, keys), seq!["bool"@]),
            |e: Env, o: Value, v: Value| said_value(e, got(o, keys)),
            names,
            long,
        ),
        is_case(
            rest[4],
            |o: Value| of_kind(got(o, keys), seq!["map"@, "list"@]),
            |e: Env, o: Value, v: Value| Value::Missing,
            names,
            long,
        ),
        keys.len() > 0,
        forall|x: means::Term| #[trigger]
            says_term(choice.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && cases_say(all + marked, ps) && other is None),
        forall|y: means::Term| #[trigger]
            says_term(r.formal(), y) ==> says_term(choice.formal(), y),
        marked.len() == if mark is Some {
            1int
        } else {
            0int
        },
        mark is Some ==> true_when(
            w,
            marked[0].0,
            s,
            key_found(got(held(q), keys.drop_last()), keys.last()),
        ),
        mark is Some ==> worth(w, marked[0].1, s, Value::Str(mark->0)),
    ensures
        worth(w, r, s, along(w.env, held(q), keys, ex, mark, v)),
{
    hide(key_found);
    hide(read_value);
    hide(got);
    hide(off_the_way);
    hide(is_case);
    hide(case_holds);
    hide(case_values);
    hide(blank_said);
    let u = got(held(q), keys);
    let off = off_the_way(held(q), keys);
    let holds = case_holds(held(q), keys);
    let values = case_values(w.env, held(q), keys, v);
    lemma_rest_cases(w, s, q, keys, rest, names, long, v);
    reveal(case_holds);
    reveal(case_values);
    let all_holds = with_blank(holds, ex, blank_said(w, u));
    let all_values = with_blank_value(values, ex);
    let more_holds = if mark is Some {
        all_holds.push(key_found(got(held(q), keys.drop_last()), keys.last()))
    } else {
        all_holds
    };
    let more_values = if mark is Some {
        all_values.push(Value::Str(mark->0))
    } else {
        all_values
    };
    let cases = all + marked;
    assert(all.len() == all_holds.len() && all.len() == all_values.len());
    assert forall|i: int| 0 <= i < cases.len() implies true_when(
        w,
        #[trigger] cases[i].0,
        s,
        more_holds[i],
    ) by {
        if i < all.len() {
            assert(cases[i] == all[i]);
            assert(more_holds[i] == all_holds[i]);
            if ex && i >= 2 {
                assert(all[i] == rest[i - 1]);
                assert(all_holds[i] == holds[i - 1]);
            }
        } else {
            assert(cases[i] == marked[0]);
        }
    }
    assert forall|i: int| 0 <= i < cases.len() && more_holds[i] implies worth(
        w,
        (#[trigger] cases[i]).1,
        s,
        more_values[i],
    ) by {
        if i < all.len() {
            assert(cases[i] == all[i]);
            assert(more_values[i] == all_values[i]);
            assert(more_holds[i] == all_holds[i]);
            if ex && i >= 2 {
                assert(all[i] == rest[i - 1]);
                assert(all_values[i] == values[i - 1]);
            }
        } else {
            assert(cases[i] == marked[0]);
        }
    }
    lemma_choose_term(w, choice, cases, s, more_holds, more_values);
    assert(!off ==> !bracketed(u)) by {
        lemma_off_at(held(q), keys);
    }
    lemma_choice_read(w, u, off, ex, v);
    lemma_read_along_is(w.env, held(q), keys, ex, v);
    let read_it = read_along(w.env, held(q), keys, ex, v);
    let said = along(w.env, held(q), keys, ex, mark, v);
    assert(chosen_of(more_holds, more_values) == said) by {
        if mark is Some {
            let found = key_found(got(held(q), keys.drop_last()), keys.last());
            let m = mark->0;
            lemma_chosen_tail(all_holds, all_values, found, Value::Str(m));
            lemma_some_case(w, u, off, ex);
            reveal_with_fuel(first_of, 3);
            let none = null_along(held(q), keys, m, true);
            assert(said == first_of(seq![read_it, none]));
            assert(seq![read_it, none].drop_first() =~= seq![none]);
            assert(seq![none].drop_first() =~= Seq::<Value>::empty());
            if !(off || kinded(u)) {
                assert(read_it == Value::Missing) by {
                    reveal(read_value);
                    reveal(blanked);
                }
            } else {
                assert(none is Missing);
            }
        }
    }
    lemma_made_worth(w, r, choice, s, said);
}

/// The cases with that of an empty text after the first, where there is one.
spec fn with_blank(holds: Seq<bool>, ex: bool, blank: bool) -> Seq<bool> {
    if ex {
        seq![holds[0], blank] + holds.drop_first()
    } else {
        holds
    }
}

spec fn with_blank_value(values: Seq<Value>, ex: bool) -> Seq<Value> {
    if ex {
        seq![values[0], Value::Missing] + values.drop_first()
    } else {
        values
    }
}

/// The first case that holds reads the value, with or without the case of an empty text.
#[verifier::spinoff_prover]
proof fn lemma_choice_read(w: World, u: Value, off: bool, ex: bool, v: Value)
    requires
        one_string(v),
        !off ==> !bracketed(u),
    ensures
        chosen_of(
            with_blank(
                seq![
                    off,
                    of_kind(u, seq!["string"@, "int"@]),
                    of_kind(u, seq!["real"@]),
                    of_kind(u, seq!["bool"@]),
                    of_kind(u, seq!["map"@, "list"@]),
                ],
                ex,
                blank_said(w, u),
            ),
            with_blank_value(
                seq![
                    Value::Missing,
                    cast(u, Kind::Str, None, Fraction::Cut),
                    real_said(u, v),
                    said_value(w.env, u),
                    Value::Missing,
                ],
                ex,
            ),
        ) == if off {
            Value::Missing
        } else {
            read_value(w.env, blanked(u, ex), v)
        },
{
    hide(read_value);
    hide(blank_said);
    hide(written_value);
    hide(cast);
    hide(of_kind);
    hide(bracketed);
    let holds = seq![
        off,
        of_kind(u, seq!["string"@, "int"@]),
        of_kind(u, seq!["real"@]),
        of_kind(u, seq!["bool"@]),
        of_kind(u, seq!["map"@, "list"@]),
    ];
    let values = seq![
        Value::Missing,
        cast(u, Kind::Str, None, Fraction::Cut),
        real_said(u, v),
        said_value(w.env, u),
        Value::Missing,
    ];
    let empty = ex && blank_said(w, u);
    let either = off || empty;
    assert(either == (off || (ex && u == Value::Str(Seq::empty())))) by {
        reveal(bracketed);
        if u is List {
            lemma_list_bracketed(u);
        } else {
            lemma_blank_said(w, u);
        }
    }
    let joined = seq![either] + holds.drop_first();
    assert(chosen_of(with_blank(holds, ex, blank_said(w, u)), with_blank_value(values, ex))
        == chosen_of(joined, values)) by {
        if ex {
            lemma_first_two(off, blank_said(w, u), holds.drop_first(), values.drop_first());
            assert(seq![Value::Missing] + values.drop_first() =~= values);
        } else {
            assert(joined =~= holds);
        }
    }
    assert(!either ==> !bracketed(u));
    lemma_cases_read(w, u, either, v);
    assert(joined =~= seq![
        either,
        of_kind(u, seq!["string"@, "int"@]),
        of_kind(u, seq!["real"@]),
        of_kind(u, seq!["bool"@]),
        of_kind(u, seq!["map"@, "list"@]),
    ]);
    assert(!either ==> chosen_of(joined, values) == read_value(w.env, u, v));
    assert(either ==> chosen_of(joined, values) == Value::Missing);
    assert(!either ==> blanked(u, ex) == u);
    assert(either && !off ==> blanked(u, ex) == Value::Missing);
    assert(read_value(w.env, Value::Missing, v) == Value::Missing) by {
        reveal(read_value);
    }
}

/// A path that is not off the way does not end at a list.
proof fn lemma_off_at(of: Value, keys: Seq<Text>)
    requires
        keys.len() > 0,
    ensures
        !off_the_way(of, keys) ==> !bracketed(got(of, keys)),
{
    assert(keys.take(keys.len() as int) =~= keys);
}

proof fn lemma_read_along_is(e: Env, of: Value, keys: Seq<Text>, ex: bool, v: Value)
    requires
        keys.len() > 0,
    ensures
        read_along(e, of, keys, ex, v) == if off_the_way(of, keys) {
            Value::Missing
        } else {
            read_value(e, blanked(got(of, keys), ex), v)
        },
{
}

/// What the read of a field gives, in the form the column's term needs it.
proof fn lemma_had(
    names: crate::told::plans::Names,
    query: Text,
    layout: Layout,
    name: Text,
    old: Term,
)
    requires
        name.len() > 0,
        forall|g: crate::told::plans::Ground| #[trigger] (names.given)(g) ==> flow::vendors(g),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            (super::super::super::seen::Place { query, cols: layout }).sees(q, w, s) ==> worth(
                w,
                old,
                s,
                field(q, name),
            ),
    ensures
        had_there(names, query, layout, name, old),
{
    reveal(had_there);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] flow::sound(ground(w), query, layout, here.row) implies {
        let q = flow::asked(ground(w), query, layout, here.row);
        &&& q.env == w.env && q.row == here.row
        &&& worth(w, old, here, field(q, name))
        &&& one_string(field(q, name))
    } by {
        let q = flow::asked(ground(w), query, layout, here.row);
        assert((names.given)(ground(w)));
        assert(q.env == w.env);
        assert(q.row == here.row);
        assert((super::super::super::seen::Place { query, cols: layout }).sees(q, w, here));
        lemma_field_settled(ground(w), query, layout, here.row, name);
        assert(worth(w, old, here, field(q, name)));
    }
}

/// Where the row is one the layout is sound of, the term is worth the field as it was.
#[verifier::opaque]
spec fn had_there(
    names: crate::told::plans::Names,
    query: Text,
    layout: Layout,
    name: Text,
    old: Term,
) -> bool {
    forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] flow::sound(ground(w), query, layout, here.row) ==> {
            let q = flow::asked(ground(w), query, layout, here.row);
            &&& q.env == w.env && q.row == here.row
            &&& worth(w, old, here, field(q, name))
            &&& one_string(field(q, name))
        }
}

/// The column's term is worth what the column says, in every row.
#[verifier::spinoff_prover]
proof fn lemma_field_there(
    ex: bool,
    names: crate::told::plans::Names,
    query: Text,
    layout: Layout,
    parts: Seq<Text>,
    paths: Seq<Seq<Text>>,
    name: Text,
    r: Term,
    made: Term,
    before: Seq<Term>,
    old: Term,
    args: Seq<Term>,
    nulls: Nulls,
    from: Text,
    prefix: Text,
    long: Term,
)
    requires
        paths == cuts(parts),
        forall|g: crate::told::plans::Ground| #[trigger] (names.given)(g) ==> flow::vendors(g),
        parts.len() > 0,
        forall|e: Env, of: Value, v: Value|
            (#[trigger] said_of(e, of, paths, ex, nulls, v)).len() == before.len(),
        args == before.push(old),
        made.formal() == call_json("coalesce"@, each(args)),
        forall|y: means::Term| #[trigger] says_term(r.formal(), y) ==> says_term(made.formal(), y),
        forall|i: int, w: World, s: Scope, q: Asked, v: Value|
            0 <= i < before.len() && has_plans(w, names) && q.row == s.row && q.env == w.env
                && worth(w, long, s, v) && one_string(v) ==> #[trigger] worth(
                w,
                before[i],
                s,
                said_of(w.env, held(q), paths, ex, nulls, v)[i],
            ),
        forall|q: Asked, w: World, s: Scope|
            (super::super::super::seen::Place { query, cols: layout }).sees(q, w, s) && has_plans(
                w,
                names,
            ) ==> #[trigger] worth(w, long, s, said_number(w.env, field(q, from), prefix, name)),
        had_there(names, query, layout, name, old),
    ensures
        worth_there(names, query, layout, r, column_says(from, parts, name, ex, nulls, prefix)),
{
    hide(read_value);
    hide(got);
    hide(cuts);
    hide(said_of);
    hide(column_says);
    hide(worth);
    hide(said_number);
    reveal(had_there);
    let says = column_says(from, parts, name, ex, nulls, prefix);
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] flow::sound(
            ground(w),
            query,
            layout,
            here.row,
        ) implies #[trigger] worth(
        w,
        r,
        here,
        says(flow::asked(ground(w), query, layout, here.row)),
    ) by {
        let q = flow::asked(ground(w), query, layout, here.row);
        assert((super::super::super::seen::Place { query, cols: layout }).sees(q, w, here)) by {
            assert((names.given)(ground(w)));
            assert(q.env == w.env);
            assert(q.row == here.row);
        }
        let v = said_number(w.env, field(q, from), prefix, name);
        assert(worth(w, long, here, v));
        assert(one_string(v)) by {
            assert((names.given)(ground(w)));
            assert(super::super::super::seen::vendors(w.env));
            lemma_number_flat(w.env, field(q, from), prefix, name);
        }
        assert forall|i: int| 0 <= i < before.len() implies worth(
            w,
            #[trigger] before[i],
            here,
            said_of(w.env, held(q), paths, ex, nulls, v)[i],
        ) by {}
        lemma_field_here(
            ex,
            w,
            here,
            q,
            parts,
            name,
            r,
            made,
            before,
            old,
            args,
            nulls,
            from,
            prefix,
        );
    }
}

/// In one row, what the terms of the paths give and then the field is what the column
/// says.
#[verifier::spinoff_prover]
proof fn lemma_field_here(
    ex: bool,
    w: World,
    here: Scope,
    q: Asked,
    parts: Seq<Text>,
    name: Text,
    r: Term,
    made: Term,
    before: Seq<Term>,
    old: Term,
    args: Seq<Term>,
    nulls: Nulls,
    from: Text,
    prefix: Text,
)
    requires
        parts.len() > 0,
        said_of(
            w.env,
            held(q),
            cuts(parts),
            ex,
            nulls,
            said_number(w.env, field(q, from), prefix, name),
        ).len() == before.len(),
        args == before.push(old),
        forall|i: int|
            0 <= i < before.len() ==> worth(
                w,
                #[trigger] before[i],
                here,
                said_of(
                    w.env,
                    held(q),
                    cuts(parts),
                    ex,
                    nulls,
                    said_number(w.env, field(q, from), prefix, name),
                )[i],
            ),
        worth(w, old, here, field(q, name)),
        made.formal() == call_json("coalesce"@, each(args)),
        forall|y: means::Term| #[trigger] says_term(r.formal(), y) ==> says_term(made.formal(), y),
        one_string(field(q, name)),
        q.env == w.env,
    ensures
        worth(w, r, here, column_says(from, parts, name, ex, nulls, prefix)(q)),
{
    hide(said_of);
    hide(column_says);
    hide(cuts);
    hide(got);
    let said = said_of(
        w.env,
        held(q),
        cuts(parts),
        ex,
        nulls,
        said_number(w.env, field(q, from), prefix, name),
    );
    assert(args[said.len() as int] == old);
    assert forall|i: int| 0 <= i < said.len() implies worth(
        w,
        #[trigger] args[i],
        here,
        said[i],
    ) by {
        assert(args[i] == before[i]);
    }
    lemma_member_field(ex, w, here, q, parts, name, r, made, args, nulls, from, prefix);
}

/// Whether the text of `handleNull` is the one that the query asks for.
pub(super) open spec fn marks_as(mark: Option<&str>, nulls: Nulls) -> bool {
    match mark {
        Some(m) => !(nulls is Discard) && m@ == mark_text(nulls),
        None => nulls is Discard,
    }
}

/// The term of the one path of a column is what is found along it.
#[verifier::spinoff_prover]
proof fn lemma_one_column(
    names: crate::told::plans::Names,
    made: Term,
    all: Seq<Seq<Text>>,
    ex: bool,
    mark: Option<Text>,
    nulls: Nulls,
    long: Term,
)
    requires
        all.len() == 1,
        mark matches Some(m) ==> !(nulls is Discard) && m == mark_text(nulls),
        mark is None ==> nulls is Discard,
        forall|w: World, s: Scope, q: Asked, v: Value|
            #![trigger worth(w, made, s, along(w.env, held(q), all[0], ex, mark, v))]
            has_plans(w, names) && q.row == s.row && q.env == w.env && worth(w, long, s, v)
                && one_string(v) ==> worth(w, made, s, along(w.env, held(q), all[0], ex, mark, v)),
    ensures
        forall|i: int, w: World, s: Scope, q: Asked, v: Value|
            0 <= i < 1 && has_plans(w, names) && q.row == s.row && q.env == w.env && worth(
                w,
                long,
                s,
                v,
            ) && one_string(v) ==> #[trigger] worth(
                w,
                seq![made][i],
                s,
                said_of(w.env, held(q), all, ex, nulls, v)[i],
            ),
{
    hide(worth);
    hide(along);
    hide(found_of);
    assert forall|i: int, w: World, s: Scope, q: Asked, v: Value|
        0 <= i < 1 && has_plans(w, names) && q.row == s.row && q.env == w.env && worth(
            w,
            long,
            s,
            v,
        ) && one_string(v) implies #[trigger] worth(
        w,
        seq![made][i],
        s,
        said_of(w.env, held(q), all, ex, nulls, v)[i],
    ) by {
        lemma_found_of_one(w.env, held(q), all, ex, nulls, mark, v);
        assert(worth(w, made, s, along(w.env, held(q), all[0], ex, mark, v)));
    }
}

/// The terms of the paths of a column, and of their `null` cases, are what is found.
#[verifier::spinoff_prover]
proof fn lemma_many_columns(
    names: crate::told::plans::Names,
    reads: Seq<Term>,
    made: Seq<Term>,
    all: Seq<Seq<Text>>,
    ex: bool,
    mark: Option<Text>,
    nulls: Nulls,
    long: Term,
)
    requires
        all.len() != 1,
        reads.len() == all.len(),
        made.len() == if mark is Some {
            all.len() as int
        } else {
            0int
        },
        mark matches Some(m) ==> !(nulls is Discard) && m == mark_text(nulls),
        mark is None ==> nulls is Discard,
        forall|i: int, w: World, s: Scope, q: Asked, v: Value|
            0 <= i < all.len() && has_plans(w, names) && q.row == s.row && q.env == w.env && worth(
                w,
                long,
                s,
                v,
            ) && one_string(v) ==> #[trigger] worth(
                w,
                reads[i],
                s,
                read_along(w.env, held(q), all[i], ex, v),
            ),
        mark is Some ==> forall|i: int, w: World, s: Scope, q: Asked|
            0 <= i < made.len() && q.row == s.row ==> #[trigger] worth(
                w,
                made[i],
                s,
                null_along(held(q), all[i], mark->0, false),
            ),
    ensures
        forall|e: Env, of: Value, v: Value|
            (#[trigger] said_of(e, of, all, ex, nulls, v)).len() == (reads + made).len(),
        forall|i: int, w: World, s: Scope, q: Asked, v: Value|
            0 <= i < (reads + made).len() && has_plans(w, names) && q.row == s.row && q.env == w.env
                && worth(w, long, s, v) && one_string(v) ==> #[trigger] worth(
                w,
                (reads + made)[i],
                s,
                said_of(w.env, held(q), all, ex, nulls, v)[i],
            ),
{
    hide(worth);
    hide(read_along);
    hide(null_along);
    assert forall|i: int, w: World, s: Scope, q: Asked, v: Value|
        0 <= i < (reads + made).len() && has_plans(w, names) && q.row == s.row && q.env == w.env
            && worth(w, long, s, v) && one_string(v) implies #[trigger] worth(
        w,
        (reads + made)[i],
        s,
        said_of(w.env, held(q), all, ex, nulls, v)[i],
    ) by {
        if i < reads.len() {
            assert((reads + made)[i] == reads[i]);
            assert(worth(w, reads[i], s, read_along(w.env, held(q), all[i], ex, v)));
        } else {
            let k = i - reads.len();
            assert((reads + made)[i] == made[k]);
            assert(worth(w, made[k], s, null_along(held(q), all[k], mark->0, false)));
        }
    }
}

/// For one path, what is found is what the choice of it is worth.
#[verifier::spinoff_prover]
proof fn lemma_found_of_one(
    e: Env,
    of: Value,
    paths: Seq<Seq<Text>>,
    ex: bool,
    nulls: Nulls,
    mark: Option<Text>,
    long: Value,
)
    requires
        paths.len() == 1,
        mark matches Some(m) ==> !(nulls is Discard) && m == mark_text(nulls),
        mark is None ==> nulls is Discard,
    ensures
        first_of(found_of(e, of, paths, ex, nulls, long)) == along(e, of, paths[0], ex, mark, long),
{
    hide(read_value);
    hide(got);
    hide(null_along);
    let read_it = read_along(e, of, paths[0], ex, long);
    assert(reads_of(e, of, paths, ex, long) =~= seq![read_it]);
    reveal_with_fuel(first_of, 3);
    match mark {
        None => {
            assert(found_of(e, of, paths, ex, nulls, long) =~= seq![read_it]);
            assert(seq![read_it].drop_first() =~= Seq::<Value>::empty());
        },
        Some(m) => {
            let none = null_along(of, paths[0], m, true);
            assert(found_of(e, of, paths, ex, nulls, long) =~= seq![read_it, none]);
        },
    }
}

/// The first of what is read along the paths and what the event had.
#[verifier::spinoff_prover]
proof fn lemma_member_field(
    ex: bool,
    w: World,
    here: Scope,
    q: Asked,
    parts: Seq<Text>,
    name: Text,
    r: Term,
    made: Term,
    args: Seq<Term>,
    nulls: Nulls,
    from: Text,
    prefix: Text,
)
    requires
        parts.len() > 0,
        args.len() == said_of(
            w.env,
            held(q),
            cuts(parts),
            ex,
            nulls,
            said_number(w.env, field(q, from), prefix, name),
        ).len() + 1,
        forall|i: int|
            0 <= i < said_of(
                w.env,
                held(q),
                cuts(parts),
                ex,
                nulls,
                said_number(w.env, field(q, from), prefix, name),
            ).len() ==> worth(
                w,
                #[trigger] args[i],
                here,
                said_of(
                    w.env,
                    held(q),
                    cuts(parts),
                    ex,
                    nulls,
                    said_number(w.env, field(q, from), prefix, name),
                )[i],
            ),
        worth(
            w,
            args[said_of(
                w.env,
                held(q),
                cuts(parts),
                ex,
                nulls,
                said_number(w.env, field(q, from), prefix, name),
            ).len() as int],
            here,
            field(q, name),
        ),
        made.formal() == call_json("coalesce"@, each(args)),
        forall|y: means::Term| #[trigger] says_term(r.formal(), y) ==> says_term(made.formal(), y),
        one_string(field(q, name)),
        q.env == w.env,
    ensures
        worth(w, r, here, column_says(from, parts, name, ex, nulls, prefix)(q)),
{
    hide(read_value);
    hide(got);
    hide(cuts);
    hide(found_of);
    let paths = cuts(parts);
    let said = said_of(
        w.env,
        held(q),
        paths,
        ex,
        nulls,
        said_number(w.env, field(q, from), prefix, name),
    );
    let had = field(q, name);
    let texts = said.push(had);
    assert forall|i: int| 0 <= i < args.len() implies worth(
        w,
        #[trigger] args[i],
        here,
        texts[i],
    ) by {
        if i < said.len() {
            assert(texts[i] == said[i]);
        }
    }
    lemma_said_flat(
        w.env,
        held(q),
        paths,
        ex,
        nulls,
        said_number(w.env, field(q, from), prefix, name),
    );
    assert forall|i: int| 0 <= i < texts.len() implies !((#[trigger] texts[i]) is List) by {
        if i < said.len() {
            assert(texts[i] == said[i]);
        }
    }
    lemma_coalesce_term(w, made, args, here, texts);
    lemma_first_push(said, had);
    assert(first_of(said) == first_of(
        found_of(
            w.env,
            held(q),
            paths,
            ex,
            nulls,
            said_number(w.env, field(q, from), prefix, name),
        ),
    )) by {
        if paths.len() == 1 {
            reveal_with_fuel(first_of, 3);
            assert(said.drop_first() =~= Seq::<Value>::empty());
        }
    }
    lemma_made_worth(w, r, made, here, first_of(texts));
}

/// None of what the terms of a column are worth is a list.
#[verifier::spinoff_prover]
proof fn lemma_said_flat(
    e: Env,
    of: Value,
    paths: Seq<Seq<Text>>,
    ex: bool,
    nulls: Nulls,
    long: Value,
)
    requires
        one_string(long),
    ensures
        forall|i: int|
            0 <= i < said_of(e, of, paths, ex, nulls, long).len() ==> !((#[trigger] said_of(
                e,
                of,
                paths,
                ex,
                nulls,
                long,
            )[i]) is List),
{
    hide(read_value);
    hide(got);
    hide(null_along);
    let said = said_of(e, of, paths, ex, nulls, long);
    assert forall|i: int| 0 <= i < said.len() implies !((#[trigger] said[i]) is List) by {
        if paths.len() == 1 {
            lemma_reads_flat(e, of, paths, ex, nulls, long);
        } else {
            let reads = reads_of(e, of, paths, ex, long);
            let marks = marks_of(of, paths, nulls);
            assert(said =~= reads + marks);
            if i < reads.len() {
                assert(said[i] == reads[i]);
                lemma_read_flat(e, blanked(got(of, paths[i]), ex), long);
            } else {
                let k = i - reads.len();
                assert(said[i] == marks[k]);
                reveal(null_along);
                assert(marks[k] is Str || marks[k] is Missing);
            }
        }
    }
}

proof fn lemma_first_push(values: Seq<Value>, last: Value)
    ensures
        first_of(values.push(last)) == first_of(seq![first_of(values), last]),
    decreases values.len(),
{
    let all = values.push(last);
    let two = seq![first_of(values), last];
    assert(two.drop_first() =~= seq![last]);
    assert(seq![last].drop_first() =~= Seq::empty());
    reveal_with_fuel(first_of, 3);
    if values.len() == 0 {
        assert(all =~= seq![last]);
    } else {
        assert(all.drop_first() =~= values.drop_first().push(last));
        lemma_first_push(values.drop_first(), last);
        let rest = seq![first_of(values.drop_first()), last];
        assert(rest.drop_first() =~= seq![last]);
        assert(all[0] == values[0]);
    }
}

} // verus!

/// The parts of a name cut at each `.`.
#[verus_spec(r =>
    ensures
        r@.len() > 0,
        no_dots(views(r@)),
        dot_joined(views(r@)) == rest@,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn split_at_dots(rest: &str) -> Vec<String> {
    let len = rest.unicode_len();
    let mut parts: Vec<String> = Vec::new();
    let mut part = String::new();
    let mut next = 0;
    proof! {
        assert(views(parts@).push(part@) =~= seq![Seq::empty()]);
        assert(rest@.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= len,
            len == rest@.len(),
            no_dots(views(parts@)),
            forall|i: int| 0 <= i < part@.len() ==> #[trigger] part@[i] != '.',
            dot_joined(views(parts@).push(part@)) == rest@.take(next as int),
        decreases len - next,
    ))]
    while next < len {
        let c = rest.get_char(next);
        proof_decl! { let ghost (before, last) = (views(parts@), part@); }
        proof! { assert(rest@.take(next + 1) =~= rest@.take(next as int).push(c)); }
        if c == '.' {
            parts.push(part);
            part = String::new();
            proof! {
                assert(views(parts@) =~= before.push(last));
                lemma_joined_dot(before.push(last));
                assert forall|i: int, k: int| 0 <= i < views(parts@).len() && 0 <= k < views(parts@)[i].len()
                    implies (#[trigger] views(parts@)[i][k]) != '.' by {
                    if i < before.len() {
                        assert(views(parts@)[i] == before[i]);
                    } else {
                        assert(views(parts@)[i] == last);
                    }
                }
            }
        } else {
            part.push(c);
            proof! {
                assert(part@ =~= last.push(c));
                lemma_joined_last(before, last, c);
            }
        }
        next += 1;
    }
    proof_decl! { let ghost (before, last) = (views(parts@), part@); }
    parts.push(part);
    proof! {
        assert(views(parts@) =~= before.push(last));
        assert(rest@.take(len as int) =~= rest@);
        assert forall|i: int, k: int| 0 <= i < views(parts@).len() && 0 <= k < views(parts@)[i].len()
            implies (#[trigger] views(parts@)[i][k]) != '.' by {
            if i < before.len() {
                assert(views(parts@)[i] == before[i]);
            } else {
                assert(views(parts@)[i] == last);
            }
        }
    }
    parts
}

/// A key, and after it the keys of a path from its `from`th on.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        views(r@) == seq![first@] + views(of@).skip(from as int),
)]
fn behind_key(first: String, of: &[String], from: usize) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    proof_decl! { let ghost key = first@; }
    all.push(first);
    let mut next = from;
    proof! { assert(views(all@) =~= seq![key] + views(of@).subrange(from as int, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= next <= of@.len(),
            views(all@) == seq![key] + views(of@).subrange(from as int, next as int),
        decreases of@.len() - next,
    ))]
    while next < of.len() {
        proof_decl! { let ghost was = views(all@); }
        let one = of[next].as_str().to_owned();
        proof_decl! { let ghost text = one@; }
        all.push(one);
        proof! {
            assert(views(all@) =~= was.push(text));
            assert(views(of@).subrange(from as int, next + 1) =~= views(of@).subrange(from as int, next as int).push(text));
            assert(views(all@) =~= seq![key] + views(of@).subrange(from as int, next + 1));
        }
        next += 1;
    }
    proof! { assert(views(of@).subrange(from as int, of@.len() as int) =~= views(of@).skip(from as int)); }
    all
}

/// The ways to cut a name into keys, from its parts, as `cuts` lists them.
#[verus_spec(r =>
    requires
        parts@.len() > 0,
    ensures
        paths_of(r@) == cuts(views(parts@)),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn cuts_of(parts: &[String]) -> Vec<Vec<String>> {
    let mut at = parts.len() - 1;
    let last = parts[at].as_str().to_owned();
    let only = behind_key(last, parts, parts.len());
    proof_decl! { let ghost first = only; }
    let mut all: Vec<Vec<String>> = vec![only];
    proof! {
        let tail = views(parts@).skip(at as int);
        assert(views(parts@).skip(parts@.len() as int) =~= Seq::empty());
        assert(views(first@) =~= tail);
        assert(cuts(tail) == seq![tail]) by { reveal_with_fuel(cuts, 2); }
        assert(paths_of(all@) =~= seq![tail]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at < parts@.len(),
            paths_of(all@) == cuts(views(parts@).skip(at as int)),
        decreases at,
    ))]
    while at > 0 {
        at -= 1;
        proof_decl! { let ghost rest = paths_of(all@); }
        let mut more: Vec<Vec<String>> = Vec::new();
        let mut next = 0;
        proof! {
            assert forall|r: int| 0 <= r < all@.len() implies (#[trigger] all@[r])@.len() > 0 by {
                lemma_cuts_join(views(parts@).skip(at + 1));
                assert(paths_of(all@)[r] == views(all@[r]@));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= all@.len(),
                at < parts@.len(),
                rest == paths_of(all@),
                forall|r: int| 0 <= r < all@.len() ==> (#[trigger] all@[r])@.len() > 0,
                more@.len() == 2 * next,
                forall|i: int| 0 <= i < 2 * next ==> #[trigger] paths_of(more@)[i] == cut_at(parts@[at as int]@, rest, i),
            decreases all@.len() - next,
        ))]
        while next < all.len() {
            let path = &all[next];
            let apart = behind_key(parts[at].as_str().to_owned(), path.as_slice(), 0);
            let mut key = parts[at].as_str().to_owned();
            key.push('.');
            key.push_str(path[0].as_str());
            let joined = behind_key(key, path.as_slice(), 1);
            proof! {
                let head = parts@[at as int]@;
                let r = rest[next as int];
                assert(r == views(path@));
                assert(views(path@).skip(0) =~= views(path@));
                assert(r.len() > 0);
                assert(r[0] == path@[0]@);
                let whole = views(joined@)[0];
                assert(whole =~= head + seq!['.'] + r[0]);
                assert(views(joined@) =~= r.update(0, head + seq!['.'] + r[0]));
                assert(views(apart@) =~= seq![head] + r);
            }
            proof_decl! { let ghost (a, b, before) = (apart, joined, more@); }
            more.push(apart);
            more.push(joined);
            proof! {
                assert forall|i: int| 0 <= i < 2 * (next + 1) implies #[trigger] paths_of(more@)[i] == cut_at(parts@[at as int]@, rest, i) by {
                    if i < 2 * next {
                        assert(more@[i] == before[i]);
                        assert(paths_of(before)[i] == cut_at(parts@[at as int]@, rest, i));
                    } else if i == 2 * next {
                        assert(more@[i] == a);
                        assert(i % 2 == 0 && i / 2 == next);
                    } else {
                        assert(more@[i] == b);
                        assert(i % 2 == 1 && i / 2 == next);
                    }
                }
            }
            next += 1;
        }
        proof! {
            let tail = views(parts@).skip(at as int);
            assert(tail.drop_first() =~= views(parts@).skip(at + 1));
            assert(tail[0] == parts@[at as int]@);
            assert(paths_of(more@) =~= cuts(tail)) by {
                assert(cuts(tail).len() == 2 * rest.len());
                assert forall|i: int| 0 <= i < cuts(tail).len() implies paths_of(more@)[i] == #[trigger] cuts(tail)[i] by {
                    assert(paths_of(more@)[i] == cut_at(parts@[at as int]@, rest, i));
                }
            }
        }
        all = more;
    }
    proof! { assert(views(parts@).skip(0) =~= views(parts@)); }
    all
}

verus! {

/// A member that is a text or a whole number has its cast as its case's value.
proof fn lemma_case_text(
    r: (Predicate, Term),
    member: Term,
    path: Seq<String>,
    kinds: Seq<Text>,
    names: crate::told::plans::Names,
)
    requires
        kinds == seq!["string"@, "int"@],
        forall|w: World, s: Scope, q: Asked|
            #![trigger true_when(w, r.0, s, of_kind(got(held(q), views(path)), kinds))]
            q.row == s.row ==> true_when(w, r.0, s, of_kind(got(held(q), views(path)), kinds)),
        forall|w: World, s: Scope, q: Asked|
            #![trigger worth(w, member, s, got(held(q), views(path)))]
            q.row == s.row ==> worth(w, member, s, got(held(q), views(path))),
        forall|w: World, s: Scope, v: Value| #[trigger]
            worth(w, member, s, v) ==> worth(w, r.1, s, cast(v, Kind::Str, None, Fraction::Cut)),
    ensures
        any_case(
            r,
            |o: Value| of_kind(got(o, views(path)), seq!["string"@, "int"@]),
            |e: Env, o: Value, v: Value| cast(got(o, views(path)), Kind::Str, None, Fraction::Cut),
            names,
        ),
{
    let keys = views(path);
    let holds = |o: Value| of_kind(got(o, keys), seq!["string"@, "int"@]);
    let gives = |e: Env, o: Value, v: Value| cast(got(o, keys), Kind::Str, None, Fraction::Cut);
    assert forall|long: Term| #[trigger] is_case(r, holds, gives, names, long) by {
        reveal(is_case);
        assert forall|w: World, s: Scope, q: Asked, v: Value|
            #![trigger true_when(w, r.0, s, holds(held(q))), worth(w, long, s, v)]
            q.row == s.row && has_plans(w, names) && worth(w, long, s, v) implies true_when(
            w,
            r.0,
            s,
            holds(held(q)),
        ) && worth(w, r.1, s, gives(w.env, held(q), v)) by {
            let u = got(held(q), keys);
            assert(worth(w, member, s, u));
            assert(worth(w, r.1, s, cast(u, Kind::Str, None, Fraction::Cut)));
            assert(true_when(w, r.0, s, of_kind(u, seq!["string"@, "int"@])));
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `parseJson()` with `handleNull=discard` where the columns read later under the prefix
    /// are names of members. Whether it is one; if not, the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && exists|s: Stage|
                    #[trigger] json_means(old(self).query@, *call, s) && final(flow).may() == behind(old(flow).may(), s),
    )]
    pub(super) fn json_read(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((from, prefix, mark, exclude)) = json_asked(call) else {
            return false;
        };
        if !flow.cols.no_order() {
            return false;
        }
        let Some((stage, columns)) = self.later_columns(call, at) else {
            return false;
        };
        let Some(members) = members_of(&columns, prefix.as_str(), &flow.cols) else {
            return false;
        };
        if members.is_empty() {
            return false;
        }
        proof_decl! {
            let ghost (query, later) = (self.query@, call.at);
            let ghost named = read_or_outside(query, later, prefix@);
        }
        proof! {
            assert forall|name: Text| name.len() > 0 && #[trigger] named(name) && under(prefix@, name)
                implies exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == name by {
                let all = crate::cql::names::texts_of(columns@);
                assert(read_behind(query, later)(name));
                assert(all.contains(name));
                let c = choose|c: int| 0 <= c < all.len() && all[c] == name;
                assert(columns@[c]@ == name);
                assert(under(prefix@, columns@[c]@));
            }
            assert(asked_some(*call, from@, prefix@));
        }
        proof_decl! {
            let ghost (nulls, excluded): (Nulls, bool) = choose|nulls: Nulls, excluded: bool|
                #[trigger] asked_as(*call, from@, prefix@, nulls, excluded);
            assert(marks_as(mark, nulls) && excluded == exclude);
        }
        proof_with! { Ghost(named), Ghost(prefix@), Ghost(nulls) }
        self.json_read_nodes(
            flow,
            from.as_str(),
            &members,
            stage,
            exclude,
            mark,
            prefix.as_str(),
            at,
        );
        proof! {
            let meant = crate::cql::stages::named::on_named(
                each_zero_or_one(json_gives(from@, prefix@, nulls, exclude, false)),
                named,
            );
            assert(json_args(*call) == Some((from@, prefix@, nulls, exclude)));
            assert(named == read_or_outside(query, call.at, prefix@));
            lemma_meant(query, *call, from@, prefix@, nulls, exclude);
            assert(json_means(query, *call, meant));
        }
        true
    }

    /// The four nodes of [`Lowerer::json_read`].
    #[expect(
        clippy::too_many_lines,
        clippy::too_many_arguments,
        reason = "the nodes of the plan in order, each with what its proof reads of it"
    )]
    #[verus_spec(
        with
            Ghost(named): Ghost<Named>,
            Ghost(prefix): Ghost<Text>,
            Ghost(nulls): Ghost<Nulls>,
        requires
            marks_as(mark, nulls),
            old(flow).told(self.query@, self.plans()),
            staged(*old(flow)),
            old(flow).cols.kept().1.len() == 0,
            from@.len() > 0,
            under_text@ == prefix,
            forall|k: int| 0 <= k < members@.len() ==> {
                &&& plain_under(prefix, (#[trigger] members@[k]).0@)
                &&& read_as(prefix, members@[k].0@, members@[k].1@)
                &&& can_set(old(flow).cols.layout(), members@[k].0@)
            },
            forall|name: Text| name.len() > 0 && #[trigger] named(name) && under(prefix, name)
                ==> exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == name,
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == behind(
                old(flow).may(),
                crate::cql::stages::named::on_named(
                    each_zero_or_one(json_gives(from@, prefix, nulls, no_empty, false)),
                    named,
                ),
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn json_read_nodes(
        &self,
        flow: &mut Flow,
        from: &str,
        members: &[(String, Vec<Vec<String>>)],
        stage: usize,
        no_empty: bool,
        mark: Option<&str>,
        under_text: &str,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols = was.cols.layout();
            let ghost s = was.shape(query);
            let ghost to: Seq<(Text, bool)> = Seq::new(members@.len(), |k: int| (members@[k].0@, false));
            let ghost parts: Seq<Seq<Text>> = Seq::new(members@.len(), |k: int| split_by(prefix, members@[k].0@, members@[k].1@));
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under_plan = input.formal(); }
        let put = self.object_put(input, from, &flow.cols, at);
        proof_decl! { let ghost put_formal = put.formal(); }
        let passed = self.object_pass(put, at);
        proof_decl! { let ghost passed_formal = passed.formal(); }
        proof_with! { Ghost(prefix), Ghost(nulls) }
        let set = self.members_set(members, &flow.cols, no_empty, mark, from, under_text, at);
        proof_decl! { let ghost of_set = set@; }
        let node = passed.map(set);
        let mapped = placed::plan(&self.s, node, at);
        proof_decl! { let ghost mapped_formal = mapped.formal(); }
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(mapped_formal, p) implies says_map(p, passed_formal, of_set, None, Seq::empty()) by {
                lemma_sets(node.formal(), passed_formal, of_set, p);
            }
        }
        flow.plan = self.object_gone(mapped, at);
        let mut next = 0;
        proof! { assert(to.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= members@.len(),
                to.len() == members@.len(),
                parts.len() == members@.len(),
                forall|k: int| 0 <= k < to.len() ==> #[trigger] to[k] == (members@[k].0@, false),
                flow.said == was.said,
                flow.cols.layout() == sets_in(cols, to.take(next as int)),
                flow.cols.kept().1 == was.cols.kept().1,
                flow.cols.kept().2 == was.cols.kept().2,
                forall|n: Text| #[trigger]
                    flow.cols.kept().0.contains(n) <==> was.cols.kept().0.contains(n)
                        && (forall|k: int| 0 <= k < next ==> (#[trigger] to[k]).0 != n),
            decreases members@.len() - next,
        ))]
        while next < members.len() {
            proof! {
                assert(to.take(next + 1).drop_last() =~= to.take(next as int));
                assert(to.take(next + 1).last() == (members@[next as int].0@, false));
            }
            proof_decl! { let ghost plan_was = flow.plan.formal(); }
            flow.cols.set(members[next].0.as_str(), false);
            next += 1;
        }
        proof_decl! { let ghost gone_formal = flow.plan.formal(); }
        wide::open(&mut flow.cols.open, stage, Names::new());
        proof! {
            assert(to.take(members@.len() as int) =~= to);
            let t = flow.shape(query);
            lemma_by_keys(was.cols.kept().1, false);
            assert(was.cols.kept().1 =~= Seq::empty());
            assert(t.by == s.by);
            lemma_query_alone(was.cols.kept().0, s);
            lemma_query_alone(flow.cols.kept().0, t);
            let may = was.may();
            let of = choose|of: Seq<(String, Term)>|
                #![trigger of.len()]
                of.len() == 1 && of[0].0@ == object()
                    && (forall|p: means::Plan| #[trigger] says_plan(put_formal, p) ==> says_map(p, under_plan, of, None, Seq::empty()))
                    && puts_object(names, query, cols, from@, of[0].1);
            let test = choose|test: Predicate| #[trigger] passes_object(names, passed_formal, put_formal, test);
            assert forall|k: int| 0 <= k < to.len() implies plain_under(prefix, (#[trigger] to[k]).0) && !to[k].1 && can_set(s.cols, to[k].0) by {
                assert(to[k] == (members@[k].0@, false));
                assert(plain_under(prefix, members@[k].0@));
            }
            assert forall|k: int| 0 <= k < to.len() implies split_of(prefix, (#[trigger] to[k]).0, parts[k]) by {
                assert(to[k] == (members@[k].0@, false));
                assert(parts[k] == split_by(prefix, members@[k].0@, members@[k].1@));
                assert(read_as(prefix, members@[k].0@, members@[k].1@));
            }
            assert forall|k: int| 0 <= k < to.len() implies (#[trigger] of_set[k]).0@ == column_of(to[k].0)
                && worth_there(names, s.query, s.cols, of_set[k].1, column_says(from@, parts[k], to[k].0, no_empty, nulls, prefix)) by {
                assert(to[k] == (members@[k].0@, false));
                assert(parts[k] == split_by(prefix, members@[k].0@, members@[k].1@));
            }
            assert forall|name: Text| name.len() > 0 && #[trigger] named(name) && under(prefix, name)
                implies exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name by {
                let k = choose|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == name;
                assert(to[k].0 == name);
            }
            assert forall|n: Text| #[trigger] flow.cols.kept().0.contains(n) implies was.cols.kept().0.contains(n)
                && forall|k: int| 0 <= k < to.len() ==> (#[trigger] to[k]).0 != n by {}
            lemma_plain_nodes(
                under_plan, put_formal, passed_formal, mapped_formal, gone_formal, of, test, of_set,
                names, s, t, may, from@, prefix, parts, to, was.cols.kept().0, flow.cols.kept().0, named, no_empty, nulls,);
            let meant = crate::cql::stages::named::on_named(
                each_zero_or_one(json_gives(from@, prefix, nulls, no_empty, false)),
                named,
            );
            lemma_behind_closed(may, meant);
            flow.said@ = behind(may, meant);
            lemma_sets_elements(cols, to);
        }
    }

    /// The terms of the `map` that sets the members' columns.
    #[verus_spec(r =>
        with
            Ghost(prefix): Ghost<Text>,
            Ghost(nulls): Ghost<Nulls>,
        requires
            marks_as(mark, nulls),
            from@.len() > 0,
            under_text@ == prefix,
            forall|k: int| 0 <= k < members@.len() ==> {
                &&& (#[trigger] members@[k]).0@.len() > 0
                &&& read_as(prefix, members@[k].0@, members@[k].1@)
            },
        ensures
            r@.len() == members@.len(),
            forall|k: int| 0 <= k < members@.len() ==> (#[trigger] r@[k]).0@ == column_of(members@[k].0@),
            forall|k: int| #![trigger r@[k]] 0 <= k < members@.len() ==> worth_there(
                self.plans(), self.query@, cols.layout(), r@[k].1,
                column_says(from@, split_by(prefix, members@[k].0@, members@[k].1@), members@[k].0@, no_empty, nulls, prefix),
            ),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one stage")]
    fn members_set(
        &self,
        members: &[(String, Vec<Vec<String>>)],
        cols: &Columns,
        no_empty: bool,
        mark: Option<&str>,
        from: &str,
        under_text: &str,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= members@.len(),
                set@.len() == next,
                marks_as(mark, nulls),
                from@.len() > 0,
                under_text@ == prefix,
                forall|k: int| 0 <= k < members@.len() ==> {
                    &&& (#[trigger] members@[k]).0@.len() > 0
                    &&& read_as(prefix, members@[k].0@, members@[k].1@)
                },
                forall|k: int| 0 <= k < next ==> (#[trigger] set@[k]).0@ == column_of(members@[k].0@),
                forall|k: int| #![trigger set@[k]] 0 <= k < next ==> worth_there(
                    self.plans(), self.query@, cols.layout(), set@[k].1,
                    column_says(from@, split_by(prefix, members@[k].0@, members@[k].1@), members@[k].0@, no_empty, nulls, prefix),
                ),
            decreases members@.len() - next,
        ))]
        while next < members.len() {
            let name = members[next].0.as_str();
            proof_with! { Ghost(prefix), Ghost(nulls) }
            let value = self.member_field(
                name,
                members[next].1.as_slice(),
                cols,
                no_empty,
                mark,
                from,
                under_text,
                at,
            );
            proof_decl! { let ghost was = set@; }
            set.push((stored(name), value));
            proof! {
                assert forall|k: int| #![trigger set@[k]] 0 <= k < next + 1 implies worth_there(
                    self.plans(), self.query@, cols.layout(), set@[k].1,
                    column_says(from@, split_by(prefix, members@[k].0@, members@[k].1@), members@[k].0@, no_empty, nulls, prefix),
                ) by {
                    if k < next {
                        assert(set@[k] == was[k]);
                    }
                }
            }
            next += 1;
        }
        set
    }

    /// What is read of each path.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < paths@.len() ==> (#[trigger] paths@[i])@.len() > 0,
        ensures
            r@.len() == paths@.len(),
            forall|i: int, w: World, s: Scope, q: Asked, v: Value|
                0 <= i < paths@.len() && has_plans(w, self.plans()) && q.row == s.row && q.env == w.env
                    && worth(w, *long, s, v) && one_string(v) ==> #[trigger] worth(
                    w,
                    r@[i],
                    s,
                    read_along(w.env, held(q), paths_of(paths@)[i], no_empty, v),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_values(
        &self,
        paths: &[Vec<String>],
        no_empty: bool,
        long: &Term,
        at: ByteSpan,
    ) -> Vec<Term> {
        let mut values: Vec<Term> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= paths@.len(),
                values@.len() == next,
                                forall|i: int| 0 <= i < paths@.len() ==> (#[trigger] paths@[i])@.len() > 0,
                forall|i: int, w: World, s: Scope, q: Asked, v: Value|
                    0 <= i < next && has_plans(w, self.plans()) && q.row == s.row && q.env == w.env
                        && worth(w, *long, s, v) && one_string(v) ==> #[trigger] worth(w, values@[i], s, read_along(w.env, held(q), paths_of(paths@)[i], no_empty, v)),
            decreases paths@.len() - next,
        ))]
        while next < paths.len() {
            let value = self.member_value(paths[next].as_slice(), no_empty, None, long.again(), at);
            proof_decl! { let ghost was = values@; let ghost made_value = value; }
            values.push(value);
            proof! {
                assert forall|i: int, w: World, s: Scope, q: Asked, v: Value|
                    0 <= i < next + 1 && has_plans(w, self.plans()) && q.row == s.row && q.env == w.env
                        && worth(w, *long, s, v) && one_string(v)
                    implies #[trigger] worth(w, values@[i], s, read_along(w.env, held(q), paths_of(paths@)[i], no_empty, v)) by {
                    assert(paths_of(paths@)[i] == views(paths@[i]@));
                    if i < next {
                        assert(values@[i] == was[i]);
                    } else {
                        assert(values@[i] == made_value);
                        assert(worth(w, made_value, s, along(w.env, held(q), views(paths@[i]@), no_empty, None, v)));
                        assert(worth(w, made_value, s, read_along(w.env, held(q), views(paths@[i]@), no_empty, v)));
                    }
                }
            }
            next += 1;
        }
        values
    }

    /// The terms of a column's paths.
    #[verus_spec(r =>
        with
            Ghost(nulls): Ghost<Nulls>,
        requires
            paths@.len() > 0,
            forall|i: int| 0 <= i < paths@.len() ==> (#[trigger] paths@[i])@.len() > 0,
            marks_as(mark, nulls),
        ensures
            forall|e: Env, of: Value, v: Value|
                (#[trigger] said_of(e, of, paths_of(paths@), no_empty, nulls, v)).len() == r@.len(),
            forall|i: int, w: World, s: Scope, q: Asked, v: Value|
                0 <= i < r@.len() && has_plans(w, self.plans()) && q.row == s.row && q.env == w.env
                    && worth(w, long, s, v) && one_string(v) ==> #[trigger] worth(
                    w,
                    r@[i],
                    s,
                    said_of(w.env, held(q), paths_of(paths@), no_empty, nulls, v)[i],
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn column_terms(
        &self,
        paths: &[Vec<String>],
        no_empty: bool,
        mark: Option<&str>,
        long: Term,
        at: ByteSpan,
    ) -> Vec<Term> {
        proof_decl! {
            let ghost given = long;
            let ghost all = paths_of(paths@);
        }
        proof! {
            assert(all.len() == paths@.len());
        }
        if paths.len() == 1 {
            let only = self.member_value(paths[0].as_slice(), no_empty, mark, long, at);
            proof_decl! { let ghost made = only; }
            let r = vec![only];
            proof! {
                assert(all[0] == views(paths@[0]@));
                assert(r@ =~= seq![made]);
                lemma_one_column(self.plans(), made, all, no_empty, mark_view(mark), nulls, given);
            }
            return r;
        }
        let mut values = self.member_values(paths, no_empty, &long, at);
        proof_decl! { let ghost reads = values@; }
        let mut marks = match mark {
            Some(text) => self.null_terms(paths, text, at),
            None => Vec::new(),
        };
        proof_decl! { let ghost made = marks@; }
        values.append(&mut marks);
        proof! {
            assert(values@ =~= reads + made);
            lemma_many_columns(self.plans(), reads, made, all, no_empty, mark_view(mark), nulls, given);
        }
        values
    }

    /// For each path, whether the object has a `null` there, which `text` marks.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < paths@.len() ==> (#[trigger] paths@[i])@.len() > 0,
        ensures
            r@.len() == paths@.len(),
            forall|i: int, w: World, s: Scope, q: Asked|
                0 <= i < r@.len() && q.row == s.row
                    ==> #[trigger] worth(w, r@[i], s, null_along(held(q), paths_of(paths@)[i], text@, false)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn null_terms(&self, paths: &[Vec<String>], text: &str, at: ByteSpan) -> Vec<Term> {
        proof_decl! { let ghost all = paths_of(paths@); }
        let mut values: Vec<Term> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= paths@.len(),
                all == paths_of(paths@),
                values@.len() == next,
                forall|i: int| 0 <= i < paths@.len() ==> (#[trigger] paths@[i])@.len() > 0,
                forall|i: int, w: World, s: Scope, q: Asked|
                    0 <= i < next && q.row == s.row
                        ==> #[trigger] worth(w, values@[i], s, null_along(held(q), all[i], text@, false)),
            decreases paths@.len() - next,
        ))]
        while next < paths.len() {
            let null = self.member_null(paths[next].as_slice(), text, at);
            proof_decl! { let ghost was = values@; let ghost made = null; }
            values.push(null);
            proof! {
                assert forall|i: int, w: World, s: Scope, q: Asked|
                    0 <= i < next + 1 && q.row == s.row
                    implies #[trigger] worth(w, values@[i], s, null_along(held(q), all[i], text@, false)) by {
                    assert(all[i] == views(paths@[i]@));
                    if i < next {
                        assert(values@[i] == was[i]);
                    } else {
                        assert(values@[i] == made);
                        assert(worth(w, made, s, null_along(held(q), views(paths@[i]@), text@, false)));
                    }
                }
            }
            next += 1;
        }
        values
    }

    /// The value of a column that the object may have, and else the event's.
    #[verus_spec(r =>
        with
            Ghost(prefix): Ghost<Text>,
            Ghost(nulls): Ghost<Nulls>,
        requires
            name@.len() > 0,
            marks_as(mark, nulls),
            read_as(prefix, name@, paths@),
            from@.len() > 0,
            under_text@ == prefix,
        ensures
            worth_there(self.plans(), self.query@, cols.layout(), r, column_says(from@, split_by(prefix, name@, paths@), name@, no_empty, nulls, prefix)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_arguments, reason = "the parts of one stage")]
    fn member_field(
        &self,
        name: &str,
        paths: &[Vec<String>],
        cols: &Columns,
        no_empty: bool,
        mark: Option<&str>,
        from: &str,
        under_text: &str,
        at: ByteSpan,
    ) -> Term {
        let old = self.read(name, cols, at).0;
        proof_decl! {
            let ghost old_term = old;
            let ghost parts = split_by(prefix, name@, paths@);
        }
        proof! {
            assert(split_of(prefix, name@, parts) && paths_of(paths@) == cuts(parts));
            lemma_cuts_join(parts);
            assert(paths@.len() == paths_of(paths@).len());
            assert forall|i: int| 0 <= i < paths@.len() implies (#[trigger] paths@[i])@.len() > 0 by {
                assert(paths_of(paths@)[i] == views(paths@[i]@));
                assert(cuts(parts)[i].len() > 0);
            }
        }
        let long = self.number_box(from, under_text, name, cols, at);
        proof_decl! { let ghost long_term = long; }
        proof_with! { Ghost(nulls) }
        let mut values = self.column_terms(paths, no_empty, mark, long, at);
        proof_decl! { let ghost before = values@; }
        values.push(old);
        proof_decl! { let ghost args = values@; }
        let made = Term::call("coalesce", values);
        proof_decl! { let ghost made_call = made; }
        let r = term(&self.s, made, at);
        proof! {
            super::super::super::lemma_plans_vendors(*self);
            lemma_had(self.plans(), self.query@, cols.layout(), name@, old_term);
            lemma_field_there(no_empty, self.plans(), self.query@, cols.layout(), parts, paths_of(paths@), name@, r, made_call, before, old_term, args, nulls, from@, prefix, long_term);
        }
        r
    }

    /// A call that LogScale answers from the values of its arguments and from nothing else.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, values: Seq<Value>|
                #![trigger worth(w, r, s, one(answer(w.env, name@, values)))]
                (has_plans(w, self.plans()) || admits(w.module, w.env) && crate::cql::seen::vendors(w.env))
                    && values.len() == args@.len() && args@.len() > 0 && (forall|i: int|
                    #![trigger args@[i]]
                    0 <= i < args@.len() ==> (args@[i] matches Argument::Named(_, t) && worth(
                        w,
                        t,
                        s,
                        values[i],
                    ))) ==> worth(w, r, s, one(answer(w.env, name@, values))) && one_string(
                    one(answer(w.env, name@, values)),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn asked_box(&self, name: &str, args: Vec<Argument>, at: ByteSpan) -> Term {
        proof_decl! { let ghost given = args@; }
        let mut of = Boxed::new(name, Why::Unsupported, args);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let made = Term::boxed(of);
        let r = term(&self.s, made, at);
        proof! {
            super::super::super::lemma_plans_vendors(*self);
            assert forall|w: World, s: Scope, values: Seq<Value>|
                #![trigger worth(w, r, s, one(answer(w.env, name@, values)))]
                (has_plans(w, self.plans()) || admits(w.module, w.env) && crate::cql::seen::vendors(w.env))
                    && values.len() == given.len() && given.len() > 0 && (forall|i: int|
                    #![trigger given[i]]
                    0 <= i < given.len() ==> (given[i] matches Argument::Named(_, t) && worth(
                        w,
                        t,
                        s,
                        values[i],
                    ))) implies worth(w, r, s, one(answer(w.env, name@, values))) && one_string(
                one(answer(w.env, name@, values)),
            ) by {
                if has_plans(w, self.plans()) {
                    assert((self.plans().given)(ground(w)));
                    assert(flow::vendors(ground(w)));
                }
                let v = answer(w.env, name@, values);
                lemma_flat_answer(w.env, name@, values);
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                    assert(says_term(made.formal(), x));
                    let call = x->Opaque_0;
                    assert(box_says(asked, call));
                    assert forall|i: int| 0 <= i < values.len() implies argument_gives(w, #[trigger] call.args[i], s, values[i]) by {
                        assert(argument_says(asked.args@[i], call.args[i]));
                        assert(asked.args@[i] == given[i]);
                    }
                    lemma_box_gives(w, call, s, values);
                }
            }
        }
        r
    }

    /// What `parseJson()` writes for `true` or `false`, asked for the value.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, r, s, said_value(w.env, u))]
                has_plans(w, self.plans()) && worth(w, value, s, u) ==> worth(w, r, s, said_value(w.env, u)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn value_box(&self, value: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost value_term = value; }
        let args = vec![Argument::Named("value".to_owned(), value)];
        proof_decl! { let ghost given = args@; }
        let r = self.asked_box("parseJson() value", args, at);
        proof! {
            assert forall|w: World, s: Scope, u: Value|
                #![trigger worth(w, r, s, said_value(w.env, u))]
                has_plans(w, self.plans()) && worth(w, value_term, s, u) implies worth(w, r, s, said_value(w.env, u)) by {
                let values = seq![u];
                assert forall|i: int| #![trigger given[i]] 0 <= i < given.len() implies (given[i] matches Argument::Named(_, t) && worth(w, t, s, values[i])) by {}
                assert(worth(w, r, s, one(answer(w.env, "parseJson() value"@, values))));
            }
        }
        r
    }

    /// What `parseJson()` writes for a number whose digits `parse_json` does not keep,
    /// asked for the text of the field and the member that the prefix and the name tell.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope|
                self.place(*cols).sees(q, w, s) && has_plans(w, self.plans()) ==> #[trigger] worth(
                    w,
                    r,
                    s,
                    said_number(w.env, field(q, from@), prefix@, name@),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(in crate::cql) fn number_box(
        &self,
        from: &str,
        prefix: &str,
        name: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let read = self.read(from, cols, at).0;
        let under_text = term(&self.s, Term::text(prefix), at);
        let member = term(&self.s, Term::text(name), at);
        proof_decl! { let ghost (read_term, prefix_term, member_term) = (read, under_text, member); }
        let args = vec![
            Argument::Named("text".to_owned(), read),
            Argument::Named("prefix".to_owned(), under_text),
            Argument::Named("name".to_owned(), member),
        ];
        proof_decl! { let ghost given = args@; }
        let r = self.asked_box("parseJson() number", args, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope|
                self.place(*cols).sees(q, w, s) && has_plans(w, self.plans()) implies #[trigger] worth(
                    w,
                    r,
                    s,
                    said_number(w.env, field(q, from@), prefix@, name@),
                ) by {
                let values = seq![field(q, from@), Value::Str(prefix@), Value::Str(name@)];
                assert(worth(w, read_term, s, field(q, from@)));
                lemma_text_worth(w, prefix_term, s, prefix@);
                lemma_text_worth(w, member_term, s, name@);
                assert forall|i: int| #![trigger given[i]] 0 <= i < given.len() implies (given[i] matches Argument::Named(_, t) && worth(w, t, s, values[i])) by {}
                assert(worth(w, r, s, one(answer(w.env, "parseJson() number"@, values))));
            }
        }
        r
    }

    /// A value on the way of the path that is an array hides what is behind it.
    #[verus_spec(r =>
        requires
            path@.len() > 0,
        ensures
            any_case(r, |o: Value| off_the_way(o, views(path@)), |e: Env, o: Value, v: Value| Value::Missing, self.plans()),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_listed(&self, path: &[String], at: ByteSpan) -> (Predicate, Term) {
        let test = self.member_off(path, at);
        let r = (test, self.missing_value(at));
        proof! {
            let keys = views(path@);
            let holds = |o: Value| off_the_way(o, keys);
            let gives = |e: Env, o: Value, v: Value| Value::Missing;
            assert forall|long: Term| #[trigger] is_case(r, holds, gives, self.plans(), long) by {
                reveal(is_case);
                assert forall|w: World, s: Scope, q: Asked, v: Value|
                    #![trigger true_when(w, r.0, s, holds(held(q))), worth(w, long, s, v)]
                    q.row == s.row && has_plans(w, self.plans()) && worth(w, long, s, v) implies true_when(w, r.0, s, holds(held(q)))
                        && worth(w, r.1, s, gives(w.env, held(q), v)) by {
                    assert(true_when(w, r.0, s, off_the_way(held(q), keys)));
                    assert(worth(w, r.1, s, Value::Missing));
                }
            }
        }
        r
    }

    /// A text or a whole number is its text.
    #[verus_spec(r =>
        ensures
            any_case(r, |o: Value| of_kind(got(o, views(path@)), seq!["string"@, "int"@]), |e: Env, o: Value, v: Value| cast(got(o, views(path@)), Kind::Str, None, Fraction::Cut), self.plans()),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_text(&self, path: &[String], at: ByteSpan) -> (Predicate, Term) {
        let texts = vec![self.kind_name("string", at), self.kind_name("int", at)];
        proof_decl! { let ghost kinds = seq!["string"@, "int"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(path, texts, at);
        let got_value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost got_term = got_value; }
        let value = self.text_of(got_value, at);
        let r = (test, value);
        proof! {
            assert(views(path@).take(path@.len() as int) =~= views(path@));
            lemma_case_text(r, got_term, path@, kinds, self.plans());
        }
        r
    }

    /// A number with a fraction is what JSON writes. One of a size of 2^63 or more may be a
    /// whole number whose digits `parse_json` did not keep: it is `long`, the answer that is
    /// asked for the member.
    #[verus_spec(r =>
        ensures
            is_case(r, |o: Value| of_kind(got(o, views(path@)), seq!["real"@]), |e: Env, o: Value, v: Value| real_said(got(o, views(path@)), v), self.plans(), long),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_real(&self, path: &[String], long: Term, at: ByteSpan) -> (Predicate, Term) {
        proof_decl! { let ghost given = long; }
        let texts = vec![self.kind_name("real", at)];
        proof_decl! { let ghost kinds = seq!["real"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(path, texts, at);
        let written = self.member_written(path, at);
        proof_decl! { let ghost written_term = written; }
        let big = self.member_huge(path, at);
        proof_decl! { let ghost big_made = big; }
        let unsaid = term(&self.s, long, at);
        proof_decl! { let ghost unsaid_term = unsaid; }
        let made = Term::choose(vec![(big, unsaid)], Some(written));
        proof_decl! { let ghost choice = made; }
        let value = term(&self.s, made, at);
        let r = (test, value);
        proof! {
            reveal(is_case);
            let keys = views(path@);
            let holds = |o: Value| of_kind(got(o, keys), seq!["real"@]);
            let gives = |e: Env, o: Value, v: Value| real_said(got(o, keys), v);
            assert forall|w: World, s: Scope, q: Asked, v: Value|
                #![trigger true_when(w, r.0, s, holds(held(q))), worth(w, given, s, v)]
                q.row == s.row && has_plans(w, self.plans()) && worth(w, given, s, v) implies true_when(w, r.0, s, holds(held(q)))
                    && (holds(held(q)) ==> worth(w, r.1, s, gives(w.env, held(q), v))) by {
                let u = got(held(q), keys);
                assert(true_when(w, r.0, s, of_kind(u, seq!["real"@])));
                if of_kind(u, seq!["real"@]) {
                    lemma_kinds(u);
                    assert(true_when(w, big_made, s, huge(u)));
                    assert(worth(w, written_term, s, written_value(got(held(q), keys))));
                    crate::cql::numbers::made::lemma_placed_worth(w, unsaid_term, given, s, v);
                    lemma_choose_else(w, choice, big_made, unsaid_term, written_term, s, huge(u), v, written_value(u));
                    lemma_made_worth(w, r.1, choice, s, real_said(u, v));
                }
            }
        }
        r
    }

    /// Whether a `real` at a path is of a size of 2^63 or more.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, huge(got(held(q), views(path@))))]
                q.row == s.row && got(held(q), views(path@)) is Real ==> true_when(w, r, s, huge(got(held(q), views(path@)))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_huge(&self, path: &[String], at: ByteSpan) -> Predicate {
        let value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost above_term = value; }
        let most = term(&self.s, Term::constant(Constant::Int(i64::MAX)), at);
        proof_decl! { let ghost most_term = most; }
        let of = vec![most];
        proof_decl! { let ghost over = of@; }
        let above = crate::index::test(value, Op::Gt, of);
        proof_decl! { let ghost above_made = above; }
        let above = put(&self.s, above, at);
        proof_decl! { let ghost above_test = above; }
        let value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost below_term = value; }
        let least = term(&self.s, Term::constant(Constant::Int(i64::MIN)), at);
        proof_decl! { let ghost least_term = least; }
        let of = vec![least];
        proof_decl! { let ghost under = of@; }
        let below = crate::index::test(value, Op::Le, of);
        proof_decl! { let ghost below_made = below; }
        let below = put(&self.s, below, at);
        proof_decl! { let ghost below_test = below; }
        let steps = vec![above, below];
        proof_decl! { let ghost all = steps@; }
        let any = Predicate::some_of(steps);
        proof_decl! { let ghost any_made = any; }
        let r = put(&self.s, any, at);
        proof! {
            let keys = views(path@);
            assert(keys.take(path@.len() as int) =~= keys);
            assert(over =~= seq![most_term]);
            assert(under =~= seq![least_term]);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, huge(got(held(q), keys)))]
                q.row == s.row && got(held(q), keys) is Real implies true_when(w, r, s, huge(got(held(q), keys))) by {
                let v = got(held(q), keys);
                let bits = v->Real_0;
                assert(worth(w, above_term, s, got(held(q), keys.take(path@.len() as int))));
                assert(worth(w, below_term, s, got(held(q), keys.take(path@.len() as int))));
                lemma_constant_worth(w, Constant::Int(i64::MAX), most_term, s);
                lemma_constant_worth(w, Constant::Int(i64::MIN), least_term, s);
                let hold = seq![scaled(bits) > i64::MAX * two_to(1074), scaled(bits) <= i64::MIN * two_to(1074)];
                assert forall|p: means::Predicate| #[trigger] says_predicate(above_test.formal(), p)
                    implies tells(w, p, s, hold[0]) by {
                    assert(says_predicate(above_made.formal(), p));
                    lemma_tests_tell(w, p, above_term, Op::Gt, over, s, v, seq![Value::Int(i64::MAX as int)]);
                    let t = p->Test_0;
                    lemma_real_meets(w.env, w.module.tokenizers, t.op, taken(w.env, t.case), bits, i64::MAX);
                }
                assert forall|p: means::Predicate| #[trigger] says_predicate(below_test.formal(), p)
                    implies tells(w, p, s, hold[1]) by {
                    assert(says_predicate(below_made.formal(), p));
                    lemma_tests_tell(w, p, below_term, Op::Le, under, s, v, seq![Value::Int(i64::MIN as int)]);
                    let t = p->Test_0;
                    lemma_real_meets(w.env, w.module.tokenizers, t.op, taken(w.env, t.case), bits, i64::MIN);
                }
                assert(true_when(w, above_test, s, hold[0]));
                assert(true_when(w, below_test, s, hold[1]));
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == huge(v)) by {
                    if huge(v) {
                        if scaled(bits) > i64::MAX * two_to(1074) {
                            assert(hold[0]);
                        } else {
                            assert(hold[1]);
                        }
                    }
                }
                assert forall|p: means::Predicate| #[trigger] says_predicate(r.formal(), p)
                    implies tells(w, p, s, huge(v)) by {
                    assert(says_predicate(any_made.formal(), p));
                    let ps = p->Any_0;
                    assert(ps.len() == all.len());
                    assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], s, hold[i]) by {
                        assert(says_predicate(all[i].formal(), ps[i]));
                        assert(all[0] == above_test && all[1] == below_test);
                    }
                    lemma_any_tells(w, ps, s, hold);
                }
            }
        }
        r
    }

    /// Of an object or an array nothing is read.
    #[verus_spec(r =>
        ensures
            any_case(r, |o: Value| of_kind(got(o, views(path@)), seq!["map"@, "list"@]), |e: Env, o: Value, v: Value| Value::Missing, self.plans()),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_parts(&self, path: &[String], at: ByteSpan) -> (Predicate, Term) {
        let texts = vec![self.kind_name("map", at), self.kind_name("list", at)];
        proof_decl! { let ghost kinds = seq!["map"@, "list"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(path, texts, at);
        let value = self.missing_value(at);
        let r = (test, value);
        proof! {
            let keys = views(path@);
            let holds = |o: Value| of_kind(got(o, keys), seq!["map"@, "list"@]);
            let gives = |e: Env, o: Value, v: Value| Value::Missing;
            assert forall|long: Term| #[trigger] is_case(r, holds, gives, self.plans(), long) by {
                reveal(is_case);
                assert forall|w: World, s: Scope, q: Asked, v: Value|
                    #![trigger true_when(w, r.0, s, holds(held(q))), worth(w, long, s, v)]
                    q.row == s.row && has_plans(w, self.plans()) && worth(w, long, s, v) implies true_when(w, r.0, s, holds(held(q)))
                        && worth(w, r.1, s, gives(w.env, held(q), v)) by {
                    assert(true_when(w, r.0, s, of_kind(got(held(q), keys), seq!["map"@, "list"@])));
                    assert(worth(w, r.1, s, Value::Missing));
                }
            }
        }
        r
    }

    /// Nobody states how `true` and `false` are written: each value is asked for.
    #[verus_spec(r =>
        ensures
            any_case(r, |o: Value| of_kind(got(o, views(path@)), seq!["bool"@]), |e: Env, o: Value, v: Value| said_value(e, got(o, views(path@))), self.plans()),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_bool(&self, path: &[String], at: ByteSpan) -> (Predicate, Term) {
        let texts = vec![self.kind_name("bool", at)];
        proof_decl! { let ghost kinds = seq!["bool"@]; }
        proof_with! { Ghost(kinds) }
        let test = self.member_kind(path, texts, at);
        let got_value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost got_term = got_value; }
        let value = self.value_box(got_value, at);
        let r = (test, value);
        proof! {
            let keys = views(path@);
            assert(keys.take(path@.len() as int) =~= keys);
            let holds = |o: Value| of_kind(got(o, keys), seq!["bool"@]);
            let gives = |e: Env, o: Value, v: Value| said_value(e, got(o, keys));
            assert forall|long: Term| #[trigger] is_case(r, holds, gives, self.plans(), long) by {
                reveal(is_case);
                assert forall|w: World, s: Scope, q: Asked, v: Value|
                    #![trigger true_when(w, r.0, s, holds(held(q))), worth(w, long, s, v)]
                    q.row == s.row && has_plans(w, self.plans()) && worth(w, long, s, v) implies true_when(w, r.0, s, holds(held(q)))
                        && worth(w, r.1, s, gives(w.env, held(q), v)) by {
                    let u = got(held(q), keys);
                    assert(worth(w, got_term, s, got(held(q), keys.take(path@.len() as int))));
                    assert(worth(w, r.1, s, said_value(w.env, u)));
                    assert(true_when(w, r.0, s, of_kind(u, seq!["bool"@])));
                }
            }
        }
        r
    }

    /// The case that writes the mark of a `null`: the object has the key.
    #[verus_spec(r =>
        requires
            path@.len() > 0,
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, key_found(got(held(q), views(path@).drop_last()), views(path@).last()))]
                q.row == s.row ==> true_when(w, r.0, s, key_found(got(held(q), views(path@).drop_last()), views(path@).last()))
                    && worth(w, r.1, s, Value::Str(text@)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_marked(&self, path: &[String], text: &str, at: ByteSpan) -> (Predicate, Term) {
        let there = self.member_key_there(path, at);
        let value = term(&self.s, Term::text(text), at);
        proof_decl! { let ghost (there_made, value_term) = (there, value); }
        proof! {
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, there_made, s, key_found(got(held(q), views(path@).drop_last()), views(path@).last()))]
                q.row == s.row implies true_when(w, there_made, s, key_found(got(held(q), views(path@).drop_last()), views(path@).last()))
                    && worth(w, value_term, s, Value::Str(text@)) by {
                lemma_text_worth(w, value_term, s, text@);
            }
        }
        (there, value)
    }

    /// What is read of the value at a path of the object: its text, and nothing of an
    /// object or an array, or behind one. With a `mark`, the one path of a name, and the
    /// mark where there is a `null`.
    #[verus_spec(r =>
        requires
            path@.len() > 0,
        ensures
            forall|w: World, s: Scope, q: Asked, v: Value|
                #![trigger worth(w, r, s, along(w.env, held(q), views(path@), no_empty, mark_view(mark), v))]
                has_plans(w, self.plans()) && q.row == s.row && q.env == w.env && worth(w, long, s, v)
                    && one_string(v) ==> worth(
                    w,
                    r,
                    s,
                    along(w.env, held(q), views(path@), no_empty, mark_view(mark), v),
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_value(
        &self,
        path: &[String],
        no_empty: bool,
        mark: Option<&str>,
        long: Term,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost given = long; }
        let first = self.case_listed(path, at);
        let second = self.case_text(path, at);
        let copy = long.again();
        proof_decl! { let ghost copied = copy; }
        let third = self.case_real(path, copy, at);
        proof! {
            let keys = views(path@);
            lemma_case_copied(
                third,
                |o: Value| of_kind(got(o, keys), seq!["real"@]),
                |e: Env, o: Value, v: Value| real_said(got(o, keys), v),
                self.plans(),
                copied,
                given,
            );
        }
        let fourth = self.case_bool(path, at);
        let fifth = self.case_parts(path, at);
        proof_decl! {
            let ghost rest = seq![first, second, third, fourth, fifth];
            let ghost mut blank = arbitrary::<(Predicate, Term)>();
        }
        let mut cases = if no_empty {
            let empty = self.case_blank(path, at);
            proof! { blank = empty; }
            vec![first, empty, second, third, fourth, fifth]
        } else {
            vec![first, second, third, fourth, fifth]
        };
        proof_decl! {
            let ghost all = cases@;
            let ghost mut marked: Seq<(Predicate, Term)> = Seq::empty();
        }
        if let Some(text) = mark {
            let case = self.case_marked(path, text, at);
            proof_decl! { let ghost case_made = case; }
            cases.push(case);
            proof! {
                marked = seq![case_made];
            }
        }
        proof_decl! { let ghost cased = cases@; }
        let chosen = Term::choose(cases, None);
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            let keys = views(path@);
            if no_empty {
                assert(all =~= seq![rest[0], blank] + rest.drop_first());
            } else {
                assert(all =~= rest);
            }
            assert(cased =~= all + marked);
            super::super::super::lemma_plans_vendors(*self);
            lemma_value_there(self.plans(), keys, r, choice, all, no_empty, rest, blank, marked, mark_view(mark), given);
        }
        r
    }

    /// The mark where the last key of a path is there with a `null`, and no value.
    #[verus_spec(r =>
        requires
            path@.len() > 0,
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, null_along(held(q), views(path@), mark@, false))]
                q.row == s.row ==> worth(w, r, s, null_along(held(q), views(path@), mark@, false)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_null(&self, path: &[String], mark: &str, at: ByteSpan) -> Term {
        let off = self.member_off(path, at);
        let first = self.missing_value(at);
        let value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost value_term = value; }
        let present = Predicate::present(value);
        proof_decl! { let ghost present_made = present; }
        let present = put(&self.s, present, at);
        let second = self.missing_value(at);
        let there = self.member_key_there(path, at);
        let third = term(&self.s, Term::text(mark), at);
        proof_decl! { let ghost (off_made, there_made) = (off, there); }
        let cases = vec![(off, first), (present, second), (there, third)];
        proof_decl! { let ghost all = cases@; }
        let chosen = Term::choose(cases, None);
        proof_decl! { let ghost choice = chosen; }
        let r = term(&self.s, chosen, at);
        proof! {
            let keys = views(path@);
            assert(keys.take(path@.len() as int) =~= keys);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, null_along(held(q), keys, mark@, false))]
                q.row == s.row implies worth(w, r, s, null_along(held(q), keys, mark@, false)) by {
                let u = got(held(q), keys);
                let off_way = off_the_way(held(q), keys);
                let found = key_found(got(held(q), keys.drop_last()), keys.last());
                assert(worth(w, value_term, s, got(held(q), keys.take(path@.len() as int))));
                assert forall|p: means::Predicate| #[trigger] says_predicate(all[1].0.formal(), p)
                    implies tells(w, p, s, crate::told::there(u)) by {
                    assert(says_predicate(present_made.formal(), p));
                    let x = p->Present_0;
                    assert(gives(w, x, s, u));
                    lemma_present_tells(w, x, s, u);
                }
                assert(all[0].0 == off_made && all[2].0 == there_made);
                assert(true_when(w, off_made, s, off_the_way(held(q), views(path@))));
                assert(true_when(w, there_made, s, key_found(got(held(q), views(path@).drop_last()), views(path@).last())));
                assert(true_when(w, all[0].0, s, off_way));
                assert(true_when(w, all[1].0, s, crate::told::there(u)));
                assert(true_when(w, all[2].0, s, found));
                assert(worth(w, all[0].1, s, Value::Missing));
                assert(worth(w, all[1].1, s, Value::Missing));
                lemma_text_worth(w, all[2].1, s, mark@);
                let holds = seq![off_way, crate::told::there(u), found];
                let values = seq![Value::Missing, Value::Missing, Value::Str(mark@)];
                lemma_choose_term(w, choice, all, s, holds, values);
                assert(chosen_of(holds, values) == null_along(held(q), keys, mark@, false)) by {
                    assert(!off_way ==> crate::told::there(u) == !(u is Missing)) by {
                        if !off_way && u is List {
                            lemma_off_at(held(q), keys);
                            lemma_list_bracketed(u);
                        }
                    }
                    assert(holds.drop_first() =~= seq![crate::told::there(u), found]);
                    assert(values.drop_first() =~= seq![Value::Missing, Value::Str(mark@)]);
                    assert(holds.drop_first().drop_first() =~= seq![found]);
                    assert(values.drop_first().drop_first() =~= seq![Value::Str(mark@)]);
                    reveal_with_fuel(chosen_of, 4);
                }
                lemma_made_worth(w, r, choice, s, null_along(held(q), keys, mark@, false));
            }
        }
        r
    }

    /// With `excludeEmpty=true` an empty text is not read.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, blank_said(w, got(held(q), views(path@))))]
                q.row == s.row ==> true_when(w, r.0, s, blank_said(w, got(held(q), views(path@)))) && worth(
                    w,
                    r.1,
                    s,
                    Value::Missing,
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn case_blank(&self, path: &[String], at: ByteSpan) -> (Predicate, Term) {
        let empty = term(&self.s, Term::text(""), at);
        proof_decl! { let ghost empty_term = empty; }
        let value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost value_term = value; }
        let values = vec![empty];
        proof_decl! { let ghost given = values@; }
        let test = crate::index::test(value, Op::Eq(None), values);
        proof_decl! { let ghost tested = test; }
        let blank = put(&self.s, test, at);
        let r = (blank, self.missing_value(at));
        proof! {
            let keys = views(path@);
            assert(keys.take(path@.len() as int) =~= keys);
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
            assert(given =~= seq![empty_term]);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r.0, s, blank_said(w, got(held(q), keys)))]
                q.row == s.row implies true_when(w, r.0, s, blank_said(w, got(held(q), keys))) && worth(
                    w,
                    r.1,
                    s,
                    Value::Missing,
                ) by {
                let v = got(held(q), keys);
                assert(worth(w, value_term, s, got(held(q), keys.take(path@.len() as int))));
                lemma_text_worth(w, empty_term, s, ""@);
                assert forall|p: means::Predicate| #[trigger] says_predicate(r.0.formal(), p)
                    implies crate::told::tests(p, value_term, Op::Eq(None), given) by {
                    assert(says_predicate(tested.formal(), p));
                }
                lemma_blank_test(w, r.0, value_term, empty_term, s, v);
            }
        }
        r
    }

    /// The value behind the first `keys` keys of a path.
    #[verus_spec(r =>
        requires
            keys <= path@.len(),
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, got(held(q), views(path@).take(keys as int)))]
                q.row == s.row ==> worth(w, r, s, got(held(q), views(path@).take(keys as int))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_get(&self, path: &[String], keys: usize, at: ByteSpan) -> Term {
        let mut value = self.column_of_row("$json", at);
        let mut next = 0;
        proof! {
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, value, s, got(held(q), views(path@).take(0)))]
                q.row == s.row implies worth(w, value, s, got(held(q), views(path@).take(0))) by {
                assert(views(path@).take(0) =~= Seq::empty());
                assert(worth(w, value, s, held(q)));
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= keys <= path@.len(),
                forall|w: World, s: Scope, q: Asked|
                    #![trigger worth(w, value, s, got(held(q), views(path@).take(next as int)))]
                    q.row == s.row ==> worth(w, value, s, got(held(q), views(path@).take(next as int))),
            decreases keys - next,
        ))]
        while next < keys {
            let key = term(&self.s, Term::text(path[next].as_str()), at);
            proof_decl! { let ghost (of_term, key_term, text) = (value, key, path@[next as int]@); }
            let parts = vec![value, key];
            proof_decl! { let ghost args = parts@; }
            let made = Term::call("get", parts);
            proof_decl! { let ghost made_call = made; }
            value = term(&self.s, made, at);
            proof! {
                assert(args =~= seq![of_term, key_term]);
                let behind = views(path@).take(next + 1);
                assert(behind.drop_last() =~= views(path@).take(next as int));
                assert(behind.last() == text);
                assert forall|w: World, s: Scope, q: Asked|
                    #![trigger worth(w, value, s, got(held(q), behind))]
                    q.row == s.row implies worth(w, value, s, got(held(q), behind)) by {
                    let before = got(held(q), views(path@).take(next as int));
                    assert(worth(w, of_term, s, before));
                    lemma_text_worth(w, key_term, s, text);
                    lemma_get_term(w, made_call, of_term, key_term, s, before, text);
                    lemma_made_worth(w, value, made_call, s, child(before, text));
                }
            }
            next += 1;
        }
        value
    }

    /// `to_json` of the value at a path.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, written_value(got(held(q), views(path@))))]
                q.row == s.row ==> worth(w, r, s, written_value(got(held(q), views(path@)))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_written(&self, path: &[String], at: ByteSpan) -> Term {
        let value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost value_term = value; }
        let made = plain_call_of_one("to_json", value);
        proof_decl! { let ghost made_call = made; }
        let r = term(&self.s, made, at);
        proof! {
            let keys = views(path@);
            assert(keys.take(path@.len() as int) =~= keys);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger worth(w, r, s, written_value(got(held(q), keys)))]
                q.row == s.row implies worth(w, r, s, written_value(got(held(q), keys))) by {
                let v = got(held(q), keys);
                assert(worth(w, value_term, s, got(held(q), keys.take(path@.len() as int))));
                lemma_written_worth(w, made_call, value_term, s, v);
                lemma_made_worth(w, r, made_call, s, written_value(v));
            }
        }
        r
    }

    /// Whether the object above the last key of a path has it with a `null`: one of its
    /// members, written as JSON, is an object of that key with a `null`.
    #[verus_spec(r =>
        requires
            path@.len() > 0,
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, key_found(got(held(q), views(path@).drop_last()), views(path@).last()))]
                q.row == s.row ==> true_when(w, r, s, key_found(got(held(q), views(path@).drop_last()), views(path@).last())),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_key_there(&self, path: &[String], at: ByteSpan) -> Predicate {
        let keys = path.len() - 1;
        let above = self.member_get(path, keys, at);
        proof_decl! { let ghost above_term = above; }
        let of = vec![above];
        proof_decl! { let ghost of_args = of@; }
        let entries = Term::call("entries", of);
        proof_decl! { let ghost entries_made = entries; }
        let entries = term(&self.s, entries, at);
        proof_decl! { let ghost entries_term = entries; }
        let element = Term::element("member");
        proof_decl! { let ghost element_term = element; }
        let element = term(&self.s, element, at);
        proof_decl! { let ghost element_placed = element; }
        let make = plain_call_of_one("to_json", element);
        proof_decl! { let ghost make_made = make; }
        let make = term(&self.s, make, at);
        proof_decl! { let ghost make_term = make; }
        let listed = crate::called::mapped(entries, "member", make);
        proof_decl! { let ghost listed_made = listed; }
        let listed = term(&self.s, listed, at);
        proof_decl! { let ghost listed_term = listed; }
        let name = term(&self.s, Term::text(path[keys].as_str()), at);
        proof_decl! { let ghost (name_term, text) = (name, path@[keys as int]@); }
        let quoted_name = plain_call_of_one("to_json", name);
        proof_decl! { let ghost quoted_made = quoted_name; }
        let quoted_name = term(&self.s, quoted_name, at);
        proof_decl! { let ghost quoted_term = quoted_name; }
        let opening = term(&self.s, Term::text("{"), at);
        proof_decl! { let ghost opening_term = opening; }
        let closing = term(&self.s, Term::text(":null}"), at);
        proof_decl! { let ghost closing_term = closing; }
        let parts = vec![opening, quoted_name, closing];
        proof_decl! { let ghost given = parts@; }
        let null = crate::called::concat(parts);
        proof_decl! { let ghost null_made = null; }
        let null = term(&self.s, null, at);
        proof_decl! { let ghost null_term = null; }
        let searched = vec![listed, null];
        proof_decl! { let ghost searched_args = searched@; }
        let place = Term::call("index_of", searched);
        proof_decl! { let ghost place_term = place; }
        let placed_there = term(&self.s, place, at);
        let present = Predicate::present(placed_there);
        proof_decl! { let ghost present_made = present; }
        let r = put(&self.s, present, at);
        proof! {
            let all = views(path@);
            assert(all.drop_last() =~= all.take(keys as int));
            assert(all.last() == text);
            assert(of_args =~= seq![above_term]);
            assert(searched_args =~= seq![listed_term, null_term]);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, key_found(got(held(q), all.drop_last()), all.last()))]
                q.row == s.row implies true_when(w, r, s, key_found(got(held(q), all.drop_last()), all.last())) by {
                let v = got(held(q), all.drop_last());
                assert(worth(w, above_term, s, got(held(q), views(path@).take(keys as int))));
                lemma_entries_term(w, entries_made, above_term, s, v);
                lemma_made_worth(w, entries_term, entries_made, s, entries_said(v));
                assert forall|x: Value|
                    #![trigger s.element(0, "member"@, x)]
                    worth(w, make_term, s.element(0, "member"@, x), written_value(x)) by {
                    let there = s.element(0, "member"@, x);
                    lemma_element_worth(w, element_term, "member"@, there, x);
                    lemma_made_worth(w, element_placed, element_term, there, x);
                    lemma_written_worth(w, make_made, element_placed, there, x);
                    lemma_made_worth(w, make_term, make_made, there, written_value(x));
                }
                lemma_text_worth(w, name_term, s, text);
                lemma_written_worth(w, quoted_made, name_term, s, Value::Str(text));
                lemma_made_worth(w, quoted_term, quoted_made, s, written_value(Value::Str(text)));
                lemma_text_worth(w, opening_term, s, "{"@);
                lemma_text_worth(w, closing_term, s, ":null}"@);
                let values = seq![Value::Str("{"@), Value::Str(quoted(text)), Value::Str(":null}"@)];
                assert(crate::called::all_worth(w, given, s, values)) by {
                    assert(written_value(Value::Str(text)) == Value::Str(quoted(text)));
                    assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], s, values[i]) by {
                        assert(i == 0 || i == 1 || i == 2);
                    }
                }
                lemma_made_worth(w, null_term, null_made, s, crate::called::together(values, Seq::empty()));
                assert forall|x: means::Term| #[trigger] says_term(listed_term.formal(), x) implies says_term(listed_made.formal(), x) by {}
                assert(crate::called::is_mapped(listed_term, entries_term, "member"@, make_term));
                assert forall|p: means::Predicate| #[trigger] says_predicate(r.formal(), p)
                    implies (p matches means::Predicate::Present(x, empty) && says_term(place_term.formal(), x) && empty == means::Choice::Set(false)) by {
                    assert(says_predicate(present_made.formal(), p));
                }
                lemma_key_there(w, r, place_term, listed_term, entries_term, make_term, null_term, "member"@, s, v, text);
            }
        }
        r
    }

    /// Whether the value behind the first `keys` keys is an array: its text opens with `[`.
    #[verus_spec(r =>
        requires
            keys <= path@.len(),
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, bracketed(got(held(q), views(path@).take(keys as int))))]
                q.row == s.row ==> true_when(w, r, s, bracketed(got(held(q), views(path@).take(keys as int)))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_listed(&self, path: &[String], keys: usize, at: ByteSpan) -> Predicate {
        let value = self.member_get(path, keys, at);
        proof_decl! { let ghost value_term = value; }
        let written = plain_call_of_one("to_json", value);
        proof_decl! { let ghost written_call = written; }
        let written = term(&self.s, written, at);
        proof_decl! { let ghost written_placed = written; }
        let opening = term(&self.s, Term::text("["), at);
        proof_decl! { let ghost opening_term = opening; }
        let op = Op::Prefix(Choice::of(Case::Exact));
        proof_decl! { let ghost asked_op = op; }
        let r = self.holds(written, op, opening, at);
        proof! {
            let behind = views(path@).take(keys as int);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, bracketed(got(held(q), behind)))]
                q.row == s.row implies true_when(w, r, s, bracketed(got(held(q), behind))) by {
                let v = got(held(q), behind);
                assert(worth(w, value_term, s, v));
                lemma_bracket_test(w, written_call, written_placed, opening_term, r, asked_op, value_term, s, v);
            }
        }
        r
    }

    /// Whether the path goes into an array, or ends at one.
    #[verus_spec(r =>
        requires
            path@.len() > 0,
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, off_the_way(held(q), views(path@)))]
                q.row == s.row ==> true_when(w, r, s, off_the_way(held(q), views(path@))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_off(&self, path: &[String], at: ByteSpan) -> Predicate {
        let mut steps: Vec<Predicate> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= path@.len(),
                steps@.len() == next,
                forall|i: int, w: World, s: Scope, q: Asked|
                    0 <= i < next && q.row == s.row
                        ==> #[trigger] true_when(w, steps@[i], s, step_says(q, views(path@), i)),
            decreases path@.len() - next,
        ))]
        while next < path.len() {
            let step = self.member_listed(path, next + 1, at);
            proof_decl! { let ghost was = steps@; let ghost made = step; }
            steps.push(step);
            proof! {
                assert forall|i: int, w: World, s: Scope, q: Asked|
                    0 <= i < next + 1 && q.row == s.row
                    implies #[trigger] true_when(w, steps@[i], s, step_says(q, views(path@), i)) by {
                    if i < next {
                        assert(steps@[i] == was[i]);
                    } else {
                        assert(steps@[i] == made);
                        assert(true_when(w, made, s, bracketed(got(held(q), views(path@).take(i + 1)))));
                    }
                }
            }
            next += 1;
        }
        proof_decl! { let ghost all = steps@; }
        let any = Predicate::some_of(steps);
        proof_decl! { let ghost any_made = any; }
        let r = put(&self.s, any, at);
        proof! {
            let keys = views(path@);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, off_the_way(held(q), keys))]
                q.row == s.row implies true_when(w, r, s, off_the_way(held(q), keys)) by {
                let hold = Seq::new(all.len(), |i: int| step_says(q, keys, i));
                let off = off_the_way(held(q), keys);
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == off) by {
                    if off {
                        let i = choose|i: int| 0 < i <= keys.len() && bracketed(#[trigger] got(held(q), keys.take(i)));
                        assert(hold[i - 1] == step_says(q, keys, i - 1));
                    }
                    if exists|i: int| 0 <= i < hold.len() && hold[i] {
                        let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                        assert(bracketed(got(held(q), keys.take(i + 1))));
                    }
                }
                assert forall|p: means::Predicate| #[trigger] says_predicate(r.formal(), p)
                    implies crate::told::tells(w, p, s, off) by {
                    assert(says_predicate(any_made.formal(), p));
                    let ps = p->Any_0;
                    assert(ps.len() == all.len());
                    assert forall|i: int| 0 <= i < ps.len() implies crate::told::tells(w, #[trigger] ps[i], s, hold[i]) by {
                        assert(says_predicate(all[i].formal(), ps[i]));
                        assert(true_when(w, all[i], s, step_says(q, keys, i)));
                    }
                    lemma_any_tells(w, ps, s, hold);
                }
            }
        }
        r
    }

    /// The name of a kind, as a term.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(name@)),
    )]
    fn kind_name(&self, name: &str, at: ByteSpan) -> Term {
        let r = term(&self.s, Term::text(name), at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, Value::Str(name@)) by {
                lemma_text_worth(w, r, s, name@);
            }
        }
        r
    }

    /// Whether the member is of one of some kinds.
    #[verus_spec(r =>
        with
            Ghost(texts): Ghost<Seq<Text>>,
        requires
            kinds@.len() == texts.len(),
            forall|i: int, w: World, s: Scope| 0 <= i < texts.len() ==> #[trigger] worth(w, kinds@[i], s, Value::Str(texts[i])),
        ensures
            forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, of_kind(got(held(q), views(path@)), texts))]
                q.row == s.row ==> true_when(w, r, s, of_kind(got(held(q), views(path@)), texts)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn member_kind(&self, path: &[String], kinds: Vec<Term>, at: ByteSpan) -> Predicate {
        let value = self.member_get(path, path.len(), at);
        proof_decl! { let ghost value_term = value; }
        let made = plain_call_of_one("type_of", value);
        proof_decl! { let ghost made_call = made; }
        let kind = term(&self.s, made, at);
        proof_decl! { let ghost kind_term = kind; let ghost names = kinds@; }
        let test = crate::index::test(kind, Op::Eq(None), kinds);
        proof_decl! { let ghost tested = test; }
        let r = put(&self.s, test, at);
        proof! {
            let keys = views(path@);
            assert(keys.take(path@.len() as int) =~= keys);
            assert forall|w: World, s: Scope, q: Asked|
                #![trigger true_when(w, r, s, of_kind(got(held(q), keys), texts))]
                q.row == s.row implies true_when(w, r, s, of_kind(got(held(q), keys), texts)) by {
                let v = got(held(q), keys);
                assert(worth(w, value_term, s, got(held(q), keys.take(path@.len() as int))));
                lemma_type_term(w, made_call, value_term, s, v);
                lemma_made_worth(w, kind_term, made_call, s, type_said(v));
                assert forall|i: int| 0 <= i < names.len() implies worth(w, #[trigger] names[i], s, Value::Str(texts[i])) by {}
                assert forall|p: means::Predicate| #[trigger] says_predicate(r.formal(), p)
                    implies crate::told::tests(p, kind_term, Op::Eq(None), names) by {
                    assert(says_predicate(tested.formal(), p));
                }
                lemma_kind_test(w, r, kind_term, names, texts, s, v);
            }
        }
        r
    }
}

/// The columns under the prefix, each with its name without it, where every one is a name
/// that a member of the whole object can have and a field that can be set.
#[verus_spec(r =>
    ensures
        r matches Some(members) ==> {
            &&& forall|k: int| 0 <= k < members@.len() ==> {
                &&& plain_under(prefix@, (#[trigger] members@[k]).0@)
                &&& read_as(prefix@, members@[k].0@, members@[k].1@)
                &&& can_set(cols.layout(), members@[k].0@)
            }
            &&& forall|c: int| 0 <= c < columns@.len() && under(prefix@, (#[trigger] columns@[c])@)
                ==> exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == columns@[c]@
        },
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn members_of(
    columns: &[String],
    prefix: &str,
    cols: &Columns,
) -> Option<Vec<(String, Vec<Vec<String>>)>> {
    let mut members: Vec<(String, Vec<Vec<String>>)> = Vec::new();
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= columns@.len(),
            forall|k: int| 0 <= k < members@.len() ==> {
                &&& plain_under(prefix@, (#[trigger] members@[k]).0@)
                &&& read_as(prefix@, members@[k].0@, members@[k].1@)
                &&& can_set(cols.layout(), members@[k].0@)
            },
            forall|c: int| 0 <= c < next && under(prefix@, (#[trigger] columns@[c])@)
                ==> exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == columns@[c]@,
        decreases columns@.len() - next,
    ))]
    while next < columns.len() {
        let column = columns[next].as_str();
        // A column of an array's objects is the module's own, and the old code's.
        if column.unicode_len() > 0 && column.get_char(0) == '$' {
            return None;
        }
        proof_decl! { let ghost was = members@; }
        if let Some(rest) = rest_of(column, prefix) {
            if !settable(cols, column) || (column.unicode_len() > 0 && column.get_char(0) == '@') {
                return None;
            }
            let rest = rest?;
            let parts = split_at_dots(rest.as_str());
            // More parts than this and the old code reads nothing.
            if parts.len() > KEYS {
                return None;
            }
            let paths = cuts_of(parts.as_slice());
            proof! { assert(split_of(prefix@, column@, views(parts@))); }
            members.push((column.to_owned(), paths));
        }
        proof! {
            assert forall|c: int| 0 <= c < next + 1 && under(prefix@, (#[trigger] columns@[c])@)
                implies exists|k: int| 0 <= k < members@.len() && (#[trigger] members@[k]).0@ == columns@[c]@ by {
                if c < next {
                    let k = choose|k: int| 0 <= k < was.len() && (#[trigger] was[k]).0@ == columns@[c]@;
                    assert(members@[k] == was[k]);
                } else {
                    assert(members@[was.len() as int].0@ == columns@[c]@);
                }
            }
        }
        next += 1;
    }
    Some(members)
}

/// What a column that starts with the prefix has behind it; `Some(None)` where that is no
/// name that a member of the whole object can have.
#[expect(
    clippy::option_option,
    reason = "not under the prefix, under it with no name read, or the name"
)]
#[verus_spec(r =>
    ensures
        r is None ==> !under(prefix@, column@),
        r matches Some(Some(rest)) ==> {
            &&& under(prefix@, column@)
            &&& rest@ == column@.skip(prefix@.len() as int)
            &&& rest@.len() > 0
            &&& no_bracket(rest@)
        },
)]
fn rest_of(column: &str, prefix: &str) -> Option<Option<String>> {
    let (n, m) = (prefix.unicode_len(), column.unicode_len());
    if n > m {
        return None;
    }
    let mut same = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == prefix@.len(),
            m == column@.len(),
            n <= m,
            same <= n,
            forall|i: int| 0 <= i < same ==> column@[i] == prefix@[i],
        decreases n - same,
    ))]
    while same < n {
        if column.get_char(same) != prefix.get_char(same) {
            proof! { assert(column@.take(n as int)[same as int] != prefix@[same as int]); }
            return None;
        }
        same += 1;
    }
    proof! { assert(column@.take(n as int) =~= prefix@); }
    let mut rest = String::new();
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= i <= m,
            m == column@.len(),
            rest@ == column@.subrange(n as int, i as int),
            no_bracket(rest@),
        decreases m - i,
    ))]
    while i < m {
        let c = column.get_char(i);
        if c == '[' || c == ']' {
            return Some(None);
        }
        rest.push(c);
        proof! {
            assert(column@.subrange(n as int, i + 1) =~= column@.subrange(n as int, i as int).push(c));
        }
        i += 1;
    }
    proof! { assert(rest@ =~= column@.skip(n as int)); }
    if rest.as_str().unicode_len() == 0 {
        return Some(None);
    }
    Some(Some(rest))
}
