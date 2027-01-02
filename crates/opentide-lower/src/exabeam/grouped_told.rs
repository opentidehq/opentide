//! What the parts of a group give, and what `told::groups` says of its node, in the
//! terms of `results`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Function, Selected};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{self as formal, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, column, lemma_one_is_settled, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::{Column, lemma_raw, raw};
#[cfg(verus_keep_ghost)]
use super::given::sorts;
#[cfg(verus_keep_ghost)]
use super::grouped_keys::{group_names, is_any_agg, is_any_made, lemma_any_read, shown_places};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, lower, open_name, value_of};
#[cfg(verus_keep_ghost)]
use super::results::{self, picks_second};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Aggregate, Term, Unknown};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_group_says, pairs_say, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, each, each_pair, lemma_absent, lemma_there, open_json, pair, put_in,
    says_function, says_plan, says_term, term_opens, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::fields::{lemma_any_value, lemma_open_option, lemma_open_term_taken};
#[cfg(verus_keep_ghost)]
use crate::told::many::{is_call, lemma_call_gives, lemma_is_call};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, second, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;

verus! {

// ---- What a term of a key gives
/// The lower case of the text of one value.
pub open spec fn lowered_one(v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(unicode_lower(s, false)),
        None => Value::Missing,
    }
}

/// The lower case of a value: of each of a list's, in one list.
pub open spec fn lowered(v: Value) -> Value {
    match one(v) {
        Value::List(items) => Value::List(
            present(items.map_values(|x: Value| listed(lowered_one(x))).flatten()),
        ),
        x => lowered_one(x),
    }
}

/// Whether the rows are grouped by a field's text in lower case.
pub open spec fn folds(e: opentide_semantics::env::Env, of: Named) -> bool {
    (of.holds is Text || of.holds is Unknown || of.holds is List) && picks_second(e, "group_case"@)
}

/// What the term of a key gives on a row.
pub open spec fn key_term(e: opentide_semantics::env::Env, of: Named, row: Record) -> Value {
    if folds(e, of) {
        lowered(raw(e, of, row))
    } else {
        raw(e, of, row)
    }
}

/// The key's term gives what `results` groups a row by.
pub proof fn lemma_key_term(q: Asked, of: Named)
    ensures
        one(key_term(q.env, of, q.row)) == results::grouping(q, of),
        one(raw(q.env, of, q.row)) == value_of(q, of),
{
    let own = raw(q.env, of, q.row);
    let v = value_of(q, of);
    lemma_raw(q, of);
    if folds(q.env, of) {
        lemma_one_is_settled(own);
        assert(one(v) == v);
        let f = |v: Value|
            match as_text(v) {
                Some(s) => Value::Str(unicode_lower(s, false)),
                None => Value::Missing,
            };
        assert(results::grouping(q, of) =~= results::of_each(v, f));
        if let Value::List(items) = v {
            assert(items.map_values(|x: Value| listed(lowered_one(x))) =~= items.map_values(
                |x: Value| listed(f(x)),
            ));
        }
    } else {
        lemma_one_is_settled(own);
    }
}

/// A call of `lower` that reads each value of a list gives their lower case.
pub(super) proof fn lemma_lowered_gives(w: World, xs: Seq<means::Term>, at: Scope, v: Value)
    requires
        xs.len() == 1,
        gives(w, xs[0], at, v),
    ensures
        gives(
            w,
            means::Term::Call(
                means::Function::Lower { case: means::Choice::Set(Case::Simple) },
                xs,
                true,
            ),
            at,
            lowered(v),
        ),
{
    let f = means::Function::Lower { case: means::Choice::Set(Case::Simple) };
    assert forall|inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>| #[trigger]
        opentide_semantics::function::call(w.env, f, seq![v], true, inner) == Ok::<
            Value,
            opentide_semantics::env::Stop,
        >(lowered(v)) by {
        lemma_lower_call(w.env, v, inner);
    }
    assert forall|i: int| 0 <= i < xs.len() implies gives(w, #[trigger] xs[i], at, seq![v][i]) by {}
    lemma_call_gives(w, f, xs, true, at, seq![v], lowered(v));
}

/// What the function `lower` answers, reading each value of a list.
pub(super) proof fn lemma_lower_call(
    e: opentide_semantics::env::Env,
    v: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    ensures
        opentide_semantics::function::call(
            e,
            means::Function::Lower { case: means::Choice::Set(Case::Simple) },
            seq![v],
            true,
            inner,
        ) == Ok::<Value, opentide_semantics::env::Stop>(lowered(v)),
{
    reveal(opentide_semantics::function::call);
    let f = means::Function::Lower { case: means::Choice::Set(Case::Simple) };
    let args = seq![v].map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert(args[0] == one(v));
    lemma_one_is_settled(v);
    if one(v) is Missing {
        assert(opentide_semantics::function::some_missing(args));
    } else {
        assert(!opentide_semantics::function::some_missing(args));
        if let Value::List(items) = one(v) {
            assert(opentide_semantics::function::some_list(args, 0));
            assert(!opentide_semantics::function::some_list(args, 1));
            let each_one = |i: int|
                if one(items[i]) is Missing || one(items[i]) is List {
                    Ok(Value::Missing)
                } else {
                    opentide_semantics::function::function(
                        e,
                        f,
                        args.update(0, one(items[i])),
                        inner,
                    )
                };
            let found = items.map_values(|x: Value| lowered_one(x));
            assert forall|i: int| 0 <= i < items.len() implies #[trigger] each_one(i) == Ok::<
                Value,
                opentide_semantics::env::Stop,
            >(found[i]) by {
                lemma_one_is_settled(items[i]);
                if !(one(items[i]) is Missing || one(items[i]) is List) {
                    lemma_lower_one(e, items[i], args.update(0, one(items[i])), inner);
                }
            }
            crate::told::lemma_each(items.len(), each_one);
            let all = opentide_semantics::env::each(items.len(), each_one);
            assert(all->Ok_0 =~= found);
            assert(found.map_values(|v: Value| listed(v)) =~= items.map_values(
                |x: Value| listed(lowered_one(x)),
            ));
        } else {
            assert(!opentide_semantics::function::some_list(args, 0));
            lemma_lower_one(e, v, args, inner);
        }
    }
}

/// What it answers for one value that is there.
pub(super) proof fn lemma_lower_one(
    e: opentide_semantics::env::Env,
    v: Value,
    args: Seq<Value>,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        !(one(v) is Missing),
        !(one(v) is List),
        args.len() == 1,
        args[0] == one(v),
    ensures
        opentide_semantics::function::function(
            e,
            means::Function::Lower { case: means::Choice::Set(Case::Simple) },
            args,
            inner,
        ) == Ok::<Value, opentide_semantics::env::Stop>(lowered_one(v)),
{
    reveal(opentide_semantics::function::function);
    lemma_one_is_settled(v);
    assert(as_text(one(v)) == as_text(v));
}

/// `lower` with the case and the lists written is read as that call.
pub proof fn lemma_lower_term(parts: Seq<formal::Json>, of: Seq<Term>, x: means::Term)
    requires
        parts.len() == 3,
        parts[0] == call_json("lower"@, each(of)),
        put_in(parts[0], "case"@, formal::Json::Str("simple"@), parts[1]),
        put_in(parts[1], "lists"@, formal::Json::Str("each"@), parts[2]),
        says_term(parts[2], x),
    ensures
        x matches means::Term::Call(f, xs, l) && l && f == (means::Function::Lower {
            case: means::Choice::Set(Case::Simple),
        }) && terms_say(each(of), xs),
{
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("case");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    let all = parts[0]->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    let j = parts[2];
    assert(is_call(j, "lower"@, of, true));
    lemma_is_call(j, "lower"@, of, true, x);
    let f = x->Call_0;
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::lower_form);
    Case::Simple.lemma_reads();
}

// ---- Aggregates
/// Whether this is the aggregate of a function, which reads this column where it
/// reads one.
pub open spec fn is_aggregate(of: Agg, function: Function, field: Option<Named>) -> bool {
    match field {
        None => of is Rows,
        Some(field) => {
            &&& match function {
                Function::Count => of is Count,
                Function::Min => of is Min,
                Function::Max => of is Max,
                Function::Sum => of is Sum,
                Function::Avg => of is Avg,
            }
            &&& forall|w: World, at: Scope|
                admits(w.module, w.env) ==> #[trigger] worth(
                    w,
                    of.reads()->0,
                    at,
                    raw(w.env, field, at.row),
                )
        },
    }
}

// ---- The node
/// What a list is as a key: each of its elements, or one value.
pub open spec fn list_taken(e: opentide_semantics::env::Env, keys: Seq<Named>) -> ListKey {
    if results::has_list(keys) && !picks_second(e, "group_lists"@) {
        ListKey::Each
    } else {
        ListKey::Whole
    }
}

/// What a row does that lacks a key: of a `DISTINCT` (`once`), nobody says.
pub open spec fn missing_taken(e: opentide_semantics::env::Env, once: bool) -> MissingKey {
    if once && picks_second(e, "distinct_missing"@) {
        MissingKey::Drop
    } else {
        MissingKey::Same
    }
}

/// Whether no rows give a row, where there are no keys.
pub open spec fn empty_taken(e: opentide_semantics::env::Env) -> OnEmpty {
    if picks_second(e, "empty_aggregate"@) {
        OnEmpty::None
    } else {
        OnEmpty::Row
    }
}

/// Whether a plan groups the plan written as `input` by these columns, with these
/// aggregates, and picks a value under the name of each key that it shows one of.
pub open spec fn is_group_of(
    p: means::Plan,
    input: formal::Json,
    once: bool,
    keys: Seq<Named>,
    aggs: Seq<formal::Json>,
) -> bool {
    p matches means::Plan::Group {
        input: of,
        names,
        keys: by,
        aggs: made,
        max_groups,
        past,
        on_empty,
    } && {
        &&& says_plan(input, *of)
        &&& names == group_names(keys)
        &&& by.terms.len() == keys.len()
        &&& max_groups is None
        &&& forall|w: World, s: Scope, j: int|
            admits(w.module, w.env) && 0 <= j < keys.len() ==> #[trigger] gives(
                w,
                by.terms[j],
                s,
                key_term(w.env, keys[j], s.row),
            )
        &&& forall|e: opentide_semantics::env::Env| #[trigger]
            taken(e, by.list) == list_taken(e, keys)
        &&& keys.len() > 0 ==> (by.missing matches Some(missing) && forall|
            e: opentide_semantics::env::Env,
        | #[trigger]
            taken(e, missing) == missing_taken(e, once))
        &&& keys.len() == 0 ==> by.missing is None && (on_empty matches Some(empty) && forall|
            e: opentide_semantics::env::Env,
        | #[trigger]
            taken(e, empty) == empty_taken(e))
        &&& made.len() == aggs.len() + shown_places(keys).len()
        &&& forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] made[k])
        &&& forall|m: int|
            0 <= m < shown_places(keys).len() ==> is_any_agg(
                keys[#[trigger] shown_places(keys)[m]],
                made[aggs.len() + m],
            )
    }
}

/// A `group` with keys is read as it was made.
pub proof fn lemma_read_keyed(
    node: formal::Json,
    input: formal::Json,
    by: Seq<(String, Term)>,
    missing: formal::Json,
    list: formal::Json,
    aggs: Seq<formal::Json>,
    p: means::Plan,
)
    requires
        by.len() > 0,
        says_plan(node, p),
        is_node(
            node,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, each_pair(by)),
                ("missing_key"@, missing),
                ("list_key"@, list),
                ("aggs"@, formal::Json::List(aggs)),
            ],
        ),
    ensures
        p matches means::Plan::Group {
            input: of,
            names,
            keys,
            aggs: made,
            max_groups,
            past,
            on_empty,
        } && {
            &&& says_plan(input, *of)
            &&& names.len() == by.len()
            &&& keys.terms.len() == by.len()
            &&& names =~= by.map_values(|one: (String, Term)| one.0@)
            &&& forall|j: int|
                0 <= j < by.len() ==> says_term(by[j].1.formal(), #[trigger] keys.terms[j])
            &&& max_groups is None
            &&& (keys.missing matches Some(c) && form::option::<MissingKey>(missing) == Some(c))
            &&& form::option::<ListKey>(list) == Some(keys.list)
            &&& made.len() == aggs.len()
            &&& forall|k: int| 0 <= k < made.len() ==> says_aggregate(aggs[k], #[trigger] made[k])
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    reveal_strlit("on_empty");
    let members = seq![
        ("input"@, input),
        ("keys"@, each_pair(by)),
        ("missing_key"@, missing),
        ("list_key"@, list),
        ("aggs"@, formal::Json::List(aggs)),
    ];
    let of = seq![
        ("node"@, formal::Json::Str("group"@)),
        ("input"@, input),
        ("keys"@, each_pair(by)),
        ("missing_key"@, missing),
        ("list_key"@, list),
        ("aggs"@, formal::Json::List(aggs)),
    ];
    assert(seq![("node"@, formal::Json::Str("group"@))] + members =~= of);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    lemma_there(of, 3);
    lemma_there(of, 4);
    lemma_there(of, 5);
    assert(get(node, "node"@) == member(of, "node"@));
    assert(get(node, "input"@) == member(of, "input"@));
    assert(get(node, "keys"@) == member(of, "keys"@));
    assert(get(node, "missing_key"@) == member(of, "missing_key"@));
    assert(get(node, "list_key"@) == member(of, "list_key"@));
    assert(get(node, "aggs"@) == member(of, "aggs"@));
    assert(get(node, "max_groups"@) == member(of, "max_groups"@));
    lemma_group_says(node, p);
    if let means::Plan::Group { names, keys, .. } = p {
        lemma_read_pairs(by, names, keys.terms);
    }
}

/// A `group` with no keys is read as it was made.
pub proof fn lemma_read_all(
    node: formal::Json,
    input: formal::Json,
    by: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    empty: formal::Json,
    p: means::Plan,
)
    requires
        by.len() == 0,
        says_plan(node, p),
        is_node(
            node,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, each_pair(by)),
                ("aggs"@, formal::Json::List(aggs)),
                ("on_empty"@, empty),
            ],
        ),
    ensures
        p matches means::Plan::Group {
            input: of,
            names,
            keys,
            aggs: made,
            max_groups,
            past,
            on_empty,
        } && {
            &&& says_plan(input, *of)
            &&& names.len() == 0
            &&& keys.terms.len() == 0
            &&& max_groups is None
            &&& keys.missing is None
            &&& keys.list == means::Choice::Set(ListKey::Whole)
            &&& (on_empty matches Some(c) && form::option::<OnEmpty>(empty) == Some(c))
            &&& made.len() == aggs.len()
            &&& forall|k: int| 0 <= k < made.len() ==> says_aggregate(aggs[k], #[trigger] made[k])
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    let members = seq![
        ("input"@, input),
        ("keys"@, each_pair(by)),
        ("aggs"@, formal::Json::List(aggs)),
        ("on_empty"@, empty),
    ];
    let of = seq![
        ("node"@, formal::Json::Str("group"@)),
        ("input"@, input),
        ("keys"@, each_pair(by)),
        ("aggs"@, formal::Json::List(aggs)),
        ("on_empty"@, empty),
    ];
    assert(seq![("node"@, formal::Json::Str("group"@))] + members =~= of);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    lemma_there(of, 3);
    lemma_there(of, 4);
    assert(get(node, "node"@) == member(of, "node"@));
    assert(get(node, "input"@) == member(of, "input"@));
    assert(get(node, "keys"@) == member(of, "keys"@));
    assert(get(node, "aggs"@) == member(of, "aggs"@));
    assert(get(node, "on_empty"@) == member(of, "on_empty"@));
    assert(get(node, "missing_key"@) == member(of, "missing_key"@));
    assert(get(node, "list_key"@) == member(of, "list_key"@));
    assert(get(node, "max_groups"@) == member(of, "max_groups"@));
    lemma_group_says(node, p);
    if let means::Plan::Group { names, keys, .. } = p {
        lemma_read_pairs(by, names, keys.terms);
    }
}

/// Names with terms are read as their names and what reads each term.
pub(super) proof fn lemma_read_pairs(
    by: Seq<(String, Term)>,
    names: Seq<Seq<char>>,
    terms: Seq<means::Term>,
)
    requires
        names.len() == terms.len(),
        pairs_say(each_pair(by), names.zip_with(terms)),
    ensures
        terms.len() == by.len(),
        names =~= by.map_values(|one: (String, Term)| one.0@),
        forall|j: int| 0 <= j < by.len() ==> says_term(by[j].1.formal(), #[trigger] terms[j]),
{
    let all = each_pair(by)->List_0;
    assert(all.len() == names.zip_with(terms).len());
    assert(all.len() == by.len());
    let written = by.map_values(|one: (String, Term)| one.0@);
    assert forall|j: int| 0 <= j < by.len() implies #[trigger] names[j] == written[j] && says_term(
        by[j].1.formal(),
        terms[j],
    ) by {
        assert(all[j] == pair(by[j]));
        assert(names.zip_with(terms)[j] == (names[j], terms[j]));
        let two = all[j]->List_0;
        assert(two[0] == formal::Json::Str(by[j].0@));
        assert(two[1] == by[j].1.formal());
    }
    assert forall|j: int| 0 <= j < by.len() implies says_term(
        by[j].1.formal(),
        #[trigger] terms[j],
    ) by {
        assert(names[j] == written[j]);
    }
}

// ---- The keys
/// Whether no two of some columns have one name, in any case.
pub open spec fn apart(of: Seq<Named>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < of.len() ==> lower((#[trigger] of[a]).name) != lower((#[trigger] of[b]).name)
}

/// Whether each column of a `SELECT` reads a field or what an extraction named.
pub open spec fn reads_fields(columns: Seq<Selected>) -> bool {
    forall|i: int|
        0 <= i < columns.len() ==> (#[trigger] columns[i]).shows is Field || !(
        columns[i].shows is Star) && columns[i].alias is Some
}

/// What one more field adds to those each once.
pub proof fn lemma_one_more(of: Seq<Named>, i: int)
    requires
        0 <= i,
    ensures
        i < of.len() ==> results::each_once(of.take(i + 1)) == if results::is_among(
            results::each_once(of.take(i)),
            of[i],
        ) {
            results::each_once(of.take(i))
        } else {
            results::each_once(of.take(i)).push(of[i])
        },
{
    if i < of.len() {
        assert(of.take(i + 1).drop_last() =~= of.take(i));
    }
}

/// A column of a name that no key has is one key more.
pub proof fn lemma_new_key(keys: Seq<Column>, one: Column)
    requires
        apart(sorts(keys)),
        forall|j: int|
            0 <= j < keys.len() ==> lower((#[trigger] keys[j]).name@) != lower(one.name@),
    ensures
        apart(sorts(keys.push(one))),
        sorts(keys.push(one)) == sorts(keys).push(one.means()),
        !results::is_among(sorts(keys), one.means()),
{
    let (before, after) = (sorts(keys), sorts(keys.push(one)));
    assert(after =~= before.push(one.means()));
    assert forall|a: int, b: int| 0 <= a < b < after.len() implies lower((#[trigger] after[a]).name)
        != lower((#[trigger] after[b]).name) by {
        assert(after[a] == before[a]);
        assert(before[a] == keys[a].means());
        if b < keys.len() {
            assert(after[b] == before[b]);
        }
    }
    if results::is_among(before, one.means()) {
        let j = choose|j: int|
            0 <= j < before.len() && lower((#[trigger] before[j]).name) == lower(one.means().name);
        assert(before[j] == keys[j].means());
    }
}

/// One of a name that a key has is that key.
pub proof fn lemma_known_key(keys: Seq<Column>, one: Column)
    requires
        exists|j: int| 0 <= j < keys.len() && lower((#[trigger] keys[j]).name@) == lower(one.name@),
    ensures
        results::is_among(sorts(keys), one.means()),
{
    let j = choose|j: int|
        0 <= j < keys.len() && lower((#[trigger] keys[j]).name@) == lower(one.name@);
    assert(sorts(keys)[j] == keys[j].means());
}

/// Whether a column of a group's rows reads this of them: the key of its name.
pub open spec fn read_of_group(keys: Seq<Named>, from: Named, of: Named) -> bool {
    exists|j: int|
        0 <= j < keys.len() && lower((#[trigger] keys[j]).name) == lower(from.name) && of == (
        Named { name: keys[j].name, holds: from.holds, unsaid: None, other: None })
}

/// Where a key has the name of a column, the column is read from it.
pub proof fn lemma_found_key(keys: Seq<Column>, from: Column, found: Option<usize>)
    requires
        match found {
            Some(i) => i < keys.len() && lower(keys[i as int].name@) == lower(from.name@),
            None => forall|j: int|
                0 <= j < keys.len() ==> lower((#[trigger] keys[j]).name@) != lower(from.name@),
        },
    ensures
        match found {
            Some(i) => results::is_among(sorts(keys), from.means()) && (read_of_group(
                sorts(keys),
                from.means(),
                Named { name: keys[i as int].name@, holds: from.holds, unsaid: None, other: None },
            )),
            None => !results::is_among(sorts(keys), from.means()),
        },
{
    let all = sorts(keys);
    match found {
        Some(i) => {
            assert(all[i as int] == keys[i as int].means());
        },
        None => {
            if results::is_among(all, from.means()) {
                let j = choose|j: int|
                    0 <= j < all.len() && lower((#[trigger] all[j]).name) == lower(
                        from.means().name,
                    );
                assert(all[j] == keys[j].means());
            }
        },
    }
}

// ---- The terms
/// A key whose case nobody says is worth, of the two, what `results` groups by.
pub proof fn lemma_cased_key(
    key: Column,
    why: Unknown,
    read: Term,
    given: Seq<Term>,
    parts: Seq<formal::Json>,
    lowered: Term,
    r: Term,
)
    requires
        key.holds is Text || key.holds is Unknown || key.holds is List,
        why.name() == open_name("group_case"@),
        forall|w: World, s: Scope|
            admits(w.module, w.env) ==> #[trigger] worth(
                w,
                read,
                s,
                raw(w.env, key.means(), s.row),
            ),
        given.len() == 1,
        forall|w: World, s: Scope|
            admits(w.module, w.env) ==> #[trigger] worth(
                w,
                given[0],
                s,
                raw(w.env, key.means(), s.row),
            ),
        parts.len() == 3,
        parts[0] == call_json("lower"@, each(given)),
        put_in(parts[0], "case"@, formal::Json::Str("simple"@), parts[1]),
        put_in(parts[1], "lists"@, formal::Json::Str("each"@), parts[2]),
        parts[2] == lowered.formal(),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                read.formal(),
                lowered.formal(),
            )),
    ensures
        forall|w: World, s: Scope|
            admits(w.module, w.env) ==> #[trigger] worth(
                w,
                r,
                s,
                key_term(w.env, key.means(), s.row),
            ),
{
    assert forall|w: World, s: Scope| admits(w.module, w.env) implies #[trigger] worth(
        w,
        r,
        s,
        key_term(w.env, key.means(), s.row),
    ) by {
        let own = raw(w.env, key.means(), s.row);
        let v = key_term(w.env, key.means(), s.row);
        assert(worth(w, read, s, own));
        assert(worth(w, given[0], s, own));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            s,
            v,
        ) by {
            let open = x->Open_0;
            let of = open.candidates->0;
            if second(w.env, open.id) {
                lemma_lower_term(parts, given, of[1]);
                let xs = of[1]->Call_1;
                assert(each(given)->List_0[0] == given[0].formal());
                assert(says_term(given[0].formal(), xs[0]));
                lemma_lowered_gives(w, xs, s, own);
            } else {
                assert(says_term(read.formal(), of[0]));
            }
            lemma_open_term_taken(w, open, s, v);
        }
    }
}

// ---- The node as made
/// The `group` that the lowering writes groups by its keys, with its aggregates: the
/// first `n` are those of its functions, the others pick the values that it shows of
/// its keys.
pub proof fn lemma_group_made(
    node: formal::Json,
    input: formal::Json,
    once: bool,
    keys: Seq<Column>,
    by: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    n: int,
    options: (formal::Json, formal::Json),
    on_empty: formal::Json,
    empty_why: Unknown,
    missing_why: Option<Unknown>,
    list_why: Option<Unknown>,
    p: means::Plan,
)
    requires
        says_plan(node, p),
        by.len() == keys.len(),
        forall|j: int| 0 <= j < keys.len() ==> (#[trigger] by[j]).0@ == group_names(sorts(keys))[j],
        forall|w: World, s: Scope, j: int|
            admits(w.module, w.env) && 0 <= j < keys.len() ==> #[trigger] worth(
                w,
                by[j].1,
                s,
                key_term(w.env, keys[j].means(), s.row),
            ),
        0 <= n,
        aggs.len() == n + shown_places(sorts(keys)).len(),
        forall|m: int|
            0 <= m < shown_places(sorts(keys)).len() ==> is_any_made(
                sorts(keys)[#[trigger] shown_places(sorts(keys))[m]],
                aggs[n + m].formal(),
            ),
        empty_why.name() == open_name("empty_aggregate"@),
        on_empty == open_json(
            empty_why,
            formal::Json::List(seq![OnEmpty::Row.formal(), OnEmpty::None.formal()]),
        ),
        by.len() > 0 ==> {
            &&& if once {
                missing_why matches Some(why) && why.name() == open_name("distinct_missing"@)
                    && options.0 == open_json(
                    why,
                    formal::Json::List(seq![MissingKey::Same.formal(), MissingKey::Drop.formal()]),
                )
            } else {
                options.0 == MissingKey::Same.formal()
            }
            &&& if results::has_list(sorts(keys)) {
                list_why matches Some(why) && why.name() == open_name("group_lists"@) && options.1
                    == open_json(
                    why,
                    formal::Json::List(seq![ListKey::Each.formal(), ListKey::Whole.formal()]),
                )
            } else {
                options.1 == ListKey::Whole.formal()
            }
        },
        is_node(
            node,
            "group"@,
            seq![("input"@, input), ("keys"@, each_pair(by))] + (if by.len() == 0 {
                Seq::<(Seq<char>, formal::Json)>::empty()
            } else {
                seq![("missing_key"@, options.0), ("list_key"@, options.1)]
            }) + seq![("aggs"@, each(aggs))] + if by.len() == 0 {
                seq![("on_empty"@, on_empty)]
            } else {
                Seq::empty()
            },
        ),
    ensures
        is_group_of(
            p,
            input,
            once,
            sorts(keys),
            aggs.take(n).map_values(|one: Aggregate| one.formal()),
        ),
{
    let all = aggs.map_values(|one: Aggregate| one.formal());
    assert(each(aggs) == formal::Json::List(all));
    let members = seq![("input"@, input), ("keys"@, each_pair(by))] + (if by.len() == 0 {
        Seq::<(Seq<char>, formal::Json)>::empty()
    } else {
        seq![("missing_key"@, options.0), ("list_key"@, options.1)]
    }) + seq![("aggs"@, each(aggs))] + if by.len() == 0 {
        seq![("on_empty"@, on_empty)]
    } else {
        Seq::empty()
    };
    if by.len() == 0 {
        assert(members =~= seq![
            ("input"@, input),
            ("keys"@, each_pair(by)),
            ("aggs"@, formal::Json::List(all)),
            ("on_empty"@, on_empty),
        ]);
        lemma_read_all(node, input, by, all, on_empty, p);
    } else {
        assert(members =~= seq![
            ("input"@, input),
            ("keys"@, each_pair(by)),
            ("missing_key"@, options.0),
            ("list_key"@, options.1),
            ("aggs"@, formal::Json::List(all)),
        ]);
        lemma_read_keyed(node, input, by, options.0, options.1, all, p);
    }
    if let means::Plan::Group {
        input: of,
        names,
        keys: read,
        aggs: made,
        max_groups,
        past,
        on_empty: empty,
    } = p {
        assert(names =~= group_names(sorts(keys))) by {
            assert forall|j: int| 0 <= j < keys.len() implies #[trigger] names[j] == group_names(
                sorts(keys),
            )[j] by {
                assert(by[j].0@ == group_names(sorts(keys))[j]);
            }
        }
        assert forall|w: World, s: Scope, j: int|
            admits(w.module, w.env) && 0 <= j < keys.len() implies #[trigger] gives(
            w,
            read.terms[j],
            s,
            key_term(w.env, sorts(keys)[j], s.row),
        ) by {
            assert(sorts(keys)[j] == keys[j].means());
            assert(says_term(by[j].1.formal(), read.terms[j]));
            assert(worth(w, by[j].1, s, key_term(w.env, keys[j].means(), s.row)));
        }
        if by.len() == 0 {
            empty_why_taken(empty_why, empty->0);
            assert(!results::has_list(sorts(keys)));
            assert forall|e: opentide_semantics::env::Env| #[trigger]
                taken(e, read.list) == list_taken(e, sorts(keys)) by {}
        } else {
            MissingKey::Same.lemma_reads();
            MissingKey::Drop.lemma_reads();
            if once {
                let why = missing_why->0;
                lemma_open_option(why, MissingKey::Same, MissingKey::Drop, read.missing->0);
            }
            assert forall|e: opentide_semantics::env::Env| #[trigger]
                taken(e, read.missing->0) == missing_taken(e, once) by {}
            assert forall|e: opentide_semantics::env::Env| #[trigger]
                taken(e, read.list) == list_taken(e, sorts(keys)) by {
                ListKey::Whole.lemma_reads();
                if results::has_list(sorts(keys)) {
                    let why = list_why->0;
                    lemma_open_option(why, ListKey::Each, ListKey::Whole, read.list);
                }
            }
        }
        let counted = aggs.take(n).map_values(|one: Aggregate| one.formal());
        assert forall|k: int| 0 <= k < counted.len() implies says_aggregate(
            counted[k],
            #[trigger] made[k],
        ) by {
            assert(says_aggregate(all[k], made[k]));
            assert(counted[k] == all[k]);
        }
        assert forall|m: int| 0 <= m < shown_places(sorts(keys)).len() implies is_any_agg(
            sorts(keys)[#[trigger] shown_places(sorts(keys))[m]],
            made[counted.len() + m],
        ) by {
            assert(says_aggregate(all[n + m], made[n + m]));
            assert(all[n + m] == aggs[n + m].formal());
            lemma_any_read(sorts(keys)[shown_places(sorts(keys))[m]], all[n + m], made[n + m]);
        }
    }
}

/// What the open value of an aggregation of no rows gives.
pub(super) proof fn empty_why_taken(why: Unknown, c: means::Choice<OnEmpty>)
    requires
        why.name() == open_name("empty_aggregate"@),
        form::option::<OnEmpty>(
            open_json(why, formal::Json::List(seq![OnEmpty::Row.formal(), OnEmpty::None.formal()])),
        ) == Some(c),
    ensures
        forall|e: opentide_semantics::env::Env| #[trigger] taken(e, c) == empty_taken(e),
{
    OnEmpty::Row.lemma_reads();
    OnEmpty::None.lemma_reads();
    lemma_open_option(why, OnEmpty::Row, OnEmpty::None, c);
}

} // verus!
