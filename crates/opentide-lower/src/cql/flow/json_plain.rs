//! `parseJson()` with `handleNull=discard`, where every column that the query reads later
//! under the prefix is a name that a member of the object can have itself: a `map` that
//! puts the object in a column of the module's own, a filter that may drop what is not
//! JSON, a `map` that sets each of those columns from `get` of the object, and a `map`
//! that takes the module's column away.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::{number as json_number, read_json};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, entries, json_text, parses, shown, value_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, digit, int_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, one, over, place, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says as says_predicate, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{child, second, true_when};

#[cfg(verus_keep_ghost)]
use super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field, open_name, read};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::named::on_named;
#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{
    as_is_or_none, but_open, each_zero_or_one, huge, json_event, json_gives, json_leaves, json_put,
    json_written, leaves_written, left_open, member_path, member_runs, named_twice, nameless,
    null_unsaid, one_leaf_left, outside_or_none, said_number, said_value, uncounted_null, under,
    unsaid_leaf, vendors_or_none, whole_text,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::boxes::but_for;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::{genuine, passing, row_of};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{Nulls, assign_all, json_value};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, digits, text_of, there};
#[cfg(verus_keep_ghost)]
use super::super::steps::calls::json_step::{
    kept_object, object_value, opens, parsed_value, reads_object, there_is,
};
#[cfg(verus_keep_ghost)]
use super::chain::{closed, lemma_unchanged};
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_columns_apart, lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::fields::nth;
#[cfg(verus_keep_ghost)]
use super::fills::made_by;
#[cfg(verus_keep_ghost)]
use super::filters::lemma_filtered_fit;
#[cfg(verus_keep_ghost)]
use super::json_nulls::{lemma_found_null, lemma_null_found, null_along};
#[cfg(verus_keep_ghost)]
use super::json_path::{joined, walk};
#[cfg(verus_keep_ghost)]
use super::json_prefixed::{lemma_json_outside, lemma_made_leaf};
#[cfg(verus_keep_ghost)]
use super::json_reads::{
    cuts, dot_joined, got, lemma_cut_listed, lemma_cuts_join, lemma_got_walk, lemma_joined_dots,
    lemma_leaf_at, lemma_member_of_leaf, lemma_path_under, lemma_walk_got, no_dots, off_the_way,
};
#[cfg(verus_keep_ghost)]
use super::json_stage::{
    Held, an_object, lemma_object_put, lemma_own_gone, marked, object, of_the_query, unchanged,
};
#[cfg(verus_keep_ghost)]
use super::json_terms::{bracketed, chosen_of, first_of, lemma_key_found, written_value};
#[cfg(verus_keep_ghost)]
use super::json_top::{
    is_member, lemma_assigned, lemma_flat_all, lemma_get_member, lemma_leaf_named, lemma_of_member,
    marked as has_mark, nests,
};
#[cfg(verus_keep_ghost)]
use super::kv_stage::lemma_filtered_named;
#[cfg(verus_keep_ghost)]
use super::layouts::{lemma_last_name, sets_in, with_all};
#[cfg(verus_keep_ghost)]
use super::maps::{is_behind, last_of, lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::named::allows_alike;
#[cfg(verus_keep_ghost)]
use super::puts::{heeds, lemma_puts, lemma_puts_flows, puts, sets_as as stage_sets_as};
#[cfg(verus_keep_ghost)]
use super::ways::{by_keys, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, alike, asked, behind, changes, each_by, event_of, fit, flows, holds_field,
    worth_there,
};

#[cfg(verus_keep_ghost)]
use super::super::stages::parsed::{element_path, element_runs};
#[cfg(verus_keep_ghost)]
use crate::spl::counted_sums::lemma_rounded_within;
#[cfg(verus_keep_ghost)]
use crate::told::doubles::{
    lemma_doublings, lemma_powers, lemma_scaled, lemma_size_grows, lemma_two_to_above,
    lemma_two_to_add, size_of,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{reads_back, whole_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{doublings, rounded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, nearest, nearest_size};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;

verus! {

// ---- What is read of the object
/// What is read of a value of the parsed object: its text, that of a number with a
/// fraction as JSON writes it, and nothing of an object or an array. `true` and `false`
/// are asked, and a number of a size of 2^63 or more has the answer `long` for its member.
pub(in crate::cql) open spec fn read_value(e: Env, u: Value, long: Value) -> Value {
    if u is Missing || bracketed(u) {
        Value::Missing
    } else if u is Str || u is Int {
        cast(u, Kind::Str, None, Fraction::Cut)
    } else if u is Real {
        if huge(u) {
            long
        } else {
            written_value(u)
        }
    } else if u is Bool {
        said_value(e, u)
    } else {
        Value::Missing
    }
}

/// A value as `excludeEmpty=true` leaves it: none of an empty text.
pub(in crate::cql) open spec fn blanked(u: Value, ex: bool) -> Value {
    if ex && u == Value::Str(Seq::empty()) {
        Value::Missing
    } else {
        u
    }
}

/// What is read along a path of keys of the object: nothing where the path goes through an
/// array or ends at one.
pub(in crate::cql) open spec fn read_along(
    e: Env,
    of: Value,
    keys: Seq<Text>,
    ex: bool,
    long: Value,
) -> Value {
    if off_the_way(of, keys) {
        Value::Missing
    } else {
        read_value(e, blanked(got(of, keys), ex), long)
    }
}

/// The text that `handleNull` gives a `null`.
pub(in crate::cql) open spec fn mark_text(nulls: Nulls) -> Text {
    if nulls is Keep {
        "null"@
    } else {
        Seq::empty()
    }
}

/// What the null cases give along each of some paths; none with `handleNull=discard`.
pub(in crate::cql) open spec fn marks_of(of: Value, paths: Seq<Seq<Text>>, nulls: Nulls) -> Seq<
    Value,
> {
    if nulls is Discard {
        Seq::empty()
    } else {
        Seq::new(paths.len(), |i: int| null_along(of, paths[i], mark_text(nulls), paths.len() == 1))
    }
}

/// What is read along the paths, and after it what the null cases give.
pub(in crate::cql) open spec fn found_of(
    e: Env,
    of: Value,
    paths: Seq<Seq<Text>>,
    ex: bool,
    nulls: Nulls,
    long: Value,
) -> Seq<Value> {
    reads_of(e, of, paths, ex, long) + marks_of(of, paths, nulls)
}

/// What is read along each of some paths.
pub(in crate::cql) open spec fn reads_of(
    e: Env,
    of: Value,
    paths: Seq<Seq<Text>>,
    ex: bool,
    long: Value,
) -> Seq<Value> {
    Seq::new(paths.len(), |i: int| read_along(e, of, paths[i], ex, long))
}

/// What a column under the prefix has behind the stage: what is read of the first cut of
/// its name that reads something, and else what the event had. `parts` are the name,
/// without the prefix, cut at each `.`.
pub(in crate::cql) open spec fn new_value(
    e: Env,
    x: Event,
    from: Text,
    parts: Seq<Text>,
    name: Text,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
) -> Value {
    let read = first_of(
        found_of(
            e,
            object_value(x(from)),
            cuts(parts),
            ex,
            nulls,
            said_number(e, x(from), prefix, name),
        ),
    );
    if read is Missing {
        x(name)
    } else {
        read
    }
}

/// The values of all the columns that are set.
pub(in crate::cql) open spec fn new_values(
    e: Env,
    x: Event,
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
) -> Seq<Value> {
    Seq::new(to.len(), |k: int| new_value(e, x, from, parts[k], to[k].0, ex, nulls, prefix))
}

/// What the `map` does to an event.
pub(in crate::cql) open spec fn set_by(
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
) -> spec_fn(Ground, Event) -> Event {
    |g: Ground, x: Event| with_all(x, to, new_values(g.env, x, from, parts, to, ex, nulls, prefix))
}

/// Whether no character of a text is a `[` or a `]`.
pub(in crate::cql) open spec fn no_bracket(s: Text) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] != '[' && s[k] != ']'
}

/// A column under the prefix whose name, without it, has no `[`.
pub(in crate::cql) open spec fn plain_under(prefix: Text, name: Text) -> bool {
    &&& prefix.len() < name.len()
    &&& name.take(prefix.len() as int) == prefix
    &&& no_bracket(name.skip(prefix.len() as int))
    &&& name[0] != '@'
}

/// The parts of the name of such a column.
pub(in crate::cql) open spec fn split_of(prefix: Text, name: Text, parts: Seq<Text>) -> bool {
    &&& parts.len() > 0
    &&& no_dots(parts)
    &&& dot_joined(parts) == name.skip(prefix.len() as int)
}

/// With `excludeEmpty`, what is written for a leaf is what is read of its blanked value.
proof fn lemma_blank_put(
    e: Env,
    x: Event,
    name: Text,
    leaf: Json,
    ex: bool,
    nulls: Nulls,
    long: Value,
)
    requires
        name.len() > 0,
        name[0] != '@',
        leaf is Int && !fits(leaf->Int_0) ==> parses(leaf),
        one_string(long),
    ensures
        json_put(x, name, leaf, read_value(e, value_of(leaf), long), nulls, ex, false)
            == written_of(e, leaf, ex, nulls, long),
{
    let v = read_value(e, value_of(leaf), long);
    if leaf is List || leaf is Object || unsaid_leaf(leaf) {
        assert(value_of(leaf) != Value::Str(Seq::empty()));
    } else {
        lemma_read_leaf(e, leaf, long);
        match leaf {
            Json::Null => {
                assert(value_of(leaf) == Value::Missing);
                lemma_read_missing(e, long);
                reveal_strlit("null");
            },
            Json::Str(t) => {
                assert(value_of(leaf) == Value::Str(t));
                assert(v == Value::Str(t));
                if ex && t.len() == 0 {
                    assert(t =~= Seq::empty());
                    lemma_read_missing(e, long);
                }
            },
            Json::Int(n) => {
                lemma_int_text(n);
                assert(v == Value::Str(whole_text(n)));
                reveal_with_fuel(one, 2);
            },
            Json::Real(r) => {
                let t = choose|t: Text|
                    #![trigger json_number(t)]
                    json_number(t) == Some((Json::Real(r), Seq::<char>::empty())) && v
                        == Value::Str(t);
                assert(t.len() > 0) by {
                    reveal_with_fuel(json_number, 1);
                }
                reveal_with_fuel(one, 2);
            },
            _ => {},
        }
    }
}

proof fn lemma_read_missing(e: Env, long: Value)
    ensures
        read_value(e, Value::Missing, long) == Value::Missing,
{
}

/// One name behind the `map`.
proof fn lemma_set_value(
    g: Ground,
    x: Event,
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    name: Text,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
) -> (k: int)
    ensures
        (exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name) ==> 0 <= k < to.len()
            && to[k].0 == name && set_by(from, parts, to, ex, nulls, prefix)(g, x)(name)
            == new_value(g.env, x, from, parts[k], name, ex, nulls, prefix),
        !(exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name) ==> set_by(
            from,
            parts,
            to,
            ex,
            nulls,
            prefix,
        )(g, x)(name) == x(name),
{
    lemma_last_name(to, name);
    last_of(super::layouts::columns_of(to), column_of(name))
}

pub(in crate::cql) proof fn lemma_read_flat(e: Env, u: Value, long: Value)
    requires
        one_string(long),
    ensures
        one_string(read_value(e, u, long)),
{
    reveal_with_fuel(one, 2);
}

pub(in crate::cql) proof fn lemma_child_scalar(o: Value, k: Text)
    requires
        one_string(o),
    ensures
        child(o, k) is Missing,
{
    reveal_with_fuel(one, 2);
    if !(o is Missing) {
        let parts = opentide_semantics::value::listed(o).map_values(
            |x: Value|
                if one(x) is Map {
                    value_at(one(x)->Map_0, k)
                } else {
                    Value::Missing
                },
        );
        assert(parts =~= seq![Value::Missing]);
        reveal_with_fuel(opentide_semantics::value::gathered, 1);
        let all = parts.map_values(|v: Value| opentide_semantics::value::listed(v));
        assert(all =~= seq![seq![Value::Missing]]);
        assert(all.flatten() =~= seq![Value::Missing]) by {
            reveal_with_fuel(Seq::flatten, 2);
            assert(all.drop_first() =~= Seq::empty());
        }
        assert(all.flatten().filter(|v: Value| !(v is Missing)) =~= Seq::empty()) by {
            reveal_with_fuel(Seq::filter, 2);
            assert(all.flatten().drop_last() =~= Seq::empty());
        }
    }
}

/// A number's digits, as the meaning writes them and as a cast does.
proof fn lemma_digits(n: nat)
    ensures
        digits(n) == decimal(n),
        decimal(n).len() > 0,
        decimal(n)[0] != '[',
    decreases n,
{
    assert(seq![(('0' as u32) + (n % 10)) as u32 as char] =~= seq![digit((n % 10) as int)]);
    if n < 10 {
        assert(n % 10 == n);
        assert(digit(n as int) != '[');
    } else {
        lemma_digits(n / 10);
        assert(digits(n / 10) + seq![digit((n % 10) as int)] =~= decimal(n / 10).push(
            digit((n % 10) as int),
        ));
    }
}

proof fn lemma_int_text(n: int)
    ensures
        int_text(n) == whole_text(n),
        int_text(n).len() > 0,
        int_text(n)[0] != '[',
{
    if n < 0 {
        lemma_digits((-n) as nat);
    } else {
        lemma_digits(n as nat);
    }
}

/// A leaf writes what is read of its value.
proof fn lemma_read_leaf(e: Env, j: Json, long: Value)
    requires
        !nests(j),
        j is Int && !fits(j->Int_0) ==> parses(j),
        one_string(long),
    ensures
        json_written(j, read_value(e, value_of(j), long), e, long),
{
    reveal(parses);
    let u = value_of(j);
    lemma_read_flat(e, u, long);
    reveal_with_fuel(value_of, 1);
    if j is Bool {
        assert(!bracketed(u)) by {
            reveal_with_fuel(shown, 1);
            reveal_with_fuel(json_text, 1);
            reveal_strlit("true");
            reveal_strlit("false");
        }
    } else if j is Int && !fits(j->Int_0) {
        lemma_huge_whole(j->Int_0);
    } else if j is Real && (huge(u) || !(is_finite(j->Real_0) && reads_back(j->Real_0))) {
    } else {
        match j {
            Json::Null => {},
            Json::Str(s) => {
                assert(!bracketed(u)) by {
                    reveal_with_fuel(shown, 1);
                    reveal_with_fuel(json_text, 1);
                    assert(json_text(shown(u))[0] == '"');
                }
                reveal_with_fuel(one, 2);
            },
            Json::Int(n) if fits(n) => {
                lemma_int_text(n);
                assert(u == Value::Int(n));
                assert(!bracketed(u)) by {
                    reveal_with_fuel(shown, 1);
                    reveal_with_fuel(json_text, 1);
                }
                reveal_with_fuel(one, 2);
            },
            Json::Real(r) => {
                opentide_semantics::written::lemma_real(r, Seq::empty());
                assert(opentide_semantics::json::real_json(r) + Seq::<char>::empty()
                    =~= opentide_semantics::json::real_json(r));
                let t = opentide_semantics::json::real_json(r);
                assert(json_text(shown(u)) == t) by {
                    reveal_with_fuel(shown, 1);
                    reveal_with_fuel(json_text, 1);
                }
                assert(json_number(t) == Some((Json::Real(r), Seq::<char>::empty())));
            },
            _ => {},
        }
    }
}

/// A whole number beyond 64 bits that `parse_json` gives is a `real` of a size of
/// 2^63 or more.
#[verifier::spinoff_prover]
proof fn lemma_huge_whole(n: int)
    requires
        !fits(n),
        !(whole_value(n) is Missing),
    ensures
        whole_value(n) is Real,
        huge(whole_value(n)),
{
    let m = (if n < 0 {
        -n
    } else {
        n
    }) as nat;
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let unit = two_to(1074);
    let top = two_to(1137);
    lemma_two_to_above(1074);
    lemma_two_to_add(63, 1074);
    let units = m * unit;
    assert(units >= top) by (nonlinear_arith)
        requires
            units == m * unit,
            top == two_to(63) * unit,
            m >= two_to(63),
            unit > 0,
    ;
    let p = doublings(units, 1);
    let x = two_to(p);
    lemma_doublings(units, 1);
    lemma_two_to_above(p);
    assert(1 * x == x);
    lemma_two_to_add(53, p);
    if p < 1085 {
        lemma_powers(53 + p, 1137);
        assert(false);
    }
    let whole: int = two_to(52) as int;
    lemma_rounded_within(units as int, x as int, whole, two_to(53) as int);
    let q = rounded(units as int, x as int, Half::Even);
    let size = nearest_size(m, 1);
    assert(size == p * two_to(52) + q);
    let low: nat = 1086 * 0x10_0000_0000_0000;
    assert(size >= low) by (nonlinear_arith)
        requires
            size == p * two_to(52) + q,
            q >= two_to(52),
            p >= 1085,
            two_to(52) == 0x10_0000_0000_0000,
            low == 1086 * 0x10_0000_0000_0000,
    ;
    assert(size < 2047 * two_to(52));
    let bits = nearest(n, 1)->0;
    assert(whole_value(n) == Value::Real(bits));
    assert(low / two_to(52) == 1086 && low % two_to(52) == 0) by (compute);
    lemma_two_to_add(52, 1085);
    assert(size_of(low) == top);
    if low < size {
        lemma_size_grows(low, size);
    }
    assert(size_of(size) >= two_to(63) * unit);
    lemma_scaled(bits);
}

/// What a value that parses is made of parses.
proof fn lemma_leaves_parse(j: Json, at: Text)
    requires
        parses(j),
    ensures
        forall|m: int|
            0 <= m < json_leaves(j, at).len() ==> parses((#[trigger] json_leaves(j, at)[m]).1),
    decreases j,
{
    reveal(parses);
    let says = |one: (Text, Json)| parses(one.1);
    match j {
        Json::List(of) => if of.len() > 0 {
            let parts = element_runs(of, at);
            assert forall|i: int, k: int|
                0 <= i < parts.len() && 0 <= k < parts[i].len() implies says(
                #[trigger] parts[i][k],
            ) by {
                lemma_leaves_parse(of[i], element_path(at, i as nat));
                assert(parts[i] == json_leaves(of[i], element_path(at, i as nat)));
            }
            lemma_flat_all(parts, says);
            assert forall|m: int| 0 <= m < json_leaves(j, at).len() implies parses(
                (#[trigger] json_leaves(j, at)[m]).1,
            ) by {
                assert(says(parts.flatten()[m]));
            }
        },
        Json::Object(of) => if of.len() > 0 {
            let parts = member_runs(of, at);
            assert forall|i: int, k: int|
                0 <= i < parts.len() && 0 <= k < parts[i].len() implies says(
                #[trigger] parts[i][k],
            ) by {
                lemma_leaves_parse(of[i].1, member_path(at, of[i].0));
                assert(parts[i] == json_leaves(of[i].1, member_path(at, of[i].0)));
            }
            lemma_flat_all(parts, says);
            assert forall|m: int| 0 <= m < json_leaves(j, at).len() implies parses(
                (#[trigger] json_leaves(j, at)[m]).1,
            ) by {
                assert(says(parts.flatten()[m]));
            }
        },
        _ => {},
    }
}

/// Of a value with parts nothing is read.
proof fn lemma_read_nested(e: Env, j: Json, long: Value)
    requires
        nests(j),
    ensures
        read_value(e, value_of(j), long) is Missing,
{
    let u = value_of(j);
    reveal_with_fuel(value_of, 1);
    if j is List {
        assert(bracketed(u)) by {
            reveal_with_fuel(shown, 1);
            reveal_with_fuel(json_text, 1);
        }
    }
}

/// No leaf has parts.
proof fn lemma_shallow(j: Json, at: Text)
    ensures
        forall|m: int|
            0 <= m < json_leaves(j, at).len() ==> !nests((#[trigger] json_leaves(j, at)[m]).1),
    decreases j, 1nat,
{
    let says = |leaf: (Text, Json)| !nests(leaf.1);
    match j {
        Json::List(items) => {
            if items.len() > 0 {
                let parts = super::super::stages::parsed::element_runs(items, at);
                assert(json_leaves(j, at) == parts.flatten());
                assert forall|i: int, m: int|
                    0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                    #[trigger] parts[i][m],
                ) by {
                    let under = super::super::stages::parsed::element_path(at, i as nat);
                    assert(parts[i] == json_leaves(items[i], under));
                    lemma_shallow(items[i], under);
                }
                lemma_flat_all(parts, says);
            }
        },
        Json::Object(members) => {
            if members.len() > 0 {
                let parts = member_runs(members, at);
                assert(json_leaves(j, at) == parts.flatten());
                assert forall|i: int, m: int|
                    0 <= i < parts.len() && 0 <= m < parts[i].len() implies says(
                    #[trigger] parts[i][m],
                ) by {
                    let under = member_path(at, members[i].0);
                    assert(parts[i] == json_leaves(members[i].1, under));
                    lemma_shallow(members[i].1, under);
                }
                lemma_flat_all(parts, says);
            }
        },
        _ => {},
    }
}

/// Every name under an array has a `[`, so it is no name without one.
proof fn lemma_list_marks(items: Seq<Json>, m: int)
    requires
        items.len() > 0,
        0 <= m < json_leaves(Json::List(items), Seq::empty()).len(),
    ensures
        !no_bracket(json_leaves(Json::List(items), Seq::empty())[m].0),
{
    let j = Json::List(items);
    let parts = super::super::stages::parsed::element_runs(items, Seq::empty());
    assert(json_leaves(j, Seq::empty()) == parts.flatten());
    let says = |leaf: (Text, Json)| !no_bracket(leaf.0);
    assert forall|i: int, k: int| 0 <= i < parts.len() && 0 <= k < parts[i].len() implies says(
        #[trigger] parts[i][k],
    ) by {
        let under = super::super::stages::parsed::element_path(Seq::empty(), i as nat);
        assert(under[0] == '[');
        assert(parts[i] == json_leaves(items[i], under));
        super::json_reads::lemma_starts_with(items[i], under);
        let leaf = parts[i][k];
        assert(leaf.0.take(under.len() as int)[0] == '[');
        assert(leaf.0[0] == '[');
    }
    lemma_flat_all(parts, says);
    assert(says(parts.flatten()[m]));
}

// ---- One event
/// What the leaves of the object write in the event, where each leaf's value is read.
pub(in crate::cql) open spec fn leaf_writes(
    e: Env,
    x: Event,
    leaves: Seq<(Text, Json)>,
    prefix: Text,
    ex: bool,
    nulls: Nulls,
    src: Value,
) -> Seq<(Text, Value)> {
    Seq::new(
        leaves.len(),
        |m: int|
            (
                prefix + leaves[m].0,
                json_put(
                    x,
                    prefix + leaves[m].0,
                    leaves[m].1,
                    read_value(
                        e,
                        value_of(leaves[m].1),
                        said_number(e, src, prefix, prefix + leaves[m].0),
                    ),
                    nulls,
                    ex,
                    false,
                ),
            ),
    )
}

/// The first of some values is one of them, and where it is none each of them is none.
proof fn lemma_first_is(values: Seq<Value>) -> (k: int)
    ensures
        first_of(values) is Missing ==> forall|i: int|
            0 <= i < values.len() ==> (#[trigger] values[i]) is Missing,
        !(first_of(values) is Missing) ==> 0 <= k < values.len() && values[k] == first_of(values),
    decreases values.len(),
{
    if values.len() == 0 {
        0
    } else if !(values[0] is Missing) {
        0
    } else {
        let rest = values.drop_first();
        let k = lemma_first_is(rest);
        assert(first_of(values) == first_of(rest));
        if first_of(rest) is Missing {
            assert forall|i: int| 0 <= i < values.len() implies (
            #[trigger] values[i]) is Missing by {
                if i > 0 {
                    assert(values[i] == rest[i - 1]);
                }
            }
        }
        k + 1
    }
}

/// The event that is what the columns set in the names they set, and else what the
/// leaves leave, is one that the leaves leave.
#[verifier::spinoff_prover]
proof fn lemma_columns_written(
    g: Ground,
    x: Event,
    from: Text,
    prefix: Text,
    j: Json,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    y: Event,
    values: Seq<Value>,
    ex: bool,
    nulls: Nulls,
)
    requires
        parts.len() == to.len(),
        forall|k: int|
            0 <= k < to.len() ==> plain_under(prefix, (#[trigger] to[k]).0) && split_of(
                prefix,
                to[k].0,
                parts[k],
            ),
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        values == Seq::new(
            json_leaves(j, Seq::empty()).len(),
            |m: int|
                read_value(
                    g.env,
                    value_of(json_leaves(j, Seq::empty())[m].1),
                    said_number(g.env, x(from), prefix, prefix + json_leaves(j, Seq::empty())[m].0),
                ),
        ),
        forall|name: Text|
            name.len() > 0 && !left_open(j, prefix, nulls, name) ==> #[trigger] y(name)
                == json_event(x, json_leaves(j, Seq::empty()), values, prefix, nulls, ex, false)(
                name,
            ),
        forall|name: Text|
            name.len() > 0 && #[trigger] named_twice(json_leaves(j, Seq::empty()), prefix, name)
                && !null_unsaid(j, prefix, nulls, name) ==> y(name) == if exists|k: int|
                0 <= k < to.len() && (#[trigger] to[k]).0 == name {
                set_by(from, parts, to, ex, nulls, prefix)(g, x)(name)
            } else {
                json_event(x, json_leaves(j, Seq::empty()), values, prefix, nulls, ex, false)(name)
            },
    ensures
        leaves_written(g.env, y, x, x(from), j, values, prefix, nulls, ex, false),
{
    hide(read_value);
    hide(json_put);
    let leaves = json_leaves(j, Seq::empty());
    let made = json_event(x, leaves, values, prefix, nulls, ex, false);
    let does = set_by(from, parts, to, ex, nulls, prefix);
    lemma_shallow(j, Seq::empty());
    assert forall|m: int| 0 <= m < leaves.len() implies json_written(
        (#[trigger] leaves[m]).1,
        values[m],
        g.env,
        said_number(g.env, x(from), prefix, prefix + leaves[m].0),
    ) by {
        lemma_leaves_parse(j, Seq::empty());
        lemma_read_leaf(
            g.env,
            leaves[m].1,
            said_number(g.env, x(from), prefix, prefix + leaves[m].0),
        );
    }
    assert forall|name: Text|
        name.len() > 0 && #[trigger] named_twice(leaves, prefix, name) && !null_unsaid(
            j,
            prefix,
            nulls,
            name,
        ) implies exists|i: int| #[trigger]
        one_leaf_left(y, x, leaves, values, prefix, nulls, ex, false, name, i) by {
        if exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name {
            lemma_set_twice(g, x, from, prefix, j, parts, to, values, name, ex, nulls);
            let m = choose|m: int| #[trigger]
                one_leaf_left(
                    x_set(x, name, does(g, x)(name)),
                    x,
                    leaves,
                    values,
                    prefix,
                    nulls,
                    ex,
                    false,
                    name,
                    m,
                );
            assert(y(name) == does(g, x)(name));
            assert(one_leaf_left(y, x, leaves, values, prefix, nulls, ex, false, name, m));
        } else {
            lemma_made_leaf(x, leaves, values, prefix, nulls, ex, false, name);
            let m = choose|m: int| #[trigger]
                one_leaf_left(made, x, leaves, values, prefix, nulls, ex, false, name, m);
            assert(y(name) == made(name));
            assert(one_leaf_left(y, x, leaves, values, prefix, nulls, ex, false, name, m));
        }
    }
    assert(but_open(y, x, j, values, prefix, nulls, ex, false));

}

/// An event that has one value in every name.
pub(in crate::cql) open spec fn x_set(x: Event, name: Text, v: Value) -> Event {
    |n: Text|
        if n == name {
            v
        } else {
            x(n)
        }
}

/// A name that two leaves are written to and that the columns set has what one of them
/// writes.
#[verifier::spinoff_prover]
proof fn lemma_set_twice(
    g: Ground,
    x: Event,
    from: Text,
    prefix: Text,
    j: Json,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    values: Seq<Value>,
    name: Text,
    ex: bool,
    nulls: Nulls,
)
    requires
        parts.len() == to.len(),
        forall|k: int|
            0 <= k < to.len() ==> plain_under(prefix, (#[trigger] to[k]).0) && split_of(
                prefix,
                to[k].0,
                parts[k],
            ),
        exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name,
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        named_twice(json_leaves(j, Seq::empty()), prefix, name),
        !null_unsaid(j, prefix, nulls, name),
        values == Seq::new(
            json_leaves(j, Seq::empty()).len(),
            |m: int|
                read_value(
                    g.env,
                    value_of(json_leaves(j, Seq::empty())[m].1),
                    said_number(g.env, x(from), prefix, prefix + json_leaves(j, Seq::empty())[m].0),
                ),
        ),
    ensures
        exists|m: int| #[trigger]
            one_leaf_left(
                x_set(x, name, set_by(from, parts, to, ex, nulls, prefix)(g, x)(name)),
                x,
                json_leaves(j, Seq::empty()),
                values,
                prefix,
                nulls,
                ex,
                false,
                name,
                m,
            ),
{
    hide(read_value);
    hide(found_of);
    hide(json_put);
    let leaves = json_leaves(j, Seq::empty());
    let k = lemma_set_value(g, x, from, parts, to, name, ex, nulls, prefix);
    assert(plain_under(prefix, to[k].0) && split_of(prefix, to[k].0, parts[k]));
    let (a, b) = choose|a: int, b: int|
        0 <= a < b < leaves.len() && prefix + (#[trigger] leaves[a]).0 == name && prefix + (
        #[trigger] leaves[b]).0 == name;
    let rest = name.skip(prefix.len() as int);
    assert((prefix + leaves[a].0).skip(prefix.len() as int) =~= leaves[a].0);
    assert(leaves[a].0 == rest);
    assert(name =~= prefix + rest);
    assert(under(prefix, name));
    let m = lemma_found_some(
        g.env,
        x,
        from,
        j,
        rest,
        parts[k],
        a,
        ex,
        nulls,
        said_number(g.env, x(from), prefix, name),
    );
    assert(prefix + leaves[m].0 =~= name);
    lemma_leaves_parse(j, Seq::empty());
    lemma_blank_put(
        g.env,
        x,
        name,
        leaves[m].1,
        ex,
        nulls,
        said_number(g.env, x(from), prefix, name),
    );
    assert(values[m] == read_value(
        g.env,
        value_of(leaves[m].1),
        said_number(g.env, x(from), prefix, prefix + leaves[m].0),
    ));
    let first = first_of(
        found_of(
            g.env,
            object_value(x(from)),
            cuts(parts[k]),
            ex,
            nulls,
            said_number(g.env, x(from), prefix, name),
        ),
    );
    assert(json_put(x, name, leaves[m].1, values[m], nulls, ex, false) == first);
    assert(first is Missing ==> forall|i: int|
        0 <= i < leaves.len() && prefix + (#[trigger] leaves[i]).0 == name ==> json_put(
            x,
            name,
            leaves[i].1,
            values[i],
            nulls,
            ex,
            false,
        ) is Missing) by {
        if first is Missing {
            assert forall|i: int|
                0 <= i < leaves.len() && prefix + (#[trigger] leaves[i]).0 == name implies json_put(
                x,
                name,
                leaves[i].1,
                values[i],
                nulls,
                ex,
                false,
            ) is Missing by {
                assert((prefix + leaves[i].0).skip(prefix.len() as int) =~= leaves[i].0);
                let n = lemma_found_some(
                    g.env,
                    x,
                    from,
                    j,
                    rest,
                    parts[k],
                    i,
                    ex,
                    nulls,
                    said_number(g.env, x(from), prefix, name),
                );
                assert(n == i);
                lemma_blank_put(
                    g.env,
                    x,
                    name,
                    leaves[i].1,
                    ex,
                    nulls,
                    said_number(g.env, x(from), prefix, name),
                );
                assert(values[i] == read_value(
                    g.env,
                    value_of(leaves[i].1),
                    said_number(g.env, x(from), prefix, name),
                ));
            }
        }
    }
    assert(one_leaf_left(
        x_set(x, name, set_by(from, parts, to, ex, nulls, prefix)(g, x)(name)),
        x,
        leaves,
        values,
        prefix,
        nulls,
        ex,
        false,
        name,
        m,
    ));
}

/// What is found along the cuts of a name that leaves have is what one of them writes.
#[verifier::spinoff_prover]
proof fn lemma_found_some(
    e: Env,
    x: Event,
    from: Text,
    j: Json,
    rest: Text,
    parts: Seq<Text>,
    i0: int,
    ex: bool,
    nulls: Nulls,
    long: Value,
) -> (m: int)
    requires
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        parts.len() > 0,
        no_dots(parts),
        dot_joined(parts) == rest,
        rest.len() > 0,
        no_bracket(rest),
        0 <= i0 < json_leaves(j, Seq::empty()).len(),
        json_leaves(j, Seq::empty())[i0].0 == rest,
        !(nulls is Discard) ==> !uncounted_null(j, rest),
    ensures
        0 <= m < json_leaves(j, Seq::empty()).len(),
        json_leaves(j, Seq::empty())[m].0 == rest,
        first_of(found_of(e, object_value(x(from)), cuts(parts), ex, nulls, long)) is Missing ==> m
            == i0,
        first_of(found_of(e, object_value(x(from)), cuts(parts), ex, nulls, long)) == written_of(
            e,
            json_leaves(j, Seq::empty())[m].1,
            ex,
            nulls,
            long,
        ),
{
    hide(read_value);
    hide(blanked);
    let leaves = json_leaves(j, Seq::empty());
    let of = object_value(x(from));
    let paths = cuts(parts);
    let reads = reads_of(e, of, paths, ex, long);
    let marks = marks_of(of, paths, nulls);
    let found = reads + marks;
    let mark = mark_text(nulls);
    let k = lemma_first_is(found);
    lemma_cuts_join(parts);
    if !(first_of(found) is Missing) {
        if k < reads.len() {
            assert(found[k] == reads[k]);
            let m = lemma_read_is_leaf(e, x, from, j, paths[k], ex, long);
            let leaf = leaves[m].1;
            if leaf is Null {
                assert(read_value(e, blanked(value_of(leaf), ex), long) is Missing) by {
                    reveal(read_value);
                    reveal(blanked);
                }
                assert(false);
            }
            m
        } else {
            let at = k - reads.len();
            assert(found[k] == marks[at]);
            lemma_mark_is_leaf(x, from, j, paths[at], mark, paths.len() == 1)
        }
    } else {
        let leaf = leaves[i0].1;
        let at = lemma_leaf_cut(j, rest, parts, i0);
        let keys = paths[at];
        lemma_walk_got(j, keys);
        lemma_map_object(x(from), j);
        assert(got(of, keys) == value_of(leaf));
        if leaf is Null && !(nulls is Discard) {
            lemma_null_found(j, keys, mark, paths.len() == 1);
            assert(marks[at] == Value::Str(mark));
            assert(found[reads.len() + at] == marks[at]);
            assert(false);
        }
        assert(found[at] == reads[at]);
        assert(read_value(e, blanked(value_of(leaf), ex), long) is Missing) by {
            if off_the_way(of, keys) {
                let n = choose|n: int|
                    0 < n <= keys.len() && bracketed(#[trigger] got(of, keys.take(n)));
                assert(n == keys.len());
                assert(keys.take(n) =~= keys);
                reveal(read_value);
                reveal(blanked);
            }
        }
        i0
    }
}

/// The first of some values that are all nothing or one value is that value where one of
/// them is.
proof fn lemma_first_same(values: Seq<Value>, v: Value)
    requires
        forall|i: int|
            0 <= i < values.len() ==> (#[trigger] values[i]) is Missing || values[i] == v,
        exists|i: int| 0 <= i < values.len() && #[trigger] values[i] == v,
    ensures
        first_of(values) == v,
    decreases values.len(),
{
    let i = choose|i: int| 0 <= i < values.len() && #[trigger] values[i] == v;
    let rest = values.drop_first();
    if values[0] is Missing {
        if i == 0 {
            lemma_first_none(values);
        } else {
            assert(rest[i - 1] == v);
            assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]) is Missing
                || rest[k] == v by {
                assert(rest[k] == values[k + 1]);
            }
            lemma_first_same(rest, v);
        }
    }
}

proof fn lemma_first_none(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Missing,
    ensures
        first_of(values) is Missing,
    decreases values.len(),
{
    if values.len() > 0 {
        let rest = values.drop_first();
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]) is Missing by {
            assert(rest[k] == values[k + 1]);
        }
        lemma_first_none(rest);
    }
}

/// Of what is no object, nothing is read along any cut of a name.
proof fn lemma_none_read(e: Env, of: Value, parts: Seq<Text>, ex: bool, nulls: Nulls, long: Value)
    requires
        one_string(of),
        parts.len() > 0,
    ensures
        first_of(found_of(e, of, cuts(parts), ex, nulls, long)) is Missing,
{
    hide(null_along);
    lemma_cuts_join(parts);
    let paths = cuts(parts);
    let reads = reads_of(e, of, paths, ex, long);
    let marks = marks_of(of, paths, nulls);
    assert forall|i: int| 0 <= i < reads.len() implies (#[trigger] reads[i]) is Missing by {
        let keys = paths[i];
        lemma_child_scalar(of, keys[0]);
        lemma_got_none(of, keys);
    }
    lemma_no_marks(of, paths, nulls);
    lemma_first_tail(reads, marks);
    lemma_first_none(reads);
}

proof fn lemma_no_marks(of: Value, paths: Seq<Seq<Text>>, nulls: Nulls)
    requires
        one_string(of),
    ensures
        forall|i: int|
            0 <= i < marks_of(of, paths, nulls).len() ==> (#[trigger] marks_of(
                of,
                paths,
                nulls,
            )[i]) is Missing,
{
    hide(null_along);
    let marks = marks_of(of, paths, nulls);
    assert forall|i: int| 0 <= i < marks.len() implies (#[trigger] marks[i]) is Missing by {
        lemma_no_mark(of, paths[i], mark_text(nulls), paths.len() == 1);
    }
}

/// Nothing is found of a `null` in what is no object or array.
proof fn lemma_no_mark(of: Value, keys: Seq<Text>, mark: Text, lone: bool)
    requires
        one_string(of),
    ensures
        null_along(of, keys, mark, lone) is Missing,
{
    if keys.len() > 0 && !(null_along(of, keys, mark, lone) is Missing) {
        lemma_child_scalar(of, keys[0]);
        let above = keys.drop_last();
        lemma_key_found(got(of, above), keys.last());
        if keys.len() > 1 {
            assert(above[0] == keys[0]);
            lemma_got_none(of, above);
        } else {
            assert(above =~= Seq::empty());
        }
    }
}

/// What gives nothing, behind some values, adds nothing to the first of them.
proof fn lemma_first_tail(values: Seq<Value>, tail: Seq<Value>)
    requires
        forall|i: int| 0 <= i < tail.len() ==> (#[trigger] tail[i]) is Missing,
    ensures
        first_of(values + tail) == first_of(values),
    decreases values.len(),
{
    if values.len() == 0 {
        assert(values + tail =~= tail);
        lemma_first_none(tail);
    } else {
        assert((values + tail).drop_first() =~= values.drop_first() + tail);
        assert((values + tail)[0] == values[0]);
        lemma_first_tail(values.drop_first(), tail);
    }
}

/// What the null cases find along a path is a leaf of the path's name that is `null`.
#[verifier::spinoff_prover]
proof fn lemma_mark_is_leaf(
    x: Event,
    from: Text,
    j: Json,
    keys: Seq<Text>,
    mark: Text,
    lone: bool,
) -> (m: int)
    requires
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        keys.len() > 0,
        !(null_along(object_value(x(from)), keys, mark, lone) is Missing),
    ensures
        0 <= m < json_leaves(j, Seq::empty()).len(),
        json_leaves(j, Seq::empty())[m] == (dot_joined(keys), Json::Null),
{
    let of = object_value(x(from));
    if j is List {
        lemma_list_object(x(from), j);
        lemma_child_scalar(of, keys[0]);
        lemma_no_mark(of, keys, mark, lone);
        assert(false);
        0
    } else {
        lemma_map_object(x(from), j);
        assert(of == value_of(j));
        lemma_found_null(j, keys, mark, lone);
        let members = j->Object_0;
        assert(keys[0].len() > 0) by {
            reveal_with_fuel(walk, 2);
            let i = choose|i: int| #[trigger] is_member(members, keys[0], i);
            assert(is_member(members, keys[0], i));
            assert(members[i].0.len() > 0);
        }
        lemma_joined_dots(keys);
        lemma_leaf_at(j, Seq::empty(), keys)
    }
}

proof fn lemma_got_none(of: Value, keys: Seq<Text>)
    requires
        keys.len() > 0,
        child(of, keys[0]) is Missing,
    ensures
        got(of, keys) is Missing,
    decreases keys.len(),
{
    let rest = keys.drop_last();
    if keys.len() > 1 {
        assert(rest[0] == keys[0]);
        lemma_got_none(of, rest);
    } else {
        assert(rest =~= Seq::empty());
        assert(got(of, rest) == of);
        assert(keys.last() == keys[0]);
    }
}

/// What the event has in a column's name once the object is written: what is read along
/// the cuts of the name, and else what it had.
#[verifier::spinoff_prover]
proof fn lemma_written_name(
    e: Env,
    x: Event,
    from: Text,
    prefix: Text,
    j: Json,
    name: Text,
    parts: Seq<Text>,
    ex: bool,
    nulls: Nulls,
)
    requires
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        plain_under(prefix, name),
        split_of(prefix, name, parts),
        !left_open(j, prefix, nulls, name),
    ensures
        assign_all(x, leaf_writes(e, x, json_leaves(j, Seq::empty()), prefix, ex, nulls, x(from)))(
            name,
        ) == new_value(e, x, from, parts, name, ex, nulls, prefix),
{
    hide(read_value);
    hide(blanked);
    hide(json_put);
    let leaves = json_leaves(j, Seq::empty());
    let rest = name.skip(prefix.len() as int);
    let to = leaf_writes(e, x, leaves, prefix, ex, nulls, x(from));
    assert(name =~= prefix + rest);
    assert(under(prefix, name));
    assert(!named_twice(leaves, prefix, name));
    assert(rest.len() > 0);
    // A leaf writes the name only where its own name is the rest of it.
    assert forall|m: int| 0 <= m < leaves.len() && (#[trigger] to[m]).0 == name implies leaves[m].0
        == rest by {
        assert((prefix + leaves[m].0).skip(prefix.len() as int) =~= leaves[m].0);
    }
    if exists|m: int| 0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == rest {
        let m0 = choose|m: int| 0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == rest;
        assert forall|m: int| 0 <= m < leaves.len() && (#[trigger] leaves[m]).0 == rest implies m
            == m0 by {
            assert(prefix + leaves[m].0 =~= name);
            assert(prefix + leaves[m0].0 =~= name);
            if m < m0 {
                assert(named_twice(leaves, prefix, name));
            } else if m0 < m {
                assert(named_twice(leaves, prefix, name));
            }
        }
        lemma_shallow(j, Seq::empty());
        let leaf = leaves[m0].1;
        assert(!nests(leaf));
        let rv = written_of(e, leaf, ex, nulls, said_number(e, x(from), prefix, name));
        assert forall|m: int| 0 <= m < to.len() && (#[trigger] to[m]).0 == name implies to[m].1
            == rv by {
            assert(leaves[m].0 == rest);
            assert(m == m0);
            assert(to[m].0[0] != '@');
            lemma_leaves_parse(j, Seq::empty());
            lemma_blank_put(e, x, name, leaf, ex, nulls, said_number(e, x(from), prefix, name));
        }
        assert(prefix + leaves[m0].0 =~= name);
        assert(to[m0].0 == name);
        lemma_assigned(x, to, name, rv);
        lemma_found_leaf_name(
            e,
            x,
            from,
            j,
            rest,
            parts,
            m0,
            ex,
            nulls,
            said_number(e, x(from), prefix, name),
        );
    } else {
        assert forall|m: int| 0 <= m < to.len() && (#[trigger] to[m]).0 == name implies to[m].1
            == Value::Missing by {
            assert(leaves[m].0 == rest);
        }
        lemma_assigned(x, to, name, Value::Missing);
        lemma_cuts_join(parts);
        let paths = cuts(parts);
        let of = object_value(x(from));
        let reads = reads_of(e, of, paths, ex, said_number(e, x(from), prefix, name));
        let marks = marks_of(of, paths, nulls);
        assert forall|i: int| 0 <= i < reads.len() implies (#[trigger] reads[i]) is Missing by {
            if !(reads[i] is Missing) {
                let m = lemma_read_is_leaf(
                    e,
                    x,
                    from,
                    j,
                    paths[i],
                    ex,
                    said_number(e, x(from), prefix, name),
                );
                assert(leaves[m].0 == rest);
            }
        }
        assert forall|i: int| 0 <= i < marks.len() implies (#[trigger] marks[i]) is Missing by {
            if !(marks[i] is Missing) {
                let m = lemma_mark_is_leaf(
                    x,
                    from,
                    j,
                    paths[i],
                    mark_text(nulls),
                    paths.len() == 1,
                );
                assert(leaves[m].0 == rest);
            }
        }
        lemma_first_tail(reads, marks);
        lemma_first_none(reads);
    }
}

/// What a leaf writes under a plain name: the text of `handleNull` for a `null`, else what
/// is read of it.
pub(in crate::cql) open spec fn written_of(
    e: Env,
    leaf: Json,
    ex: bool,
    nulls: Nulls,
    long: Value,
) -> Value {
    if leaf is Null && !(nulls is Discard) {
        Value::Str(mark_text(nulls))
    } else {
        read_value(e, blanked(value_of(leaf), ex), long)
    }
}

/// Where one leaf has a name, that is what is found along the cuts of the name: what is
/// read, or the text of a `null`.
#[verifier::spinoff_prover]
proof fn lemma_found_leaf_name(
    e: Env,
    x: Event,
    from: Text,
    j: Json,
    rest: Text,
    parts: Seq<Text>,
    m0: int,
    ex: bool,
    nulls: Nulls,
    long: Value,
)
    requires
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        parts.len() > 0,
        no_dots(parts),
        dot_joined(parts) == rest,
        rest.len() > 0,
        no_bracket(rest),
        0 <= m0 < json_leaves(j, Seq::empty()).len(),
        json_leaves(j, Seq::empty())[m0].0 == rest,
        forall|m: int|
            0 <= m < json_leaves(j, Seq::empty()).len() && (#[trigger] json_leaves(
                j,
                Seq::empty(),
            )[m]).0 == rest ==> m == m0,
        !(nulls is Discard) ==> !uncounted_null(j, rest),
    ensures
        first_of(found_of(e, object_value(x(from)), cuts(parts), ex, nulls, long)) == written_of(
            e,
            json_leaves(j, Seq::empty())[m0].1,
            ex,
            nulls,
            long,
        ),
{
    hide(read_value);
    hide(blanked);
    let leaves = json_leaves(j, Seq::empty());
    let leaf = leaves[m0].1;
    let of = object_value(x(from));
    let paths = cuts(parts);
    let reads = reads_of(e, of, paths, ex, long);
    let marks = marks_of(of, paths, nulls);
    let mark = mark_text(nulls);
    lemma_read_leaf_name(e, x, from, j, rest, parts, m0, ex, nulls, long);
    lemma_cuts_join(parts);
    assert forall|i: int|
        0 <= i < marks.len() && !((#[trigger] marks[i]) is Missing) implies leaf is Null && marks[i]
        == Value::Str(mark) by {
        let m = lemma_mark_is_leaf(x, from, j, paths[i], mark, paths.len() == 1);
        assert(leaves[m].0 == rest);
    }
    if leaf is Null && !(nulls is Discard) {
        assert(read_value(e, blanked(value_of(leaf), ex), long) is Missing) by {
            reveal(read_value);
            reveal(blanked);
        }
        assert forall|i: int| 0 <= i < reads.len() implies (#[trigger] reads[i]) is Missing by {
            if !(reads[i] is Missing) {
                let m = lemma_read_is_leaf(e, x, from, j, paths[i], ex, long);
                assert(leaves[m].0 == rest);
                assert(m == m0);
                assert(read_value(e, value_of(leaf), long) is Missing) by {
                    reveal(read_value);
                }
            }
        }
        let at = lemma_leaf_cut(j, rest, parts, m0);
        lemma_null_found(j, paths[at], mark, paths.len() == 1);
        lemma_map_object(x(from), j);
        assert(marks[at] == Value::Str(mark));
        let found = reads + marks;
        assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]) is Missing
            || found[i] == Value::Str(mark) by {
            if i < reads.len() {
                assert(found[i] == reads[i]);
            } else {
                assert(found[i] == marks[i - reads.len()]);
            }
        }
        assert(found[reads.len() + at] == Value::Str(mark));
        lemma_first_same(found, Value::Str(mark));
    } else {
        assert forall|i: int| 0 <= i < marks.len() implies (#[trigger] marks[i]) is Missing by {}
        lemma_first_tail(reads, marks);
    }
}

/// What is read along a path, where it is something, is what is read of a leaf of the
/// path's name.
#[verifier::spinoff_prover]
proof fn lemma_read_is_leaf(
    e: Env,
    x: Event,
    from: Text,
    j: Json,
    keys: Seq<Text>,
    ex: bool,
    long: Value,
) -> (m: int)
    requires
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        keys.len() > 0,
        !(read_along(e, object_value(x(from)), keys, ex, long) is Missing),
    ensures
        0 <= m < json_leaves(j, Seq::empty()).len(),
        json_leaves(j, Seq::empty())[m].0 == dot_joined(keys),
        read_value(e, value_of(json_leaves(j, Seq::empty())[m].1), long) == read_along(
            e,
            object_value(x(from)),
            keys,
            ex,
            long,
        ),
        read_value(e, blanked(value_of(json_leaves(j, Seq::empty())[m].1), ex), long) == read_along(
            e,
            object_value(x(from)),
            keys,
            ex,
            long,
        ),
{
    let of = object_value(x(from));
    if j is List {
        lemma_list_object(x(from), j);
        lemma_child_scalar(of, keys[0]);
        lemma_got_none(of, keys);
        assert(false);
        0
    } else {
        lemma_map_object(x(from), j);
        assert(of == value_of(j));
        lemma_got_walk(j, keys);
        let there = walk(j, keys)->0;
        assert(walk(j, keys) is Some);
        assert(got(of, keys) == value_of(there));
        if nests(there) {
            lemma_read_nested(e, there, long);
        }
        let members = j->Object_0;
        assert(keys[0].len() > 0) by {
            let i = choose|i: int| #[trigger] is_member(members, keys[0], i);
            assert(is_member(members, keys[0], i));
            assert(members[i].0.len() > 0);
        }
        lemma_joined_dots(keys);
        lemma_leaf_at(j, Seq::empty(), keys)
    }
}

/// A leaf's name without a `[` is cut somewhere into the keys that lead to it.
#[verifier::spinoff_prover]
proof fn lemma_leaf_cut(j: Json, rest: Text, parts: Seq<Text>, m0: int) -> (at: int)
    requires
        parses(j),
        j is Object || j is List,
        !nameless(j),
        parts.len() > 0,
        no_dots(parts),
        dot_joined(parts) == rest,
        rest.len() > 0,
        no_bracket(rest),
        0 <= m0 < json_leaves(j, Seq::empty()).len(),
        json_leaves(j, Seq::empty())[m0].0 == rest,
    ensures
        j is Object,
        0 <= at < cuts(parts).len(),
        cuts(parts)[at].len() > 0,
        dot_joined(cuts(parts)[at]) == rest,
        walk(j, cuts(parts)[at]) == Some(json_leaves(j, Seq::empty())[m0].1),
{
    let leaves = json_leaves(j, Seq::empty());
    let leaf = leaves[m0].1;
    let paths = cuts(parts);
    lemma_cuts_join(parts);
    if j is List {
        let items = j->List_0;
        if items.len() > 0 {
            lemma_list_marks(items, m0);
        }
        assert(false);
    }
    let members = j->Object_0;
    if members.len() == 0 {
        assert(leaves =~= seq![(Seq::<char>::empty(), j)]);
        assert(false);
    }
    assert(leaves =~= member_runs(members, Seq::empty()).flatten());
    let (i, k) = lemma_member_of_leaf(members, Seq::empty(), m0);
    let key = members[i].0;
    assert(member_path(Seq::empty(), key) == key);
    assert(key.len() > 0);
    assert(parses(members[i].1)) by {
        reveal(parses);
        assert(parses(members[i].1));
    }
    assert forall|c: int| 0 <= c < rest.len() implies rest[c] != '[' by {}
    lemma_path_under(members[i].1, key, k);
    let more = choose|path: Seq<Text>|
        walk(members[i].1, path) == Some(leaf) && rest == #[trigger] joined(key, path);
    let keys = seq![key] + more;
    assert(keys.drop_first() =~= more);
    assert(keys[0] == key);
    super::json_path::lemma_chosen(members, key, i);
    assert(is_member(members, keys[0], i));
    assert(walk(j, keys) == Some(leaf));
    lemma_joined_dots(keys);
    assert(joined(Seq::empty(), keys) == joined(key, more));
    lemma_cut_listed(parts, keys);
    let at = choose|at: int| 0 <= at < paths.len() && #[trigger] paths[at] == keys;
    assert(paths[at] == keys);
    at
}

/// Where one leaf has a name, that is what is read along the cuts of the name.
#[verifier::spinoff_prover]
proof fn lemma_read_leaf_name(
    e: Env,
    x: Event,
    from: Text,
    j: Json,
    rest: Text,
    parts: Seq<Text>,
    m0: int,
    ex: bool,
    nulls: Nulls,
    long: Value,
)
    requires
        parsed_value(x(from)) == value_of(j),
        parses(j),
        j is Object || j is List,
        !nameless(j),
        parts.len() > 0,
        no_dots(parts),
        dot_joined(parts) == rest,
        rest.len() > 0,
        no_bracket(rest),
        0 <= m0 < json_leaves(j, Seq::empty()).len(),
        json_leaves(j, Seq::empty())[m0].0 == rest,
        forall|m: int|
            0 <= m < json_leaves(j, Seq::empty()).len() && (#[trigger] json_leaves(
                j,
                Seq::empty(),
            )[m]).0 == rest ==> m == m0,
    ensures
        first_of(reads_of(e, object_value(x(from)), cuts(parts), ex, long)) == read_value(
            e,
            blanked(value_of(json_leaves(j, Seq::empty())[m0].1), ex),
            long,
        ),
{
    let leaves = json_leaves(j, Seq::empty());
    let leaf = leaves[m0].1;
    let rv = read_value(e, blanked(value_of(leaf), ex), long);
    let of = object_value(x(from));
    let paths = cuts(parts);
    let reads = reads_of(e, of, paths, ex, long);
    lemma_cuts_join(parts);
    assert forall|i: int| 0 <= i < reads.len() implies (#[trigger] reads[i]) is Missing || reads[i]
        == rv by {
        if !(reads[i] is Missing) {
            let m = lemma_read_is_leaf(e, x, from, j, paths[i], ex, long);
            assert(leaves[m].0 == rest);
        }
    }
    let at = lemma_leaf_cut(j, rest, parts, m0);
    let keys = paths[at];
    lemma_walk_got(j, keys);
    lemma_map_object(x(from), j);
    assert(got(of, keys) == value_of(leaf));
    assert(reads[at] == rv) by {
        if off_the_way(of, keys) {
            let n = choose|n: int|
                0 < n <= keys.len() && bracketed(#[trigger] got(of, keys.take(n)));
            assert(n == keys.len());
            assert(keys.take(n) =~= keys);
        }
    }
    lemma_first_same(reads, rv);
}

/// Whether some column of a record has a name.
pub(in crate::cql) open spec fn has_name(r: Record, name: Text) -> bool {
    exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name
}

pub(in crate::cql) proof fn lemma_no_name(r: Record, name: Text)
    requires
        !has_name(r, name),
    ensures
        !holds(r, name),
        value_at(Seq::empty(), name) is Missing,
    decreases r.len(),
{
    assert(place(Seq::<(Text, Value)>::empty(), name) == -1);
    if r.len() > 0 {
        let rest = r.drop_last();
        assert(r.last().0 != name) by {
            assert(r[r.len() - 1] == r.last());
        }
        assert(!has_name(rest, name)) by {
            if has_name(rest, name) {
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == name;
                assert(r[i] == rest[i]);
            }
        }
        lemma_no_name(rest, name);
    }
}

pub(in crate::cql) proof fn lemma_get_map(r: Record, k: Text)
    ensures
        child(Value::Map(r), k) == value_at(r, k),
{
    reveal_with_fuel(one, 2);
}

/// What is in the module's column of a text that reads as an array: no map.
proof fn lemma_list_object(v: Value, j: Json)
    requires
        parsed_value(v) == value_of(j),
        j is List,
    ensures
        one_string(object_value(v)),
{
    assert(parsed_value(v) is List) by {
        reveal_with_fuel(value_of, 1);
    }
    super::super::steps::calls::json_step::lemma_opens_list(v);
}

/// What is in it of one that reads as an object.
proof fn lemma_map_object(v: Value, j: Json)
    requires
        parsed_value(v) == value_of(j),
        j is Object,
    ensures
        object_value(v) == value_of(j),
        value_of(j) == Value::Map(over(Seq::empty(), entries(j->Object_0))),
{
    reveal_with_fuel(value_of, 1);
    assert(!opens(v)) by {
        reveal_with_fuel(shown, 1);
        reveal_with_fuel(json_text, 1);
    }
}

/// Of an event whose field is no object or array, nothing is read.
proof fn lemma_nothing_read(
    e: Env,
    x: Event,
    from: Text,
    parts: Seq<Text>,
    name: Text,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
)
    requires
        parts.len() > 0,
        !there(x(from)) || match read_json(text_of(x(from))) {
            Some(j) => !parses(j) || !(j is Object || j is List),
            None => true,
        },
    ensures
        new_value(e, x, from, parts, name, ex, nulls, prefix) == x(name),
{
    let v = x(from);
    assert(one_string(object_value(v))) by {
        reveal_with_fuel(value_of, 1);
        if there(v) {
            if let Some(j) = read_json(text_of(v)) {
                if parses(j) {
                    assert(parsed_value(v) == value_of(j));
                }
            }
        }
    }
    lemma_none_read(e, object_value(v), parts, ex, nulls, said_number(e, x(from), prefix, name));
}

/// An event that the filter keeps is given one that has in the named columns what the
/// `map` makes of it, and one that it may drop may be dropped.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_plain_allowed(
    g: Ground,
    x: Event,
    from: Text,
    prefix: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    named: spec_fn(Text) -> bool,
    kept: bool,
    ex: bool,
    nulls: Nulls,
)
    requires
        parts.len() == to.len(),
        forall|k: int|
            0 <= k < to.len() ==> plain_under(prefix, (#[trigger] to[k]).0) && split_of(
                prefix,
                to[k].0,
                parts[k],
            ),
        forall|name: Text|
            name.len() > 0 && #[trigger] named(name) && super::super::stages::parsed::under(
                prefix,
                name,
            ) ==> exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name,
        !kept ==> !an_object(x(from)),
    ensures
        ({
            let gives = json_gives(from, prefix, nulls, ex, false);
            if kept {
                allows_alike(gives, set_by(from, parts, to, ex, nulls, prefix), named, g, x)
            } else {
                gives(g, x, None)
            }
        }),
{
    let gives = json_gives(from, prefix, nulls, ex, false);
    let does = set_by(from, parts, to, ex, nulls, prefix);
    let v = x(from);
    if !kept {
        return;
    }
    let read = read_json(text_of(v));
    let object = there(v) && (read matches Some(j) && parses(j) && (j is Object || j is List));
    if !object {
        assert(gives(g, x, Some(x)));
        assert forall|name: Text| name.len() > 0 && #[trigger] named(name) implies x(name) == does(
            g,
            x,
        )(name) by {
            let k = lemma_set_value(g, x, from, parts, to, name, ex, nulls, prefix);
            if exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name {
                assert(split_of(prefix, to[k].0, parts[k]));
                lemma_nothing_read(g.env, x, from, parts[k], name, ex, nulls, prefix);
            }
        }
        return;
    }
    let j = read->0;
    let leaves = json_leaves(j, Seq::empty());
    let values = Seq::new(
        leaves.len(),
        |m: int|
            read_value(
                g.env,
                value_of(leaves[m].1),
                said_number(g.env, v, prefix, prefix + leaves[m].0),
            ),
    );
    let made = json_event(x, leaves, values, prefix, nulls, ex, false);
    let written = |one: (Text, Json)|
        read_value(g.env, value_of(one.1), said_number(g.env, v, prefix, prefix + one.0));
    assert(values =~= Seq::new(leaves.len(), |m: int| written(leaves[m])));
    let y: Event = if nameless(j) {
        does(g, x)
    } else {
        |name: Text|
            if null_unsaid(j, prefix, nulls, name) || named_twice(leaves, prefix, name) && (exists|
                k: int,
            |
                0 <= k < to.len() && (#[trigger] to[k]).0 == name) {
                does(g, x)(name)
            } else {
                made(name)
            }
    };
    assert forall|name: Text|
        name.len() > 0 && !super::super::stages::parsed::under(
            prefix,
            name,
        ) implies #[trigger] does(g, x)(name) == x(name) by {
        let k = lemma_set_value(g, x, from, parts, to, name, ex, nulls, prefix);
        assert(!exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name) by {
            assert forall|k: int| 0 <= k < to.len() implies (#[trigger] to[k]).0 != name by {
                assert(plain_under(prefix, to[k].0));
            }
        }
    }
    assert(gives(g, x, Some(y))) by {
        if !nameless(j) {
            assert forall|name: Text|
                name.len() > 0 && !left_open(j, prefix, nulls, name) implies #[trigger] y(name)
                == made(name) by {}
            assert forall|name: Text|
                name.len() > 0 && #[trigger] named_twice(leaves, prefix, name) && !null_unsaid(
                    j,
                    prefix,
                    nulls,
                    name,
                ) implies y(name) == if exists|k: int|
                0 <= k < to.len() && (#[trigger] to[k]).0 == name {
                does(g, x)(name)
            } else {
                made(name)
            } by {}
            lemma_columns_written(g, x, from, prefix, j, parts, to, y, values, ex, nulls);
            assert(Some(y)->Some_0 == y);
            assert(read_json(text_of(x(from)))->Some_0 == j);
        }
    }
    assert forall|name: Text| name.len() > 0 && #[trigger] named(name) implies y(name) == does(
        g,
        x,
    )(name) by {
        if !nameless(j) && named_twice(leaves, prefix, name) && !(exists|k: int|
            0 <= k < to.len() && (#[trigger] to[k]).0 == name) {
            let k = lemma_set_value(g, x, from, parts, to, name, ex, nulls, prefix);
            assert(!super::super::stages::parsed::under(prefix, name));
            lemma_json_outside(x, j, prefix, nulls, ex, false, written, name);
        }
        if !nameless(j) && !left_open(j, prefix, nulls, name) {
            let k = lemma_set_value(g, x, from, parts, to, name, ex, nulls, prefix);
            if exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name {
                assert(plain_under(prefix, to[k].0) && split_of(prefix, to[k].0, parts[k]));
                assert(parsed_value(x(from)) == value_of(j));
                lemma_written_name(g.env, x, from, prefix, j, name, parts[k], ex, nulls);
                assert(made == assign_all(
                    x,
                    leaf_writes(g.env, x, leaves, prefix, ex, nulls, x(from)),
                )) by {
                    assert(leaf_writes(g.env, x, leaves, prefix, ex, nulls, x(from)) =~= Seq::new(
                        leaves.len(),
                        |m: int|
                            (
                                prefix + leaves[m].0,
                                json_put(
                                    x,
                                    prefix + leaves[m].0,
                                    leaves[m].1,
                                    values[m],
                                    nulls,
                                    ex,
                                    false,
                                ),
                            ),
                    ));
                }
            } else {
                assert(!super::super::stages::parsed::under(prefix, name));
                lemma_json_outside(x, j, prefix, nulls, ex, false, written, name);
            }
        }
    }
}

// ---- The nodes
/// What the term of one column is worth.
pub(in crate::cql) open spec fn column_says(
    from: Text,
    parts: Seq<Text>,
    name: Text,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
) -> spec_fn(Asked) -> Value {
    |q: Asked|
        first_of(
            seq![
                first_of(
                    found_of(
                        q.env,
                        read(q, object()),
                        cuts(parts),
                        ex,
                        nulls,
                        said_number(q.env, field(q, from), prefix, name),
                    ),
                ),
                field(q, name),
            ],
        )
}

pub(in crate::cql) open spec fn columns_say(
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
) -> spec_fn(Asked) -> Seq<Value> {
    |q: Asked|
        Seq::new(to.len(), |k: int| column_says(from, parts[k], to[k].0, ex, nulls, prefix)(q))
}

/// What is found along some paths is what one field holds.
pub(in crate::cql) proof fn lemma_reads_flat(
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
        one_string(first_of(found_of(e, of, paths, ex, nulls, long))),
{
    let reads = reads_of(e, of, paths, ex, long);
    let marks = marks_of(of, paths, nulls);
    let found = reads + marks;
    assert forall|i: int| 0 <= i < found.len() implies one_string(#[trigger] found[i]) by {
        if i < reads.len() {
            assert(found[i] == reads[i]);
            lemma_read_flat(e, blanked(got(of, paths[i]), ex), long);
        } else {
            let k = i - reads.len();
            assert(found[i] == marks[k]);
            assert(marks[k] == null_along(of, paths[k], mark_text(nulls), paths.len() == 1));
            reveal_with_fuel(one, 2);
        }
    }
    lemma_first_flat(found);
}

proof fn lemma_first_flat(values: Seq<Value>)
    requires
        forall|i: int| 0 <= i < values.len() ==> one_string(#[trigger] values[i]),
    ensures
        one_string(first_of(values)),
    decreases values.len(),
{
    if values.len() > 0 && values[0] is Missing {
        let rest = values.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies one_string(#[trigger] rest[i]) by {
            assert(rest[i] == values[i + 1]);
        }
        lemma_first_flat(rest);
    }
}

proof fn lemma_first_of_two(a: Value, b: Value)
    ensures
        first_of(seq![a, b]) == if a is Missing {
            b
        } else {
            a
        },
{
    reveal_with_fuel(first_of, 3);
    assert(seq![a, b].drop_first() =~= seq![b]);
    assert(seq![b].drop_first() =~= Seq::empty());
}

/// The `map` that sets the columns sets them as [`set_by`] says, over rows whose module's
/// column holds the object.
proof fn lemma_columns_set(
    names: Names,
    s: Shape,
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    vee: Held,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
)
    requires
        from.len() > 0,
        forall|e: Env, v: Value| #[trigger] vee(e, v) == object_value(v),
        forall|k: int| 0 <= k < to.len() ==> (#[trigger] to[k]).0.len() > 0,
    ensures
        stage_sets_as(
            names,
            marked(s, from, vee),
            to,
            columns_say(from, parts, to, ex, nulls, prefix),
            made_by(set_by(from, parts, to, ex, nulls, prefix)),
        ),
{
    let m = marked(s, from, vee);
    let values = columns_say(from, parts, to, ex, nulls, prefix);
    let does = set_by(from, parts, to, ex, nulls, prefix);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), m, row)]
        has_plans(w, names) && fit(ground(w), m, row) implies {
        let was = event_of(ground(w), m.query, m.cols, row);
        changes(
            ground(w),
            made_by(does),
            was,
            with_all(was, to, values(asked(ground(w), m.query, m.cols, row))),
        )
    } by {
        let g = ground(w);
        let q = asked(g, m.query, m.cols, row);
        let was = event_of(g, m.query, m.cols, row);
        assert(q.env == g.env);
        assert(was(from) == field(q, from));
        assert(value_at(row, object()) == vee(g.env, field(q, from)));
        lemma_cell_read(q, row);
        let v = value_at(row, object());
        assert(read(q, object()) == one(v));
        lemma_one_object(field(q, from));
        assert(read(q, object()) == object_value(was(from)));
        assert(values(q) =~= new_values(g.env, was, from, parts, to, ex, nulls, prefix)) by {
            assert forall|k: int| 0 <= k < to.len() implies values(q)[k] == #[trigger] new_values(
                g.env,
                was,
                from,
                parts,
                to,
                ex,
                nulls,
                prefix,
            )[k] by {
                let name = to[k].0;
                assert(was(name) == field(q, name));
                lemma_first_of_two(
                    first_of(
                        found_of(
                            g.env,
                            read(q, object()),
                            cuts(parts[k]),
                            ex,
                            nulls,
                            said_number(g.env, field(q, from), prefix, to[k].0),
                        ),
                    ),
                    field(q, name),
                );
            }
        }
        let made = does(g, was);
        assert(made == with_all(was, to, values(q)));
        assert(made_by(does)(g, was, made));
        assert(alike(made, made));
    }
}

proof fn lemma_cell_read(q: Asked, row: Record)
    requires
        q.row == row,
    ensures
        read(q, object()) == one(value_at(row, object())),
{
    assert(object() == "$json"@);
    super::super::steps::calls::json_step::lemma_cell_of_object(row);
}

proof fn lemma_one_object(v: Value)
    ensures
        one(object_value(v)) == object_value(v),
{
    reveal_with_fuel(one, 2);
    if parsed_value(v) is List {
        super::super::steps::calls::json_step::lemma_opens_list(v);
    }
}

/// The values of the columns are what fields hold.
proof fn lemma_columns_hold(
    names: Names,
    s: Shape,
    from: Text,
    parts: Seq<Text>,
    name: Text,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
)
    requires
        name.len() > 0,
    ensures
        holds_field(
            names,
            s.query,
            s.cols,
            column_says(from, parts, name, ex, nulls, prefix),
            false,
        ),
{
    let says = column_says(from, parts, name, ex, nulls, prefix);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), super::sound(ground(w), s.query, s.cols, row)]
        has_plans(w, names) && super::sound(ground(w), s.query, s.cols, row) implies {
        let v = says(asked(ground(w), s.query, s.cols, row));
        settled(v) && one_string(v)
    } by {
        let q = asked(ground(w), s.query, s.cols, row);
        let r = first_of(
            found_of(
                q.env,
                read(q, object()),
                cuts(parts),
                ex,
                nulls,
                said_number(q.env, field(q, from), prefix, name),
            ),
        );
        lemma_reads_flat(
            q.env,
            read(q, object()),
            cuts(parts),
            ex,
            nulls,
            said_number(q.env, field(q, from), prefix, name),
        );
        lemma_first_of_two(r, field(q, name));
        lemma_field_settled(ground(w), s.query, s.cols, row, name);
        reveal_with_fuel(one, 2);
    }
}

/// The `map` that sets the columns, over rows whose module's column holds the object,
/// is the stage that does [`set_by`] to each event.
#[verifier::spinoff_prover]
proof fn lemma_columns_flow(
    mapped: formal::Json,
    passed: formal::Json,
    of_set: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    t: Shape,
    kept: May,
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    was_there: Set<Text>,
    still_there: Set<Text>,
    vee: Held,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
)
    requires
        from.len() > 0,
        forall|e: Env, v: Value| #[trigger] vee(e, v) == object_value(v),
        flows(passed, names, marked(s, from, vee), kept),
        s.by == by_keys(Seq::empty(), false),
        t.query == s.query,
        t.cols == sets_in(s.cols, to),
        t.by == s.by,
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) == all_there(was_there, row),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) == all_there(still_there, row),
        forall|n: Text| #[trigger]
            still_there.contains(n) ==> was_there.contains(n) && forall|k: int|
                0 <= k < to.len() ==> (#[trigger] to[k]).0 != n,
        of_set.len() == to.len(),
        forall|k: int| 0 <= k < to.len() ==> (#[trigger] of_set[k]).0@ == column_of(to[k].0),
        forall|k: int|
            0 <= k < to.len() ==> (#[trigger] to[k]).0.len() > 0 && !to[k].1 && can_set(
                s.cols,
                to[k].0,
            ),
        forall|k: int|
            0 <= k < to.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of_set[k]).1,
                column_says(from, parts[k], to[k].0, ex, nulls, prefix),
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(mapped, p) ==> says_map(p, passed, of_set, None, Seq::empty()),
    ensures
        flows(
            mapped,
            names,
            t,
            behind(kept, each_by(made_by(set_by(from, parts, to, ex, nulls, prefix)))),
        ),
{
    let m = marked(s, from, vee);
    let values = columns_say(from, parts, to, ex, nulls, prefix);
    let does = set_by(from, parts, to, ex, nulls, prefix);
    let keys = Seq::<Text>::empty();
    lemma_by_keys(Seq::empty(), false);
    assert(heeds(m.by, keys)) by {
        assert(m.by == by_keys(Seq::empty(), false));
        assert(super::ways::columns(Seq::empty()) =~= keys);
    }
    assert(puts(of_set, to, keys)) by {
        assert forall|i: int| 0 <= i < to.len() implies (#[trigger] of_set[i]).0@ == column_of(
            to[i].0,
        ) by {}
    }
    assert forall|i: int| 0 <= i < to.len() implies can_set(m.cols, (#[trigger] to[i]).0) by {}
    assert forall|k: int| 0 <= k < of_set.len() implies worth_there(
        names,
        m.query,
        m.cols,
        (#[trigger] of_set[k]).1,
        nth(values, k),
    ) by {
        lemma_nth_column(from, parts, to, k, ex, nulls, prefix);
    }
    assert forall|k: int|
        0 <= k < to.len() && (exists|x: means::Term| #[trigger]
            crate::made::says_term(of_set[k].1.formal(), x)) implies holds_field(
        names,
        m.query,
        m.cols,
        nth(values, k),
        (#[trigger] to[k]).1,
    ) by {
        lemma_nth_column(from, parts, to, k, ex, nulls, prefix);
        lemma_columns_hold(names, m, from, parts[k], to[k].0, ex, nulls, prefix);
    }
    lemma_columns_set(names, s, from, parts, to, vee, ex, nulls, prefix);
    assert forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), m, row), (t.also)(ground(w), new)]
        has_plans(w, names) && fit(ground(w), m, row) && is_behind(
            row,
            new,
            of_set,
            values(asked(ground(w), m.query, m.cols, row)),
            None,
            Seq::empty(),
        ) implies (t.also)(ground(w), new) by {
        assert((s.also)(ground(w), row));
        assert(all_there(was_there, row));
        assert forall|n: Text| #[trigger] still_there.contains(n) implies !(value_at(
            new,
            column_of(n),
        ) is Missing) by {
            lemma_puts(of_set, to, keys, column_of(n));
            lemma_last_name(to, n);
            lemma_columns_apart(n, n);
            assert(was_there.contains(n));
        }
    }
    assert forall|q: Asked| (#[trigger] values(q)).len() == of_set.len() by {}
    lemma_puts_flows(
        mapped,
        passed,
        of_set,
        names,
        m,
        t.also,
        kept,
        keys,
        to,
        values,
        made_by(does),
    );
    assert(Shape { cols: sets_in(m.cols, to), also: t.also, ..m } =~= t);
}

proof fn lemma_nth_column(
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    k: int,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
)
    requires
        0 <= k < to.len(),
    ensures
        nth(columns_say(from, parts, to, ex, nulls, prefix), k) =~= column_says(
            from,
            parts[k],
            to[k].0,
            ex,
            nulls,
            prefix,
        ),
{
    assert forall|q: Asked| #[trigger]
        nth(columns_say(from, parts, to, ex, nulls, prefix), k)(q) == column_says(
            from,
            parts[k],
            to[k].0,
            ex,
            nulls,
            prefix,
        )(q) by {}
}

/// Whether the filter keeps an event: `said` of what it is asked.
pub(in crate::cql) open spec fn kept_by(from: Text) -> spec_fn(Asked) -> bool {
    |q: Asked|
        second(q.env, open_name("json_invalid"@)) ==> there_is(one(object_value(field(q, from))))
}

/// The object is put in the module's column, and what is not JSON may drop.
#[verifier::spinoff_prover]
proof fn lemma_object_filtered(
    input: formal::Json,
    put: formal::Json,
    passed: formal::Json,
    of_put: Seq<(String, Term)>,
    test: Predicate,
    names: Names,
    s: Shape,
    may: May,
    from: Text,
    vee: Held,
)
    requires
        from.len() > 0,
        forall|e: Env, v: Value| #[trigger] vee(e, v) == object_value(v),
        flows(input, names, s, may),
        closed(may),
        s.by == by_keys(Seq::empty(), false),
        of_the_query(s),
        of_put.len() == 1,
        of_put[0].0@ == object(),
        forall|p: means::Plan| #[trigger]
            says_plan(put, p) ==> says_map(p, input, of_put, None, Seq::empty()),
        worth_there(names, s.query, s.cols, of_put[0].1, |q: Asked| object_value(field(q, from))),
        forall|p: means::Plan| #[trigger]
            says_plan(passed, p) ==> (p matches means::Plan::Filter { input: q, condition }
                && says_plan(put, *q) && says_predicate(test.formal(), condition)),
        forall|w: World, here: opentide_semantics::env::Scope|
            has_plans(w, names) ==> #[trigger] true_when(
                w,
                test,
                here,
                kept_object(w.env, here.row),
            ),
    ensures
        flows(
            passed,
            names,
            marked(s, from, vee),
            behind(may, passing(s.query, s.cols, kept_by(from))),
        ),
{
    let said = kept_by(from);
    lemma_by_keys(Seq::empty(), false);
    lemma_unchanged(may, unchanged());
    assert((|q: Asked| vee(q.env, field(q, from))) =~= (|q: Asked| object_value(field(q, from))));
    lemma_object_put(put, input, of_put, names, s, may, from, vee);
    let m = marked(s, from, vee);
    assert(flows(put, names, m, may));
    // The filter.
    assert forall|w: World, here: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] fit(ground(w), m, here.row) implies true_when(
        w,
        test,
        here,
        said(asked(ground(w), m.query, m.cols, here.row)),
    ) by {
        let q = asked(ground(w), m.query, m.cols, here.row);
        assert(q.env == w.env);
        assert(value_at(here.row, object()) == object_value(field(q, from)));
        assert(true_when(w, test, here, kept_object(w.env, here.row)));
    }
    lemma_filtered_fit(passed, put, names, m, may, test, said);
}

/// Two events alike in their fields are alike behind the `map`.
proof fn lemma_set_alike(
    g: Ground,
    a: Event,
    b: Event,
    from: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    ex: bool,
    nulls: Nulls,
    prefix: Text,
)
    requires
        from.len() > 0,
        alike(a, b),
    ensures
        alike(
            set_by(from, parts, to, ex, nulls, prefix)(g, a),
            set_by(from, parts, to, ex, nulls, prefix)(g, b),
        ),
{
    assert forall|name: Text| name.len() > 0 implies #[trigger] set_by(
        from,
        parts,
        to,
        ex,
        nulls,
        prefix,
    )(g, a)(name) == #[trigger] set_by(from, parts, to, ex, nulls, prefix)(g, b)(name) by {
        lemma_last_name(to, name);
        assert(a(from) == b(from));
        assert(a(name) == b(name));
        let i = last_of(super::layouts::columns_of(to), column_of(name));
        if i >= 0 {
            assert(to[i].0 == name);
        }
    }
}

/// A `map` of [`set_by`] behind that filter is `parseJson()`.
#[verifier::spinoff_prover]
proof fn lemma_plain_means(
    gone: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    from: Text,
    prefix: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    named: spec_fn(Text) -> bool,
    ex: bool,
    nulls: Nulls,
)
    requires
        parts.len() == to.len(),
        forall|k: int| 0 <= k < to.len() ==> split_of(prefix, (#[trigger] to[k]).0, parts[k]),
        from.len() > 0,
        forall|k: int| 0 <= k < to.len() ==> plain_under(prefix, (#[trigger] to[k]).0),
        forall|name: Text|
            name.len() > 0 && #[trigger] named(name) && super::super::stages::parsed::under(
                prefix,
                name,
            ) ==> exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name,
        flows(
            gone,
            names,
            t,
            behind(
                behind(may, passing(s.query, s.cols, kept_by(from))),
                each_by(made_by(set_by(from, parts, to, ex, nulls, prefix))),
            ),
        ),
    ensures
        flows(
            gone,
            names,
            t,
            behind(
                may,
                on_named(each_zero_or_one(json_gives(from, prefix, nulls, ex, false)), named),
            ),
        ),
{
    hide(json_gives);
    hide(read_value);
    hide(new_value);
    hide(set_by);
    hide(plain_under);
    hide(split_of);
    hide(object_value);
    let said = kept_by(from);
    let does = set_by(from, parts, to, ex, nulls, prefix);
    let gives = json_gives(from, prefix, nulls, ex, false);
    assert forall|g: Ground, x: Event|
        #![trigger genuine(g, s.query, s.cols, x)]
        genuine(g, s.query, s.cols, x) implies if said(asked(g, s.query, s.cols, row_of(x))) {
        allows_alike(gives, does, named, g, x)
    } else {
        gives(g, x, None)
    } by {
        let q = asked(g, s.query, s.cols, row_of(x));
        assert(x(from) == field(q, from));
        let keeps = said(q);
        if !keeps {
            assert(!an_object(field(q, from))) by {
                if an_object(field(q, from)) {
                    super::super::steps::calls::json_step::lemma_object_there(field(q, from));
                }
            }
        }
        lemma_plain_allowed(g, x, from, prefix, parts, to, named, keeps, ex, nulls);
    }
    assert forall|g: Ground, a: Event, b: Event|
        #![trigger does(g, a), does(g, b)]
        alike(a, b) implies alike(does(g, a), does(g, b)) by {
        lemma_set_alike(g, a, b, from, parts, to, ex, nulls, prefix);
    }
    lemma_filtered_named(gone, names, t, may, s.query, s.cols, said, does, gives, named);
}

/// The nodes are `parseJson()` as far as the names that a later stage reads, and those
/// outside the prefix, go.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_plain_nodes(
    input: formal::Json,
    put: formal::Json,
    passed: formal::Json,
    mapped: formal::Json,
    gone: formal::Json,
    of_put: Seq<(String, Term)>,
    test: Predicate,
    of_set: Seq<(String, Term)>,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    from: Text,
    prefix: Text,
    parts: Seq<Seq<Text>>,
    to: Seq<(Text, bool)>,
    was_there: Set<Text>,
    still_there: Set<Text>,
    named: spec_fn(Text) -> bool,
    ex: bool,
    nulls: Nulls,
)
    requires
        parts.len() == to.len(),
        forall|k: int| 0 <= k < to.len() ==> split_of(prefix, (#[trigger] to[k]).0, parts[k]),
        from.len() > 0,
        flows(input, names, s, may),
        closed(may),
        s.by == by_keys(Seq::empty(), false),
        of_the_query(s),
        of_the_query(t),
        t.query == s.query,
        t.cols == sets_in(s.cols, to),
        t.by == s.by,
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) == all_there(was_there, row),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) == all_there(still_there, row),
        forall|n: Text| #[trigger]
            still_there.contains(n) ==> was_there.contains(n) && forall|k: int|
                0 <= k < to.len() ==> (#[trigger] to[k]).0 != n,
        of_put.len() == 1,
        of_put[0].0@ == object(),
        forall|p: means::Plan| #[trigger]
            says_plan(put, p) ==> says_map(p, input, of_put, None, Seq::empty()),
        worth_there(names, s.query, s.cols, of_put[0].1, |q: Asked| object_value(field(q, from))),
        forall|p: means::Plan| #[trigger]
            says_plan(passed, p) ==> (p matches means::Plan::Filter { input: q, condition }
                && says_plan(put, *q) && says_predicate(test.formal(), condition)),
        forall|w: World, here: opentide_semantics::env::Scope|
            has_plans(w, names) ==> #[trigger] true_when(
                w,
                test,
                here,
                kept_object(w.env, here.row),
            ),
        of_set.len() == to.len(),
        forall|k: int| 0 <= k < to.len() ==> (#[trigger] of_set[k]).0@ == column_of(to[k].0),
        forall|k: int|
            0 <= k < to.len() ==> plain_under(prefix, (#[trigger] to[k]).0) && !to[k].1 && can_set(
                s.cols,
                to[k].0,
            ),
        forall|k: int|
            0 <= k < to.len() ==> worth_there(
                names,
                s.query,
                s.cols,
                (#[trigger] of_set[k]).1,
                column_says(from, parts[k], to[k].0, ex, nulls, prefix),
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(mapped, p) ==> says_map(p, passed, of_set, None, Seq::empty()),
        forall|p: means::Plan| #[trigger]
            says_plan(gone, p) ==> says_map(
                p,
                mapped,
                Seq::<(String, Term)>::empty(),
                None,
                seq![object()],
            ),
        forall|name: Text|
            name.len() > 0 && #[trigger] named(name) && super::super::stages::parsed::under(
                prefix,
                name,
            ) ==> exists|k: int| 0 <= k < to.len() && (#[trigger] to[k]).0 == name,
    ensures
        flows(
            gone,
            names,
            t,
            behind(
                may,
                on_named(each_zero_or_one(json_gives(from, prefix, nulls, ex, false)), named),
            ),
        ),
{
    hide(json_gives);
    hide(read_value);
    hide(object_value);
    hide(column_says);
    hide(all_there);
    let vee: Held = |e: Env, v: Value| object_value(v);
    let said = kept_by(from);
    lemma_object_filtered(input, put, passed, of_put, test, names, s, may, from, vee);
    let kept = behind(may, passing(s.query, s.cols, said));
    assert forall|k: int| 0 <= k < to.len() implies (#[trigger] to[k]).0.len() > 0 by {
        assert(plain_under(prefix, to[k].0));
    }
    lemma_unchanged(may, unchanged());
    // The columns.
    let does = set_by(from, parts, to, ex, nulls, prefix);
    lemma_columns_flow(
        mapped,
        passed,
        of_set,
        names,
        s,
        t,
        kept,
        from,
        parts,
        to,
        was_there,
        still_there,
        vee,
        ex,
        nulls,
        prefix,
    );
    let full = behind(kept, each_by(made_by(does)));
    lemma_own_gone(gone, mapped, names, t, t, full);
    super::chain::lemma_behind_closed(kept, each_by(made_by(does)));
    lemma_unchanged(full, unchanged());
    lemma_plain_means(gone, names, s, t, may, from, prefix, parts, to, named, ex, nulls);
}

} // verus!
