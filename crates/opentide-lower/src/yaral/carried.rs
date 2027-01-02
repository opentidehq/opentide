//! What a join takes of the rows of one input: the columns that the input made, each under the
//! variable's name, and those of the placeholders under their own.
//!
//! What is proved ([`lemma_carried_rows`]): the plan has one row for each row of the input's,
//! with the same event behind it, and under the variable's name every column that the input has
//! by then (`fits::has`), its `$id` and `$time` where its source has them, and the interval of an
//! entity, each with its value; and each placeholder's column as it was.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{names_it, staying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, holds, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside::{gives_some, lemma_value_in, value_in};
use super::columns::begins_ph;
#[cfg(verus_keep_ghost)]
use super::columns::reads;
use super::fields::{Input, Source};
#[cfg(verus_keep_ghost)]
use super::fits::has;
use super::named::Names;
#[cfg(verus_keep_ghost)]
use super::own_rows::lemma_found;
#[cfg(verus_keep_ghost)]
use super::steps::{just, lemma_map_read, listed_names, map_members};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, each_pair, lemma_dressed_term, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};

/// The columns of one input that are carried: those it made, and those that its source has.
#[verus_spec(r =>
    ensures
        forall|name: Seq<char>| is_carried(*one, name) ==> #[trigger] r.has(name),
        forall|name: Seq<char>| #[trigger] r.has(name) <==> is_listed(*one, name),
)]
pub(super) fn names_of(one: &Input) -> Names {
    let mut names = Names::none();
    let mut d = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            d <= one.depths@.len(),
            forall|i: int, k: int|
                0 <= i < d && 0 <= k < one.depths@[i].0@.len() ==> names.has(
                    (#[trigger] one.depths@[i].0@[k]).0@,
                ),
            forall|name: Seq<char>| #[trigger] names.has(name) ==> one.sets(name),
        decreases one.depths@.len() - d,
    ))]
    while d < one.depths.len() {
        let set = &one.depths[d].0;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                d < one.depths@.len(),
                set@ == one.depths@[d as int].0@,
                k <= set@.len(),
                forall|i: int, k: int|
                    0 <= i < d && 0 <= k < one.depths@[i].0@.len() ==> names.has(
                        (#[trigger] one.depths@[i].0@[k]).0@,
                    ),
                forall|i: int| 0 <= i < k ==> names.has((#[trigger] set@[i]).0@),
                forall|name: Seq<char>| #[trigger] names.has(name) ==> one.sets(name),
            decreases set@.len() - k,
        ))]
        while k < set.len() {
            names.insert(set[k].0.clone());
            k += 1;
        }
        d += 1;
    }
    proof! {
        assert forall|name: Seq<char>| one.sets(name) implies #[trigger] names.has(name) by {
            let (i, k) = choose|i: int, k: int|
                0 <= i < one.depths@.len() && 0 <= k < one.depths@[i].0@.len() && (
                #[trigger] one.depths@[i].0@[k]).0@ == name;
        }
    }
    if matches!(one.source, Source::Graph) {
        names.insert("metadata.interval.start_time".to_owned());
        names.insert("metadata.interval.end_time".to_owned());
    }
    if matches!(
        one.source,
        Source::Graph | Source::Table(_) | Source::Stage(_)
    ) {
        let table = one.table.listed();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= table@.len(),
                forall|name: Seq<char>| one.sets(name) ==> #[trigger] names.has(name),
                one.source is Graph ==> names.has("metadata.interval.start_time"@) && names.has(
                    "metadata.interval.end_time"@,
                ),
                forall|i: int| 0 <= i < k ==> names.has((#[trigger] table@[i])@),
                forall|name: Seq<char>| #[trigger] names.has(name) ==> is_listed(*one, name),
                one.source is Graph || one.source is Table || one.source is Stage,
                forall|name: Seq<char>| one.table.has(name) == exists|k: int| 0 <= k < table@.len() && (#[trigger] table@[k])@ == name,
            decreases table@.len() - k,
        ))]
        while k < table.len() {
            names.insert(table[k].clone());
            k += 1;
        }
    }
    if matches!(
        one.source,
        Source::Events | Source::Detections | Source::Stage(_)
    ) {
        names.insert("$id".to_owned());
        names.insert("$time".to_owned());
        names.insert("$ws".to_owned());
        names.insert("$we".to_owned());
    }
    names
}

/// The rows of one input for a join: the columns under the variable's name, `mark` as the
/// column that tells its rows apart or says that one is there, and the placeholders' columns, `bound`.
#[verus_spec(r =>
    ensures
        carries(*one, r.formal(), plan.formal(), mark, bound@),
)]
pub(super) fn carried(
    one: &Input,
    plan: Plan,
    mark: Option<(String, Term)>,
    bound: Vec<String>,
    at: ByteSpan,
) -> Plan {
    let held = names_of(one);
    let names = held.listed();
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < set@.len() ==> of_input(*one, #[trigger] set@[k]),
            forall|n: int|
                0 <= n < i && !"$ph."@.is_prefix_of((#[trigger] names@[n])@) ==> is_set(
                    set@,
                    above(*one, names@[n]@),
                ),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        if !begins_ph(name) {
            proof_decl! { let ghost before = set@; }
            set.push((under(one, name), column_term(name, at)));
            proof! {
                lemma_pushed(before, set@[before.len() as int]);
                assert(set@ =~= before.push(set@[before.len() as int]));
                assert(of_name(*one, set@[before.len() as int], name@));
            }
        }
        i += 1;
    }
    proof_decl! { let ghost first = set@; }
    if let Some(mark) = mark {
        set.push((under(one, mark.0.as_str()), mark.1));
        proof! {
            lemma_pushed(first, set@[first.len() as int]);
            assert(set@ =~= first.push(set@[first.len() as int]));
        }
    }
    proof_decl! { let ghost second = set@; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bound@.len(),
            second.len() <= set@.len(),
            forall|k: int| 0 <= k < second.len() ==> #[trigger] set@[k] == second[k],
            forall|k: int| second.len() <= k < set@.len() ==> of_bound(bound@, #[trigger] set@[k]),
            forall|name: Seq<char>| is_set(second, name) ==> #[trigger] is_set(set@, name),
            forall|n: int| 0 <= n < i ==> is_set(set@, (#[trigger] bound@[n])@),
        decreases bound@.len() - i,
    ))]
    while i < bound.len() {
        proof_decl! { let ghost before = set@; }
        set.push((bound[i].clone(), column_term(bound[i].as_str(), at)));
        proof! {
            lemma_pushed(before, set@[before.len() as int]);
            assert(set@ =~= before.push(set@[before.len() as int]));
            assert(set@[before.len() as int].0@ == bound@[i as int]@);
        }
        i += 1;
    }
    proof_decl! { let ghost whole = set@; }
    let keep: Vec<String> = Vec::new();
    proof_decl! { let ghost none = keep@; }
    let made = plan.project(set, keep);
    proof_decl! { let ghost bare = made.formal(); }
    let r = made.at(at, &[]);
    proof! {
        assert(each(none)->List_0 =~= listed_names(Seq::empty())->List_0);
        assert(first.len() <= second.len() <= whole.len());
        assert forall|k: int| 0 <= k < whole.len() implies of_input(*one, #[trigger] whole[k])
            || of_mark(*one, whole[k], mark) || of_bound(bound@, whole[k]) by {
            if k < first.len() {
                assert(second[k] == first[k]);
            }
        }
        assert forall|name: Seq<char>| #[trigger] is_carried(*one, name) && !"$ph."@.is_prefix_of(
            name,
        ) implies is_set(whole, above(*one, name)) by {
            assert(held.has(name));
            let n = choose|n: int| 0 <= n < names@.len() && (#[trigger] names@[n])@ == name;
            assert(is_set(first, above(*one, names@[n]@)));
        }
        assert(takes(*one, whole, mark, bound@));
        let members = map_members(plan.formal(), whole, "keep"@, Seq::empty());
        assert(members =~= seq![("input"@, plan.formal()), ("set"@, each_pair(whole)), ("keep"@, each(none))]);
        assert(dressed(r.formal(), bare));
        assert(super::steps::is_step(r.formal(), "map"@, members));
    }
    r
}

/// A column of an input under the variable's name.
#[verus_spec(r =>
    ensures
        r@ == above(*one, name@),
)]
pub(super) fn under(one: &Input, name: &str) -> String {
    let mut out = one.shown.as_str().to_owned();
    out.push('.');
    out.push_str(name);
    proof! {
        reveal_strlit(".");
        assert(out@ =~= one.shown@ + "."@ + name@);
    }
    out
}

/// A column of the row.
#[verus_spec(r =>
    ensures
        reads(r, means::Term::Field(name@, None)),
)]
pub(super) fn column_term(name: &str, at: ByteSpan) -> Term {
    let bare = Term::field(name, None);
    proof_decl! { let ghost given = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
            == means::Term::Field(name@, None) by {
            lemma_dressed_term(r.formal(), given, x);
        }
    }
    r
}

verus! {

/// Whether a name is one of those that [`names_of`] gives: one that the input sets, or one that
/// its source has. Of a stage it may set one that [`is_carried`] does not have.
pub(super) open spec fn is_listed(one: Input, name: Text) -> bool {
    ||| one.sets(name)
    ||| is_carried(one, name)
}

/// Whether an input has a column that a join carries: one that it made or its source has.
pub(super) open spec fn is_carried(one: Input, name: Text) -> bool {
    ||| has(one, name)
    ||| (one.source is Graph || one.source is Table || one.source is Stage) && one.table.has(name)
    ||| one.source is Graph && (name == "metadata.interval.start_time"@ || name
        == "metadata.interval.end_time"@)
    ||| (one.source is Events || one.source is Detections || one.source is Stage) && (name == "$id"@
        || name == "$time"@ || name == "$ws"@ || name == "$we"@)
}

/// The name of a column of an input above it.
pub(super) open spec fn above(one: Input, name: Text) -> Text {
    one.shown@ + "."@ + name
}

/// Whether a column is that of an input with this name.
spec fn of_name(one: Input, c: (String, Term), name: Text) -> bool {
    c.0@ == above(one, name) && reads(c.1, means::Term::Field(name, None))
}

/// Whether a column is one of an input's.
spec fn of_input(one: Input, c: (String, Term)) -> bool {
    exists|name: Text| #[trigger] of_name(one, c, name)
}

/// Whether a column is the one that says that the row is there.
spec fn of_mark(one: Input, c: (String, Term), mark: Option<(String, Term)>) -> bool {
    mark matches Some(m) && m.1 == c.1 && c.0@ == above(one, m.0@)
}

/// Whether a column is a placeholder's.
spec fn of_bound(bound: Seq<String>, c: (String, Term)) -> bool {
    exists|n: int|
        0 <= n < bound.len() && c.0@ == (#[trigger] bound[n])@ && reads(
            c.1,
            means::Term::Field(bound[n]@, None),
        )
}

/// Whether some columns have one of this name.
spec fn is_set(set: Seq<(String, Term)>, name: Text) -> bool {
    exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == name
}

/// One column more.
proof fn lemma_pushed(set: Seq<(String, Term)>, c: (String, Term))
    ensures
        forall|name: Text| is_set(set, name) ==> #[trigger] is_set(set.push(c), name),
        is_set(set.push(c), c.0@),
{
    assert(set.push(c)[set.len() as int] == c);
    assert forall|name: Text| is_set(set, name) implies #[trigger] is_set(set.push(c), name) by {
        let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == name;
        assert(set.push(c)[k] == set[k]);
    }
}

/// Whether some columns are those that a join takes of an input.
spec fn takes(
    one: Input,
    set: Seq<(String, Term)>,
    mark: Option<(String, Term)>,
    bound: Seq<String>,
) -> bool {
    &&& forall|k: int|
        0 <= k < set.len() ==> of_input(one, #[trigger] set[k]) || of_mark(one, set[k], mark)
            || of_bound(bound, set[k])
    &&& forall|name: Text| #[trigger]
        is_carried(one, name) && !"$ph."@.is_prefix_of(name) ==> is_set(set, above(one, name))
    &&& mark matches Some(m) ==> is_set(set, above(one, m.0@))
    &&& forall|n: int| 0 <= n < bound.len() ==> is_set(set, (#[trigger] bound[n])@)
}

/// Whether a plan has the rows of another with the columns that a join takes, and no other.
pub(super) closed spec fn carries(
    one: Input,
    j: formal::Json,
    from: formal::Json,
    mark: Option<(String, Term)>,
    bound: Seq<String>,
) -> bool {
    exists|set: Seq<(String, Term)>| #[trigger]
        takes(one, set, mark, bound) && super::steps::is_step(
            j,
            "map"@,
            map_members(from, set, "keep"@, Seq::empty()),
        )
}

/// A join takes the same columns by any names that read the same.
pub(super) proof fn lemma_carries_alike(
    one: Input,
    j: formal::Json,
    from: formal::Json,
    mark: Option<(String, Term)>,
    a: Seq<String>,
    b: Seq<String>,
)
    requires
        carries(one, j, from, mark, a),
        a.len() == b.len(),
        forall|k: int| 0 <= k < a.len() ==> (#[trigger] a[k])@ == b[k]@,
    ensures
        carries(one, j, from, mark, b),
{
    let set = choose|set: Seq<(String, Term)>| #[trigger]
        takes(one, set, mark, a) && super::steps::is_step(
            j,
            "map"@,
            map_members(from, set, "keep"@, Seq::empty()),
        );
    assert forall|k: int| 0 <= k < set.len() implies of_input(one, #[trigger] set[k]) || of_mark(
        one,
        set[k],
        mark,
    ) || of_bound(b, set[k]) by {
        if of_bound(a, set[k]) {
            let n = choose|n: int|
                0 <= n < a.len() && set[k].0@ == (#[trigger] a[n])@ && reads(
                    set[k].1,
                    means::Term::Field(a[n]@, None),
                );
            assert(b[n]@ == a[n]@);
        }
    }
    assert forall|n: int| 0 <= n < b.len() implies is_set(set, (#[trigger] b[n])@) by {
        assert(a[n]@ == b[n]@);
    }
    assert(takes(one, set, mark, b));
}

/// Whether a row has under the variable's name what the row of the input has, and what the
/// placeholders hold under theirs.
pub(super) open spec fn carried_row(
    one: Input,
    bound: Seq<String>,
    row: Record,
    is: Record,
) -> bool {
    &&& forall|name: Text| #[trigger]
        is_carried(one, name) && !"$ph."@.is_prefix_of(name) ==> has_as(
            is,
            above(one, name),
            row,
            name,
        )
    &&& forall|n: int| 0 <= n < bound.len() ==> has_as(is, (#[trigger] bound[n])@, row, bound[n]@)
}

/// Whether a row has under one name what another has under another.
pub(super) open spec fn has_as(is: Record, name: Text, row: Record, was: Text) -> bool {
    holds(is, name) && value_at(is, name) == one(column(Value::Map(row), was))
}

/// The columns of the rows that a join takes of an input, and no other.
pub(super) open spec fn only_carried(one: Input, bound: Seq<String>, is: Record) -> bool {
    forall|name: Text| #[trigger]
        holds(is, name) ==> (exists|of: Text| name == #[trigger] above(one, of)) || exists|n: int|
            0 <= n < bound.len() && name == (#[trigger] bound[n])@
}

/// What a join reads of an input: a row for each of its rows, in their order, with the same
/// events behind it, the columns of the input under the variable's name, and those of the
/// placeholders under their own.
///
/// The name of a variable starts with no `$` (its sign is not part of it) and that of a
/// placeholder's column does, so neither is taken for the other.
pub(super) proof fn lemma_carried_rows(
    w: World,
    input: Input,
    mark: Option<(String, Term)>,
    bound: Seq<String>,
    from: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
) -> (source: (means::Plan, Scope))
    requires
        carries(input, j, from, mark, bound),
        says_plan(j, p),
        input.shown@.len() > 0 ==> input.shown@[0] != '$',
        forall|n: int| 0 <= n < bound.len() ==> "$ph."@.is_prefix_of((#[trigger] bound[n])@),
        mark matches Some(m) ==> forall|s: Scope| #[trigger] gives_some(w, m.1, s),
        mark matches Some(m) ==> !is_carried(input, m.0@),
    ensures
        says_plan(from, source.0),
        within(source.1, at),
        match table(w, source.0, source.1) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|i: int|

                0 <= i < rows.len() ==> (#[trigger] out[i]).behind == rows[i].behind && carried_row(
                    input,
                    bound,
                    rows[i].row,
                    out[i].row,
                ) && only_carried(input, bound, out[i].row),
        },
{
    let set = choose|set: Seq<(String, Term)>| #[trigger]
        takes(input, set, mark, bound) && super::steps::is_step(
            j,
            "map"@,
            map_members(from, set, "keep"@, Seq::empty()),
        );
    lemma_map_read(j, from, set, true, Seq::empty(), p);
    let source = *p->Map_input;
    let named = p->Map_set;
    let (keep, drop) = (p->Map_keep, p->Map_drop);
    let values = |row: Record|
        Seq::new(named.len(), |k: int| value_in(w, set[k].1, Scope { row, ..at }));
    let good = |row: Record| true;
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < named.len() implies #[trigger] gives(
        w,
        named[k].1,
        here,
        values(here.row)[k],
    ) by {
        let there = Scope { row: here.row, ..at };
        assert(named[k].0 == set[k].0@);
        assert(gives_some(w, set[k].1, there)) by {
            lemma_set_gives(w, input, set, mark, bound, k, there);
        }
        let v = choose|v: Value| #[trigger] worth(w, set[k].1, there, v);
        lemma_value_in(w, set[k].1, named[k].1, there, here, v);
    }
    lemma_map_on(w, p, at, values, good);
    if let Ok(rows) = table(w, source, at.part(0)) {
        let out = table(w, p, at)->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] out[i]).behind
            == rows[i].behind && carried_row(input, bound, rows[i].row, out[i].row) && only_carried(
            input,
            bound,
            out[i].row,
        ) by {
            let row = rows[i].row;
            let more = Seq::new(named.len(), |k: int| (named[k].0, values(row)[k]));
            assert(out[i].row == set_on(row, named, keep, drop, values(row)));
            lemma_none_stay(row, drop);
            assert(out[i].row == opentide_semantics::value::over(Seq::empty(), more));
            assert forall|k: int| 0 <= k < more.len() implies (#[trigger] more[k]).0 == set[k].0@
                && forall|name: Text| #[trigger]
                reads(set[k].1, means::Term::Field(name, None)) ==> more[k].1 == one(
                    column(Value::Map(row), name),
                ) by {
                assert(named[k].0 == set[k].0@);
                let there = Scope { row, ..at };
                assert forall|name: Text| #[trigger]
                    reads(set[k].1, means::Term::Field(name, None)) implies more[k].1 == one(
                    column(Value::Map(row), name),
                ) by {
                    let v = one(column(Value::Map(row), name));
                    lemma_field_gives(w, set[k].1, name, there);
                    lemma_value_in(w, set[k].1, named[k].1, there, there, v);
                }
            }
            lemma_row_carried(input, set, mark, bound, row, more);
        }
    }
    (source, at.part(0))
}

/// Nothing of a row stays where nothing is kept.
proof fn lemma_none_stay(row: Record, drop: means::Naming)
    ensures
        staying(row, Some(just(Seq::empty())), drop) == Seq::<(Text, Value)>::empty(),
{
    let keep = Some(just(Seq::empty()));
    let f = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    let left = row.filter(f);
    assert(staying(row, keep, drop) == left);
    if left.len() > 0 {
        row.lemma_filter_contains_rev(f, left[0]);
        assert(f(left[0]));
        assert(false);
    }
    assert(left =~= Seq::empty());
}

/// A column's term has the value of the column.
pub(super) proof fn lemma_field_gives(w: World, of: Term, name: Text, s: Scope)
    requires
        reads(of, means::Term::Field(name, None)),
    ensures
        worth(w, of, s, one(column(Value::Map(s.row), name))),
{
    let v = one(column(Value::Map(s.row), name));
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        v,
    ) by {
        lemma_plain_gives(w, x, s, v);
    }
}

/// Each column that a join takes has some value.
proof fn lemma_set_gives(
    w: World,
    input: Input,
    set: Seq<(String, Term)>,
    mark: Option<(String, Term)>,
    bound: Seq<String>,
    k: int,
    s: Scope,
)
    requires
        takes(input, set, mark, bound),
        0 <= k < set.len(),
        mark matches Some(m) ==> forall|s: Scope| #[trigger] gives_some(w, m.1, s),
    ensures
        gives_some(w, set[k].1, s),
{
    if of_input(input, set[k]) {
        let name = choose|name: Text| #[trigger] of_name(input, set[k], name);
        lemma_field_gives(w, set[k].1, name, s);
    } else if of_bound(bound, set[k]) {
        let n = choose|n: int|
            0 <= n < bound.len() && set[k].0@ == (#[trigger] bound[n])@ && reads(
                set[k].1,
                means::Term::Field(bound[n]@, None),
            );
        lemma_field_gives(w, set[k].1, bound[n]@, s);
    }
}

/// Two columns of an input with one name above it are one.
proof fn lemma_above_once(input: Input, a: Text, b: Text)
    requires
        above(input, a) == above(input, b),
    ensures
        a == b,
{
    let n = input.shown@.len() + "."@.len();
    assert(above(input, a).skip(n as int) =~= a);
    assert(above(input, b).skip(n as int) =~= b);
}

/// The row that the columns make.
proof fn lemma_row_carried(
    input: Input,
    set: Seq<(String, Term)>,
    mark: Option<(String, Term)>,
    bound: Seq<String>,
    row: Record,
    more: Record,
)
    requires
        takes(input, set, mark, bound),
        input.shown@.len() > 0 ==> input.shown@[0] != '$',
        forall|n: int| 0 <= n < bound.len() ==> "$ph."@.is_prefix_of((#[trigger] bound[n])@),
        mark matches Some(m) ==> !is_carried(input, m.0@),
        more.len() == set.len(),
        forall|k: int|
            0 <= k < more.len() ==> (#[trigger] more[k]).0 == set[k].0@ && forall|name: Text|
             #[trigger]
                reads(set[k].1, means::Term::Field(name, None)) ==> more[k].1 == one(
                    column(Value::Map(row), name),
                ),
    ensures
        carried_row(input, bound, row, opentide_semantics::value::over(Seq::empty(), more)),
        only_carried(input, bound, opentide_semantics::value::over(Seq::empty(), more)),
{
    let is = opentide_semantics::value::over(Seq::empty(), more);
    assert forall|name: Text|
        #![trigger is_set(set, name)]
        #![trigger holds(is, name)]
        holds(is, name) == is_set(set, name) && value_at(is, name) == value_at(more, name) by {
        lemma_over(Seq::empty(), more, name);
        lemma_found(more, name);
        if is_set(set, name) {
            let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == name;
            assert(more[k].0 == name);
        }
        if holds(more, name) {
            assert(more[opentide_semantics::value::place(more, name)].0 == name);
        }
    }
    assert forall|name: Text| #[trigger]
        is_carried(input, name) && !"$ph."@.is_prefix_of(name) implies has_as(
        is,
        above(input, name),
        row,
        name,
    ) by {
        let full = above(input, name);
        assert(is_set(set, full));
        lemma_found(more, full);
        let k = opentide_semantics::value::place(more, full);
        let there = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == full;
        assert(more[there].0 == full);
        assert(more[k].0 == full && value_at(more, full) == more[k].1);
        assert(!of_bound(bound, set[k])) by {
            lemma_apart(input, name, bound, set[k]);
        }
        if of_mark(input, set[k], mark) {
            lemma_above_once(input, name, (mark->0).0@);
        }
        let other = choose|other: Text| #[trigger] of_name(input, set[k], other);
        lemma_above_once(input, name, other);
    }
    assert forall|n: int| 0 <= n < bound.len() implies has_as(
        is,
        (#[trigger] bound[n])@,
        row,
        bound[n]@,
    ) by {
        let full = bound[n]@;
        assert(is_set(set, full));
        lemma_found(more, full);
        let k = opentide_semantics::value::place(more, full);
        let there = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == full;
        assert(more[there].0 == full);
        assert(more[k].0 == full && value_at(more, full) == more[k].1);
        assert(set[k].0@ == full);
        if of_input(input, set[k]) {
            let other = choose|other: Text| #[trigger] of_name(input, set[k], other);
            lemma_not_above(input, other, full);
        }
        if of_mark(input, set[k], mark) {
            lemma_not_above(input, (mark->0).0@, full);
        }
        assert(of_bound(bound, set[k]));
    }
    assert forall|name: Text| #[trigger] holds(is, name) implies (exists|of: Text|
        name == #[trigger] above(input, of)) || exists|n: int|
        0 <= n < bound.len() && name == (#[trigger] bound[n])@ by {
        assert(is_set(set, name));
        let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == name;
        if of_input(input, set[k]) {
            let other = choose|other: Text| #[trigger] of_name(input, set[k], other);
            assert(name == above(input, other));
        } else if of_mark(input, set[k], mark) {
            assert(name == above(input, (mark->0).0@));
        }
    }
}

/// A column of an input is no placeholder's.
pub(super) proof fn lemma_not_above(input: Input, of: Text, name: Text)
    requires
        input.shown@.len() > 0 ==> input.shown@[0] != '$',
        "$ph."@.is_prefix_of(name),
    ensures
        name != above(input, of),
{
    reveal_strlit("$ph.");
    reveal_strlit(".");
    assert(name.subrange(0, 4)[0] == '$');
    assert(name[0] == '$');
    let full = above(input, of);
    if input.shown@.len() > 0 {
        assert(full[0] == input.shown@[0]);
    } else {
        assert(full[0] == '.');
    }
}

/// So neither is one of the columns that a join takes.
proof fn lemma_apart(input: Input, name: Text, bound: Seq<String>, c: (String, Term))
    requires
        input.shown@.len() > 0 ==> input.shown@[0] != '$',
        forall|n: int| 0 <= n < bound.len() ==> "$ph."@.is_prefix_of((#[trigger] bound[n])@),
        c.0@ == above(input, name),
    ensures
        !of_bound(bound, c),
{
    if of_bound(bound, c) {
        let n = choose|n: int|
            0 <= n < bound.len() && c.0@ == (#[trigger] bound[n])@ && reads(
                c.1,
                means::Term::Field(bound[n]@, None),
            );
        lemma_not_above(input, name, bound[n]@);
    }
}

} // verus!
