//! What the proofs of `columns`, `let`, `sort` and `parse` share.
//!
//! - [`lemma_rows_map`]: a `map` whose terms are worth given values on each row makes of each row
//!   [`made_of`] it, and [`lemma_made_value`] is what that row has under each name.
//! - [`lemma_alike_over`] and [`lemma_kept_alike`]: columns of the lowering's own beside those of a
//!   row change nothing of what a part of a query reads.
//! - [`lemma_expand_makes`]: an `expand` node.
//! - [`carried_into`]: what `Making::carried` adds.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Flag, Piece};
use opentide_s1ql::reading::{Against, Part, Says};
use opentide_semantics::demand::{
    Columns, lemma_column, lemma_place, near, read_from, same_in, stems,
};
use opentide_semantics::env::{Scope, Table as Tuples, Tuple};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_left, lemma_listed, lemma_over};
use opentide_semantics::meaning::{World, visible};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::records::lemma_texts;
use opentide_semantics::text::{decimal, digit};
use opentide_semantics::value::{
    Order, Record, Text, Value, below, column, holds as has_name, over, own, place, texts,
    value_at, with,
};
use opentide_semantics::words::{Dialect, DropKeep, Maps, NoMatch};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::meaning::{self, Asked, case_of, column_of, core};
use super::flows::{
    Hunting, Knows, Ordering, carries, each_reads_written, found_at, hunted, is_key, is_map,
    is_ours, is_plain as plain_name, lemma_map_makes, makes, mapped, mapped_by, nth_name, plain,
    rank_of, read_name, reads_written, starts,
};
use super::meaning::rows::{column_names, format_pattern, groups_before, has_unsaid};
use super::meaning::{Hunted, cell, on, second};
use crate::form::{Term, Value as _};
use crate::made::nodes::{
    each_two, is_node, lemma_expand_says, lemma_map_says, lemma_two_names, pairs_say,
};
use crate::made::{Reads as _, each, each_pair, pair, says_plan, says_term};
use crate::told::expanded::{
    Opening, count, lemma_expand_tells, lemma_spread_none, lemma_spread_push, row_at, rows_of,
    spread,
};
use crate::told::plans::{Ground, Names, ground, lemma_node};
use crate::told::rows::set_on;
use crate::told::{gives, worth};

pub mod commands;

verus! {

// ---- Records
/// A name that every pair of it gives one value has that value.
pub proof fn lemma_record_value(of: Record, name: Text, v: Value)
    requires
        exists|j: int| 0 <= j < of.len() && (#[trigger] of[j]).0 == name,
        forall|j: int| 0 <= j < of.len() && (#[trigger] of[j]).0 == name ==> of[j].1 == v,
    ensures
        has_name(of, name),
        value_at(of, name) == v,
{
    lemma_listed(of, name);
    lemma_place(of, name);
    lemma_place_name(of, name);
}

/// The place of a name holds that name.
pub proof fn lemma_place_name(of: Record, name: Text)
    ensures
        has_name(of, name) ==> of[place(of, name)].0 == name,
    decreases of.len(),
{
    lemma_place(of, name);
    if of.len() > 0 && of.last().0 != name {
        lemma_place_name(of.drop_last(), name);
        lemma_place(of.drop_last(), name);
    }
}

/// The columns that stay of a row, where some are listed.
pub open spec fn kept_only(keep: Option<Seq<Text>>) -> Option<means::Naming> {
    match keep {
        Some(names) => Some(means::Naming { names, like: Seq::empty() }),
        None => None,
    }
}

/// No column.
pub open spec fn none() -> means::Naming {
    means::Naming { names: Seq::empty(), like: Seq::empty() }
}

/// The columns that a `map` sets.
pub open spec fn set_record(names: Seq<Text>, values: Seq<Value>) -> Record {
    Seq::new(names.len(), |k: int| (names[k], values[k]))
}

/// What a `map` makes of a row: what stays of it, and what is set.
pub open spec fn made_of(
    names: Seq<Text>,
    keep: Option<Seq<Text>>,
    row: Record,
    values: Seq<Value>,
) -> Record {
    over(staying(row, kept_only(keep), none()), set_record(names, values))
}

/// Whether a column stays.
pub open spec fn stays(keep: Option<Seq<Text>>, name: Text) -> bool {
    match keep {
        Some(names) => names.contains(name),
        None => true,
    }
}

/// What stays of a row, under a name.
pub proof fn lemma_staying_value(row: Record, keep: Option<Seq<Text>>, name: Text)
    ensures
        has_name(staying(row, kept_only(keep), none()), name) == (has_name(row, name) && stays(
            keep,
            name,
        )),
        value_at(staying(row, kept_only(keep), none()), name) == if stays(keep, name) {
            value_at(row, name)
        } else {
            Value::Missing
        },
{
    let naming = kept_only(keep);
    let left = |c: (Text, Value)|
        !names_it(none(), c.0) && match naming {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(row, naming, none()) == row.filter(left));
    assert forall|n: Text| #[trigger] left((n, Value::Missing)) == stays(keep, n) by {
        assert(!none().names.contains(n));
    }
    assert forall|n: Text, x: Value, y: Value| #[trigger]
        left((n, x)) == #[trigger] left((n, y)) by {}
    lemma_left(row, left, name);
    assert(left((name, Value::Missing)) == stays(keep, name));
}

/// What a row that a `map` makes has under a name that it sets.
pub proof fn lemma_made_set(
    names: Seq<Text>,
    keep: Option<Seq<Text>>,
    row: Record,
    values: Seq<Value>,
    name: Text,
    v: Value,
)
    requires
        names.contains(name),
        forall|k: int| 0 <= k < names.len() && #[trigger] names[k] == name ==> values[k] == v,
    ensures
        has_name(made_of(names, keep, row, values), name),
        value_at(made_of(names, keep, row, values), name) == v,
{
    let set = set_record(names, values);
    let left = staying(row, kept_only(keep), none());
    let k = choose|k: int| 0 <= k < names.len() && names[k] == name;
    assert(set[k].0 == name);
    assert forall|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == name implies set[j].1
        == v by {
        assert(names[j] == name);
    }
    lemma_record_value(set, name, v);
    lemma_over(left, set, name);
}

/// The same under a name that it does not set.
pub proof fn lemma_made_unset(
    names: Seq<Text>,
    keep: Option<Seq<Text>>,
    row: Record,
    values: Seq<Value>,
    name: Text,
)
    requires
        !names.contains(name),
    ensures
        has_name(made_of(names, keep, row, values), name) == (has_name(row, name) && stays(
            keep,
            name,
        )),
        value_at(made_of(names, keep, row, values), name) == if stays(keep, name) {
            value_at(row, name)
        } else {
            Value::Missing
        },
{
    let set = set_record(names, values);
    let left = staying(row, kept_only(keep), none());
    lemma_unset(names, values, name);
    lemma_over(left, set, name);
    lemma_staying_value(row, keep, name);
}

/// A name that is not set is not one of what is set.
pub proof fn lemma_unset(names: Seq<Text>, values: Seq<Value>, name: Text)
    requires
        !names.contains(name),
    ensures
        !has_name(set_record(names, values), name),
{
    let set = set_record(names, values);
    lemma_listed(set, name);
    if has_name(set, name) {
        let j = choose|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == name;
        assert(names[j] == name);
    }
}

// ---- The node
/// The names that a `map` is written with.
pub open spec fn names_set(set: Seq<(String, Term)>) -> Seq<Text> {
    set.map_values(|x: (String, Term)| x.0@)
}

/// The texts of a list of names.
pub open spec fn texts_of(of: Seq<String>) -> Seq<Text> {
    of.map_values(|x: String| x@)
}

/// Whether each term of a `map` is worth its value on each row.
pub open spec fn terms_worth(
    names: Names,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    values: spec_fn(World, Seq<Value>, Record) -> Seq<Value>,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>, k: int|
        carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= k
            < set.len() ==> #[trigger] worth(w, set[k].1, here, values(w, found, here.row)[k])
}

/// The members of a `map`.
pub open spec fn map_members(
    from: formal::Json,
    set: Seq<(String, Term)>,
    keep: Option<Seq<String>>,
) -> Seq<(Text, formal::Json)> {
    match keep {
        Some(keep) => seq![("input"@, from), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        None => seq![("input"@, from), ("set"@, each_pair(set))],
    }
}

/// The words of a `map` differ.
proof fn lemma_words()
    ensures
        "input"@ != "node"@ && "set"@ != "node"@ && "input"@ != "set"@,
        "keep"@ != "node"@ && "keep"@ != "input"@ && "keep"@ != "set"@,
        "keep_like"@ != "node"@ && "keep_like"@ != "input"@ && "keep_like"@ != "set"@,
        "keep_like"@ != "keep"@,
        "drop"@ != "node"@ && "drop"@ != "input"@ && "drop"@ != "set"@ && "drop"@ != "keep"@,
        "drop_like"@ != "node"@ && "drop_like"@ != "input"@ && "drop_like"@ != "set"@,
        "drop_like"@ != "keep"@,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    assert("input"@.len() == 5 && "node"@.len() == 4 && "set"@.len() == 3 && "keep"@.len() == 4);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    assert("keep_like"@.len() == 9 && "drop_like"@.len() == 9);
}

/// A `map` that the lowering writes makes of each row what [`made_of`] says.
#[verifier::spinoff_prover]
pub proof fn lemma_rows_map(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    keep: Option<Seq<String>>,
    values: spec_fn(World, Seq<Value>, Record) -> Seq<Value>,
    made: spec_fn(World, Seq<Value>, Record) -> Record,
)
    requires
        is_node(to, "map"@, map_members(from, set, keep)),
        terms_worth(names, terms, set, values),
        forall|w: World, found: Seq<Value>, row: Record| #[trigger]
            made(w, found, row) == made_of(
                names_set(set),
                match keep {
                    Some(keep) => Some(texts_of(keep)),
                    None => None,
                },
                row,
                values(w, found, row),
            ),
    ensures
        makes(to, from, names, terms, mapped_by(made)),
{
    assert forall|p: means::Plan| #[trigger] says_plan(to, p) implies is_map(
        p,
        from,
        names,
        terms,
        values,
        made,
    ) by {
        lemma_words();
        let members = map_members(from, set, keep);
        lemma_node(to, "map"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "set"@);
        assert(get_of(to, "input"@) == Some(from));
        assert(get_of(to, "set"@) == Some(each_pair(set)));
        if keep is Some {
            assert(members[2].0 == "keep"@);
            assert(get_of(to, "keep"@) == Some(each(keep->0)));
        } else {
            assert(get_of(to, "keep"@) is None);
        }
        assert(get_of(to, "keep_like"@) is None);
        assert(get_of(to, "drop"@) is None);
        assert(get_of(to, "drop_like"@) is None);
        lemma_map_says(to, p);
        if let means::Plan::Map { input, set: built, keep: k, drop: d } = p {
            let all = each_pair(set)->List_0;
            assert(built.len() == set.len());
            assert forall|i: int| 0 <= i < built.len() implies (#[trigger] built[i]).0 == set[i].0@
                && says_term(set[i].1.formal(), built[i].1) by {
                assert(all[i] == pair(set[i]));
            }
            assert(d.names =~= Seq::empty() && d.like =~= Seq::empty());
            if let Some(kept) = keep {
                lemma_texts_of(kept);
                assert(k->0.like =~= Seq::empty());
                assert(k == kept_only(Some(texts_of(kept))));
            } else {
                assert(k is None);
            }
            assert forall|w: World, here: Scope, found: Seq<Value>, i: int|
                carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= i
                    < built.len() implies #[trigger] gives(
                w,
                built[i].1,
                here,
                values(w, found, here.row)[i],
            ) by {
                assert(worth(w, set[i].1, here, values(w, found, here.row)[i]));
                assert(says_term(set[i].1.formal(), built[i].1));
            }
            assert forall|w: World, found: Seq<Value>, row: Record| #[trigger]
                made(w, found, row) == set_on(row, built, k, d, values(w, found, row)) by {
                assert(Seq::new(built.len(), |i: int| (built[i].0, values(w, found, row)[i]))
                    =~= set_record(names_set(set), values(w, found, row)));
            }
        }
    }
    lemma_map_makes(to, from, names, terms, values, made);
}

/// What is under a name of a node.
pub open spec fn get_of(j: formal::Json, key: Text) -> Option<formal::Json> {
    opentide_semantics::canonical::get(j, key)
}

/// The names in a list of texts.
proof fn lemma_texts_of(of: Seq<String>)
    ensures
        form::names(each(of)) matches Some(names) ==> names == texts_of(of),
{
    if let Some(names) = form::names(each(of)) {
        assert forall|i: int| 0 <= i < of.len() implies names[i] == #[trigger] of[i]@ by {
            assert(each(of)->List_0[i] == of[i].formal());
        }
        assert(names =~= texts_of(of));
    }
}

/// Rows that a `map` makes of rows that it sets nothing of are the rows.
pub proof fn lemma_mapped_same(rows: Tuples, made: spec_fn(Record) -> Record)
    requires
        forall|row: Record| #[trigger] made(row) == row,
    ensures
        mapped(rows, made) == rows,
{
    assert(mapped(rows, made) =~= rows);
}

/// A `map` that sets nothing and keeps all leaves a row as it is.
pub proof fn lemma_made_nothing(row: Record, values: Seq<Value>)
    ensures
        made_of(Seq::empty(), None, row, values) == row,
{
    let naming = kept_only(None);
    let left = |c: (Text, Value)|
        !names_it(none(), c.0) && match naming {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(row, naming, none()) == row.filter(left));
    lemma_all_left(row, left);
    assert(set_record(Seq::empty(), values) =~= Seq::empty());
}

/// A filter that all pass leaves all.
proof fn lemma_all_left(row: Record, left: spec_fn((Text, Value)) -> bool)
    requires
        forall|c: (Text, Value)| #[trigger] left(c),
    ensures
        row.filter(left) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_all_left(row.drop_last(), left);
        assert(left(row.last()));
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

// ---- Names of the lowering's own
/// The digits of a number are no `.`, and no two numbers have the same.
pub proof fn lemma_nth(what: Text, n: nat)
    ensures
        !what.contains('.') ==> !nth_name(what, n).contains('.'),
        nth_name(what, n).len() == what.len() + decimal(n).len(),
        forall|k: int| 0 <= k < what.len() ==> #[trigger] nth_name(what, n)[k] == what[k],
        forall|m: nat| #[trigger] nth_name(what, m) == nth_name(what, n) ==> m == n,
{
    lemma_decimal(n);
    let name = nth_name(what, n);
    if !what.contains('.') && name.contains('.') {
        let i = choose|i: int| 0 <= i < name.len() && name[i] == '.';
        if i < what.len() {
            assert(what[i] == '.');
        } else {
            assert(name[i] == decimal(n)[i - what.len()]);
        }
    }
    assert forall|m: nat| #[trigger] nth_name(what, m) == name implies m == n by {
        lemma_decimal(m);
        assert(decimal(m) =~= nth_name(what, m).skip(what.len() as int));
        assert(decimal(n) =~= name.skip(what.len() as int));
    }
}

/// `$sort`, `$order` and the `$keep` of its place may be keys of an order.
pub proof fn lemma_nth_key(n: nat)
    ensures
        is_key(nth_name("$sort"@, n), n as int),
        is_key(nth_name("$order"@, n), n as int),
        is_key(nth_name("$keep"@, n), n as int),
{
    lemma_own_word("$sort"@, n);
    lemma_own_word("$order"@, n);
    lemma_own_word("$keep"@, n);
}

/// A `$value` is one of the lowering's own.
pub proof fn lemma_nth_value(n: nat)
    ensures
        is_ours(nth_name("$value"@, n)),
        starts(nth_name("$value"@, n), "$value"@),
{
    let name = nth_name("$value"@, n);
    reveal_strlit("$value");
    reveal_strlit("$time");
    reveal_strlit("$table");
    reveal_strlit("$agg");
    lemma_nth("$value"@, n);
    assert("$value"@[0] == '$' && "$value"@[1] == 'v');
    assert(name[0] == '$' && name[1] == 'v');
    assert("$time"@[1] == 't' && "$table"@[1] == 't' && "$agg"@[1] == 'a');
    if starts(name, "$table"@) {
        assert(name.take("$table"@.len() as int)[1] == name[1]);
    }
    if starts(name, "$agg"@) {
        assert(name.take("$agg"@.len() as int)[1] == name[1]);
    }
    assert(name.take("$value"@.len() as int) =~= "$value"@);
}

/// One of the three words, and a number after it.
proof fn lemma_own_word(what: Text, n: nat)
    requires
        what == "$sort"@ || what == "$order"@ || what == "$keep"@,
    ensures
        is_key(nth_name(what, n), n as int),
{
    let name = nth_name(what, n);
    reveal_strlit("$sort");
    reveal_strlit("$order");
    reveal_strlit("$keep");
    reveal_strlit("$value");
    reveal_strlit("$time");
    reveal_strlit("$table");
    reveal_strlit("$agg");
    lemma_nth(what, n);
    assert(!what.contains('.'));
    assert(what.len() >= 5 && what[0] == '$' && (what[1] == 's' || what[1] == 'o' || what[1]
        == 'k'));
    assert(name[0] == what[0] && name[1] == what[1]);
    assert("$time"@[1] == 't' && "$table"@[1] == 't' && "$agg"@[1] == 'a' && "$value"@[1] == 'v');
    reveal_strlit("$lookup");
    assert("$lookup"@[1] == 'l');
    if starts(name, "$lookup"@) {
        assert(name.take("$lookup"@.len() as int)[1] == name[1]);
    }
    if starts(name, "$table"@) {
        assert(name.take("$table"@.len() as int)[1] == name[1]);
    }
    if starts(name, "$agg"@) {
        assert(name.take("$agg"@.len() as int)[1] == name[1]);
    }
    if starts(name, "$value"@) {
        assert(name.take("$value"@.len() as int)[1] == name[1]);
    }
    if starts(name, "$keep"@) {
        assert(name.take("$keep"@.len() as int)[1] == name[1]);
        assert("$keep"@[1] == 'k');
        assert(what == "$keep"@) by {
            assert("$sort"@[1] == 's' && "$order"@[1] == 'o');
        }
    }
}

// ---- What a row has under a name
/// A name without `.` is read of its own column.
pub proof fn lemma_dotless(row: Record, name: Text)
    requires
        !name.contains('.'),
    ensures
        cell(row, name) == value_at(row, name),
{
    reveal(column);
    if !has_name(row, name) {
        lemma_no_dot_below(row, name, name.len());
        lemma_place(row, name);
    }
}

proof fn lemma_no_dot_below(row: Record, name: Text, most: nat)
    requires
        !name.contains('.'),
    ensures
        below(Value::Map(row), name, most) is Missing,
    decreases most,
{
    if !(most <= 1 || most > name.len()) {
        let at = (most - 1) as nat;
        assert(name[at as int] != '.');
        lemma_no_dot_below(row, name, at);
        assert(below(Value::Map(row), name, most) == below(Value::Map(row), name, at));
    }
}

/// A name reads the same of two rows that have the same in the columns that it is read from.
pub proof fn lemma_same_cell(a: Record, b: Record, name: Text)
    requires
        forall|c: Text| #[trigger]
            read_from(name, c) ==> has_name(a, c) == has_name(b, c) && value_at(a, c) == value_at(
                b,
                c,
            ),
    ensures
        cell(a, name) == cell(b, name),
{
    assert forall|c: Text| #[trigger] stems(name).names.contains(c) implies same_in(a, b, c) by {
        assert(read_from(name, c));
    }
    lemma_column(a, b, stems(name), name);
}

/// Rows whose keys read the same stand by the same.
pub proof fn lemma_same_rank(s: Hunted, k: Knows, a: Record, b: Record)
    requires
        k.keys matches Ordering::By(keys) ==> forall|i: int|
            0 <= i < keys.len() ==> cell(a, (#[trigger] keys[i]).0) == cell(b, keys[i].0),
        k.keys matches Ordering::Grouped(keys) ==> forall|i: int|
            0 <= i < keys.len() ==> cell(a, (#[trigger] keys[i]).0) == cell(b, keys[i].0),
    ensures
        rank_of(s, k, a) == rank_of(s, k, b),
{
    assert(rank_of(s, k, a) =~= rank_of(s, k, b));
}

// ---- Columns beside those of a row
/// Whether two rows are the same to what a part of a query reads.
pub open spec fn reads_same(a: Record, b: Record) -> bool {
    &&& visible(a) == visible(b)
    &&& a.filter(|c: (Text, Value)| !own(c.0)) == b.filter(|c: (Text, Value)| !own(c.0))
    &&& forall|name: Text| read_name(name) ==> #[trigger] cell(a, name) == cell(b, name)
}

/// A filter that no pair of a name passes does not see that name written.
proof fn lemma_filter_with(r: Record, name: Text, v: Value, f: spec_fn((Text, Value)) -> bool)
    requires
        forall|x: Value| !#[trigger] f((name, x)),
    ensures
        with(r, name, v).filter(f) == r.filter(f),
    decreases r.len(),
{
    assert(!f((name, v)));
    if r.len() == 0 {
        lemma_filter_push(Seq::empty(), (name, v), f);
        assert(Seq::<(Text, Value)>::empty().push((name, v)) =~= seq![(name, v)]);
        assert(r =~= Seq::empty());
    } else {
        let (rest, last) = (r.drop_last(), r.last());
        assert(rest.push(last) =~= r);
        match texts(last.0, name) {
            Order::Before => {
                lemma_filter_push(r, (name, v), f);
            },
            Order::Tied => {
                lemma_texts(last.0, name);
                assert(!f((name, last.1)));
                lemma_filter_push(rest, (name, v), f);
                lemma_filter_push(rest, last, f);
            },
            Order::After => {
                lemma_filter_with(rest, name, v, f);
                lemma_filter_push(with(rest, name, v), last, f);
                lemma_filter_push(rest, last, f);
            },
        }
    }
}

proof fn lemma_filter_push<A>(s: Seq<A>, x: A, f: spec_fn(A) -> bool)
    ensures
        s.push(x).filter(f) == if f(x) {
            s.filter(f).push(x)
        } else {
            s.filter(f)
        },
{
    reveal(Seq::filter);
    assert(s.push(x).drop_last() =~= s);
}

proof fn lemma_filter_over(r: Record, set: Record, f: spec_fn((Text, Value)) -> bool)
    requires
        forall|j: int, x: Value| 0 <= j < set.len() ==> !#[trigger] f(((#[trigger] set[j]).0, x)),
    ensures
        over(r, set).filter(f) == r.filter(f),
    decreases set.len(),
{
    if set.len() > 0 {
        let rest = set.drop_last();
        assert forall|j: int, x: Value| 0 <= j < rest.len() implies !#[trigger] f(
            ((#[trigger] rest[j]).0, x),
        ) by {
            assert(rest[j] == set[j]);
        }
        lemma_filter_over(r, rest, f);
        let last = set[set.len() - 1];
        assert forall|x: Value| !#[trigger] f((last.0, x)) by {}
        lemma_filter_with(over(r, rest), last.0, last.1, f);
    }
}

/// A name that a query writes, or that the reader makes, is read from no column of the
/// lowering's own.
proof fn lemma_name_theirs(name: Text, column: Text)
    requires
        read_name(name),
        read_from(name, column),
    ensures
        !is_ours(column),
{
    reveal_strlit("$time");
    if column != name {
        let k = column.len() as int;
        assert(name[k] == '.');
        assert(column[0] == name.take(k)[0]);
        if name == "$time"@ {
            assert("$time"@[k] != '.');
        }
    }
}

/// The column that such a name is has such a name.
proof fn lemma_name_column(name: Text)
    requires
        read_name(name),
    ensures
        read_name(column_of(name)),
{
}

/// Columns of the lowering's own beside those of a row change nothing of what is read.
pub proof fn lemma_alike_over(a: Record, set: Record)
    requires
        forall|j: int| 0 <= j < set.len() ==> is_ours((#[trigger] set[j]).0),
    ensures
        reads_same(a, over(a, set)),
{
    let b = over(a, set);
    let seen_one = |c: (Text, Value)| !own(c.0) && !(c.1 is Missing);
    let named = |c: (Text, Value)| !own(c.0);
    assert forall|j: int, x: Value| 0 <= j < set.len() implies !#[trigger] seen_one(
        ((#[trigger] set[j]).0, x),
    ) by {
        assert(is_ours(set[j].0));
    }
    assert forall|j: int, x: Value| 0 <= j < set.len() implies !#[trigger] named(
        ((#[trigger] set[j]).0, x),
    ) by {
        assert(is_ours(set[j].0));
    }
    lemma_filter_over(a, set, seen_one);
    lemma_filter_over(a, set, named);
    assert(visible(a) == a.filter(seen_one));
    assert(visible(b) == b.filter(seen_one));
    assert forall|name: Text| read_name(name) implies #[trigger] cell(a, name) == cell(b, name) by {
        assert forall|c: Text| #[trigger] read_from(name, c) implies has_name(a, c) == has_name(
            b,
            c,
        ) && value_at(a, c) == value_at(b, c) by {
            lemma_name_theirs(name, c);
            lemma_listed(set, c);
            if has_name(set, c) {
                let j = choose|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == c;
                assert(is_ours(set[j].0));
            }
            lemma_over(a, set, c);
        }
        lemma_same_cell(a, b, name);
    }
}

/// The names that the reader makes, and a search reads, are such names.
proof fn lemma_read_names()
    ensures
        read_name("message"@),
        read_name("timestamp"@),
{
    reveal_strlit("message");
    reveal_strlit("timestamp");
    assert("message"@[0] == 'm');
    assert("timestamp"@[0] == 't');
}

// ---- The same of each part
/// One of some parts that read what a query writes.
proof fn lemma_one_reads(of: Seq<Part>, i: int)
    requires
        each_reads_written(of),
        0 <= i < of.len(),
    ensures
        reads_written(of[i]),
{
    reveal_with_fuel(each_reads_written, 2);
}

/// A name that a query writes reads the same.
proof fn lemma_read_alike(q: Asked, r: Record, name: Text)
    requires
        reads_same(q.row, r),
        read_name(name),
    ensures
        meaning::read(of_row(q, r), name) == meaning::read(q, name),
{
    lemma_name_column(name);
    assert(cell(q.row, column_of(name)) == cell(r, column_of(name)));
}

/// The same of a column.
proof fn lemma_column_alike(q: Asked, r: Record, name: Text)
    requires
        reads_same(q.row, r),
        read_name(name),
    ensures
        meaning::read_column(of_row(q, r), name) == meaning::read_column(q, name),
{
    assert(cell(q.row, name) == cell(r, name));
}

/// What no page says is answered the same.
proof fn lemma_unsaid_alike(q: Asked, r: Record)
    requires
        reads_same(q.row, r),
    ensures
        forall|name: Text, at: opentide_core::ByteSpan| #[trigger]
            meaning::unsaid(of_row(q, r), name, at) == meaning::unsaid(q, name, at),
        forall|name: Text, at: opentide_core::ByteSpan| #[trigger]
            meaning::unsaid_so(of_row(q, r), name, at) == meaning::unsaid_so(q, name, at),
{
    assert forall|name: Text, at: opentide_core::ByteSpan| #[trigger]
        meaning::unsaid(of_row(q, r), name, at) == meaning::unsaid(q, name, at) by {}
    assert forall|name: Text, at: opentide_core::ByteSpan| #[trigger]
        meaning::unsaid_so(of_row(q, r), name, at) == meaning::unsaid_so(q, name, at) by {
        assert(meaning::unsaid(of_row(q, r), name, at) == meaning::unsaid(q, name, at));
    }
}

/// A call gives the same, from the same values.
#[verifier::spinoff_prover]
proof fn lemma_called_alike(
    q: Asked,
    r: Record,
    f: opentide_s1ql::reading::Function,
    name: Text,
    args: Seq<Part>,
    vs: Seq<Value>,
    time: Value,
    at: opentide_core::ByteSpan,
)
    requires
        reads_same(q.row, r),
    ensures
        meaning::called(of_row(q, r), f, name, args, vs, time, at) == meaning::called(
            q,
            f,
            name,
            args,
            vs,
            time,
            at,
        ),
{
    let p = of_row(q, r);
    lemma_unsaid_alike(q, r);
    assert forall|a: Value, b: Value| #[trigger]
        meaning::in_both(p, a, b) == meaning::in_both(q, a, b) by {
        let one = opentide_semantics::value::listed(a);
        let there = opentide_semantics::value::listed(opentide_semantics::value::one(b));
        assert(one.map_values(
            |x: Value|
                Value::Bool(
                    meaning::meets_one(
                        p,
                        means::Op::Eq,
                        opentide_semantics::words::Case::Exact,
                        x,
                        there,
                    ),
                ),
        ) =~= one.map_values(
            |x: Value|
                Value::Bool(
                    meaning::meets_one(
                        q,
                        means::Op::Eq,
                        opentide_semantics::words::Case::Exact,
                        x,
                        there,
                    ),
                ),
        ));
    }
    assert(meaning::tested(p, f, args, vs) == meaning::tested(q, f, args, vs));
    assert(meaning::of_array(p, f, args, vs) == meaning::of_array(q, f, args, vs));
    assert(meaning::given(p, f, args, vs, time) == meaning::given(q, f, args, vs, time));
}

/// A comparison of the same subject and value is met the same.
#[verifier::spinoff_prover]
proof fn lemma_meets_alike(
    q: Asked,
    r: Record,
    s: meaning::Subject,
    sign: opentide_s1ql::reading::Sign,
    with: Against,
    v: Value,
    at: opentide_core::ByteSpan,
)
    requires
        reads_same(q.row, r),
    ensures
        meaning::meets(of_row(q, r), s, sign, with, v, at) == meaning::meets(
            q,
            s,
            sign,
            with,
            v,
            at,
        ),
{
    lemma_unsaid_alike(q, r);
}

/// A word is found the same.
proof fn lemma_found_alike(q: Asked, r: Record, of: Part, pattern: Text)
    requires
        reads_same(q.row, r),
    ensures
        meaning::word_found(of_row(q, r), of) == meaning::word_found(q, of),
        meaning::pattern_found(of_row(q, r), pattern, of.at) == meaning::pattern_found(
            q,
            pattern,
            of.at,
        ),
{
    lemma_unsaid_alike(q, r);
    lemma_read_names();
    reveal_strlit("message");
    reveal_strlit("timestamp");
    assert("message"@ != "timestamp"@);
    lemma_read_alike(q, r, "message"@);
    assert forall|word: Text| #[trigger]
        meaning::searched(of_row(q, r), word) == meaning::searched(q, word) by {}
}

/// What is asked of another row.
pub open spec fn of_row(q: Asked, row: Record) -> Asked {
    Asked { row, ..q }
}

/// The value of a part is the same of two rows that read the same.
pub proof fn lemma_kept_alike(q: Asked, r: Record, of: Part)
    requires
        reads_same(q.row, r),
        reads_written(of),
    ensures
        meaning::kept(of_row(q, r), of) == meaning::kept(q, of),
    decreases of, 3nat, 0nat,
{
    if meaning::is_condition(of) || (of.says matches Says::Any(parts) && meaning::all_conditions(
        parts@,
    )) {
        lemma_holds_alike(q, r, of, false);
    } else {
        lemma_made_alike(q, r, of);
    }
}

/// The same of the value of one that is no condition.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_made_alike(q: Asked, r: Record, of: Part)
    requires
        reads_same(q.row, r),
        reads_written(of),
    ensures
        meaning::made(of_row(q, r), of) == meaning::made(q, of),
    decreases of, 1nat, 0nat,
{
    hide(meaning::called);
    hide(meaning::math);
    hide(meaning::negative);
    let p = of_row(q, r);
    lemma_unsaid_alike(q, r);
    match of.says {
        Says::Any(_) => lemma_first_alike(q, r, of, 0),
        Says::Minus(inner) => {
            lemma_kept_alike(q, r, *inner);
            reveal(meaning::negative);
        },
        Says::Path(inner, _) => lemma_kept_alike(q, r, *inner),
        Says::Math(a, op, b) => {
            lemma_kept_alike(q, r, *a);
            lemma_kept_alike(q, r, *b);
            reveal(meaning::math);
        },
        Says::Either(_, a, b) => {
            lemma_kept_alike(q, r, *a);
            lemma_kept_alike(q, r, *b);
        },
        Says::Choose(when, a, b) => {
            lemma_holds_alike(q, r, *when, false);
            lemma_kept_alike(q, r, *a);
            lemma_kept_alike(q, r, *b);
        },
        Says::Call(f, name, args) => {
            lemma_arguments_alike(q, r, of);
            let time = if args.len() == 2 {
                lemma_one_reads(args@, 0);
                lemma_kept_alike(q, r, args[0]);
                meaning::kept(q, args[0])
            } else {
                lemma_read_names();
                lemma_read_alike(q, r, "timestamp"@);
                meaning::read(q, "timestamp"@)
            };
            lemma_called_alike(q, r, f, name@, args@, meaning::arguments(q, of), time, of.at);
        },
        Says::Field(name) => lemma_read_alike(q, r, name@),
        Says::Column(name, _) => lemma_column_alike(q, r, name@),
        Says::Over(does, inner, name, asked) => {
            if !(name@.len() > 0 && name@[0] == '$') {
                lemma_kept_alike(q, r, *inner);
                let v = meaning::computed(
                    q.env,
                    meaning::kind_of(*inner),
                    meaning::kept(q, *inner),
                );
                lemma_over_alike(q, r, *asked, name@, does, v, of.at);
            }
        },
        _ => {},
    }
}

proof fn lemma_first_alike(q: Asked, r: Record, of: Part, from: nat)
    requires
        reads_same(q.row, r),
        reads_written(of),
    ensures
        meaning::first_true(of_row(q, r), of, from) == meaning::first_true(q, of, from),
    decreases of, 0nat, meaning::options(of) - from,
{
    if let Says::Any(parts) = of.says {
        if from < parts.len() {
            lemma_one_reads(parts@, from as int);
            lemma_kept_alike(q, r, parts[from as int]);
            if from + 1 < parts.len() {
                lemma_first_alike(q, r, of, from + 1);
            }
        }
    }
}

proof fn lemma_arguments_alike(q: Asked, r: Record, of: Part)
    requires
        reads_same(q.row, r),
        reads_written(of),
    ensures
        meaning::arguments(of_row(q, r), of) == meaning::arguments(q, of),
    decreases of, 0nat, 0nat,
{
    if let Says::Call(_, _, args) = of.says {
        assert forall|i: int| 0 <= i < args@.len() implies meaning::kept(
            of_row(q, r),
            #[trigger] args[i],
        ) == meaning::kept(q, args[i]) by {
            lemma_one_reads(args@, i);
            lemma_kept_alike(q, r, args[i]);
        }
        assert(meaning::arguments(of_row(q, r), of) =~= meaning::arguments(q, of));
    }
}

proof fn lemma_over_alike(
    q: Asked,
    r: Record,
    asked: Part,
    name: Text,
    does: opentide_s1ql::reading::Over,
    v: Value,
    at: opentide_core::ByteSpan,
)
    requires
        reads_same(q.row, r),
        reads_written(asked),
    ensures
        meaning::over_all(of_row(q, r), asked, name, does, v, at) == meaning::over_all(
            q,
            asked,
            name,
            does,
            v,
            at,
        ),
    decreases asked, 5nat, 0nat,
{
    let all = opentide_semantics::value::listed(v);
    lemma_made_of_alike(q, r, asked, name, all, all.len());
    lemma_said_of_alike(q, r, asked, name, all, all.len());
    assert(meaning::unsaid(of_row(q, r), "array_map"@, at) == meaning::unsaid(q, "array_map"@, at));
}

proof fn lemma_made_of_alike(
    q: Asked,
    r: Record,
    asked: Part,
    name: Text,
    all: Seq<Value>,
    first: nat,
)
    requires
        reads_same(q.row, r),
        reads_written(asked),
    ensures
        meaning::made_of_each(of_row(q, r), asked, name, all, first) == meaning::made_of_each(
            q,
            asked,
            name,
            all,
            first,
        ),
    decreases asked, 4nat, first,
{
    if first > 0 {
        lemma_made_of_alike(q, r, asked, name, all, (first - 1) as nat);
        let one = meaning::with(q, name, all[first - 1]);
        lemma_kept_alike(one, r, asked);
        assert(meaning::with(of_row(q, r), name, all[first - 1]) == of_row(one, r));
    }
}

proof fn lemma_said_of_alike(
    q: Asked,
    r: Record,
    asked: Part,
    name: Text,
    all: Seq<Value>,
    first: nat,
)
    requires
        reads_same(q.row, r),
        reads_written(asked),
    ensures
        meaning::said_of_each(of_row(q, r), asked, name, all, first) == meaning::said_of_each(
            q,
            asked,
            name,
            all,
            first,
        ),
    decreases asked, 4nat, first,
{
    if first > 0 {
        lemma_said_of_alike(q, r, asked, name, all, (first - 1) as nat);
        let one = meaning::with(q, name, all[first - 1]);
        lemma_holds_alike(one, r, asked, false);
        assert(meaning::with(of_row(q, r), name, all[first - 1]) == of_row(one, r));
    }
}

/// The same of whether an expression holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_holds_alike(q: Asked, r: Record, of: Part, alone: bool)
    requires
        reads_same(q.row, r),
        reads_written(of),
    ensures
        meaning::holds(of_row(q, r), of, alone) == meaning::holds(q, of, alone),
    decreases of, 2nat, 0nat,
{
    hide(meaning::meets);
    hide(meaning::word_found);
    hide(meaning::pattern_found);
    let p = of_row(q, r);
    let at = of.at;
    lemma_unsaid_alike(q, r);
    match of.says {
        Says::All(parts) | Says::Any(parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies meaning::holds(
                p,
                #[trigger] parts@[i],
                alone,
            ) == meaning::holds(q, parts@[i], alone) by {
                lemma_one_reads(parts@, i);
                lemma_holds_alike(q, r, parts@[i], alone);
            }
        },
        Says::Not(inner) => lemma_holds_alike(q, r, *inner, alone),
        Says::Compare(inner, sign, with) => {
            if let Against::Part(other) = with {
                lemma_kept_alike(q, r, *other);
            }
            let v = match with {
                Against::Part(other) => meaning::kept(q, *other),
                Against::List(_) => Value::Missing,
            };
            assert forall|s: meaning::Subject| #[trigger]
                meaning::meets(p, s, sign, with, v, at) == meaning::meets(
                    q,
                    s,
                    sign,
                    with,
                    v,
                    at,
                ) by {
                lemma_meets_alike(q, r, s, sign, with, v, at);
            }
            assert(meaning::refused(p, sign, at) == meaning::refused(q, sign, at));
            match inner.says {
                Says::Each(_, fields) => {
                    reveal_with_fuel(reads_written, 2);
                    assert forall|i: int| 0 <= i < fields@.len() implies meaning::kept(
                        p,
                        #[trigger] fields[i],
                    ) == meaning::kept(q, fields[i]) by {
                        lemma_one_reads(fields@, i);
                        lemma_kept_alike(q, r, fields[i]);
                    }
                },
                Says::Shortcut => {},
                Says::Star => {
                    assert(meaning::everything(p) == meaning::everything(q));
                },
                _ => lemma_kept_alike(q, r, *inner),
            }
        },
        Says::Pattern(pattern) => lemma_found_alike(q, r, of, pattern@),
        Says::Star | Says::Each(..) | Says::Shortcut | Says::Other(_) => lemma_made_alike(q, r, of),
        _ => {
            lemma_found_alike(q, r, of, Seq::empty());
            lemma_made_alike(q, r, of);
        },
    }
}

// ---- What `carried` adds
/// Whether the key at `i` of an order is copied to a column of its own: one of the lowering's
/// stays.
pub open spec fn key_copied(k: Knows, i: int) -> bool {
    k.keys matches Ordering::By(keys) ==> !is_ours(keys[i].0)
}

/// How many keys an order has.
pub open spec fn key_count(k: Knows) -> int {
    match k.keys {
        Ordering::By(keys) => keys.len() as int,
        Ordering::Grouped(keys) => keys.len() as int,
    }
}

/// The name of the key at `i`.
pub open spec fn key_name(k: Knows, i: int) -> Text {
    match k.keys {
        Ordering::By(keys) => keys[i].0,
        Ordering::Grouped(keys) => keys[i].0,
    }
}

/// Whether `set` is `before` and then what `carried` sets after it, and `keep` lists the keys
/// that it keeps.
pub open spec fn carried_into(
    names: Names,
    of: Hunting,
    k: Knows,
    before: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
) -> bool {
    &&& before.len() <= set.len()
    &&& set.take(before.len() as int) == before
    &&& super::order_told::carried_into(names, of, k, set.skip(before.len() as int), keep)
}

// ---- A format of `parse`
/// Where the columns stand among the first `n` parts of a format.
pub open spec fn column_places(pieces: Seq<Piece>, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 || n > pieces.len() {
        Seq::empty()
    } else {
        let less = column_places(pieces, (n - 1) as nat);
        if pieces[n - 1] is Column {
            less.push(n - 1)
        } else {
            less
        }
    }
}

/// The name of a part that is a column.
pub open spec fn piece_name(piece: Piece) -> Text {
    match piece {
        Piece::Column(name, _) => name@,
        Piece::Text(_) => Seq::empty(),
    }
}

/// A number as a `usize`, the largest where it is more.
pub open spec fn at_most(n: nat) -> usize {
    if n <= usize::MAX {
        n as usize
    } else {
        usize::MAX
    }
}

/// The places are those of the columns, each once, and their names are the columns'.
pub proof fn lemma_column_places(pieces: Seq<Piece>, n: nat)
    requires
        n <= pieces.len(),
    ensures
        column_names(pieces.take(n as int)) == column_places(pieces, n).map_values(
            |i: int| piece_name(pieces[i]),
        ),
        forall|j: int|
            0 <= j < column_places(pieces, n).len() ==> 0 <= #[trigger] column_places(pieces, n)[j]
                < n && pieces[column_places(pieces, n)[j]] is Column,
        forall|i: int|
            0 <= i < n && (#[trigger] pieces[i]) is Column ==> column_places(pieces, n).contains(i),
    decreases n,
{
    reveal(Seq::filter);
    let name = |i: int| piece_name(pieces[i]);
    if n == 0 {
        assert(pieces.take(0) =~= Seq::empty());
        assert(column_names(pieces.take(0)) =~= column_places(pieces, 0).map_values(name));
    } else {
        let m = (n - 1) as nat;
        lemma_column_places(pieces, m);
        let (a, b) = (pieces.take(n as int), pieces.take(m as int));
        assert(a.drop_last() =~= b);
        assert(a.last() == pieces[m as int]);
        let (less, places) = (column_places(pieces, m), column_places(pieces, n));
        let column = |p: Piece| p is Column;
        assert(a.filter(column) == if column(a.last()) {
            b.filter(column).push(a.last())
        } else {
            b.filter(column)
        });
        assert(b.filter(column).len() == less.len()) by {
            assert(column_names(b).len() == less.map_values(name).len());
        }
        assert forall|j: int| 0 <= j < column_names(a).len() implies #[trigger] column_names(a)[j]
            == places.map_values(name)[j] by {
            if j < less.len() {
                assert(column_names(b)[j] == less.map_values(name)[j]);
            }
        }
        assert(column_names(a) =~= places.map_values(name));
        assert forall|i: int|
            0 <= i < n && (#[trigger] pieces[i]) is Column implies places.contains(i) by {
            if i < m {
                let j = choose|j: int| 0 <= j < less.len() && less[j] == i;
                assert(places[j] == i);
            } else {
                assert(places[less.len() as int] == i);
            }
        }
    }
}

/// The pattern that a column takes, where what is open is answered by `other`.
pub open spec fn column_with(flag: Flag, other: bool, last: bool) -> Text {
    match flag {
        Flag::Digits => "\\d+"@,
        Flag::Identifier => if other {
            "[A-Za-z_][A-Za-z0-9_]*"@
        } else {
            "\\w+"@
        },
        Flag::Unsaid => if other {
            "\\S*"@
        } else if last {
            ".*"@
        } else {
            ".*?"@
        },
        Flag::Regex(pattern) => pattern@,
    }
}

/// The regular expression of the first `n` parts of a format, with one answer to what is open.
pub open spec fn format_with(pieces: Seq<Piece>, other: bool, n: nat) -> Text
    decreases n,
{
    if n == 0 || n > pieces.len() {
        Seq::empty()
    } else {
        format_with(pieces, other, (n - 1) as nat) + match pieces[n - 1] {
            Piece::Text(text) => text@,
            Piece::Column(_, flag) => "("@ + column_with(flag, other, n - 1 == pieces.len() - 1)
                + ")"@,
        }
    }
}

/// The meaning's pattern is the one with the answer that the format asks for.
pub proof fn lemma_format(s: Hunted, pieces: Seq<Piece>, n: nat)
    requires
        n <= pieces.len(),
    ensures
        format_pattern(s, pieces, n) == format_with(
            pieces,
            if has_unsaid(pieces) {
                second(s, "placeholder"@)
            } else {
                second(s, "identifier-pattern"@)
            },
            n,
        ),
    decreases n,
{
    if n > 0 {
        lemma_format(s, pieces, (n - 1) as nat);
        if pieces[n - 1] matches Piece::Column(_, Flag::Unsaid) {
            assert(has_unsaid(pieces));
        }
    }
}

/// A pattern has no more groups than characters.
pub proof fn lemma_groups_bound(rest: Text, at: meaning::Within)
    ensures
        meaning::groups_from(rest, at) <= rest.len(),
    decreases rest.len(),
{
    if rest.len() > 0 {
        let one = meaning::Within { first: false, ..at };
        lemma_groups_bound(rest.skip(1), one);
        lemma_groups_bound(rest.skip(1), meaning::Within { quoted: false, ..at });
        if rest.len() >= 2 {
            lemma_groups_bound(rest.skip(2), meaning::Within { quoted: false, ..at });
            lemma_groups_bound(rest.skip(2), meaning::Within { quoted: true, ..at });
            lemma_groups_bound(rest.skip(2), one);
        }
        let inside = meaning::Within { classes: at.classes + 1, first: true, quoted: false };
        lemma_groups_bound(rest.skip(1), inside);
        if rest.len() >= 2 {
            lemma_groups_bound(rest.skip(2), inside);
        }
        if at.classes > 0 {
            lemma_groups_bound(
                rest.skip(1),
                meaning::Within { classes: (at.classes - 1) as nat, ..one },
            );
        }
    }
}

/// The groups before a part are no more than those before a later one.
pub proof fn lemma_groups_grow(pieces: Seq<Piece>, a: nat, b: nat)
    requires
        a <= b <= pieces.len(),
    ensures
        groups_before(pieces, a) <= groups_before(pieces, b),
    decreases b - a,
{
    if a < b {
        lemma_groups_grow(pieces, a, (b - 1) as nat);
    }
}

/// What `capture` gives of a text.
pub open spec fn capture_of(w: World, of: Hunting, pattern: Text, group: nat, v: Value) -> Value {
    let s = hunted(ground(w), of);
    core(
        s.env,
        means::Function::Capture {
            pattern,
            flags: Seq::empty(),
            dialect: means::Choice::Set(Dialect::Java),
            case: means::Choice::Set(case_of(on(s, Seq::empty(), Seq::empty()), false)),
            group: Some(means::CaptureGroup::Number(group)),
            no_match: means::Choice::Set(NoMatch::Missing),
            all: means::Choice::Set(false),
            max: None,
        },
        seq![v],
    )
}

// ---- The rows of each element
/// Which row and element each row of an `expand` is of.
pub proof fn lemma_origins(rows: Tuples, o: Opening) -> (origin: Seq<(int, int)>)
    requires
        o.most is None,
    ensures
        origin.len() == spread(rows, o).len(),
        origin.no_duplicates(),
        forall|k: int|
            0 <= k < origin.len() ==> 0 <= (#[trigger] origin[k]).0 < rows.len() && 0 <= origin[k].1
                < count(rows[origin[k].0], o) && spread(rows, o)[k] == row_at(
                rows[origin[k].0],
                o,
                origin[k].1,
            ),
        forall|a: int, e: int|
            0 <= a < rows.len() && 0 <= e < count(rows[a], o) ==> #[trigger] origin.contains(
                (a, e),
            ),
    decreases rows.len(),
{
    if rows.len() == 0 {
        assert(rows =~= Seq::empty());
        lemma_spread_none(o);
        Seq::empty()
    } else {
        let (less, last) = (rows.drop_last(), rows.last());
        let before = lemma_origins(less, o);
        assert(less.push(last) =~= rows);
        lemma_spread_push(less, o, last);
        let n = rows.len() - 1;
        let here = Seq::new(count(last, o), |e: int| (n, e));
        let origin = before + here;
        assert(rows_of(last, o).len() == count(last, o));
        assert forall|i: int, j: int|
            0 <= i < origin.len() && 0 <= j < origin.len() && i != j implies origin[i]
            != origin[j] by {
            if i < before.len() && j < before.len() {
                assert(before[i] != before[j]);
            } else if i < before.len() {
                assert(before[i].0 < n);
            } else if j < before.len() {
                assert(before[j].0 < n);
            } else {
                assert(origin[i].1 != origin[j].1);
            }
        }
        assert forall|k: int| 0 <= k < origin.len() implies 0 <= (#[trigger] origin[k]).0
            < rows.len() && 0 <= origin[k].1 < count(rows[origin[k].0], o) && spread(rows, o)[k]
            == row_at(rows[origin[k].0], o, origin[k].1) by {
            if k < before.len() {
                assert(origin[k] == before[k]);
                assert(rows[before[k].0] == less[before[k].0]);
            } else {
                assert(origin[k] == (n, k - before.len()));
                assert(spread(rows, o)[k] == rows_of(last, o)[k - before.len()]);
            }
        }
        assert forall|a: int, e: int|
            0 <= a < rows.len() && 0 <= e < count(rows[a], o) implies #[trigger] origin.contains(
            (a, e),
        ) by {
            if a < n {
                assert(rows[a] == less[a]);
                assert(before.contains((a, e)));
                let k = choose|k: int| 0 <= k < before.len() && before[k] == (a, e);
                assert(origin[k] == (a, e));
            } else {
                assert(origin[before.len() + e] == (a, e));
            }
        }
        origin
    }
}

// ---- A row for each element
/// What an `expand` of these columns is told, as the lowering writes one: an empty array and a
/// null give no row.
pub open spec fn opening(columns: Seq<(String, String)>) -> Opening {
    Opening {
        columns: columns.map_values(|n: (String, String)| (n.0@, n.1@)),
        index: None,
        missing: DropKeep::Drop,
        empty: DropKeep::Drop,
        maps: Maps::One,
        most: None,
    }
}

/// The rows of each row's elements, one after another.
pub open spec fn spread_by(columns: Seq<(String, String)>) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples| out == spread(rows, opening(columns))
}

/// An `expand` that the lowering writes spreads the rows of its input.
#[verifier::spinoff_prover]
pub proof fn lemma_expand_makes(
    to: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    columns: Seq<(String, String)>,
)
    requires
        is_node(
            to,
            "expand"@,
            seq![
                ("input"@, from),
                ("columns"@, each_two(columns)),
                ("missing"@, DropKeep::Drop.formal()),
                ("empty"@, DropKeep::Drop.formal()),
                ("maps"@, Maps::One.formal()),
            ],
        ),
    ensures
        makes(to, from, names, terms, spread_by(columns)),
{
    let does = spread_by(columns);
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] super::flows::made_at(w, p, at, from, found, does) by {
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("columns");
        reveal_strlit("index");
        reveal_strlit("missing");
        reveal_strlit("empty");
        reveal_strlit("maps");
        let members = seq![
            ("input"@, from),
            ("columns"@, each_two(columns)),
            ("missing"@, DropKeep::Drop.formal()),
            ("empty"@, DropKeep::Drop.formal()),
            ("maps"@, Maps::One.formal()),
        ];
        assert("node"@[0] == 'n' && "maps"@[0] == 'm' && "input"@[0] == 'i' && "index"@[0] == 'i');
        assert("input"@[2] == 'p' && "index"@[2] == 'd' && "empty"@[0] == 'e');
        assert("columns"@.len() == 7 && "missing"@.len() == 7 && "columns"@[0] == 'c');
        assert("maps"@.len() == 4 && "node"@.len() == 4);
        lemma_node(to, "expand"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "columns"@ && members[2].0
            == "missing"@);
        assert(members[3].0 == "empty"@ && members[4].0 == "maps"@);
        assert(get_of(to, "index"@) is None);
        lemma_expand_says(to, p);
        DropKeep::Drop.lemma_reads();
        Maps::One.lemma_reads();
        lemma_two_names(columns);
        if let means::Plan::Expand { input, columns: read, index, missing, empty, maps } = p {
            assert(read =~= opening(columns).columns);
            assert(index is None);
            if let Ok(rows) = opentide_semantics::meaning::table(w, *input, at.part(0)) {
                lemma_expand_tells(w, p, at, rows);
            }
            assert(says_plan(from, *input) && opentide_semantics::meaning::table(
                w,
                *input,
                at.part(0),
            ) == opentide_semantics::meaning::table(w, *input, at.part(0)));
        }
    }
}

} // verus!
