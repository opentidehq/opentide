//! Columns that an input sets beside those of the paths whose rows are proved: of a path
//! with a place or a key, `about[1].hostname` or `additional.fields["k"]`. Their names have a
//! `[`, which no name of a path of names alone has, and which no such name is read through. So
//! a row with them holds in every other column what the row without them does.
//!
//! What is proved: two rows that differ in such columns alone are read alike under every
//! other name (`lemma_read_alike`), and stay so where a level's columns are set
//! (`lemma_set_alike`) and a list is unnested (`lemma_spread_alike`).
//!
//! Ghost only.

use opentide_semantics::algebra::seqs::lemma_filter_map;
use opentide_semantics::env::{Scope, Table, Tuple};

use opentide_semantics::kept_columns::{lemma_over, lemma_with};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, below, column, holds, over, place, value_at};
use vstd::prelude::*;

use super::meaning::asked::{Step, Typing};
use super::own::names_only;
use super::spelled::unique::{name_char, reader_name, reader_steps, spelled};
use super::spelled::{Said, with_step, written_as};
use super::unnested::{Reading, column_of, element_of, readable, source_of};
use crate::form::{Term, Value as _};
use crate::made::says_term;
use crate::told::expanded::{Opening, lists_of, row_at, rows_of, set_at};
use crate::told::{alike, gives, worth};

verus! {

/// Whether a name is one of a column beside those of paths of names.
pub(super) open spec fn beside(name: Text) -> bool {
    name.contains('[')
}

/// Whether two rows hold the same in every other column.
pub(super) open spec fn rows_alike(a: Record, b: Record) -> bool {
    forall|name: Text| #[trigger]
        beside(name) || holds(a, name) == holds(b, name) && value_at(a, name) == value_at(b, name)
}

/// The columns of some that are of paths of names.
pub(super) open spec fn own_of(set: Seq<(String, Term)>) -> Seq<(String, Term)> {
    set.filter(|c: (String, Term)| !beside(c.0@))
}

/// Whether a term has some value here.
pub(super) open spec fn gives_some(w: World, term: Term, s: Scope) -> bool {
    exists|v: Value| #[trigger] worth(w, term, s, v)
}

/// Whether a term always has some value: it stops no row and no run.
pub(super) open spec fn answers(term: Term) -> bool {
    forall|w: World, s: Scope| #[trigger] gives_some(w, term, s)
}

/// Whether a term, as the definition reads it, has this value.
pub(super) open spec fn reads_as(w: World, term: Term, s: Scope, v: Value) -> bool {
    exists|x: means::Term| #[trigger] says_term(term.formal(), x) && gives(w, x, s, v)
}

/// The value that a term has.
pub(super) open spec fn value_in(w: World, term: Term, s: Scope) -> Value {
    choose|v: Value| #[trigger] reads_as(w, term, s, v)
}

/// A term has one value.
pub(super) proof fn lemma_one_answer(w: World, x: means::Term, s: Scope, a: Value, b: Value)
    requires
        gives(w, x, s, a),
        gives(w, x, s, b),
    ensures
        a == b,
{
    reveal(gives);
    assert(alike(s, s));
}

/// The value of a term is that which it is proved to be worth, at every scope of the row.
pub(super) proof fn lemma_value_in(
    w: World,
    term: Term,
    x: means::Term,
    s: Scope,
    here: Scope,
    v: Value,
)
    requires
        worth(w, term, s, v),
        says_term(term.formal(), x),
        alike(here, s),
    ensures
        value_in(w, term, s) == v,
        gives(w, x, here, v),
{
    assert(gives(w, x, s, v));
    assert(reads_as(w, term, s, v));
    let u = value_in(w, term, s);
    let y = choose|y: means::Term| #[trigger] says_term(term.formal(), y) && gives(w, y, s, u);
    assert(gives(w, y, s, v));
    lemma_one_answer(w, y, s, u, v);
    reveal(gives);
    assert forall|there: Scope| #[trigger] alike(there, here) implies alike(there, s) by {}
}

/// A dotted name without a `[` is read through columns without one.
proof fn lemma_below_alike(a: Record, b: Record, name: Text, most: nat)
    requires
        rows_alike(a, b),
        !beside(name),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if 1 < most <= name.len() {
        let at = most - 1;
        let stem = name.take(at);
        assert(!beside(stem)) by {
            if beside(stem) {
                let i = choose|i: int| 0 <= i < stem.len() && stem[i] == '[';
                assert(name[i] == '[');
            }
        }
        super::own_rows::lemma_found(a, stem);
        super::own_rows::lemma_found(b, stem);
        assert(holds(a, stem) == holds(b, stem) && value_at(a, stem) == value_at(b, stem));
        lemma_below_alike(a, b, name, at as nat);
    }
}

/// Such rows are read alike under every name without a `[`.
pub(super) proof fn lemma_read_alike(a: Record, b: Record, name: Text)
    requires
        rows_alike(a, b),
        !beside(name),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    reveal(column);
    assert(holds(a, name) == holds(b, name) && value_at(a, name) == value_at(b, name));
    lemma_below_alike(a, b, name, name.len());
}

/// Such rows stay so where the same is set in both, and more columns beside them in one.
proof fn lemma_over_alike(a: Record, b: Record, more: Record)
    requires
        rows_alike(a, b),
    ensures
        rows_alike(over(a, more), over(b, more.filter(|c: (Text, Value)| !beside(c.0)))),
    decreases more.len(),
{
    reveal(Seq::filter);
    let own = |c: (Text, Value)| !beside(c.0);
    if more.len() > 0 {
        let (rest, last) = (more.drop_last(), more.last());
        lemma_over_alike(a, b, rest);
        let (x, y) = (over(a, rest), over(b, rest.filter(own)));
        let kept = rest.filter(own).push(last);
        assert(kept.drop_last() =~= rest.filter(own));
        assert forall|name: Text| #[trigger]
            beside(name) || holds(over(a, more), name) == holds(over(b, more.filter(own)), name)
                && value_at(over(a, more), name) == value_at(over(b, more.filter(own)), name) by {
            lemma_with(x, last.0, last.1, name);
            lemma_with(y, last.0, last.1, name);
            assert(beside(name) || holds(x, name) == holds(y, name) && value_at(x, name)
                == value_at(y, name));
        }
    } else {
        assert(more.filter(own) =~= Seq::empty());
    }
}

/// The columns that a level sets in a row, each with the value of its term.
pub(super) open spec fn set_in(
    w: World,
    s: Scope,
    set: Seq<(String, Term)>,
    row: Record,
) -> Record {
    set.map_values(|c: (String, Term)| (c.0@, value_in(w, c.1, Scope { row, ..s })))
}

/// Two rows that are alike stay so where a level's columns are set in the one, and those of
/// them that are of paths of names in the other.
pub(super) proof fn lemma_set_alike(
    w: World,
    s: Scope,
    set: Seq<(String, Term)>,
    a: Record,
    b: Record,
    own: Record,
)
    requires
        rows_alike(a, b),
        own.len() == own_of(set).len(),
        forall|i: int|
            0 <= i < own.len() ==> (#[trigger] own[i]) == (
                own_of(set)[i].0@,
                value_in(w, own_of(set)[i].1, Scope { row: a, ..s }),
            ),
    ensures
        rows_alike(over(a, set_in(w, s, set, a)), over(b, own)),
{
    let f = |c: (String, Term)| (c.0@, value_in(w, c.1, Scope { row: a, ..s }));
    let is = |c: (Text, Value)| !beside(c.0);
    lemma_over_alike(a, b, set_in(w, s, set, a));
    lemma_filter_map(set, f, is);
    let (p, r) = (|c: (String, Term)| is(f(c)), |c: (String, Term)| !beside(c.0@));
    lemma_filter_same(set, p, r);
    assert(own_of(set).map_values(f) =~= own);
}

/// Two tests that say the same keep the same.
pub(super) proof fn lemma_filter_same<A>(s: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]) == g(s[i]),
    ensures
        s.filter(f) == s.filter(g),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies f(#[trigger] t[i]) == g(t[i]) by {
            assert(t[i] == s[i]);
        }
        lemma_filter_same(t, f, g);
        assert(f(s[s.len() - 1]) == g(s[s.len() - 1]));
    }
}

/// Two rows that are alike give as many rows where a list is unnested, each like the other's.
pub(super) proof fn lemma_spread_alike(a: Tuple, b: Tuple, o: Opening)
    requires
        rows_alike(a.row, b.row),
        a.behind == b.behind,
        o.index is None,
        forall|c: int| 0 <= c < o.columns.len() ==> !beside((#[trigger] o.columns[c]).0),
    ensures
        rows_of(a, o).len() == rows_of(b, o).len(),
        forall|i: int|
            0 <= i < rows_of(a, o).len() ==> rows_alike(
                (#[trigger] rows_of(a, o)[i]).row,
                rows_of(b, o)[i].row,
            ) && rows_of(a, o)[i].behind == rows_of(b, o)[i].behind,
{
    assert forall|c: int| 0 <= c < o.columns.len() implies crate::told::expanded::cell(
        a,
        (#[trigger] o.columns[c]).0,
    ) == crate::told::expanded::cell(b, o.columns[c].0) by {
        lemma_read_alike(a.row, b.row, o.columns[c].0);
    }
    assert(lists_of(a, o) =~= lists_of(b, o));
    assert(crate::told::expanded::some_missing(a, o) == crate::told::expanded::some_missing(b, o));
    assert forall|i: int| 0 <= i < rows_of(a, o).len() implies rows_alike(
        (#[trigger] rows_of(a, o)[i]).row,
        rows_of(b, o)[i].row,
    ) && rows_of(a, o)[i].behind == rows_of(b, o)[i].behind by {
        let set = set_at(a, o, i);
        assert(set =~= set_at(b, o, i));
        assert(rows_of(b, o)[i] == row_at(b, o, i));
        assert forall|name: Text| #[trigger]
            beside(name) || holds(over(a.row, set), name) == holds(over(b.row, set), name)
                && value_at(over(a.row, set), name) == value_at(over(b.row, set), name) by {
            lemma_over(a.row, set, name);
            lemma_over(b.row, set, name);
            assert(beside(name) || holds(a.row, name) == holds(b.row, name) && value_at(a.row, name)
                == value_at(b.row, name));
        }
    }
}

/// The text of names has no `[`.
proof fn lemma_names_plain(steps: Seq<Step>)
    requires
        names_only(steps),
        reader_steps(steps),
    ensures
        !beside(spelled(steps)),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let less = steps.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]) is Name by {
            assert(steps[k] is Name);
        }
        assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k] matches Step::Name(
            name,
        ) ==> reader_name(name)) by {
            assert(steps[k] == less[k]);
        }
        lemma_names_plain(less);
        let last = steps[steps.len() - 1];
        assert(last is Name);
        let name = last->Name_0;
        assert(reader_name(name));
        let (before, all) = (spelled(less), spelled(steps));
        if beside(all) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == '[';
            if before.len() == 0 {
                assert(name_char(name[i]));
            } else if i < before.len() {
                assert(before[i] == '[');
            } else if i > before.len() {
                assert(all[i] == name[i - before.len() - 1]);
                assert(name_char(name[i - before.len() - 1]));
            } else {
                assert(all[i] == '.');
            }
        }
    }
}

/// Two texts without one, one behind the other, have none.
proof fn lemma_plain_add(a: Text, b: Text)
    requires
        !beside(a),
        !beside(b),
    ensures
        !beside(a + b),
{
    if beside(a + b) {
        let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == '[';
        if i < a.len() {
            assert(a[i] == '[');
        } else {
            assert(b[i - a.len()] == '[');
        }
    }
}

/// Steps of some steps of names are such steps.
proof fn lemma_part_plain(steps: Seq<Step>, a: int, b: int)
    requires
        names_only(steps),
        reader_steps(steps),
        0 <= a <= b <= steps.len(),
    ensures
        !beside(spelled(steps.subrange(a, b))),
{
    let part = steps.subrange(a, b);
    assert forall|k: int| 0 <= k < part.len() implies (#[trigger] part[k]) is Name by {
        assert(steps[a + k] is Name);
    }
    assert forall|k: int| 0 <= k < part.len() implies (#[trigger] part[k] matches Step::Name(name)
        ==> reader_name(name)) by {
        assert(steps[a + k] == part[k]);
    }
    lemma_names_plain(part);
}

/// No element's column has a `[`.
pub(super) proof fn lemma_element_plain(list: Seq<Step>)
    requires
        names_only(list),
        reader_steps(list),
    ensures
        !beside(element_of(list)),
{
    reveal_strlit("$element.");
    lemma_names_plain(list);
    lemma_plain_add("$element."@, spelled(list));
}

/// Nor has the column of a path of names, nor what it is read from.
pub(super) proof fn lemma_reading_plain(of: Typing, r: Reading)
    requires
        readable(of, r),
    ensures
        !beside(column_of(of, r)),
        !beside(source_of(of, r)),
{
    reveal_strlit("$element.");
    reveal_strlit("$list.");
    reveal_strlit(".");
    let n = r.under.len() as int;
    lemma_names_plain(r.under);
    lemma_element_plain(r.under);
    lemma_plain_add("$list."@, spelled(r.under));
    let p = super::unnested::stem_of(of, r);
    super::opened::lemma_last_open(of, r.under, n);
    super::opened::lemma_last_open(of, r.under, n - 1);
    assert(0 <= p <= n);
    lemma_part_plain(r.under, 0, p);
    assert(r.under.subrange(0, p) =~= r.under.take(p));
    lemma_part_plain(r.under, p, n);
    lemma_plain_add("$element."@, spelled(r.under.take(p)));
    lemma_plain_add(element_of(r.under.take(p)), "."@);
    lemma_plain_add(element_of(r.under.take(p)) + "."@, spelled(r.under.subrange(p, n)));
}

/// A path with a place or a key has a column beside them.
pub(super) proof fn lemma_written_beside(steps: Seq<Said>, k: int)
    requires
        0 <= k < steps.len(),
        !(steps[k] is Field),
    ensures
        beside(written_as(steps)),
    decreases steps.len(),
{
    let before = written_as(steps.drop_last());
    let all = written_as(steps);
    if k == steps.len() - 1 {
        assert(all[before.len() as int] == '[');
    } else {
        assert(steps.drop_last()[k] == steps[k]);
        lemma_written_beside(steps.drop_last(), k);
        let i = choose|i: int| 0 <= i < before.len() && before[i] == '[';
        assert(all == with_step(before, steps.last()));
        assert(all[i] == '[');
    }
}

/// What one more column leaves of those of paths of names.
pub(super) proof fn lemma_own_push(set: Seq<(String, Term)>, one: (String, Term))
    ensures
        own_of(set.push(one)) == if beside(one.0@) {
            own_of(set)
        } else {
            own_of(set).push(one)
        },
{
    reveal(Seq::filter);
    assert(set.push(one).drop_last() =~= set);
}

/// One of them is one of all, and the other way round.
pub(super) proof fn lemma_own_has(set: Seq<(String, Term)>)
    ensures
        forall|i: int|
            0 <= i < set.len() && !beside((#[trigger] set[i]).0@) ==> own_of(set).contains(set[i]),
        forall|i: int|
            0 <= i < own_of(set).len() ==> set.contains(#[trigger] own_of(set)[i]) && !beside(
                own_of(set)[i].0@,
            ),
        own_of(set).len() <= set.len(),
    decreases set.len(),
{
    reveal(Seq::filter);
    if set.len() > 0 {
        let rest = set.drop_last();
        lemma_own_has(rest);
        let (own, all) = (own_of(rest), own_of(set));
        assert forall|i: int|
            0 <= i < set.len() && !beside((#[trigger] set[i]).0@) implies all.contains(set[i]) by {
            if i < rest.len() {
                assert(rest[i] == set[i]);
                let j = choose|j: int| 0 <= j < own.len() && own[j] == set[i];
                assert(all[j] == set[i]);
            } else {
                assert(all[own.len() as int] == set[i]);
            }
        }
        assert forall|i: int| 0 <= i < all.len() implies set.contains(#[trigger] all[i]) && !beside(
            all[i].0@,
        ) by {
            if i < own.len() {
                assert(all[i] == own[i]);
                let j = choose|j: int| 0 <= j < rest.len() && rest[j] == own[i];
                assert(set[j] == all[i]);
            } else {
                assert(set[set.len() - 1] == all[i]);
            }
        }
    }
}

} // verus!
