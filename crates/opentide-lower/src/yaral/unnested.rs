//! The columns that an input has for what is unnested, by their names: which path each is
//! of, what it is read from, and that the columns of an element are found in a row by it.
//!
//! Ghost only: `fields::Input::read` makes the columns.

use opentide_semantics::demand::lemma_place;
use opentide_semantics::value::{Record, Text, Value, below, column, holds, one, place, value_at};
use vstd::prelude::*;

use super::meaning::asked::{Asked, Step, Typing};
use super::meaning::fields::{elements, or_zero, start, typed_after};
use super::meaning::stages::copies::Copy;
use super::opened::{found, is_list, items, last_open, lemma_last_open, lemma_prefix, raw};
use super::own::{names_only, or_none, repeated_at};
use super::spelled::unique::{lemma_spelled_unique, name_char, reader_name, reader_steps, spelled};

verus! {

/// A column that an input sets for a path: with its value in a copy, or, of a repeated
/// field, with the whole list that it has there.
pub(super) ghost struct Reading {
    pub under: Seq<Step>,
    pub list: bool,
}

/// How many of the first `n` steps are repeated fields.
pub(super) open spec fn depth_of(of: Typing, steps: Seq<Step>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        depth_of(of, steps, n - 1) + if repeated_at(of, steps, n - 1) {
            1nat
        } else {
            0nat
        }
    }
}

/// How many repeated fields are unnested before a column can be set.
pub(super) open spec fn level_of(of: Typing, r: Reading) -> nat {
    if r.list {
        depth_of(of, r.under, r.under.len() - 1)
    } else {
        depth_of(of, r.under, r.under.len() as int)
    }
}

/// The column of an element of a repeated field.
pub(super) open spec fn element_of(list: Seq<Step>) -> Text {
    "$element."@ + spelled(list)
}

/// The column that a path is set in.
pub(super) open spec fn column_of(of: Typing, r: Reading) -> Text {
    if r.list {
        if level_of(of, r) == 0 {
            spelled(r.under)
        } else {
            "$list."@ + spelled(r.under)
        }
    } else if repeated_at(of, r.under, r.under.len() - 1) {
        element_of(r.under)
    } else {
        spelled(r.under)
    }
}

/// Behind which step the element is that a path is read from.
pub(super) open spec fn stem_of(of: Typing, r: Reading) -> int {
    last_open(
        of,
        r.under,
        if r.list {
            r.under.len() - 1
        } else {
            r.under.len() as int
        },
    )
}

/// The column that a path is read from.
pub(super) open spec fn source_of(of: Typing, r: Reading) -> Text {
    let p = stem_of(of, r);
    if p == 0 {
        spelled(r.under)
    } else if p == r.under.len() {
        element_of(r.under)
    } else {
        element_of(r.under.take(p)) + "."@ + spelled(r.under.subrange(p, r.under.len() as int))
    }
}

/// Whether a path is one that a column can be set for: of names that the reader makes,
/// and a list only of a repeated field.
pub(super) open spec fn readable(of: Typing, r: Reading) -> bool {
    &&& r.under.len() > 0
    &&& names_only(r.under)
    &&& reader_steps(r.under)
    &&& r.list ==> repeated_at(of, r.under, r.under.len() - 1)
}

/// What a column holds of what it is read from: an empty list, or the zero value of the
/// path's type, where there is nothing.
pub(super) open spec fn filling(q: Asked, of: Typing, r: Reading, cell: Value) -> Value {
    if r.list {
        or_none(cell)
    } else {
        or_zero(q, typed_after(of, r.under), cell)
    }
}

/// What a path has in a copy, without a zero value.
pub(super) open spec fn bare(c: Copy, of: Typing, v: Value, r: Reading) -> Value {
    if r.list {
        raw(c, of, v, r.under)
    } else {
        found(c, of, v, r.under)
    }
}

/// What the column of a path holds in a copy.
pub(super) open spec fn wanted(q: Asked, c: Copy, of: Typing, v: Value, r: Reading) -> Value {
    filling(q, of, r, one(bare(c, of, v, r)))
}

/// Whether what an event has at a path is of the shape that the schema gives it, whichever
/// elements a copy has: a field that is not repeated no list of one value, and a repeated
/// one no list or nothing as an element.
pub(super) open spec fn shaped_in(of: Typing, v: Value, r: Reading) -> bool {
    forall|c: Copy|
        if repeated_at(of, r.under, r.under.len() - 1) {
            forall|i: int|
                0 <= i < items(c, of, v, r.under).len() ==> !((#[trigger] items(
                    c,
                    of,
                    v,
                    r.under,
                )[i]) is List) && !(items(c, of, v, r.under)[i] is Missing)
        } else {
            one(#[trigger] raw(c, of, v, r.under)) == raw(c, of, v, r.under)
        }
}

/// How many are repeated among more steps is no fewer, and one more behind one.
pub(super) proof fn lemma_depth(of: Typing, steps: Seq<Step>, m: int, n: int)
    requires
        0 <= m <= n <= steps.len(),
    ensures
        depth_of(of, steps, m) <= depth_of(of, steps, n),
        m < n && repeated_at(of, steps, m) ==> depth_of(of, steps, m) < depth_of(of, steps, n),
        depth_of(of, steps.take(n), m) == depth_of(of, steps, m),
        depth_of(of, steps, n) == 0 <==> last_open(of, steps, n) == 0,
        last_open(of, steps, n) > 0 ==> depth_of(of, steps, last_open(of, steps, n)) == depth_of(
            of,
            steps,
            n,
        ),
    decreases n - m, n,
{
    lemma_prefix(of, steps, n);
    lemma_depth_take(of, steps, m, n);
    lemma_depth_last(of, steps, n);
    if m < n {
        lemma_depth_up(of, steps, m, n);
    }
}

proof fn lemma_depth_take(of: Typing, steps: Seq<Step>, m: int, n: int)
    requires
        0 <= m <= n <= steps.len(),
    ensures
        depth_of(of, steps.take(n), m) == depth_of(of, steps, m),
    decreases m,
{
    lemma_prefix(of, steps, n);
    if m > 0 {
        lemma_depth_take(of, steps, m - 1, n);
        assert(repeated_at(of, steps.take(n), m - 1) == repeated_at(of, steps, m - 1));
    }
}

proof fn lemma_depth_last(of: Typing, steps: Seq<Step>, n: int)
    requires
        0 <= n <= steps.len(),
    ensures
        depth_of(of, steps, n) == 0 <==> last_open(of, steps, n) == 0,
        last_open(of, steps, n) > 0 ==> depth_of(of, steps, last_open(of, steps, n)) == depth_of(
            of,
            steps,
            n,
        ),
    decreases n,
{
    if n > 0 {
        lemma_depth_last(of, steps, n - 1);
        lemma_last_open(of, steps, n);
    }
}

proof fn lemma_depth_up(of: Typing, steps: Seq<Step>, m: int, n: int)
    requires
        0 <= m < n <= steps.len(),
    ensures
        depth_of(of, steps, m + 1) <= depth_of(of, steps, n),
        depth_of(of, steps, m) <= depth_of(of, steps, m + 1),
        repeated_at(of, steps, m) ==> depth_of(of, steps, m) < depth_of(of, steps, m + 1),
    decreases n - m,
{
    if m + 1 < n {
        lemma_depth_up(of, steps, m + 1, n);
    }
}

/// The first characters of the names.
proof fn lemma_marks()
    ensures
        "$element."@.len() == 9,
        "$element."@[0] == '$',
        "$element."@[1] == 'e',
        "$list."@.len() == 6,
        "$list."@[0] == '$',
        "$list."@[1] == 'l',
        "."@ == seq!['.'],
{
    reveal_strlit("$element.");
    reveal_strlit("$list.");
    reveal_strlit(".");
    assert("."@ =~= seq!['.']);
}

/// The text of names starts with a character of a name.
proof fn lemma_starts(steps: Seq<Step>)
    requires
        steps.len() > 0,
        names_only(steps),
        reader_steps(steps),
    ensures
        spelled(steps).len() > 0,
        name_char(spelled(steps)[0]),
    decreases steps.len(),
{
    let last = steps[steps.len() - 1];
    assert(last is Name && reader_name(last->Name_0));
    if steps.len() == 1 {
        assert(steps.drop_last() =~= Seq::<Step>::empty());
        assert(spelled(steps) == last->Name_0);
    } else {
        lemma_less(steps);
        lemma_starts(steps.drop_last());
    }
}

/// Without the last they are still names of the reader.
proof fn lemma_less(steps: Seq<Step>)
    requires
        steps.len() > 0,
        names_only(steps),
        reader_steps(steps),
    ensures
        names_only(steps.drop_last()),
        reader_steps(steps.drop_last()),
{
    let less = steps.drop_last();
    assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]) is Name by {
        assert(steps[i] is Name);
    }
    assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i] matches Step::Name(name)
        ==> reader_name(name)) by {
        assert(less[i] == steps[i]);
    }
}

/// The first of them are names of the reader too.
pub(super) proof fn lemma_first(steps: Seq<Step>, n: int)
    requires
        0 <= n <= steps.len(),
        names_only(steps),
        reader_steps(steps),
    ensures
        names_only(steps.take(n)),
        reader_steps(steps.take(n)),
{
    let less = steps.take(n);
    assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]) is Name by {
        assert(steps[i] is Name);
    }
    assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i] matches Step::Name(name)
        ==> reader_name(name)) by {
        assert(less[i] == steps[i]);
    }
}

/// A column is of one path only.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_column_unique(of: Typing, a: Reading, b: Reading)
    requires
        readable(of, a),
        readable(of, b),
        column_of(of, a) == column_of(of, b),
    ensures
        a == b,
{
    lemma_marks();
    lemma_starts(a.under);
    lemma_starts(b.under);
    let (x, y) = (column_of(of, a), column_of(of, b));
    let (s, t) = (spelled(a.under), spelled(b.under));
    assert(x[0] == y[0] && x[1] == y[1]);
    assert(s == t) by {
        if x[0] == '$' {
            if x[1] == 'e' {
                assert(x.skip(9) =~= s && y.skip(9) =~= t);
            } else {
                assert(x.skip(6) =~= s && y.skip(6) =~= t);
            }
        }
    }
    lemma_spelled_unique(a.under, b.under);
}

/// An element's column is no column that is set, but that of the path itself, read as one
/// of its elements.
pub(super) proof fn lemma_element_apart(of: Typing, list: Seq<Step>, r: Reading)
    requires
        is_list(of, list),
        reader_steps(list),
        readable(of, r),
        column_of(of, r) == element_of(list),
    ensures
        r == (Reading { under: list, list: false }),
{
    lemma_column_unique(of, r, Reading { under: list, list: false });
}

/// Two elements' columns are of one repeated field.
pub(super) proof fn lemma_element_unique(of: Typing, a: Seq<Step>, b: Seq<Step>)
    requires
        is_list(of, a),
        is_list(of, b),
        reader_steps(a),
        reader_steps(b),
        element_of(a) == element_of(b),
    ensures
        a == b,
{
    lemma_column_unique(of, Reading { under: a, list: false }, Reading { under: b, list: false });
}

/// What stands before a dot in the text of a path is the text of its first steps.
proof fn lemma_before_dot(steps: Seq<Step>, at: int)
    requires
        names_only(steps),
        reader_steps(steps),
        0 <= at < spelled(steps).len(),
        spelled(steps)[at] == '.',
    ensures
        exists|m: int|
            0 < m < steps.len() && #[trigger] spelled(steps.take(m)) == spelled(steps).take(at),
    decreases steps.len(),
{
    let last = steps[steps.len() - 1];
    assert(last is Name && reader_name(last->Name_0));
    let name = last->Name_0;
    let less = steps.drop_last();
    lemma_less(steps);
    let n = less.len() as int;
    assert(steps.take(n) =~= less);
    if n == 0 {
        assert(less =~= Seq::<Step>::empty());
        assert(spelled(less) == Seq::<char>::empty());
        assert(spelled(steps) == name);
        assert(name_char(name[at]));
    } else {
        lemma_starts(less);
        let t = spelled(less);
        assert(spelled(steps) == t + seq!['.'] + name);
        if at < t.len() {
            assert(t[at] == '.');
            lemma_before_dot(less, at);
            let m = choose|m: int|
                0 < m < less.len() && #[trigger] spelled(less.take(m)) == t.take(at);
            assert(less.take(m) =~= steps.take(m));
            assert(t.take(at) =~= spelled(steps).take(at));
        } else if at == t.len() {
            assert(spelled(steps).take(at) =~= t);
        } else {
            assert(spelled(steps)[at] == name[at - t.len() - 1]);
            assert(name_char(name[at - t.len() - 1]));
        }
    }
}

/// The text of a path is that of its first steps, a dot and that of the others.
proof fn lemma_text_split(steps: Seq<Step>, p: int)
    requires
        0 < p < steps.len(),
        names_only(steps),
        reader_steps(steps),
    ensures
        spelled(steps) == spelled(steps.take(p)) + "."@ + spelled(
            steps.subrange(p, steps.len() as int),
        ),
    decreases steps.len(),
{
    lemma_marks();
    let n = steps.len() as int;
    let less = steps.drop_last();
    lemma_less(steps);
    lemma_first(steps, p);
    lemma_starts(steps.take(p));
    let rest = steps.subrange(p, n);
    assert(steps[n - 1] is Name);
    assert(rest.last() == steps.last());
    if p == n - 1 {
        assert(steps.take(p) =~= less);
        assert(rest.drop_last() =~= Seq::<Step>::empty());
        assert(spelled(rest.drop_last()) == Seq::<char>::empty());
        assert(spelled(rest) == steps.last()->Name_0);
        assert(spelled(steps) =~= spelled(less) + "."@ + spelled(rest));
    } else {
        lemma_text_split(less, p);
        assert(less.take(p) =~= steps.take(p));
        assert(rest.drop_last() =~= less.subrange(p, n - 1));
        lemma_starts(less);
        lemma_rest_names(steps, p, n - 1);
        lemma_starts(less.subrange(p, n - 1));
        assert(spelled(steps) =~= spelled(steps.take(p)) + "."@ + spelled(rest));
    }
}

/// Some steps of a path in a row are names of the reader too.
proof fn lemma_rest_names(steps: Seq<Step>, p: int, n: int)
    requires
        0 <= p <= n <= steps.len(),
        names_only(steps),
        reader_steps(steps),
    ensures
        names_only(steps.subrange(p, n)),
        reader_steps(steps.subrange(p, n)),
{
    let less = steps.subrange(p, n);
    assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]) is Name by {
        assert(steps[p + i] is Name);
    }
    assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i] matches Step::Name(name)
        ==> reader_name(name)) by {
        assert(less[i] == steps[p + i]);
    }
}

/// A dotted name is read in the longest column that is its start.
proof fn lemma_below_at(row: Record, name: Text, stem: Text, most: nat)
    requires
        0 < stem.len() < most <= name.len(),
        name.take(stem.len() as int) == stem,
        name[stem.len() as int] == '.',
        holds(row, stem),
        forall|at: int|
            stem.len() < at < most && #[trigger] name[at] == '.' ==> !holds(row, name.take(at)),
    ensures
        below(Value::Map(row), name, most) == column(
            value_at(row, stem),
            name.skip(stem.len() as int + 1),
        ),
    decreases most,
{
    reveal(column);
    let at = (most - 1) as int;
    lemma_place(row, name.take(at));
    if at > stem.len() {
        lemma_below_at(row, name, stem, at as nat);
        if name[at] == '.' {
            assert(!holds(row, name.take(at)));
        }
        assert(below(Value::Map(row), name, most) == below(Value::Map(row), name, at as nat));
    } else {
        assert(name.take(at) == stem);
        assert(value_at(row, stem) == row[place(row, stem)].1);
        assert(below(Value::Map(row), name, most) == column(
            row[place(row, stem)].1,
            name.skip(at + 1),
        ));
    }
}

/// Whether a row has no column that is named as those of an element or of a list that is
/// unnested, but some.
pub(super) open spec fn has_only(row: Record, some: spec_fn(Text) -> bool) -> bool {
    forall|name: Text| #[trigger]
        holds(row, name) && name.len() > 9 && name.take(9) == "$element."@ ==> some(name)
}

/// What is below an element is read from the element's column, where no column that a row
/// has is that of a repeated field further down the path.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_read_below(
    of: Typing,
    row: Record,
    under: Seq<Step>,
    p: int,
    some: spec_fn(Text) -> bool,
)
    requires
        0 < p < under.len(),
        names_only(under),
        reader_steps(under),
        holds(row, element_of(under.take(p))),
        has_only(row, some),
        forall|m: int| p < m <= under.len() ==> !some(#[trigger] element_of(under.take(m))),
    ensures
        column(
            Value::Map(row),
            element_of(under.take(p)) + "."@ + spelled(under.subrange(p, under.len() as int)),
        ) == column(
            value_at(row, element_of(under.take(p))),
            spelled(under.subrange(p, under.len() as int)),
        ),
{
    lemma_marks();
    let n = under.len() as int;
    let stem = element_of(under.take(p));
    let rest = spelled(under.subrange(p, n));
    let name = stem + "."@ + rest;
    let mark = "$element."@;
    lemma_text_split(under, p);
    lemma_first(under, p);
    lemma_starts(under.take(p));
    lemma_starts(under);
    lemma_rest_names(under, p, n);
    lemma_starts(under.subrange(p, n));
    assert(name =~= mark + spelled(under));
    assert(under.take(n) =~= under);
    assert(name == element_of(under.take(n)));
    assert(name.take(9) =~= mark);
    assert(!holds(row, name));
    assert forall|at: int|
        stem.len() < at < name.len() && #[trigger] name[at] == '.' implies !holds(
        row,
        name.take(at),
    ) by {
        let t = spelled(under);
        assert(t[at - 9] == '.');
        lemma_before_dot(under, at - 9);
        let m = choose|m: int|
            0 < m < under.len() && #[trigger] spelled(under.take(m)) == t.take(at - 9);
        assert(name.take(at) =~= element_of(under.take(m)));
        assert(name.take(at).take(9) =~= mark);
        if m <= p {
            lemma_longer(under, m, p);
        }
        assert(!some(element_of(under.take(m))));
    }
    assert(name.take(stem.len() as int) =~= stem);
    assert(name.skip(stem.len() as int + 1) =~= rest);
    lemma_below_at(row, name, stem, name.len());
    reveal(column);
}

/// More steps have no shorter text.
proof fn lemma_longer(steps: Seq<Step>, m: int, p: int)
    requires
        0 < m <= p <= steps.len(),
        names_only(steps),
        reader_steps(steps),
    ensures
        spelled(steps.take(m)).len() <= spelled(steps.take(p)).len(),
{
    let to = steps.take(p);
    lemma_first(steps, p);
    assert(to.take(m) =~= steps.take(m));
    if m < p {
        lemma_text_split(to, m);
    } else {
        assert(to =~= steps.take(m));
    }
}

/// A path's text is not empty.
pub(super) proof fn lemma_text_there(steps: Seq<Step>)
    requires
        steps.len() > 0,
        names_only(steps),
        reader_steps(steps),
    ensures
        spelled(steps).len() > 0,
{
    lemma_starts(steps);
}

/// Nor is that of its last steps.
pub(super) proof fn lemma_rest_there(steps: Seq<Step>, p: int)
    requires
        0 <= p < steps.len(),
        names_only(steps),
        reader_steps(steps),
    ensures
        spelled(steps.subrange(p, steps.len() as int)).len() > 0,
{
    lemma_rest_names(steps, p, steps.len() as int);
    lemma_starts(steps.subrange(p, steps.len() as int));
}

/// Steps whose element's column is set are a repeated field.
pub(super) proof fn lemma_element_text(of: Typing, r: Reading, list: Seq<Step>)
    requires
        readable(of, r),
        list.len() > 0,
        names_only(list),
        reader_steps(list),
        column_of(of, r) == element_of(list),
    ensures
        r == (Reading { under: list, list: false }),
        is_list(of, list),
{
    lemma_marks();
    lemma_starts(r.under);
    lemma_starts(list);
    let x = column_of(of, r);
    assert(x[0] == '$' && x[1] == 'e');
    assert(x.skip(9) =~= spelled(list));
    assert(x.skip(9) =~= spelled(r.under));
    lemma_spelled_unique(r.under, list);
}

/// The elements of a list that a column holds are those that the event has.
pub(super) proof fn lemma_elements_held(q: Asked, c: Copy, of: Typing, v: Value, r: Reading)
    requires
        r.list,
        repeated_at(of, r.under, r.under.len() - 1),
        shaped_in(of, v, r),
    ensures
        crate::told::expanded::elements(
            wanted(q, c, of, v, r),
            opentide_semantics::words::Maps::One,
        ) == items(c, of, v, r.under),
{
    let v0 = raw(c, of, v, r.under);
    let all = items(c, of, v, r.under);
    let got = crate::told::expanded::elements(
        wanted(q, c, of, v, r),
        opentide_semantics::words::Maps::One,
    );
    assert(all == elements(v0));
    if let Value::List(xs) = v0 {
        if xs.len() == 1 {
            assert(all[0] == xs[0]);
            assert(one(v0) == one(xs[0]));
            assert(one(xs[0]) == xs[0]);
            assert(got =~= all);
        } else {
            assert(got =~= all);
        }
    } else {
        assert(got =~= all);
    }
}

} // verus!
