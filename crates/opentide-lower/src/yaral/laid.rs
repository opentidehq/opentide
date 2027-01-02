//! That what `fields::Input::read` sets and unnests, path after path, stays a layout
//! (`event_rows::Layout`), of which `node_rows` says what the rows are.
//!
//! What is proved (`laid_out`): an input made of paths of names alone has at each level
//! the columns of such paths, each with a term that is worth what the path has in a
//! copy, and the lists that are unnested there, each once and behind what it is read
//! from.
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_yaral::reading::Path;
use vstd::prelude::*;

use super::beside::{
    answers, beside, gives_some, lemma_own_has, lemma_own_push, lemma_reading_plain, own_of,
};
use super::event_rows::{
    Layout, event_shaped, has_no_element, laid, lemma_among, lists_at, many, opens_well,
    reads_well, whole_of,
};
use super::fields::{Input, Raw, Source, picks_beside};
use super::fits::own_root;
use super::meaning::asked::{Asked, From, Root, Step, Typing};
use super::meaning::fields::{
    dotted, elements, has_key, item, keyed, looked, own_column, root_of, rootless, start, step_of,
    stepped, steps_of, takes_list, zero,
};
use super::meaning::stages::copies::{Copy, along, copies_from, copies_of, path_copies};
use super::node_rows::{
    all_lists, chained, copied_plainly, copies_by, event_of, last_of, lemma_lists_from,
    lemma_meant_copies, lemma_unnested_rows, level_as, lists_read, made_as, reading_right,
    rows_of_event,
};
use super::opened::{each_of, is_list, last_open, lemma_each_itself, lists_from};
use super::own::{
    cell_of, column_read, lemma_steps_between, lemma_walked_places, names_only, repeated_at,
};
use super::spelled::unique::reader_steps;
use super::spelled::{all_said, walked};
use super::unnested::{
    Reading, column_of, depth_of, element_of, filling, lemma_column_unique, lemma_depth,
    lemma_element_unique, level_of, readable, source_of, stem_of,
};
use crate::form::Term;
use crate::made::says_plan;
use crate::told::rows::within;
use crate::told::worth;

verus! {

/// The columns and the lists of each level.
pub(super) type Depths = Seq<(Vec<(String, Term)>, Vec<(String, String)>)>;

/// The message that a source's own paths start in.
pub(super) open spec fn message_at(source: Source) -> Typing {
    start(own_root(source))
}

/// Whether what an input sets and unnests are the columns and lists of some layout.
pub(super) open spec fn laid_out(depths: Depths, of: Typing) -> bool {
    exists|l: Layout| l.of == of && laid(l) && #[trigger] made_as(depths, l)
}

/// The layout of what an input sets and unnests.
pub(super) open spec fn layout_of(input: Input) -> Layout {
    choose|l: Layout|
        l.of == message_at(input.source) && laid(l) && #[trigger] made_as(input.depths@, l)
}

/// Whether a list is unnested at a level.
pub(super) open spec fn opens_at(depths: Depths, d: int, list: Seq<Step>) -> bool {
    0 <= d < depths.len() && exists|k: int|
        0 <= k < depths[d].1@.len() && (#[trigger] depths[d].1@[k]).1@ == element_of(list)
}

/// Whether a column is set at a level.
pub(super) open spec fn sets_at(depths: Depths, d: int, name: Text) -> bool {
    0 <= d < depths.len() && exists|k: int|
        0 <= k < depths[d].0@.len() && (#[trigger] depths[d].0@[k]).0@ == name
}

/// Whether a column is set at a level by this term.
pub(super) open spec fn sets_term(depths: Depths, d: int, name: Text, term: Term) -> bool {
    0 <= d < depths.len() && exists|k: int|
        0 <= k < depths[d].0@.len() && (#[trigger] depths[d].0@[k]).0@ == name && depths[d].0@[k].1
            == term
}

/// Whether a list is unnested at a level into this column.
pub(super) open spec fn unnests_as(depths: Depths, d: int, list: Text, element: Text) -> bool {
    0 <= d < depths.len() && exists|k: int|
        0 <= k < depths[d].1@.len() && (#[trigger] depths[d].1@[k]).0@ == list && depths[d].1@[k].1@
            == element
}

/// Whether the same is set and unnested at each level.
pub(super) open spec fn sets_same(depths: Depths, was: Depths) -> bool {
    &&& forall|d: int, name: Text|
        #![trigger sets_at(depths, d, name)]
        #![trigger sets_at(was, d, name)]
        sets_at(depths, d, name) == sets_at(was, d, name)
    &&& forall|d: int, name: Text, term: Term|
        #![trigger sets_term(depths, d, name, term)]
        #![trigger sets_term(was, d, name, term)]
        sets_term(depths, d, name, term) == sets_term(was, d, name, term)
    &&& forall|d: int, list: Text, element: Text|
        #![trigger unnests_as(depths, d, list, element)]
        #![trigger unnests_as(was, d, list, element)]
        unnests_as(depths, d, list, element) == unnests_as(was, d, list, element)
}

/// What setting a column at a level does: the first term of a name stays, and nothing else
/// changes.
#[verifier::opaque]
pub(super) open spec fn has_set(
    depths: Depths,
    was: Depths,
    at: int,
    name: Text,
    term: Term,
) -> bool {
    &&& !sets_at(was, at, name) ==> sets_term(depths, at, name, term)
    &&& forall|d: int, other: Text, t: Term| #[trigger]
        sets_term(was, d, other, t) ==> sets_term(depths, d, other, t)
    &&& forall|d: int, list: Text, element: Text|
        #![trigger unnests_as(depths, d, list, element)]
        #![trigger unnests_as(was, d, list, element)]
        unnests_as(depths, d, list, element) == unnests_as(was, d, list, element)
    &&& forall|d: int, other: Text| #[trigger]
        sets_at(depths, d, other) ==> sets_at(was, d, other) || d == at && other == name
}

/// What unnesting a list at a level does: it is unnested once, and nothing is set.
#[verifier::opaque]
pub(super) open spec fn has_unnested(
    depths: Depths,
    was: Depths,
    at: int,
    list: Text,
    element: Text,
) -> bool {
    &&& exists|e: Text| #[trigger] unnests_as(depths, at, list, e)
    &&& (forall|e: Text| !#[trigger] unnests_as(was, at, list, e)) ==> unnests_as(
        depths,
        at,
        list,
        element,
    )
    &&& forall|d: int, other: Text, t: Term| #[trigger]
        sets_term(was, d, other, t) ==> sets_term(depths, d, other, t)
    &&& forall|d: int, other: Text| #[trigger] sets_at(depths, d, other) ==> sets_at(was, d, other)
}

/// A level with nothing in it sets nothing.
pub(super) proof fn lemma_deeper_same(depths: Depths, was: Depths)
    requires
        depths.len() == was.len() + 1,
        forall|d: int| 0 <= d < was.len() ==> #[trigger] depths[d] == was[d],
        depths[was.len() as int].0@.len() == 0,
        depths[was.len() as int].1@.len() == 0,
    ensures
        sets_same(depths, was),
{
    assert forall|d: int, name: Text| #[trigger]
        sets_at(depths, d, name) == sets_at(was, d, name) by {
        if 0 <= d < was.len() {
            assert(depths[d] == was[d]);
        }
    }
    assert forall|d: int, name: Text, term: Term| #[trigger]
        sets_term(depths, d, name, term) == sets_term(was, d, name, term) by {
        if 0 <= d < was.len() {
            assert(depths[d] == was[d]);
        }
    }
    assert forall|d: int, list: Text, element: Text| #[trigger]
        unnests_as(depths, d, list, element) == unnests_as(was, d, list, element) by {
        if 0 <= d < was.len() {
            assert(depths[d] == was[d]);
        }
    }
}

/// One column more at a level.
pub(super) proof fn lemma_set_one(depths: Depths, was: Depths, d: int, name: Text, term: Term)
    requires
        0 <= d < was.len(),
        depths.len() == was.len(),
        forall|e: int| 0 <= e < was.len() && e != d ==> #[trigger] depths[e] == was[e],
        depths[d].1 == was[d].1,
        depths[d].0@.len() == was[d].0@.len() + 1,
        depths[d].0@.last().0@ == name,
        depths[d].0@.last().1 == term,
        forall|k: int| 0 <= k < was[d].0@.len() ==> #[trigger] depths[d].0@[k] == was[d].0@[k],
    ensures
        sets_term(depths, d, name, term),
        forall|e: int, other: Text, t: Term| #[trigger]
            sets_term(was, e, other, t) ==> sets_term(depths, e, other, t),
        forall|e: int, list: Text, element: Text| #[trigger]
            unnests_as(depths, e, list, element) == unnests_as(was, e, list, element),
        forall|e: int, other: Text| #[trigger]
            sets_at(depths, e, other) ==> sets_at(was, e, other) || e == d && other == name,
{
    let n = was[d].0@.len() as int;
    assert(depths[d].0@[n].0@ == name);
    assert forall|e: int, other: Text, t: Term| #[trigger]
        sets_term(was, e, other, t) implies sets_term(depths, e, other, t) by {
        let k = choose|k: int|
            0 <= k < was[e].0@.len() && (#[trigger] was[e].0@[k]).0@ == other && was[e].0@[k].1
                == t;
        assert(depths[e].0@[k] == was[e].0@[k]);
    }
    assert forall|e: int, other: Text| #[trigger] sets_at(depths, e, other) implies sets_at(
        was,
        e,
        other,
    ) || e == d && other == name by {
        let k = choose|k: int|
            0 <= k < depths[e].0@.len() && (#[trigger] depths[e].0@[k]).0@ == other;
        if !(e == d && k == n) {
            assert(depths[e].0@[k] == was[e].0@[k]);
        }
    }
    assert forall|e: int, list: Text, element: Text| #[trigger]
        unnests_as(depths, e, list, element) == unnests_as(was, e, list, element) by {
        if 0 <= e < was.len() {
            assert(depths[e].1 == was[e].1);
        }
    }
}

/// One list more unnested at a level.
pub(super) proof fn lemma_unnest_one(depths: Depths, was: Depths, d: int, list: Text, element: Text)
    requires
        0 <= d < was.len(),
        depths.len() == was.len(),
        forall|e: int| 0 <= e < was.len() && e != d ==> #[trigger] depths[e] == was[e],
        depths[d].0 == was[d].0,
        depths[d].1@.len() == was[d].1@.len() + 1,
        depths[d].1@.last().0@ == list,
        depths[d].1@.last().1@ == element,
    ensures
        unnests_as(depths, d, list, element),
        forall|e: int, other: Text, t: Term| #[trigger]
            sets_term(depths, e, other, t) == sets_term(was, e, other, t),
        forall|e: int, other: Text| #[trigger] sets_at(depths, e, other) == sets_at(was, e, other),
{
    let n = was[d].1@.len() as int;
    assert(depths[d].1@[n].0@ == list);
    assert forall|e: int, other: Text, t: Term| #[trigger]
        sets_term(depths, e, other, t) == sets_term(was, e, other, t) by {
        if 0 <= e < was.len() {
            assert(depths[e].0 == was[e].0);
        }
    }
    assert forall|e: int, other: Text| #[trigger]
        sets_at(depths, e, other) == sets_at(was, e, other) by {
        if 0 <= e < was.len() {
            assert(depths[e].0 == was[e].0);
        }
    }
}

/// Whether what was unnested still is.
pub(super) open spec fn opens_more(depths: Depths, was: Depths) -> bool {
    &&& was.len() <= depths.len()
    &&& forall|d: int, list: Seq<Step>| #[trigger]
        opens_at(was, d, list) ==> opens_at(depths, d, list)
}

/// Whether nothing is unnested that was not.
pub(super) open spec fn opens_more_none(depths: Depths, was: Depths) -> bool {
    forall|d: int, list: Seq<Step>| #[trigger] opens_at(depths, d, list) ==> opens_at(was, d, list)
}

/// Whether a term under a name is that of a path that can be set at a level.
pub(super) open spec fn set_ready(
    depths: Depths,
    of: Typing,
    d: int,
    r: Reading,
    name: Text,
    term: Term,
) -> bool {
    &&& readable(of, r)
    &&& level_of(of, r) == d
    &&& stem_of(of, r) > 0 ==> d > 0 && opens_at(depths, d - 1, r.under.take(stem_of(of, r)))
    &&& name == column_of(of, r)
    &&& reading_right(of, term, r)
}

/// Whether a repeated field can be unnested at a level, from a column to another.
pub(super) open spec fn open_ready(
    depths: Depths,
    of: Typing,
    d: int,
    list: Seq<Step>,
    column: Text,
    element: Text,
) -> bool {
    &&& is_list(of, list)
    &&& reader_steps(list)
    &&& level_of(of, whole_of(list)) == d
    &&& column == column_of(of, whole_of(list))
    &&& element == element_of(list)
    &&& sets_at(depths, d, column)
}

/// Whether the steps of a path as the query writes it are names alone.
pub(super) open spec fn plain_raw(raw: Seq<Raw>) -> bool {
    let under = raw.map_values(|step: Raw| step_of(step));
    &&& raw.len() > 0
    &&& names_only(under)
    &&& reader_steps(under)
}

/// Whether a path can be read whole or not: its whole list only where nothing above it is
/// repeated.
pub(super) open spec fn whole_at_top(of: Typing, raw: Seq<Raw>, whole: bool) -> bool {
    let under = raw.map_values(|step: Raw| step_of(step));
    whole ==> depth_of(of, under, under.len() - 1) == 0 || !repeated_at(of, under, under.len() - 1)
}

/// The column that a path is read from is the one that its steps behind the element have.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_source_read(
    root: Root,
    raw: Seq<Raw>,
    r: Reading,
    from: int,
    element: Option<Text>,
)
    requires
        plain_raw(raw),
        0 < r.under.len() <= raw.len(),
        r.under == raw.map_values(|step: Raw| step_of(step)).take(r.under.len() as int),
        from == stem_of(start(root), r),
        0 <= from <= r.under.len(),
        element is Some <==> from > 0,
        element matches Some(e) ==> e == element_of(r.under.take(from)),
    ensures
        source_of(start(root), r) == column_read(
            element,
            walked(root, raw).steps.subrange(from, r.under.len() as int),
        ),
{
    let under = raw.map_values(|step: Raw| step_of(step));
    let n = r.under.len() as int;
    lemma_steps_between(root, raw, from, n);
    super::unnested::lemma_first(under, n);
    assert(r.under.subrange(from, n) =~= under.subrange(from, n));
    if from == 0 {
        assert(r.under.subrange(0, n) =~= r.under);
    } else if from == n {
        assert(r.under.take(n) =~= r.under);
        assert(r.under.subrange(n, n) =~= Seq::<Step>::empty());
    } else {
        super::unnested::lemma_rest_there(r.under, from);
    }
}

/// A repeated field on the way of a path, with its list: what it is read from is the
/// element of the last one before it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_list_on_way(of: Typing, under: Seq<Step>, i: int)
    requires
        names_only(under),
        reader_steps(under),
        0 <= i < under.len(),
        repeated_at(of, under, i),
    ensures
        ({
            let list = under.take(i + 1);
            &&& is_list(of, list)
            &&& reader_steps(list)
            &&& readable(of, whole_of(list))
            &&& level_of(of, whole_of(list)) == depth_of(of, under, i)
            &&& stem_of(of, whole_of(list)) == last_open(of, under, i)
            &&& depth_of(of, under, i + 1) == depth_of(of, under, i) + 1
            &&& last_open(of, under, i + 1) == i + 1
            &&& 0 <= last_open(of, under, i) <= i
            &&& list.take(last_open(of, under, i)) == under.take(last_open(of, under, i))
        }),
{
    let list = under.take(i + 1);
    super::unnested::lemma_first(under, i + 1);
    super::opened::lemma_prefix(of, under, i + 1);
    super::opened::lemma_last_open(of, under, i);
    lemma_depth(of, under, i, i + 1);
    assert(list.take(last_open(of, under, i)) =~= under.take(last_open(of, under, i)));
}

/// Whether some steps are a repeated field that one of some paths goes through.
pub(super) open spec fn goes_through(
    of: Typing,
    read: Seq<Seq<Step>>,
    list: Seq<Step>,
    i: int,
    k: int,
) -> bool {
    &&& 0 <= i < read.len()
    &&& 0 <= k < read[i].len()
    &&& repeated_at(of, read[i], k)
    &&& list == read[i].take(k + 1)
}

/// The same of any of them.
pub(super) open spec fn read_through(of: Typing, read: Seq<Seq<Step>>, list: Seq<Step>) -> bool {
    exists|i: int, k: int| goes_through(of, read, list, i, k)
}

/// Whether what is unnested are the repeated fields that some paths go through, each at
/// its level, and no other.
pub(super) open spec fn opens_for(depths: Depths, of: Typing, read: Seq<Seq<Step>>) -> bool {
    &&& forall|d: int, list: Seq<Step>| #[trigger]
        opens_at(depths, d, list) && is_list(of, list) && reader_steps(list) ==> read_through(
            of,
            read,
            list,
        )
    &&& forall|list: Seq<Step>| #[trigger]
        read_through(of, read, list) ==> opens_at(depths, level_of(of, whole_of(list)) as int, list)
}

/// Whether what is unnested is what was, and the repeated fields among a path's first `n`
/// steps.
pub(super) open spec fn opens_those(
    depths: Depths,
    was: Depths,
    of: Typing,
    under: Seq<Step>,
    n: int,
) -> bool {
    &&& opens_more(depths, was)
    &&& forall|k: int|
        0 <= k < n && #[trigger] repeated_at(of, under, k) ==> opens_at(
            depths,
            depth_of(of, under, k) as int,
            under.take(k + 1),
        )
    &&& forall|d: int, list: Seq<Step>| #[trigger]
        opens_at(depths, d, list) && is_list(of, list) && reader_steps(list) ==> opens_at(
            was,
            d,
            list,
        ) || goes_through(of, seq![under], list, 0, list.len() - 1) && list.len() <= n
}

/// The steps below the source's name of a path as the query writes it.
pub(super) open spec fn under_of(raw: Seq<Raw>) -> Seq<Step> {
    raw.map_values(|step: Raw| step_of(step))
}

/// One path of names has one text, so it is one path.
pub(super) proof fn lemma_one_path(root: Root, a: Seq<Raw>, b: Seq<Raw>)
    requires
        plain_raw(a),
        plain_raw(b),
        walked(root, a).steps == walked(root, b).steps,
    ensures
        under_of(a) == under_of(b),
{
    super::own::lemma_first_steps(root, a, a.len() as int);
    super::own::lemma_first_steps(root, b, b.len() as int);
    assert(under_of(a).take(a.len() as int) =~= under_of(a));
    assert(under_of(b).take(b.len() as int) =~= under_of(b));
    super::spelled::unique::lemma_spelled_unique(under_of(a), under_of(b));
}

/// One more path read, of which `n` steps are unnested, is one more of the paths; and one
/// of which nothing is unnested changes nothing.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_opens_for_more(
    now: Depths,
    was: Depths,
    of: Typing,
    under: Seq<Step>,
    n: int,
    read: Seq<Seq<Step>>,
)
    requires
        names_only(under),
        reader_steps(under),
        0 <= n <= under.len(),
        opens_those(now, was, of, under, n),
        opens_for(was, of, read),
    ensures
        n == under.len() ==> opens_for(now, of, read.push(under)),
        depth_of(of, under, n) == 0 ==> opens_for(now, of, read),
{
    let more = read.push(under);
    if n == under.len() {
        assert forall|d: int, list: Seq<Step>| #[trigger]
            opens_at(now, d, list) && is_list(of, list) && reader_steps(list) implies read_through(
            of,
            more,
            list,
        ) by {
            if opens_at(was, d, list) {
                let (i, k) = choose|i: int, k: int| goes_through(of, read, list, i, k);
                assert(more[i] == read[i]);
                assert(goes_through(of, more, list, i, k));
            } else {
                assert(more[read.len() as int] == under);
                assert(goes_through(of, more, list, read.len() as int, list.len() - 1));
            }
        }
        assert forall|list: Seq<Step>| #[trigger] read_through(of, more, list) implies opens_at(
            now,
            level_of(of, whole_of(list)) as int,
            list,
        ) by {
            let (i, k) = choose|i: int, k: int| goes_through(of, more, list, i, k);
            if i < read.len() {
                assert(more[i] == read[i]);
                assert(goes_through(of, read, list, i, k));
                assert(read_through(of, read, list));
                assert(opens_at(was, level_of(of, whole_of(list)) as int, list));
            } else {
                assert(more[i] == under);
                lemma_list_on_way(of, under, k);
            }
        }
    }
    if depth_of(of, under, n) == 0 {
        assert forall|d: int, list: Seq<Step>| #[trigger]
            opens_at(now, d, list) && is_list(of, list) && reader_steps(list) implies read_through(
            of,
            read,
            list,
        ) by {
            if !opens_at(was, d, list) {
                lemma_depth(of, under, list.len() - 1, n);
                assert(seq![under][0] == under);
            }
        }
        assert forall|list: Seq<Step>| #[trigger] read_through(of, read, list) implies opens_at(
            now,
            level_of(of, whole_of(list)) as int,
            list,
        ) by {
            assert(opens_at(was, level_of(of, whole_of(list)) as int, list));
        }
    }
}

/// The steps below the source's name of some paths.
pub(super) open spec fn unders(read: Seq<Path>) -> Seq<Seq<Step>> {
    read.map_values(|p: Path| rootless(steps_of(p)))
}

/// The repeated fields of some paths, one after another, are those they go through.
proof fn lemma_lists_through(of: Typing, read: Seq<Path>, list: Seq<Step>)
    ensures
        lists_read(of, read).contains(list) <==> read_through(of, unders(read), list),
    decreases read.len(),
{
    let all = unders(read);
    if read.len() == 0 {
        assert(!lists_read(of, read).contains(list));
    } else {
        let less = read.drop_last();
        let under = rootless(steps_of(read.last()));
        let (a, b) = (lists_read(of, less), lists_from(of, under, 0));
        assert(unders(less) =~= all.drop_last());
        lemma_lists_through(of, less, list);
        lemma_lists_from(of, under, 0, list);
        if a.contains(list) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == list;
            assert((a + b)[i] == list);
        }
        if b.contains(list) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == list;
            assert((a + b)[a.len() + i] == list);
        }
        if (a + b).contains(list) {
            let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == list;
            if i < a.len() {
                assert(a[i] == list);
            } else {
                assert(b[i - a.len()] == list);
            }
        }
        if read_through(of, unders(less), list) {
            let (i, k) = choose|i: int, k: int| goes_through(of, unders(less), list, i, k);
            assert(unders(less)[i] == all[i]);
            assert(goes_through(of, all, list, i, k));
        }
        if read_through(of, all, list) {
            let (i, k) = choose|i: int, k: int| goes_through(of, all, list, i, k);
            if i < less.len() {
                assert(unders(less)[i] == all[i]);
                assert(goes_through(of, unders(less), list, i, k));
            } else {
                assert(all[i] == under);
            }
        }
        if exists|k: int|
            0 <= k < under.len() && #[trigger] repeated_at(of, under, k) && list == under.take(
                k + 1,
            ) {
            let k = choose|k: int|
                0 <= k < under.len() && #[trigger] repeated_at(of, under, k) && list == under.take(
                    k + 1,
                );
            assert(all[less.len() as int] == under);
            assert(goes_through(of, all, list, less.len() as int, k));
        }
    }
}

/// An input that unnests the repeated fields that some paths go through has rows for the
/// copies that the meaning makes for those paths (the premise of
/// `node_rows::lemma_meant_copies`).
pub(super) proof fn lemma_opens_meant(depths: Depths, l: Layout, read: Seq<Path>)
    requires
        laid(l),
        made_as(depths, l),
        opens_for(depths, l.of, unders(read)),
        forall|i: int|
            0 <= i < read.len() ==> names_only(rootless(steps_of(#[trigger] read[i])))
                && reader_steps(rootless(steps_of(read[i]))),
    ensures
        forall|list: Seq<Step>| #[trigger]
            all_lists(l).contains(list) <==> #[trigger] lists_read(l.of, read).contains(list),
{
    let n = l.reads.len() as int;
    assert forall|list: Seq<Step>| #[trigger]
        all_lists(l).contains(list) <==> #[trigger] lists_read(l.of, read).contains(list) by {
        lemma_lists_through(l.of, read, list);
        if all_lists(l).contains(list) {
            lemma_from_level(l, n, many(l, n), list);
            let (d, k) = choose|d: int, k: int|
                0 <= d < n && 0 <= k < l.lists[d].len() && #[trigger] l.lists[d][k] == list;
            assert(opens_well(l, d, l.lists[d][k]));
            assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
            assert(depths[d].1@[k].1@ == element_of(list));
            assert(opens_at(depths, d, list));
        }
        if read_through(l.of, unders(read), list) {
            let (i, k) = choose|i: int, k: int| goes_through(l.of, unders(read), list, i, k);
            let under = rootless(steps_of(read[i]));
            assert(unders(read)[i] == under);
            lemma_list_on_way(l.of, under, k);
            let d = level_of(l.of, whole_of(list)) as int;
            lemma_opened_there(depths, l, d, list);
            let there = l.lists[d];
            let j = choose|j: int| 0 <= j < there.len() && there[j] == list;
            lemma_among(l, n, many(l, n), d, j);
        }
    }
}

/// Whether the meaning makes no copy of an event for a path: it is the event's own id or
/// time, it has a key, or each repeated field on its way has a place behind it.
pub(super) open spec fn copies_none(from: From, path: Path) -> bool {
    let under = rootless(steps_of(path));
    ||| from is Stage || from is Table
    ||| has_key(under)
    ||| own_column(from, steps_of(path)) is Some
    ||| none_opened(start(root_of(from, steps_of(path))), under)
}

/// A path with a place or a key for which `Input::read` unnests nothing is one for which the
/// meaning makes no copy.
pub(super) proof fn lemma_beside_none(
    from: From,
    path: Path,
    raw: Seq<Raw>,
    typed: Seq<super::fields::Step>,
)
    requires
        raw.map_values(|step: Raw| step_of(step)) == rootless(steps_of(path)),
        all_said(typed) == walked(root_of(from, steps_of(path)), raw).steps,
        picks_beside(typed, false),
    ensures
        copies_none(from, path),
{
    let root = root_of(from, steps_of(path));
    let under = rootless(steps_of(path));
    if !has_key(under) {
        assert forall|k: int| 0 <= k < raw.len() implies !((#[trigger] raw[k]) is Key) by {
            assert(under[k] == step_of(raw[k]));
        }
        lemma_walked_places(root, raw);
        assert forall|k: int|
            0 <= k < under.len() && #[trigger] repeated_at(
                start(root),
                under,
                k,
            ) implies takes_list(under.skip(k + 1)) by {
            assert(all_said(typed)[k] == super::spelled::said(typed[k]));
            assert(!(typed[k] matches super::fields::Step::Field { repeated, .. } && repeated));
            assert(under[k + 1] == step_of(raw[k + 1]));
        }
        assert(none_opened(start(root), under));
    }
}

/// Whether each repeated field among some steps is taken as the list it is.
pub(super) open spec fn none_opened(of: Typing, steps: Seq<Step>) -> bool {
    forall|k: int|
        0 <= k < steps.len() && #[trigger] repeated_at(of, steps, k) ==> takes_list(
            steps.skip(k + 1),
        )
}

/// The paths of some for which the meaning makes copies.
pub(super) open spec fn copying(from: From, read: Seq<Path>) -> Seq<Path> {
    read.filter(|p: Path| !copies_none(from, p))
}

/// A walk that takes each list as it is leaves a copy as it was.
proof fn lemma_along_none(
    copy: Copy,
    of: Typing,
    value: Value,
    before: Text,
    names: Seq<Text>,
    steps: Seq<Step>,
)
    requires
        none_opened(of, steps),
    ensures
        along(copy, of, value, before, names, steps) == seq![copy],
    decreases steps.len(),
{
    if steps.len() > 0 {
        let (next, repeated) = stepped(of, steps[0]);
        let rest = steps.skip(1);
        assert(steps.take(0) =~= Seq::<Step>::empty());
        assert(repeated_at(of, steps, 0) == repeated);
        assert forall|k: int|
            0 <= k < rest.len() && #[trigger] repeated_at(next, rest, k) implies takes_list(
            rest.skip(k + 1),
        ) by {
            assert(steps.take(k + 1)[0] == steps[0]);
            assert(steps.take(k + 1).skip(1) =~= rest.take(k));
            assert(rest[k] == steps[k + 1]);
            assert(repeated_at(of, steps, k + 1));
            assert(steps.skip(k + 2) =~= rest.skip(k + 1));
        }
        let none = Seq::<char>::empty();
        match steps[0] {
            Step::Name(name) => {
                let full = dotted(before, name);
                let down = names.push(name);
                let items = elements(looked(value, full));
                if repeated {
                    assert(takes_list(steps.skip(0int + 1)));
                    lemma_along_none(copy, next, Value::List(items), none, down, rest);
                } else {
                    lemma_along_none(copy, next, value, full, down, rest);
                }
            },
            Step::Key(key) => {
                lemma_along_none(copy, next, keyed(looked(value, before), key), none, names, rest);
            },
            Step::Place(at) => {
                let picked = item(elements(looked(value, before)), at);
                lemma_along_none(copy, next, picked, none, names, rest);
            },
        }
    }
}

/// The copies for some paths are those for the ones of them that make any.
proof fn lemma_copies_of_copying(from: From, e: Record, read: Seq<Path>, first: Copy)
    ensures
        copies_from(from, e, read, first) == copies_from(from, e, copying(from, read), first),
    decreases read.len(),
{
    reveal(Seq::filter);
    if read.len() > 0 {
        let (less, path) = (read.drop_last(), read.last());
        lemma_copies_of_copying(from, e, less, first);
        let cs = copies_from(from, e, less, first);
        if copies_none(from, path) {
            let f = |c: Copy| path_copies(from, e, read.last(), c);
            assert forall|i: int| 0 <= i < cs.len() implies #[trigger] f(cs[i]) == seq![cs[i]] by {
                if none_opened(start(root_of(from, steps_of(path))), rootless(steps_of(path))) {
                    lemma_along_none(
                        cs[i],
                        start(root_of(from, steps_of(path))),
                        Value::Map(e),
                        Seq::empty(),
                        Seq::empty(),
                        rootless(steps_of(path)),
                    );
                }
            }
            lemma_each_itself(cs, f);
        } else {
            let kept = copying(from, less).push(path);
            assert(kept.drop_last() =~= copying(from, less));
            assert(copying(from, read) == kept);
        }
    } else {
        assert(copying(from, read) =~= Seq::empty());
    }
}

/// The copies that an input has rows for are those of the meaning.
pub(super) proof fn lemma_input_meant(input: Input, came: From, read: Seq<Path>, e: Record)
    requires
        laid_out(input.depths@, message_at(input.source)),
        opens_for(input.depths@, message_at(input.source), unders(copying(came, read))),
        forall|i: int|
            0 <= i < read.len() ==> copies_none(came, #[trigger] read[i]) || copied_plainly(
                came,
                own_root(input.source),
                read[i],
            ) && reader_steps(rootless(steps_of(read[i]))),
    ensures
        copies_by(layout_of(input), e).to_multiset() == copies_of(came, e, read).to_multiset(),
{
    let root = own_root(input.source);
    let l = layout_of(input);
    let some = copying(came, read);
    assert forall|i: int| 0 <= i < some.len() implies copied_plainly(came, root, #[trigger] some[i])
        && names_only(rootless(steps_of(some[i]))) && reader_steps(rootless(steps_of(some[i]))) by {
        read.lemma_filter_contains_rev(|p: Path| !copies_none(came, p), some[i]);
        let k = choose|k: int| 0 <= k < read.len() && read[k] == some[i];
        assert(copies_none(came, read[k]) || copied_plainly(came, root, read[k]));
        read.lemma_filter_pred(|p: Path| !copies_none(came, p), i);
    }
    lemma_opens_meant(input.depths@, l, some);
    lemma_meant_copies(l, root, came, e, some);
    lemma_copies_of_copying(came, e, read, Map::empty());
}

/// The rows of an input that `fields::Input::read` made of paths, whose node is
/// `j` over that of its source (`fields::Input::plan`): it stops where its source does,
/// and else has, for each event of the source in turn, one row for each copy that the
/// meaning makes of the event for the paths `read`, as often, in which each path of names
/// that the input has a column for has the value that it has in the copy. Of a path in
/// `read` for which the meaning makes no copy nothing is asked, and of the column of one
/// with a place or a key nothing is said.
pub(super) proof fn lemma_input_copies(
    q: Asked,
    w: World,
    input: Input,
    came: From,
    read: Seq<Path>,
    from: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
) -> (out: (Layout, (means::Plan, Scope)))
    requires
        q.env == w.env,
        within(at, s),
        one(zero(q, Typing::Unknown)) == zero(q, Typing::Unknown),
        laid_out(input.depths@, message_at(input.source)),
        opens_for(input.depths@, message_at(input.source), unders(copying(came, read))),
        forall|i: int|
            0 <= i < read.len() ==> copies_none(came, #[trigger] read[i]) || copied_plainly(
                came,
                own_root(input.source),
                read[i],
            ) && reader_steps(rootless(steps_of(read[i]))),
        chained(
            input.depths@,
            j,
            from,
            input.depths@.len() as int,
            last_of(input.depths@, input.depths@.len() as int),
        ),
        says_plan(j, p),
    ensures
        out.0 == layout_of(input),
        made_as(input.depths@, out.0),
        says_plan(from, out.1.0),
        within(out.1.1, s),
        match table(w, out.1.0, out.1.1) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(events) => {
                let l = out.0;
                let n = l.reads.len() as int;
                let gives = event_of(w, s, l, input.depths@, n, many(l, n));
                &&& table(w, p, at) == Ok::<Table, Stop>(each_of(events, gives))
                &&& forall|i: int|
                    0 <= i < events.len() && event_shaped(l, events[i].row) && has_no_element(
                        events[i].row,
                    ) ==> rows_of_event(
                        q,
                        l,
                        own_root(input.source),
                        came,
                        #[trigger] events[i],
                        gives(events[i]),
                    )
            },
        },
        forall|e: Record| #[trigger]
            copies_by(out.0, e).to_multiset() == copies_of(came, e, read).to_multiset(),
{
    let of = message_at(input.source);
    let root = own_root(input.source);
    let l = layout_of(input);
    let source = lemma_unnested_rows(q, w, l, input.depths@, root, came, from, j, p, at, s);
    let some = copying(came, read);
    assert forall|i: int| 0 <= i < some.len() implies copied_plainly(came, root, #[trigger] some[i])
        && names_only(rootless(steps_of(some[i]))) && reader_steps(rootless(steps_of(some[i]))) by {
        read.lemma_filter_contains_rev(|p: Path| !copies_none(came, p), some[i]);
        let k = choose|k: int| 0 <= k < read.len() && read[k] == some[i];
        assert(copies_none(came, read[k]) || copied_plainly(came, root, read[k]));
        read.lemma_filter_pred(|p: Path| !copies_none(came, p), i);
    }
    lemma_opens_meant(input.depths@, l, some);
    assert forall|e: Record| #[trigger]
        copies_by(l, e).to_multiset() == copies_of(came, e, read).to_multiset() by {
        lemma_meant_copies(l, root, came, e, some);
        lemma_copies_of_copying(came, e, read, Map::empty());
    }
    (l, source)
}

/// A repeated field that is unnested by then is one of a level.
proof fn lemma_from_level(l: Layout, ns: int, k: int, list: Seq<Step>)
    requires
        0 <= ns <= l.lists.len(),
        0 <= k <= many(l, ns),
        lists_at(l, ns, k).contains(list),
    ensures
        exists|d: int, i: int|
            0 <= d < ns && 0 <= i < l.lists[d].len() && #[trigger] l.lists[d][i] == list,
    decreases ns, k,
{
    if ns <= 0 {
    } else if k <= 0 {
        lemma_from_level(l, ns - 1, many(l, ns - 1), list);
    } else {
        let before = lists_at(l, ns, k - 1);
        let i = choose|i: int| 0 <= i < lists_at(l, ns, k).len() && lists_at(l, ns, k)[i] == list;
        if i < before.len() {
            assert(before[i] == list);
            lemma_from_level(l, ns, k - 1, list);
        } else {
            assert(l.lists[ns - 1][k - 1] == list);
        }
    }
}

/// Nothing set and nothing unnested is a layout.
pub(super) proof fn lemma_nothing_laid(depths: Depths, of: Typing)
    requires
        depths.len() == 1,
        depths[0].0@.len() == 0,
        depths[0].1@.len() == 0,
    ensures
        laid_out(depths, of),
        opens_for(depths, of, Seq::empty()),
{
    let l = Layout { of, reads: seq![Seq::empty()], lists: seq![Seq::empty()] };
    assert(made_as(depths, l));
}

/// Room for a level more leaves it one.
pub(super) proof fn lemma_deeper(a: Depths, b: Depths, of: Typing)
    requires
        b.len() == a.len() + 1,
        forall|d: int| 0 <= d < a.len() ==> #[trigger] b[d] == a[d],
        b[a.len() as int].0@.len() == 0,
        b[a.len() as int].1@.len() == 0,
    ensures
        opens_more(b, a),
        opens_more_none(b, a),
        laid_out(a, of) ==> laid_out(b, of),
{
    assert forall|d: int, list: Seq<Step>| #[trigger] opens_at(b, d, list) implies opens_at(
        a,
        d,
        list,
    ) by {
        let k = choose|k: int|
            0 <= k < b[d].1@.len() && (#[trigger] b[d].1@[k]).1@ == element_of(list);
        assert(d < a.len());
        assert(b[d] == a[d]);
        assert(a[d].1@[k].1@ == element_of(list));
    }
    assert forall|d: int, list: Seq<Step>| #[trigger] opens_at(a, d, list) implies opens_at(
        b,
        d,
        list,
    ) by {
        assert(b[d] == a[d]);
        let k = choose|k: int|
            0 <= k < a[d].1@.len() && (#[trigger] a[d].1@[k]).1@ == element_of(list);
        assert(b[d].1@[k].1@ == element_of(list));
    }
    if laid_out(a, of) {
        let l = choose|l: Layout| l.of == of && laid(l) && #[trigger] made_as(a, l);
        let m = Layout { of, reads: l.reads.push(Seq::empty()), lists: l.lists.push(Seq::empty()) };
        assert forall|d: int, i: int|
            0 <= d < m.reads.len() && 0 <= i < m.reads[d].len() implies reads_well(
            m,
            d,
            #[trigger] m.reads[d][i],
        ) by {
            assert(m.reads[d] == l.reads[d]);
            assert(reads_well(l, d, l.reads[d][i]));
        }
        assert forall|d: int, k: int|
            0 <= d < m.lists.len() && 0 <= k < m.lists[d].len() implies opens_well(
            m,
            d,
            #[trigger] m.lists[d][k],
        ) by {
            assert(m.lists[d] == l.lists[d]);
            assert(opens_well(l, d, l.lists[d][k]));
        }
        assert forall|d: int| 0 <= d < m.lists.len() implies (
        #[trigger] m.lists[d]).no_duplicates() by {
            if d < l.lists.len() {
                assert(l.lists[d].no_duplicates());
            }
        }
        assert forall|d: int| 0 <= d < b.len() implies level_as(
            #[trigger] b[d],
            of,
            m.reads[d],
            m.lists[d],
        ) by {
            if d < a.len() {
                assert(level_as(a[d], of, l.reads[d], l.lists[d]));
            }
        }
        assert(made_as(b, m));
    }
}

/// What is unnested at a level of a layout is one of its lists.
proof fn lemma_opened_there(depths: Depths, l: Layout, d: int, list: Seq<Step>)
    requires
        laid(l),
        made_as(depths, l),
        opens_at(depths, d, list),
        is_list(l.of, list),
        reader_steps(list),
    ensures
        l.lists[d].contains(list),
{
    let k = choose|k: int|
        0 <= k < depths[d].1@.len() && (#[trigger] depths[d].1@[k]).1@ == element_of(list);
    assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
    assert(opens_well(l, d, l.lists[d][k]));
    lemma_element_unique(l.of, l.lists[d][k], list);
}

/// One column more leaves it a layout.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_set_more(
    a: Depths,
    b: Depths,
    of: Typing,
    d: int,
    r: Reading,
    name: Text,
    term: Term,
)
    requires
        0 <= d < a.len(),
        b.len() == a.len(),
        forall|e: int| 0 <= e < a.len() && e != d ==> #[trigger] b[e] == a[e],
        b[d].1@ == a[d].1@,
        b[d].0@.len() == a[d].0@.len() + 1,
        forall|i: int| 0 <= i < a[d].0@.len() ==> #[trigger] b[d].0@[i] == a[d].0@[i],
        b[d].0@[a[d].0@.len() as int].0@ == name,
        b[d].0@[a[d].0@.len() as int].1 == term,
        laid_out(a, of),
        set_ready(a, of, d, r, name, term),
    ensures
        laid_out(b, of),
{
    let l = choose|l: Layout| l.of == of && laid(l) && #[trigger] made_as(a, l);
    let m = Layout { of, reads: l.reads.update(d, l.reads[d].push(r)), lists: l.lists };
    let p = stem_of(of, r);
    if p > 0 {
        let up = r.under.take(p);
        super::opened::lemma_last_open(
            of,
            r.under,
            if r.list {
                r.under.len() - 1
            } else {
                r.under.len() as int
            },
        );
        super::opened::lemma_prefix(of, r.under, p);
        super::unnested::lemma_first(r.under, p);
        assert(repeated_at(of, up, p - 1));
        lemma_opened_there(a, l, d - 1, up);
    }
    assert forall|e: int, i: int|
        0 <= e < m.reads.len() && 0 <= i < m.reads[e].len() implies reads_well(
        m,
        e,
        #[trigger] m.reads[e][i],
    ) by {
        if e == d && i == l.reads[d].len() {
            assert(m.reads[e][i] == r);
        } else {
            assert(m.reads[e][i] == l.reads[e][i]);
            assert(reads_well(l, e, l.reads[e][i]));
        }
    }
    assert forall|e: int, k: int|
        0 <= e < m.lists.len() && 0 <= k < m.lists[e].len() implies opens_well(
        m,
        e,
        #[trigger] m.lists[e][k],
    ) by {
        assert(opens_well(l, e, l.lists[e][k]));
        let w = whole_of(l.lists[e][k]);
        let was = l.reads[e];
        let i = choose|i: int| 0 <= i < was.len() && was[i] == w;
        assert(m.reads[e][i] == w);
    }
    assert forall|e: int| 0 <= e < b.len() implies level_as(
        #[trigger] b[e],
        of,
        m.reads[e],
        m.lists[e],
    ) by {
        assert(level_as(a[e], of, l.reads[e], l.lists[e]));
        if e == d {
            let one = b[d].0@.last();
            lemma_reading_plain(of, r);
            assert(b[d].0@ =~= a[d].0@.push(one));
            lemma_own_push(a[d].0@, one);
            let (own, was) = (own_of(b[d].0@), own_of(a[d].0@));
            assert forall|i: int| 0 <= i < m.reads[d].len() implies (#[trigger] own[i]).0@
                == column_of(of, m.reads[d][i]) && reading_right(of, own[i].1, m.reads[d][i]) by {
                if i < l.reads[d].len() {
                    assert(own[i] == was[i]);
                }
            }
            assert forall|i: int|
                0 <= i < b[d].0@.len() && beside((#[trigger] b[d].0@[i]).0@) implies answers(
                b[d].0@[i].1,
            ) by {
                if i < a[d].0@.len() {
                    assert(b[d].0@[i] == a[d].0@[i]);
                }
            }
        }
    }
    assert(made_as(b, m));
}

/// So does one column more of a path with a place or a key, that always has some value.
pub(super) proof fn lemma_set_beside(
    a: Depths,
    b: Depths,
    of: Typing,
    d: int,
    name: Text,
    term: Term,
)
    requires
        0 <= d < a.len(),
        b.len() == a.len(),
        forall|e: int| 0 <= e < a.len() && e != d ==> #[trigger] b[e] == a[e],
        b[d].1@ == a[d].1@,
        b[d].0@.len() == a[d].0@.len() + 1,
        forall|i: int| 0 <= i < a[d].0@.len() ==> #[trigger] b[d].0@[i] == a[d].0@[i],
        b[d].0@[a[d].0@.len() as int].0@ == name,
        b[d].0@[a[d].0@.len() as int].1 == term,
        laid_out(a, of),
        beside(name),
        answers(term),
    ensures
        laid_out(b, of),
{
    let l = choose|l: Layout| l.of == of && laid(l) && #[trigger] made_as(a, l);
    assert forall|e: int| 0 <= e < b.len() implies level_as(
        #[trigger] b[e],
        of,
        l.reads[e],
        l.lists[e],
    ) by {
        assert(level_as(a[e], of, l.reads[e], l.lists[e]));
        if e == d {
            let one = b[d].0@.last();
            assert(b[d].0@ =~= a[d].0@.push(one));
            lemma_own_push(a[d].0@, one);
            assert forall|i: int|
                0 <= i < b[d].0@.len() && beside((#[trigger] b[d].0@[i]).0@) implies answers(
                b[d].0@[i].1,
            ) by {
                if i < a[d].0@.len() {
                    assert(b[d].0@[i] == a[d].0@[i]);
                }
            }
        }
    }
    assert(made_as(b, l));
}

/// Each column of a layout has some value, whatever the row.
pub(super) proof fn lemma_laid_gives(q: Asked, w: World, depths: Depths, of: Typing)
    requires
        q.env == w.env,
        laid_out(depths, of),
    ensures
        forall|d: int, k: int, s: Scope|
            #![trigger gives_some(w, depths[d].0@[k].1, s)]
            0 <= d < depths.len() && 0 <= k < depths[d].0@.len() ==> gives_some(
                w,
                depths[d].0@[k].1,
                s,
            ),
{
    let l = choose|l: Layout| l.of == of && laid(l) && #[trigger] made_as(depths, l);
    assert forall|d: int, k: int, s: Scope|
        #![trigger gives_some(w, depths[d].0@[k].1, s)]
        0 <= d < depths.len() && 0 <= k < depths[d].0@.len() implies gives_some(
        w,
        depths[d].0@[k].1,
        s,
    ) by {
        let set = depths[d].0@;
        assert(level_as(depths[d], of, l.reads[d], l.lists[d]));
        if beside(set[k].0@) {
            assert(answers(set[k].1));
        } else {
            lemma_own_has(set);
            let own = own_of(set);
            assert(own.contains(set[k]));
            let i = choose|i: int| 0 <= i < own.len() && own[i] == set[k];
            let r = l.reads[d][i];
            assert(own[i].0@ == column_of(of, r));
            assert(worth(w, set[k].1, s, filling(q, of, r, cell_of(s, source_of(of, r)))));
        }
    }
}

/// Where nothing more is unnested, what is unnested is still what the paths go through.
pub(super) proof fn lemma_opens_for_kept(now: Depths, was: Depths, of: Typing, read: Seq<Seq<Step>>)
    requires
        opens_more(now, was),
        opens_more_none(now, was),
        opens_for(was, of, read),
    ensures
        opens_for(now, of, read),
{
}

/// One list more that is unnested leaves it a layout.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_open_more(
    a: Depths,
    b: Depths,
    of: Typing,
    d: int,
    list: Seq<Step>,
    column: Text,
    element: Text,
)
    requires
        0 <= d < a.len(),
        b.len() == a.len(),
        forall|e: int| 0 <= e < a.len() && e != d ==> #[trigger] b[e] == a[e],
        b[d].0@ == a[d].0@,
        b[d].1@.len() == a[d].1@.len() + 1,
        forall|i: int| 0 <= i < a[d].1@.len() ==> #[trigger] b[d].1@[i] == a[d].1@[i],
        b[d].1@[a[d].1@.len() as int].0@ == column,
        b[d].1@[a[d].1@.len() as int].1@ == element,
        forall|i: int| 0 <= i < a[d].1@.len() ==> (#[trigger] a[d].1@[i]).0@ != column,
        laid_out(a, of),
        open_ready(a, of, d, list, column, element),
    ensures
        laid_out(b, of),
{
    let l = choose|l: Layout| l.of == of && laid(l) && #[trigger] made_as(a, l);
    let m = Layout { of, reads: l.reads, lists: l.lists.update(d, l.lists[d].push(list)) };
    let w = whole_of(list);
    assert(level_as(a[d], of, l.reads[d], l.lists[d]));
    let n = choose|n: int| 0 <= n < a[d].0@.len() && (#[trigger] a[d].0@[n]).0@ == column;
    lemma_reading_plain(of, w);
    lemma_own_has(a[d].0@);
    let own = own_of(a[d].0@);
    assert(own.contains(a[d].0@[n]));
    let i = choose|i: int| 0 <= i < own.len() && own[i] == a[d].0@[n];
    assert(own[i].0@ == column_of(of, l.reads[d][i]));
    assert(reads_well(l, d, l.reads[d][i]));
    lemma_column_unique(of, l.reads[d][i], w);
    assert(l.reads[d].contains(w));
    assert forall|k: int| 0 <= k < l.lists[d].len() implies l.lists[d][k] != list by {
        assert(a[d].1@[k].0@ == column_of(of, whole_of(l.lists[d][k])));
    }
    assert forall|e: int, j: int|
        0 <= e < m.reads.len() && 0 <= j < m.reads[e].len() implies reads_well(
        m,
        e,
        #[trigger] m.reads[e][j],
    ) by {
        let r = l.reads[e][j];
        assert(reads_well(l, e, r));
        if stem_of(of, r) > 0 && e - 1 == d {
            let up = r.under.take(stem_of(of, r));
            let was = l.lists[d];
            let k = choose|k: int| 0 <= k < was.len() && was[k] == up;
            assert(m.lists[d][k] == up);
        }
    }
    assert forall|e: int, k: int|
        0 <= e < m.lists.len() && 0 <= k < m.lists[e].len() implies opens_well(
        m,
        e,
        #[trigger] m.lists[e][k],
    ) by {
        if e == d && k == l.lists[d].len() {
            assert(m.lists[e][k] == list);
        } else {
            assert(m.lists[e][k] == l.lists[e][k]);
            assert(opens_well(l, e, l.lists[e][k]));
        }
    }
    assert forall|e: int| 0 <= e < m.lists.len() implies (
    #[trigger] m.lists[e]).no_duplicates() by {
        assert(l.lists[e].no_duplicates());
    }
    assert forall|e: int| 0 <= e < b.len() implies level_as(
        #[trigger] b[e],
        of,
        m.reads[e],
        m.lists[e],
    ) by {
        assert(level_as(a[e], of, l.reads[e], l.lists[e]));
        if e == d {
            assert forall|k: int| 0 <= k < m.lists[d].len() implies (#[trigger] b[d].1@[k]).0@
                == column_of(of, whole_of(m.lists[d][k])) && b[d].1@[k].1@ == element_of(
                m.lists[d][k],
            ) by {
                if k < l.lists[d].len() {
                    assert(b[d].1@[k] == a[d].1@[k]);
                }
            }
        }
    }
    assert(made_as(b, m));
}

/// A list that is unnested already is, by the column of its list.
pub(super) proof fn lemma_open_there(
    depths: Depths,
    of: Typing,
    d: int,
    list: Seq<Step>,
    column: Text,
    element: Text,
    k: int,
)
    requires
        laid_out(depths, of),
        open_ready(depths, of, d, list, column, element),
        0 <= k < depths[d].1@.len(),
        depths[d].1@[k].0@ == column,
    ensures
        opens_at(depths, d, list),
{
    let l = choose|l: Layout| l.of == of && laid(l) && #[trigger] made_as(depths, l);
    assert(level_as(depths[d], of, l.reads[d], l.lists[d]));
    assert(opens_well(l, d, l.lists[d][k]));
    let other = l.lists[d][k];
    assert(reads_well(l, d, whole_of(other))) by {
        let was = l.reads[d];
        let i = choose|i: int| 0 <= i < was.len() && was[i] == whole_of(other);
        assert(reads_well(l, d, l.reads[d][i]));
    }
    lemma_column_unique(of, whole_of(other), whole_of(list));
    assert(depths[d].1@[k].1@ == element_of(list));
}

} // verus!
