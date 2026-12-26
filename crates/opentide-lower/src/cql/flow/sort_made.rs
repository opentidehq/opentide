//! What `order_by` makes of the fields, one key after another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, field, read};
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::each;
#[cfg(verus_keep_ghost)]
use super::super::transform::By as Named;
#[cfg(verus_keep_ghost)]
use super::layouts::{of_the_event, sets};
#[cfg(verus_keep_ghost)]
use super::maps::says_map;
#[cfg(verus_keep_ghost)]
use super::sort_keys::*;
#[cfg(verus_keep_ghost)]
use super::sort_names::{lemma_order_name, lemma_order_names_apart, order_name};
#[cfg(verus_keep_ghost)]
use super::sort_nodes::*;
#[cfg(verus_keep_ghost)]
use super::sort_ready::*;
#[cfg(verus_keep_ghost)]
use super::sorts::{Key, column_says, key_says, lemma_no_keys, order_says};
#[cfg(verus_keep_ghost)]
use super::ways::{Way, plain_column};
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, one, own};
use vstd::prelude::*;

verus! {

// ---- One key after another
/// What `order_by` has made of the fields so far.
pub(in crate::cql) ghost struct Made {
    /// The ways of the keys, and what each is ordered by.
    pub found: Seq<Way>,
    pub sources: Seq<Says>,
    /// The columns to set, what each gets, and its number.
    pub set: Seq<(String, Term)>,
    pub says: Seq<Says>,
    pub numbers: Seq<nat>,
}

/// Nothing yet.
pub(in crate::cql) open spec fn nothing() -> Made {
    Made {
        found: Seq::empty(),
        sources: Seq::empty(),
        set: Seq::empty(),
        says: Seq::empty(),
        numbers: Seq::empty(),
    }
}

/// What is made after one field more, whose keys go `way` and are ordered by
/// `source`, where `set` are the columns to set by now and `number` the last given.
pub(in crate::cql) open spec fn grown(
    made: Made,
    way: Way,
    source: Says,
    set: Seq<(String, Term)>,
    number: nat,
) -> Made {
    let more = set.len() > made.set.len();
    Made {
        found: made.found.push(way),
        sources: made.sources.push(source),
        set,
        says: if more {
            made.says.push(source)
        } else {
            made.says
        },
        numbers: if more {
            made.numbers.push(number)
        } else {
            made.numbers
        },
    }
}

/// Whether `made` is right for the first fields of `by`, with `order` their keys.
/// The columns are numbered above `first` and up to `last`.
#[verifier::opaque]
pub(in crate::cql) open spec fn so_far(
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    order: Seq<Key>,
    back: bool,
    keeps: bool,
    lost: bool,
    first: nat,
    last: nat,
    made: Made,
) -> bool {
    let n = made.found.len();
    &&& n <= by.len()
    &&& made.sources.len() == n
    &&& order_says(
        names,
        query,
        cols,
        order,
        made.found,
        back,
        also_in(query, cols, made.found, made.sources, keeps),
        made.sources,
    )
    &&& forall|k: int|
        0 <= k < n ==> key_of(
            cols,
            present,
            by[k],
            #[trigger] made.found[k],
            made.sources[k],
            k == by.len() - 1,
        )
    &&& lost ==> !keeps
    &&& !lost && !keeps ==> forall|k: int| 0 <= k < n ==> (#[trigger] made.found[k]).0 == "$time"@
    &&& made.says.len() == made.set.len()
    &&& made.numbers.len() == made.set.len()
    &&& made.set.len() > 0 ==> keeps
    &&& first <= last
    &&& forall|j: int|
        0 <= j < made.numbers.len() ==> first < #[trigger] made.numbers[j] <= last && made.set[j].0@
            == order_name(made.numbers[j])
    &&& forall|i: int, j: int|
        0 <= i < j < made.numbers.len() ==> #[trigger] made.numbers[i] < #[trigger] made.numbers[j]
    &&& forall|j: int|
        0 <= j < made.set.len() ==> worth_there(
            names,
            query,
            cols,
            (#[trigger] made.set[j]).1,
            made.says[j],
        )
    &&& forall|j: int| 0 <= j < made.set.len() ==> steady(query, cols, #[trigger] made.says[j])
    &&& forall|k: int|
        0 <= k < n && keeps && (#[trigger] made.found[k]).0 != "$time"@ ==> exists|j: int|
            0 <= j < made.set.len() && (#[trigger] made.set[j]).0@ == made.found[k].0
                && made.says[j] == made.sources[k]
}

pub(in crate::cql) proof fn lemma_start(
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    back: bool,
    keeps: bool,
    first: nat,
)
    ensures
        so_far(
            names,
            query,
            cols,
            present,
            by,
            Seq::empty(),
            back,
            keeps,
            false,
            first,
            first,
            nothing(),
        ),
{
    reveal(so_far);
    lemma_no_keys(
        names,
        query,
        cols,
        back,
        also_in(query, cols, Seq::empty(), Seq::empty(), keeps),
    );
}

/// One field more. `says` is what its keys read, and `set` the column it is given,
/// where it is kept in one.
pub(in crate::cql) proof fn lemma_step(
    names: Names,
    query: Text,
    cols: Layout,
    present: Set<Text>,
    by: Seq<Named>,
    order: Seq<Key>,
    more: Seq<Key>,
    back: bool,
    keeps: bool,
    lost: bool,
    first: nat,
    last: nat,
    next: nat,
    made: Made,
    way: Way,
    says: Says,
    set: Option<(String, Term)>,
)
    requires
        so_far(names, query, cols, present, by, order, back, keeps, lost, first, last, made),
        made.found.len() < by.len(),
        by[made.found.len() as int].field@.len() > 0,
        key_says(names, query, cols, more, way, back, says),
        key_of(
            cols,
            present,
            by[made.found.len() as int],
            way,
            source_of(cols, by[made.found.len() as int], made.found.len() == by.len() - 1),
            made.found.len() == by.len() - 1,
        ),
        says == source_of(cols, by[made.found.len() as int], made.found.len() == by.len() - 1) || (
        keeps && plain_column(way.0) && says == column_says(way.0)),
        last <= next,
        set is Some <==> keeps && !timed_key(
            cols,
            by[made.found.len() as int],
            made.found.len() == by.len() - 1,
        ),
        set matches Some(one) ==> {
            &&& last < next
            &&& one.0@ == way.0
            &&& way.0 == order_name(next)
            &&& worth_there(
                names,
                query,
                cols,
                one.1,
                source_of(cols, by[made.found.len() as int], made.found.len() == by.len() - 1),
            )
        },
    ensures
        so_far(
            names,
            query,
            cols,
            present,
            by,
            order + more,
            back,
            keeps,
            lost || !(timed_key(cols, by[made.found.len() as int], made.found.len() == by.len() - 1)
                || keeps),
            first,
            next,
            grown(
                made,
                way,
                source_of(cols, by[made.found.len() as int], made.found.len() == by.len() - 1),
                match set {
                    Some(one) => made.set.push(one),
                    None => made.set,
                },
                next,
            ),
        ),
{
    reveal(so_far);
    let i = made.found.len() as int;
    let name = by[i].field@;
    let final_key = i == by.len() - 1;
    let source = source_of(cols, by[i], final_key);
    let found = made.found.push(way);
    let sources = made.sources.push(source);
    lemma_next_key(
        names,
        query,
        cols,
        order,
        more,
        made.found,
        way,
        back,
        made.sources,
        says,
        source,
        keeps,
    );
    if set is Some {
        lemma_field_steady(query, cols, name);
        assert(source == (|q: Asked| field(q, name)));
    }
    let after_set = match set {
        Some(one) => made.set.push(one),
        None => made.set,
    };
    let after_says = match set {
        Some(one) => made.says.push(source),
        None => made.says,
    };
    assert forall|k: int| 0 <= k < found.len() implies key_of(
        cols,
        present,
        by[k],
        #[trigger] found[k],
        sources[k],
        k == by.len() - 1,
    ) by {
        if k < i {
            assert(found[k] == made.found[k]);
        }
    }
    assert forall|k: int|
        0 <= k < found.len() && keeps && (#[trigger] found[k]).0 != "$time"@ implies exists|j: int|
        0 <= j < after_set.len() && (#[trigger] after_set[j]).0@ == found[k].0 && after_says[j]
            == sources[k] by {
        if k < i {
            assert(found[k] == made.found[k]);
            let j = choose|j: int|
                0 <= j < made.set.len() && (#[trigger] made.set[j]).0@ == made.found[k].0
                    && made.says[j] == made.sources[k];
            assert(after_set[j] == made.set[j]);
            assert(after_says[j] == made.says[j]);
        } else {
            let j = made.set.len() as int;
            assert(after_set[j].0@ == found[k].0);
        }
    }
    assert forall|k: int|
        0 <= k < found.len() && !(lost || !(timed_key(cols, by[i], final_key) || keeps))
            && !keeps implies (#[trigger] found[k]).0 == "$time"@ by {
        if k < i {
            assert(found[k] == made.found[k]);
        }
    }
}

/// All fields made, the `map` that sets their columns leaves the rows ready for a
/// `keep`.
pub(in crate::cql) proof fn lemma_done(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    present: Set<Text>,
    may: May,
    by: Seq<Named>,
    order: Seq<Key>,
    back: bool,
    keeps: bool,
    lost: bool,
    first: nat,
    last: nat,
    made: Made,
)
    requires
        flows(input, names, s, may),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) == all_there(present, row),
        made.set.len() == 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_plan(input, p),
        made.set.len() > 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, made.set, None, Seq::empty()),
        so_far(names, s.query, s.cols, present, by, order, back, keeps, lost, first, last, made),
        made.found.len() == by.len(),
    ensures
        ready(j, names, s.query, s.cols, present, may, order, back, made.found, made.sources, lost),
        keys_of(s.cols, present, by, made.found, made.sources),
{
    reveal(so_far);
    let of = made.set;
    assert forall|a: int, b: int| 0 <= a < of.len() && 0 <= b < of.len() && a != b implies (
    #[trigger] of[a]).0@ != (#[trigger] of[b]).0@ by {
        assert(made.numbers[a] != made.numbers[b]) by {
            if a < b {
                assert(made.numbers[a] < made.numbers[b]);
            } else {
                assert(made.numbers[b] < made.numbers[a]);
            }
        }
        lemma_order_names_apart(made.numbers[a], made.numbers[b]);
    }
    assert forall|a: int| 0 <= a < of.len() implies own((#[trigger] of[a]).0@) && !of_the_event(
        of[a].0@,
    ) by {
        lemma_order_name(made.numbers[a]);
    }
    assert forall|k: int|
        0 <= k < made.found.len() && (#[trigger] made.found[k]).0
            == "$time"@ implies made.sources[k] == (|q: Asked| read(q, "$time"@)) by {
        assert(key_of(s.cols, present, by[k], made.found[k], made.sources[k], k == by.len() - 1));
    }
    lemma_ready(
        j,
        input,
        of,
        names,
        s,
        present,
        may,
        made.says,
        order,
        back,
        made.found,
        made.sources,
        keeps,
        lost,
    );
}

} // verus!
