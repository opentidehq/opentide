//! That each row of an input fits what is asked of its event (`ordinary::rows_fit`), where the input
//! is laid by the fields of the query's text ([`relaid::is_laid`]): under each of its columns the
//! row has what the meaning reads at the path.
//!
//! The columns are those of plain fields and the lists of the repeated fields on their way, by
//! names that no two share (`unnested::lemma_column_unique`), so a path that the lowering reads from
//! one is the path that the column was set for.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, value_at};
use opentide_yaral::reading::{Part, Path, Query};
use vstd::prelude::*;

use super::beside::{beside, lemma_own_has, lemma_reading_plain, own_of};
use super::event_rows::{Layout, event_shaped, laid, opens_well, reads_well, whole_of};
use super::fields::{Input, Raw};
use super::fits::own_under;
use super::laid::{goes_through, layout_of, message_at, opens_at, opens_for, read_through};
use super::laid_right::lemma_own_read;
use super::meaning::asked::{Asked, From, Root, Seen, Step, Typing};
use super::meaning::fields::{own_column, rootless, step_of, steps_of};
use super::node_rows::{level_as, made_as};
use super::own::{names_only, of_a_time};
use super::relaid::{
    are_columns_of, are_steps_of, field_in, has_steps, is_column_of, is_laid, is_own, part_plain,
    path_plain, reads_of,
};
use super::spelled::unique::{reader_steps, spelled};
use super::unnested::{Reading, column_of, lemma_column_unique, readable};
use super::{Ctx, Lowering};

verus! {

/// Whether a column is that of a plain field, or the list of a repeated field on the way of one.
pub(super) open spec fn is_told(r: Reading) -> bool {
    exists|path: Path, k: int| #[trigger]
        path_plain(path) && !is_own(path) && 0 < k <= steps_of(path).len() && r.under
            == #[trigger] steps_of(path).take(k) && (!r.list ==> k == steps_of(path).len())
}

/// Whether a column is one that a layout sets.
pub(super) open spec fn is_set_in(l: Layout, name: Text) -> bool {
    exists|d: int, i: int|
        0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() && column_of(
            l.of,
            #[trigger] l.reads[d][i],
        ) == name
}

/// A list of steps among those of a field is on the way of a plain path.
proof fn lemma_step_told(read: Seq<Seq<Step>>, parts: Seq<Part>, var: Text, steps: Seq<Step>)
    requires
        are_steps_of(read, parts, var),
        read.contains(steps),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
    ensures
        exists|path: Path| #[trigger]
            path_plain(path) && !is_own(path) && steps_of(path) == steps,
{
    assert(has_steps(parts, var, steps));
    let k = choose|k: int|
        0 <= k < parts.len() && reads_of(#[trigger] parts[k], var) && steps_of(field_in(parts[k]))
            == steps;
    assert(path_plain(field_in(parts[k])));
}

/// The layout of an input that is laid by some plain parts sets the input's columns, each told.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_layout_told(input: Input, parts: Seq<Part>)
    requires
        is_laid(input, parts),
        forall|k: int| 0 <= k < parts.len() ==> part_plain(#[trigger] parts[k]),
    ensures
        ({
            let l = layout_of(input);
            &&& l.of == message_at(input.source)
            &&& laid(l)
            &&& made_as(input.depths@, l)
            &&& forall|name: Text| #[trigger] input.sets(name) ==> is_set_in(l, name)
            &&& forall|d: int, i: int|
                0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() ==> is_told(
                    #[trigger] l.reads[d][i],
                )
        }),
{
    let l = layout_of(input);
    let depths = input.depths@;
    let of = message_at(input.source);
    let read = choose|read: Seq<Seq<Step>>|
        are_steps_of(read, parts, input.var@) && #[trigger] opens_for(depths, of, read)
            && are_columns_of(depths, of, read);
    assert(l.of == of && laid(l) && made_as(depths, l));
    assert forall|name: Text| #[trigger] input.sets(name) implies is_set_in(l, name) by {
        let (d, k) = choose|d: int, k: int|
            0 <= d < depths.len() && 0 <= k < depths[d].0@.len() && (
            #[trigger] depths[d].0@[k]).0@ == name;
        assert(!beside(name));
        assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
        lemma_own_has(depths[d].0@);
        let own = own_of(depths[d].0@);
        assert(own.contains(depths[d].0@[k]));
        let i = choose|i: int| 0 <= i < own.len() && own[i] == depths[d].0@[k];
        assert(own[i].0@ == column_of(l.of, l.reads[d][i]));
    }
    assert forall|d: int, i: int| 0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() implies is_told(
        #[trigger] l.reads[d][i],
    ) by {
        let r = l.reads[d][i];
        assert(reads_well(l, d, r));
        assert(level_as(depths[d], l.of, l.reads[d], l.lists[d]));
        lemma_own_has(depths[d].0@);
        let own = own_of(depths[d].0@);
        assert(own[i].0@ == column_of(l.of, r));
        assert(depths[d].0@.contains(own[i]));
        let k = choose|k: int| 0 <= k < depths[d].0@.len() && depths[d].0@[k] == own[i];
        let name = depths[d].0@[k].0@;
        assert(is_column_of(depths, of, read, d, name));
        if exists|steps: Seq<Step>| #[trigger]
            read.contains(steps) && name == column_of(of, Reading { under: steps, list: false }) {
            let steps = choose|steps: Seq<Step>| #[trigger]
                read.contains(steps) && name == column_of(
                    of,
                    Reading { under: steps, list: false },
                );
            lemma_step_told(read, parts, input.var@, steps);
            let path = choose|path: Path| #[trigger]
                path_plain(path) && !is_own(path) && steps_of(path) == steps;
            assert(readable(of, Reading { under: steps, list: false }));
            lemma_column_unique(of, r, Reading { under: steps, list: false });
            assert(steps_of(path).take(steps.len() as int) =~= steps);
        } else {
            let j = choose|j: int|
                0 <= j < depths[d].1@.len() && (#[trigger] depths[d].1@[j]).0@ == name;
            let list = l.lists[d][j];
            assert(opens_well(l, d, list));
            assert(depths[d].1@[j].0@ == column_of(of, whole_of(list)));
            lemma_column_unique(of, r, whole_of(list));
            assert(opens_at(depths, d, list));
            assert(read_through(of, read, list));
            let (n, k) = choose|n: int, k: int| goes_through(of, read, list, n, k);
            assert(read.contains(read[n]));
            lemma_step_told(read, parts, input.var@, read[n]);
            let path = choose|path: Path| #[trigger]
                path_plain(path) && !is_own(path) && steps_of(path) == read[n];
            assert(r.under == steps_of(path).take(k + 1));
        }
    }
}

} // verus!
