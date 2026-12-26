//! What the theorem on a search asks of a run ([`super::piped_told::looked_at`]), as the
//! steps of `stages` ask it: that no `FOREACH` meets a list inside a list.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
use opentide_exabeam::statements::{Selected, Stage, Stages};
use opentide_semantics::json::Json;
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::each::holds_no_list;
use super::extracted_told::extracts_to;
use super::given::{How, May, given, lemma_given_wider, looked, then};
use super::piped_told::{each_field, lists_are_flat, looked_at, runs_for, search_start};
use super::results::{self, Known, Row, Setting};
use super::search_told::{lemma_search_start, the_events};
use super::stages::{first_filter, staged};
use super::stages_told::widening;

verus! {

/// What the extractions make of the rows in the runs looked at is what `RGX_EXTRACT`
/// adds.
pub proof fn lemma_widened(j: Json, how: How, may: May, k: Known, columns: Seq<Selected>)
    requires
        given(j, how, Seq::empty(), then(looked(how, may), extracts_to(k, columns))),
    ensures
        given(j, how, Seq::empty(), then(may, widening(k, columns))),
{
    let near = looked(how, may);
    let (from, to) = (then(near, extracts_to(k, columns)), then(may, widening(k, columns)));
    assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
        let before = choose|before: Seq<Row>| #[trigger]
            near(s, before) && extracts_to(k, columns)(s, before, out);
        assert(results::is_widened(s, k, columns, before, out));
        let step = widening(k, columns);
        assert(may(s, before));
        assert(step(s, before, out));
    }
    lemma_given_wider(j, how, Seq::empty(), from, to);
}

// ---- No list inside a list
/// Whether a stage, where it is a `FOREACH` that is lowered, meets no list inside a list in
/// the rows that `may` allows.
pub open spec fn flat_at(
    when: spec_fn(Setting) -> bool,
    may: May,
    k: Known,
    of: Stage,
    preceded: bool,
) -> bool {
    of.says matches Stages::Each(each) ==> (!results::unread_stage(k, of, preceded)
        ==> holds_no_list(when, may, k, each.field->0@))
}

/// The same of the stage at `i`, in the rows that the stages before it may give.
pub open spec fn flat_before(
    when: spec_fn(Setting) -> bool,
    may: May,
    stages: Seq<Stage>,
    preceded: bool,
    i: int,
) -> bool {
    flat_at(
        when,
        then(may, staged(stages, preceded, i)),
        results::known(stages, preceded, i),
        stages[i],
        preceded || i > 0,
    )
}

/// The same of every stage.
pub open spec fn flat_in(
    when: spec_fn(Setting) -> bool,
    may: May,
    stages: Seq<Stage>,
    preceded: bool,
) -> bool {
    forall|i: int| 0 <= i < stages.len() ==> #[trigger] flat_before(when, may, stages, preceded, i)
}

/// In the runs that the theorem looks at, no `FOREACH` meets a list inside a list, after
/// the filter that the search begins with.
pub proof fn lemma_flat(filter: Seq<(Part, ByteSpan)>, stages: Seq<Stage>)
    requires
        filter.len() <= 1,
    ensures
        flat_in(
            looked_at(first_filter(filter), stages),
            then(the_events(), super::stages::finding(results::as_events(), filter)),
            stages,
            filter.len() > 0,
        ),
{
    let when = looked_at(first_filter(filter), stages);
    let find = super::stages::finding(results::as_events(), filter);
    let begins = then(the_events(), find);
    let preceded = filter.len() > 0;
    assert forall|i: int| 0 <= i < stages.len() implies #[trigger] flat_before(
        when,
        begins,
        stages,
        preceded,
        i,
    ) by {
        let k = results::known(stages, preceded, i);
        if let Stages::Each(each) = stages[i].says {
            if !results::unread_stage(k, stages[i], preceded || i > 0) {
                let field = each.field->0@;
                let may = then(begins, staged(stages, preceded, i));
                assert forall|s: Setting, rows: Seq<Row>, v: Value|
                    when(s) && s.each is None && may(s, rows) && #[trigger] results::is_value_among(
                        s,
                        k,
                        field,
                        rows,
                        v,
                    ) implies !(v is List) by {
                    let begun = choose|begun: Seq<Row>| #[trigger]
                        begins(s, begun) && staged(stages, preceded, i)(s, begun, rows);
                    let events = choose|events: Seq<Row>| #[trigger]
                        the_events()(s, events) && find(s, events, begun);
                    lemma_search_start(s, filter);
                    let first = first_filter(filter);
                    assert(begun == search_start(s, first));
                    assert((first is Some) == preceded);
                    assert(each_field(stages[i]) == Some(field));
                    assert(lists_are_flat(s, first, stages));
                    assert(runs_for(s, first, stages, i, rows, v));
                }
            }
        }
    }
}

} // verus!
