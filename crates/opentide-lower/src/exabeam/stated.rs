//! The parts of a statement: the rows that its filters find, those of the columns that it
//! shows, and the order that its `ORDER-BY` gives rows that no `SELECT` changes.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
use opentide_exabeam::statements::{Selected, Stage, Statement};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::column::names_of;
use super::column::{Column, Shown};
#[cfg(verus_keep_ghost)]
use super::extracted_told::extracts_to;
#[cfg(verus_keep_ghost)]
use super::filtered_told::{
    lemma_fits, lemma_given_kept_or_named, lemma_given_none_found, lemma_given_one_more,
    lemma_looks_one_more, lemma_placed,
};
use super::first::Sorted;
#[cfg(verus_keep_ghost)]
use super::first::{sorts_of, ways_of};
#[cfg(verus_keep_ghost)]
use super::given::{How, May, given, knows, lowers, place_of, sorts, then};
#[cfg(verus_keep_ghost)]
use super::given::{
    beside, boxing, is_read, lemma_given_asked, lemma_given_dressed, lemma_given_looked,
    lemma_given_more, looked, setting,
};
#[cfg(verus_keep_ghost)]
use super::looked_told::lemma_widened;
use super::lookup::tables;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Named, value_of};
use super::names::{distinct, groups, selected, shows_all, with_early, with_extractions};
#[cfg(verus_keep_ghost)]
use super::piped_told::looked_at;
#[cfg(verus_keep_ghost)]
use super::place::declared;
use super::place::{cuts, source};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked, asked_names};
#[cfg(verus_keep_ghost)]
use super::stages::finding;
#[cfg(verus_keep_ghost)]
use super::stages_told::{choosing, early, lemma_chosen, lemma_chosen_whole, making, widening};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
use crate::words::{BoxRows, OnFailure};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{env::Scope, json::Json, meaning::World};

#[verus_verify]
impl Lowering<'_> {
    /// A stage that is not lowered: a box over the plan, and nothing is known after it.
    #[verus_spec(r =>
        ensures
            final(self).follows(*old(self)),
            final(self).session.cuts() == old(self).session.cuts(),
            final(self).each == old(self).each,
            final(self).limited == old(self).limited,
            final(self).tables == old(self).tables,
            final(self).named == old(self).named,
            final(self).order is None,
            names_of(final(self).shown.names@) == Seq::<(Text, Named)>::empty(),
            !final(self).shown.closed,
            final(self).shown.before is None,
            forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, may: May| #[trigger] given(plan.formal(), old(self).how(when), by, may)
                ==> given(r.formal(), final(self).how(when), Seq::empty(), then(may, boxing(at))),
    )]
    pub(super) fn unlowered(&mut self, name: &str, plan: Plan, at: ByteSpan) -> Plan {
        proof_decl! { let ghost input = plan.formal(); }
        self.forget_order();
        self.shown = Shown::of_events();
        let r = self.boxed(name, Why::Unsupported, plan, at);
        proof! {
            assert(names_of(self.shown.names@) =~= Seq::<(Text, Named)>::empty());
            assert forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, may: May| #[trigger] given(input, old(self).how(when), by, may)
                implies given(r.formal(), self.how(when), Seq::empty(), then(may, boxing(at))) by {
                assert(self.how(when) == old(self).how(when));
                assert(given(input, self.how(when), by, may));
            }
        }
        r
    }

    /// A clause, or a stage, that no page gives a meaning: a box that asks Exabeam for the
    /// rows of its text over the plan's.
    #[verus_spec(r =>
        ensures
            forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, into: Seq<Named>, may: May|
                #![trigger given(plan.formal(), self.how(when), by, may), given(r.formal(), self.how(when), into, then(may, boxing(at)))]
                given(plan.formal(), self.how(when), by, may) ==> given(r.formal(), self.how(when), into, then(may, boxing(at))),
    )]
    pub(super) fn boxed(&self, name: &str, why: Why, plan: Plan, at: ByteSpan) -> Plan {
        proof_decl! { let ghost input = plan.formal(); }
        let written = Term::text(source(self.query, at));
        proof_decl! { let ghost form = written; }
        let mut of = Boxed::new(name, why, vec![Argument::Of(written)]);
        // A stage that nobody can compute may give no rows: it does not fail the search.
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost call = of; }
        let inputs = vec![plan];
        proof_decl! { let ghost parts = inputs@; }
        let node = Plan::boxed(of, inputs, BoxRows::Any);
        proof_decl! { let ghost made = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            let members = call.says().insert(1, ("inputs"@, Json::List(seq![input]))).push(("rows"@, BoxRows::Any.formal()));
            assert(each(parts)->List_0 =~= seq![input]);
            assert(is_node(made, "box"@, members));
            assert(call.args@ =~= seq![Argument::Of(form)]);
            assert forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, into: Seq<Named>, may: May|
                #![trigger given(input, self.how(when), by, may), given(r.formal(), self.how(when), into, then(may, boxing(at)))]
                given(input, self.how(when), by, may) implies given(r.formal(), self.how(when), into, then(may, boxing(at))) by {
                lemma_given_asked(call, input, made, form, self.how(when), by, into, may, at);
                lemma_given_dressed(r.formal(), made, self.how(when), into, then(may, boxing(at)));
            }
        }
        r
    }

    /// The order at hand has been read.
    #[verus_spec(
        ensures
            final(self).stays(*old(self)),
            final(self).session.named() == old(self).session.named(),
            final(self).session.cuts() == old(self).session.cuts(),
            final(self).tables == old(self).tables,
            final(self).named == old(self).named,
            sorts_of(final(self).order) == sorts_of(old(self).order),
            ways_of(final(self).order) == ways_of(old(self).order),
            final(self).is_well() == old(self).is_well(),
    )]
    pub(super) fn is_read(&mut self) {
        if let Some(of) = self.order.take() {
            self.order = Some(Sorted { read: true, ..of });
        }
    }

    /// The rows of a statement that shows columns, before its `LIMIT`. `before` has the
    /// names of the rows that it reads.
    #[verus_spec(r =>
        requires
            old(self).order is None,
            old(self).is_well(),
            old(self).named is None,
            results::listed_columns(*of) == Some(columns@),
            forall|k: Known| #[trigger] knows(*before, k) ==> !results::unread(k, *of),
        ensures
            final(self).is_well(),
            final(self).follows(*old(self)),
            final(self).each == old(self).each,
            final(self).limited == old(self).limited,
            final(self).named is None,
            final(self).looks_too(*old(self), of.filters@),
            ways_of(final(self).order) == match of.order {
                Some((fields, _)) => Some(fields@.map_values(|field: (String, Option<bool>)| field.1)),
                None => None,
            },
            forall|k: Known| #[trigger] knows(*before, k) ==> knows(final(self).shown, results::selected(results::with_names(k, columns@), columns@, results::carries(results::with_names(k, columns@), *of, later@))),
            forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, may: May, k: Known|
                #![trigger given(plan.formal(), old(self).how(when), by, may), knows(*before, k)]
                given(plan.formal(), old(self).how(when), by, may) && knows(*before, k)
                    ==> given(r.formal(), final(self).how(when), sorts_of(final(self).order), then(may, making(k, *of, later@))),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    pub(super) fn selecting(
        &mut self,
        plan: Plan,
        of: &Statement,
        columns: &[Selected],
        before: &Shown,
        at: ByteSpan,
        later: &[Stage],
    ) -> Plan {
        proof_decl! { let ghost input = plan.formal(); }
        let named = with_extractions(before, columns);
        let reading = self.reading(before);
        let mut plan = reading.extracted(plan, columns, at);
        proof_decl! { let ghost wide = plan.formal(); }
        proof! {
            assert forall|when: spec_fn(Setting) -> bool| lowers(reading, #[trigger] old(self).how(when)) by {
                assert(self.how(when) == old(self).how(when));
            }
        }
        let early_names = with_early(&named, columns);
        plan = self.filtered(plan, &of.filters, &early_names);
        proof_decl! {
            let ghost found = plan.formal();
            let ghost state_found = *self;
        }
        let whole = distinct(of) && shows_all(columns) && !groups(of);
        let carried = carries(&named, of, later);
        // The stages that the rows hand on to what they do not show: none where they
        // are not carried.
        let behind = if carried { later } else { &later[..0] };
        let (made, by) = if groups(of) || distinct(of) && !whole {
            self.reading(&named).grouped(plan, of, columns, at)
        } else {
            let order = match &of.order {
                Some((fields, _)) => fields.as_slice(),
                None => &[],
            };
            proof! { assert(order@ =~= results::order_fields(*of)); }
            self.reading(&named)
                .each_row(plan, columns, order, at, behind)
        };
        plan = made;
        proof_decl! {
            let ghost chosen = plan.formal();
            let ghost by_made = sorts(by@);
        }
        if whole {
            // No page says which columns are compared.
            let distinct_at = match &of.select {
                Some(select) => select.at,
                None => at,
            };
            proof! { assert(distinct_at == of.select->0.at); }
            plan = self.boxed("DISTINCT", Why::Unsupported, plan, distinct_at);
        }
        proof_decl! {
            let ghost done = plan.formal();
            assert(results::order_fields(*of).len() == by@.len());
            assert forall|when: spec_fn(Setting) -> bool, by_in: Seq<Named>, may: May, k: Known|
                #![trigger given(input, old(self).how(when), by_in, may), knows(*before, k)]
                given(input, old(self).how(when), by_in, may) && knows(*before, k)
                implies given(done, state_found.how(when), by_made, then(may, making(k, *of, later@))) by {
                let how = old(self).how(when);
                let how_found = state_found.how(when);
                // The extractions are asked only of the runs that are looked at.
                let near = looked(how, may);
                lemma_given_looked(input, how, by_in, may);
                let k1 = results::with_names(k, columns@);
                let ke = early(k1, columns@);
                assert(!results::unread(k, *of));
                assert(knows(named, k1));
                assert(knows(early_names, ke));
                let widened = then(may, widening(k, columns@));
                assert(given(wide, how, Seq::empty(), then(near, extracts_to(k, columns@))));
                lemma_widened(wide, how, may, k, columns@);
                let filtered = then(widened, finding(ke, of.filters@));
                assert(given(found, how_found, Seq::empty(), filtered));
                let selected = then(filtered, choosing(k1, *of, columns@, later@));
                assert(results::carries(k1, *of, later@) == carried);
                assert((behind@.len() > 0) == carried);
                assert(carried ==> behind@ == later@);
                if results::groups(*of) || (of.select matches Some(select) && select.distinct) && !whole {
                    assert(!carried);
                    let step = |s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::is_selected(s, k1, *of, columns@, Seq::empty(), before, out);
                    assert(given(chosen, how_found, by_made, then(filtered, step)));
                    assert forall|s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::is_selected(s, k1, *of, columns@, Seq::empty(), before, out)
                            == #[trigger] results::is_selected(s, k1, *of, columns@, later@, before, out) by {
                        lemma_not_carried(s, k1, *of, columns@, later@, before, out);
                    }
                    assert(step =~= choosing(k1, *of, columns@, later@));
                } else {
                    let step = |s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::is_selected(s, k1, *of, columns@, later@, before, out);
                    assert(step =~= choosing(k1, *of, columns@, later@));
                    assert(given(chosen, how_found, by_made, then(filtered, step)));
                }
                assert(given(chosen, how_found, by_made, selected));
                if whole {
                    assert(given(done, how_found, by_made, then(selected, boxing(of.select->0.at))));
                    lemma_chosen_whole(done, how_found, by_made, may, k, *of, columns@, later@);
                } else {
                    lemma_chosen(done, how_found, by_made, may, k, *of, columns@, later@);
                }
            }
        }
        if let Some((fields, at)) = &of.order {
            self.order = Some(Sorted {
                by,
                ways: ways(fields),
                at: *at,
                read: false,
            });
        }
        self.shown = selected(&named, columns, carried);
        proof! {
            assert(sorts_of(self.order) =~= by_made);
            assert forall|when: spec_fn(Setting) -> bool, by_in: Seq<Named>, may: May, k: Known|
                #![trigger given(input, old(self).how(when), by_in, may), knows(*before, k)]
                given(input, old(self).how(when), by_in, may) && knows(*before, k)
                implies given(plan.formal(), self.how(when), sorts_of(self.order), then(may, making(k, *of, later@))) by {
                assert(self.how(when) == state_found.how(when));
            }
        }
        plan
    }

    /// The rows that every filter of a statement finds.
    #[verus_spec(r =>
        requires
            old(self).is_well(),
        ensures
            final(self).is_well(),
            final(self).stays(*old(self)),
            final(self).order == old(self).order,
            final(self).named == old(self).named,
            final(self).looks_too(*old(self), filters@),
            forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, may: May, k: Known|
                #![trigger given(plan.formal(), old(self).how(when), by, may), knows(*shown, k)]
                given(plan.formal(), old(self).how(when), by, may) && knows(*shown, k)
                    ==> given(r.formal(), final(self).how(when), by, then(may, finding(k, filters@))),
    )]
    pub(super) fn filtered(
        &mut self,
        plan: Plan,
        filters: &[(Part, ByteSpan)],
        shown: &Shown,
    ) -> Plan {
        proof_decl! { let ghost input = plan.formal(); }
        let mut plan = plan;
        // The session has them already, of the filters that it was told of.
        if !filters.is_empty() {
            cuts(&mut self.session);
        }
        proof! {
            assert forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, may: May, k: Known|
                #![trigger given(input, old(self).how(when), by, may), knows(*shown, k)]
                given(input, old(self).how(when), by, may) && knows(*shown, k)
                    implies given(plan.formal(), self.how(when), by, then(may, finding(k, filters@.take(0)))) by {
                lemma_given_more(input, old(self).how(when), self.how(when), by, may);
                lemma_given_none_found(input, self.how(when), by, may, k, filters@.take(0));
            }
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= filters@.len(),
                self.stays(*old(self)),
                self.is_well(),
                filters@.len() > 0 ==> declared(self.session.cuts()),
                self.order == old(self).order,
                self.named == old(self).named,
                self.looks_too(*old(self), filters@.take(i as int)),
                forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, may: May, k: Known|
                    #![trigger given(input, old(self).how(when), by, may), knows(*shown, k)]
                    given(input, old(self).how(when), by, may) && knows(*shown, k)
                        ==> given(plan.formal(), self.how(when), by, then(may, finding(k, filters@.take(i as int)))),
            decreases filters@.len() - i,
        ))]
        while i < filters.len() {
            let (of, at) = (&filters[i].0, filters[i].1);
            proof_decl! {
                let ghost (before, state_before, tables_before) = (plan.formal(), *self, self.tables@);
            }
            tables(of, &mut self.tables);
            let reading = self.reading(shown);
            let meets = reading.part(of, 0, None);
            proof_decl! { let ghost condition = meets; }
            proof! {
                assert forall|when: spec_fn(Setting) -> bool, k: Known, w: World, here: Scope|
                    #![trigger knows(*shown, k), is_read(state_before.how(when), w, here)]
                    knows(*shown, k) && is_read(state_before.how(when), w, here) implies true_when(
                    w,
                    condition,
                    here,
                    meaning::holds(asked(setting(state_before.how(when), w, here), k, here.row), *of, 0),
                ) by {
                    assert(self.how(when) == state_before.how(when));
                    lemma_fits(reading, state_before.how(when), w, here, k);
                }
            }
            let node = plan.filter(meets);
            proof_decl! { let ghost made = node.formal(); }
            plan = node.at(self.session.place(at), self.session.via());
            proof_decl! { let ghost placed = plan.formal(); }
            plan = self.session.eased(plan);
            proof! {
                lemma_looks_one_more(old(self).tables@, tables_before, self.tables@, filters@, i as int);
                assert forall|when: spec_fn(Setting) -> bool, by: Seq<Named>, may: May, k: Known|
                    #![trigger given(input, old(self).how(when), by, may), knows(*shown, k)]
                    given(input, old(self).how(when), by, may) && knows(*shown, k)
                        implies given(plan.formal(), self.how(when), by, then(may, finding(k, filters@.take(i + 1)))) by {
                    let how_before = state_before.how(when);
                    assert(given(before, how_before, by, then(may, finding(k, filters@.take(i as int)))));
                    lemma_given_one_more(before, made, placed, condition, how_before, by, may, k, filters@, i as int);
                    lemma_given_kept_or_named(placed, plan.formal(), how_before, self.how(when).named, by,
                        then(may, finding(k, filters@.take(i + 1))));
                    assert(beside(how_before, self.how(when).named) == self.how(when));
                }
            }
            i += 1;
        }
        proof! { assert(filters@.take(i as int) =~= filters@); }
        plan
    }
}

/// Whether the rows of a statement have those that they are made of too, for the stages
/// behind it (`later`) to read what its `SELECT` left out.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] knows(*shown, k) ==> r == results::carries(k, *of, later@),
        r ==> later@.len() > 0 && (of.select matches Some(select) && !results::shows_all(select.columns@)),
)]
pub(super) fn carries(shown: &Shown, of: &Statement, later: &[Stage]) -> bool {
    !later.is_empty()
        && !shown.closed
        && !groups(of)
        && match &of.select {
            Some(select) => !select.distinct && !shows_all(&select.columns),
            None => false,
        }
}

verus! {

/// Where nothing is carried, it is all one which stages come behind a statement.
pub proof fn lemma_not_carried(
    s: Setting,
    k: Known,
    of: Statement,
    columns: Seq<Selected>,
    later: Seq<Stage>,
    before: Seq<Row>,
    out: Seq<Row>,
)
    requires
        !results::carries(k, of, later),
    ensures
        results::is_selected(s, k, of, columns, Seq::empty(), before, out) == results::is_selected(
            s,
            k,
            of,
            columns,
            later,
            before,
            out,
        ),
{
    assert(!results::carries(k, of, Seq::empty()));
}

} // verus!

/// Which way each field of an `ORDER-BY` goes.
#[verus_spec(r => ensures r@ == fields@.map_values(|field: (String, Option<bool>)| field.1))]
pub(super) fn ways(fields: &[(String, Option<bool>)]) -> Vec<Option<bool>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            out@ == fields@.take(i as int).map_values(|field: (String, Option<bool>)| field.1),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        out.push(fields[i].1);
        i += 1;
        proof! {
            assert(out@ =~= fields@.take(i as int).map_values(|field: (String, Option<bool>)| field.1));
        }
    }
    proof! { assert(fields@.take(i as int) =~= fields@); }
    out
}

/// The order that an `ORDER-BY` gives rows that no `SELECT` changes.
#[verus_spec(r =>
    ensures
        !r.read,
        r.by@.len() == fields@.len(),
        r.ways@ == fields@.map_values(|field: (String, Option<bool>)| field.1),
        forall|s: Setting, k: Known, row: Record| #![trigger place_of(s.env, sorts(r.by@), row), asked(s, k, row)] knows(*shown, k)
            ==> place_of(s.env, sorts(r.by@), row) == fields@.map_values(|field: (String, Option<bool>)| {
                let q = asked(s, k, row);
                value_of(q, meaning::field_of(q, field.0@))
            }),
)]
pub(super) fn sorted_by(shown: &Shown, fields: &[(String, Option<bool>)], at: ByteSpan) -> Sorted {
    let mut by: Vec<Column> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            by@.len() == i,
            forall|j: int, q: Asked| 0 <= j < i && q.shown == names_of(shown.names@) && q.closed == shown.closed && q.before == super::column::before_of(shown.before)
                ==> by@[j].means() == #[trigger] meaning::field_of(q, fields@[j].0@),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        by.push(shown.column(&fields[i].0));
        i += 1;
    }
    proof! {
        assert forall|s: Setting, k: Known, row: Record| #![trigger place_of(s.env, sorts(by@), row), asked(s, k, row)]
            knows(*shown, k) implies place_of(s.env, sorts(by@), row) == fields@.map_values(|field: (String, Option<bool>)| {
                let q = asked(s, k, row);
                value_of(q, meaning::field_of(q, field.0@))
            }) by {
            lemma_placed(s, k, row, by@, fields@);
        }
    }
    Sorted {
        by,
        ways: ways(fields),
        at,
        read: false,
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Runs, lower};

    /// What the module of a search writes.
    fn written(query: &str) -> String {
        let done = lower(query, Runs::Search).unwrap();
        assert!(done.gave_up.is_none(), "{query}");
        done.module.write()
    }

    /// Whether a module says this column.
    fn names(of: &str, column: &str) -> bool {
        of.contains(&format!(r#""{column}""#))
    }

    /// A stage behind a `SELECT` can read what it left out, where each of its rows is
    /// made of one that has every field.
    #[test]
    fn a_select_hands_on_each_field_that_a_later_stage_reads() {
        for query in [r#"SELECT user | host:"a""#, "SELECT user | SELECT host"] {
            let of = written(query);
            assert!(names(&of, "$before.host"), "{query}");
            // Nothing reads these, and nothing is handed on whole.
            for column in ["$before", "$before.user", "$before$time", "$before$arrived"] {
                assert!(!names(&of, column), "{query}: {column}");
            }
        }
        for query in [
            "SELECT user",
            r#"SELECT * | host:"a""#,
            r#"SELECT DISTINCT user | host:"a""#,
            r#"SELECT user, COUNT(*) GROUP-BY user | host:"a""#,
        ] {
            assert!(!written(query).contains(r#""$before"#), "{query}");
        }
    }

    /// What the result names is read there, and two names of one field are one column.
    #[test]
    fn only_what_the_select_does_not_show_is_handed_on() {
        let of = written(r#"SELECT user | WHERE user:"a" AND time:"b" AND ApproxLogTime:"c""#);
        for column in ["$before.time", "$before$time"] {
            assert!(names(&of, column), "{column}");
        }
        assert!(!names(&of, "$before.user"));
        let of = written(r#"SELECT host | WHERE host:"a""#);
        assert!(!of.contains(r#""$before"#));
        // A field that is named in two cases is one column: the plan is made, with no
        // name set twice.
        let of = written(r#"SELECT user | WHERE host:"a" AND HOST:"b""#);
        assert!(names(&of, "$before.host"));
    }
}
