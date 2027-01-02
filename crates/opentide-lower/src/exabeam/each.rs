//! `FOREACH field [ … ]`: a statement for each value of a field.
//!
//! What is proved: the statement runs once for each different value, or for as many as
//! Exabeam takes, `@field` being that value, and the result is what the runs give, one
//! after the other.
use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::raw;
#[cfg(verus_keep_ghost)]
use super::each_first_told::{keep_members, keeping, lemma_picked, takes_each};
#[cfg(verus_keep_ghost)]
use super::each_run_told::{
    apply_members, is_listed, lemma_marked_plan, lemma_run, marking, running,
};
#[cfg(verus_keep_ghost)]
use super::each_told::{each_name, lemma_listed, listing, param_name, read_raw, reads_column};
#[cfg(verus_keep_ghost)]
use super::each_whole_told::{eaching, lemma_all_rows, lemma_each_run, lemma_first_rows};
#[cfg(verus_keep_ghost)]
use super::given::{
    How, May, given, knows, lemma_given_dressed, lemma_given_looked, lemma_given_twice,
    lemma_given_wider, looked, lowers, then,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Named;
use super::place::{GIVEN, Lower, unknown};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, From, Keys, Limit, Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::JoinKind;
use crate::words::{KeepTies, ListKey, MissingKey, OnEmpty, PastApply, PastKeep};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};

/// The most distinct values that `FOREACH` takes.
#[verus_verify]
const VALUES: u32 = 100_000;
/// The column that holds the value that it is at.
#[verus_verify]
const EACH: &str = "$each";

verus! {

/// Whether no value of the field in these rows is a list, in the runs that are looked at.
/// `@field` is given one value at a time, and the plan inside is read only where that value
/// is no list.
pub open spec fn holds_no_list(
    when: spec_fn(Setting) -> bool,
    may: May,
    k: Known,
    field: Text,
) -> bool {
    forall|s: Setting, rows: Seq<Row>, v: Value|
        when(s) && s.each is None && may(s, rows) && #[trigger] results::is_value_among(
            s,
            k,
            field,
            rows,
            v,
        ) ==> !(v is List)
}

} // verus!

#[verus_verify]
impl Lower<'_, '_> {
    /// The rows of `inner` for each value of a field of the rows of `plan`, and the first
    /// of them where a limit is given. `inner` is read inside the `FOREACH`.
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    #[verus_spec(r =>
        ensures
            forall|how: How, by: Seq<Named>, may: May, own: May, k: Known|
                #![trigger given(plan.formal(), how, by, may), given(inner.formal(), How { each: Some(field@), ..how }, Seq::empty(), own), knows(*self.shown, k)]
                given(plan.formal(), how, by, may) && given(inner.formal(), How { each: Some(field@), ..how }, Seq::empty(), own)
                    && knows(*self.shown, k) && lowers(*self, how) && how.each is None && holds_no_list(how.when, may, k, field@)
                    ==> given(r.formal(), how, Seq::empty(), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::repeats(s, k, field@, match limit {
                            Some((most, _)) => Some(most as nat),
                            None => None,
                        }, own, before, out))),
    )]
    pub fn each_value(
        &self,
        plan: Plan,
        field: &str,
        inner: Plan,
        limit: Option<(u32, ByteSpan)>,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! { let ghost (source, written) = (plan.formal(), inner.formal()); }
        let listed = self.values(plan, field, at);
        proof_decl! {
            let ghost values = listed.formal();
            let ghost mut param = written;
            let ghost mut mapped = written;
        }
        // The limit tells the rows apart by `$each`, so that has to be the value also
        // where the statement gives a column of the name.
        let inner = match limit {
            Some(_) => {
                let value = Term::param(GIVEN);
                proof! { param = value.formal(); }
                let set = vec![(EACH.to_owned(), value)];
                proof_decl! { let ghost named = set@; }
                let marked = inner.map(set);
                proof! {
                    mapped = marked.formal();
                    let pairs = formal::Json::List(seq![formal::Json::List(seq![formal::Json::Str(each_name()), param])]);
                    assert(each_pair(named)->List_0 =~= pairs->List_0);
                }
                marked.at(self.s.place(at), self.s.via())
            }
            None => inner,
        };
        let value = Term::field(EACH, None);
        proof_decl! { let ghost (read, within) = (value.formal(), inner.formal()); }
        let params = vec![(GIVEN.to_owned(), value)];
        proof_decl! { let ghost passed = params@; }
        let applied = listed.apply(params, inner, false);
        proof_decl! { let ghost plain = applied.formal(); }
        let ran = applied.runs(Limit::by(From::Engine, VALUES), PastApply::Cut);
        proof_decl! { let ghost run = ran.formal(); }
        let made = ran.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost together = made.formal(); }
        proof! {
            let members = apply_members(values, read, within);
            let params = formal::Json::List(seq![formal::Json::List(seq![formal::Json::Str(param_name()), read])]);
            assert(each_pair(passed)->List_0 =~= params->List_0);
            assert(members.take(4) =~= seq![("input"@, values), ("params"@, each_pair(passed)), ("plan"@, within), ("kind"@, JoinKind::Inner.formal())]);
            assert(is_node(plain, "apply"@, members.take(4)));
            assert(members =~= members.take(4) + seq![members[4], members[5]]);
            assert(is_node(run, "apply"@, members));
        }
        let out = match limit {
            Some((rows, at)) => self.first_of_each(made, rows, at),
            None => made,
        };
        proof! {
            assert forall|how: How, by: Seq<Named>, may: May, own: May, k: Known|
                #![trigger given(source, how, by, may), given(written, How { each: Some(field@), ..how }, Seq::empty(), own), knows(*self.shown, k)]
                given(source, how, by, may) && given(written, How { each: Some(field@), ..how }, Seq::empty(), own)
                    && knows(*self.shown, k) && lowers(*self, how) && how.each is None && holds_no_list(how.when, may, k, field@)
                implies given(out.formal(), how, Seq::empty(), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::repeats(s, k, field@, match limit {
                        Some((most, _)) => Some(most as nat),
                        None => None,
                    }, own, before, out))) by {
                let inside = How { each: Some(field@), ..how };
                let marks = limit is Some;
                let asked_so = may;
                let may = looked(how, asked_so);
                lemma_given_looked(source, how, by, asked_so);
                assert forall|s: Setting| #[trigger] (how.when)(Setting { each: None, ..s }) && s.each is None implies (how.when)(s) by {
                    assert(Setting { each: None, ..s } == s);
                }
                let may_then = then(asked_so, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::repeats(s, k, field@, match limit {
                        Some((most, _)) => Some(most as nat),
                        None => None,
                    }, own, before, out));
                let inner_may = if marks { marking(own) } else { own };
                if marks {
                    lemma_marked_plan(written, mapped, param, inside, own);
                    lemma_given_dressed(within, mapped, inside, Seq::empty(), inner_may);
                }
                let lists = then(may, listing(k, field@));
                assert(given(values, how, Seq::empty(), lists));
                assert forall|s: Setting, rows: Seq<Row>, i: int|
                    #![trigger lists(s, rows), rows[i]]
                    lists(s, rows) && 0 <= i < rows.len() implies is_listed(rows[i].row) by {
                    let before = choose|before: Seq<Row>| #[trigger] may(s, before) && (listing(k, field@))(s, before, rows);
                    let v = super::each_told::values_of(rows)[i];
                    assert(results::is_value_among(s, k, field@, before, v));
                }
                lemma_run(values, within, run, read, how, lists, inner_may, field@);
                let runs = running(field@, inner_may);
                lemma_given_dressed(together, run, how, Seq::empty(), then(lists, runs));
                let all = eaching(k, field@, own, marks);
                assert forall|s: Setting, a: Seq<Row>, b: Seq<Row>, c: Seq<Row>|
                    #![trigger (listing(k, field@))(s, a, b), runs(s, b, c)]
                    (listing(k, field@))(s, a, b) && runs(s, b, c) implies all(s, a, c) by {
                    lemma_each_run(s, k, field@, own, inner_may, marks, a, b, c);
                }
                lemma_given_twice(together, how, Seq::empty(), may, listing(k, field@), runs, all);
                match limit {
                    Some((most, _)) => {
                        let kept = then(then(may, all), keeping(most as nat));
                        assert(given(out.formal(), how, Seq::empty(), kept));
                        assert forall|s: Setting, rows: Seq<Row>| #[trigger] kept(s, rows) implies may_then(s, rows) by {
                            let mid = choose|mid: Seq<Row>| #[trigger] then(may, all)(s, mid) && (keeping(most as nat))(s, mid, rows);
                            let before = choose|before: Seq<Row>| #[trigger] may(s, before) && all(s, before, mid);
                            lemma_first_rows(s, k, field@, own, most as nat, before, mid, rows);
                        }
                        lemma_given_wider(out.formal(), how, Seq::empty(), kept, may_then);
                    },
                    None => {
                        assert forall|s: Setting, rows: Seq<Row>| #[trigger] then(may, all)(s, rows) implies may_then(s, rows) by {
                            let before = choose|before: Seq<Row>| #[trigger] may(s, before) && all(s, before, rows);
                            lemma_all_rows(s, k, field@, own, before, rows);
                        }
                        lemma_given_wider(out.formal(), how, Seq::empty(), then(may, all), may_then);
                    },
                }
            }
        }
        out
    }

    /// A row for each value of a field.
    #[verus_spec(r =>
        ensures
            forall|how: How, by: Seq<Named>, may: May, k: Known|
                #![trigger given(plan.formal(), how, by, may), knows(*self.shown, k)]
                given(plan.formal(), how, by, may) && knows(*self.shown, k) && how.each is None
                    ==> given(r.formal(), how, Seq::empty(), then(may, listing(k, field@))),
    )]
    fn values(&self, plan: Plan, field: &str, at: ByteSpan) -> Plan {
        let of = self.shown.column(field);
        let term = of.term();
        proof_decl! { let ghost (input, read, named) = (plan.formal(), term.formal(), of.means()); }
        proof_decl! { let ghost made = term; }
        let keys = Keys::By(
            vec![(EACH.to_owned(), term)],
            Choice::of(MissingKey::Drop),
            Some(Choice::of(ListKey::Each)),
        );
        proof_decl! { let ghost by_value = keys; }
        let grouped = plan.group(keys, Vec::new(), OnEmpty::None);
        proof_decl! { let ghost node = grouped.formal(); }
        let r = grouped.at(self.s.place(at), self.s.via());
        proof! {
            let pairs = formal::Json::List(seq![formal::Json::List(seq![formal::Json::Str(each_name()), read])]);
            let members = seq![
                ("input"@, input),
                ("keys"@, pairs),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("list_key"@, ListKey::Each.formal()),
                ("aggs"@, formal::Json::List(Seq::empty())),
            ];
            assert(each_pair(by_value.of())->List_0 =~= pairs->List_0);
            assert(each(Seq::<crate::form::Aggregate>::empty())->List_0 =~= Seq::empty());
            assert(seq![("input"@, input), ("keys"@, each_pair(by_value.of()))] + by_value.options()
                + seq![("aggs"@, each(Seq::<crate::form::Aggregate>::empty()))] + Seq::empty() =~= members);
            assert(is_node(node, "group"@, members));
            assert(reads_column(read, named)) by {
                assert forall|w: World, x: means::Term, here: Scope|
                    #![trigger says_term(read, x), read_raw(w.env, named, here.row)]
                    says_term(read, x) && admits(w.module, w.env) implies gives(w, x, here, read_raw(w.env, named, here.row)) by {
                    assert(worth(w, made, here, raw(w.env, named, here.row)));
                }
            }
            assert forall|how: How, by: Seq<Named>, may: May, k: Known|
                #![trigger given(input, how, by, may), knows(*self.shown, k)]
                given(input, how, by, may) && knows(*self.shown, k) && how.each is None
                implies given(r.formal(), how, Seq::empty(), then(may, listing(k, field@))) by {
                assert forall|s: Setting, row: opentide_semantics::value::Record|
                    super::meaning::field_of(#[trigger] asked(s, k, row), field@) == named by {}
                lemma_listed(input, node, read, how, by, may, k, field@, named);
                lemma_given_dressed(r.formal(), node, how, Seq::empty(), then(may, listing(k, field@)));
            }
        }
        r
    }

    /// The limit behind the brackets: no page says whether it counts for each value or
    /// for the whole result.
    #[verus_spec(r =>
        ensures
            forall|how: How, may: May|
                #![trigger given(plan.formal(), how, Seq::empty(), may)]
                given(plan.formal(), how, Seq::empty(), may)
                    ==> given(r.formal(), how, Seq::empty(), then(may, keeping(rows as nat))),
    )]
    fn first_of_each(&self, plan: Plan, rows: u32, at: ByteSpan) -> Plan {
        proof_decl! { let ghost input = plan.formal(); }
        let why = unknown("foreach_limit");
        let all = Term::text("all");
        let value = Term::field(EACH, None);
        proof_decl! { let ghost (one, other) = (all.formal(), value.formal()); }
        let per = Term::open(&why, all, value);
        proof_decl! { let ghost by = per.formal(); }
        let keys = Keys::by(vec![per], MissingKey::Same);
        let order = Order(Vec::new());
        proof_decl! { let ghost (by_each, no_order) = (keys, order.formal()); }
        let kept = plan.keep(Limit::stated(rows), keys, order);
        proof_decl! { let ghost plain = kept.formal(); }
        let cut = kept.past(PastKeep::Cut);
        proof_decl! { let ghost passed = cut.formal(); }
        let tied = cut.ties(KeepTies::Pick);
        proof_decl! { let ghost node = tied.formal(); }
        let r = tied.at(self.s.place(at), self.s.via());
        proof! {
            let members = keep_members(input, rows, by);
            assert(each(by_each.of())->List_0 =~= seq![by]);
            assert(no_order->List_0 =~= Seq::empty());
            assert(members.take(5) =~= seq![("input"@, input), ("n"@, rows.formal()), ("per"@, each(by_each.of()))]
                + by_each.options() + seq![("order"@, no_order)]);
            assert(is_node(plain, "keep"@, members.take(5)));
            assert(members.take(6) =~= members.take(5) + seq![members[5]]);
            assert(is_node(passed, "keep"@, members.take(6)));
            assert(members =~= members.take(6) + seq![members[6]]);
            assert(is_node(node, "keep"@, members));
            assert(takes_each(by));
            assert forall|how: How, may: May| #![trigger given(input, how, Seq::empty(), may)]
                given(input, how, Seq::empty(), may)
                implies given(r.formal(), how, Seq::empty(), then(may, keeping(rows as nat))) by {
                lemma_picked(input, node, by, how, may, rows);
                lemma_given_dressed(r.formal(), node, how, Seq::empty(), then(may, keeping(rows as nat)));
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::super::tests::{having, module};

    const EACH: &str = r#"x | FOREACH dest_host [ src_host: @dest_host ]"#;

    #[test]
    fn a_foreach_runs_for_each_value_that_a_row_has() {
        let module = module(EACH);
        let groups = having(&module, "node", "group");
        assert_eq!(groups.len(), 1);
        assert_eq!(
            groups[0]["keys"],
            json!([["$each", groups[0]["keys"][0][1]]])
        );
        assert_eq!(groups[0]["keys"][0][1]["field"], "dest_host");
        assert_eq!(groups[0]["list_key"], "each");
        assert_eq!(groups[0]["missing_key"], "drop");
        let applies = having(&module, "node", "apply");
        assert_eq!(applies.len(), 1);
        assert_eq!(applies[0]["max"]["value"], 100_000);
        assert_eq!(applies[0]["past"], "cut");
        // Without a limit nothing has to tell the values apart.
        assert!(having(&applies[0]["plan"], "node", "map").is_empty());
    }

    /// The rows of the statement are marked with the value, over a field of the
    /// event that has the name of the mark.
    #[test]
    fn a_limit_behind_it_marks_each_row_with_its_value() {
        let module = module(&format!("{EACH} LIMIT 2"));
        let applies = having(&module, "node", "apply");
        let marks = having(&applies[0]["plan"], "node", "map");
        assert_eq!(marks.len(), 1);
        assert_eq!(marks[0]["set"][0][0], "$each");
        assert_eq!(marks[0]["set"][0][1]["param"], "v");
        let per: Vec<Value> = having(&module, "id", "exabeam:foreach_limit");
        assert_eq!(per.len(), 1);
        assert_eq!(per[0]["open"][0]["const"], "all");
        assert_eq!(per[0]["open"][1]["field"], "$each");
    }
}
