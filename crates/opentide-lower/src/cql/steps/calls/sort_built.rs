//! The subquery that `array:sort()` of texts reads its elements in order with, built so
//! that its plan is read as
//! [`lemma_sorted_term`](super::super::super::flow::arrays::sort_elements::lemma_sorted_term)
//! asks for ([`sorted_plan`]).
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Constant, Keys, Order, Plan, Term, list, text};
use crate::placed;
use crate::words::{Dir, DropKeep, Maps, OnEmpty, Place};

#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, listed};
#[cfg(verus_keep_ghost)]
use crate::made::{put_in, says_plan};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::lemma_group_node;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_row, each_two, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::member;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::sort_shape::{
    lemma_sort_expand_node, lemma_sort_list_aggregate, lemma_sort_row_node, sorted_plan,
};

verus! {

/// The column of the one row that holds every element in order.
pub(in crate::cql) const SORTED: &str = "$sorted";

/// The column of one element.
pub(in crate::cql) const EACH: &str = "$each";

/// The term is the one column of a plan of one ordered list, which is passed the list.
pub(in crate::cql) open spec fn sorts_texts(
    plan: formal::Json,
    order: formal::Json,
    values: formal::Json,
    r: formal::Json,
) -> bool {
    &&& put_in(
        formal::Json::Object(
            seq![("scalar"@, plan), ("column"@, formal::Json::Str("$sorted"@))],
        ),
        "params"@,
        formal::Json::List(
            seq![formal::Json::List(seq![formal::Json::Str("list"@), values])],
        ),
        r,
    )
    &&& forall|p: means::Plan| #[trigger]
        says_plan(plan, p) ==> sorted_plan(p, "$each"@, "list"@, order)
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// The elements of a list in the order of their texts, without regard to case.
    #[verus_spec(r =>
        ensures
            exists|plan: formal::Json, order: formal::Json| #[trigger]
                sorts_texts(plan, order, values.formal(), r.formal()),
    )]
    pub(in crate::cql) fn sorted_texts(&mut self, values: Term, order: Dir, at: ByteSpan) -> Term {
        let string = placed::term(&self.s, Term::field(EACH, None), at);
        let string = Term::call("cast", vec![string]).with("to", "string");
        let string = placed::term(&self.s, string, at);
        let lower = Term::call("lower", vec![string]).with("case", self.folds());
        let lower = placed::term(&self.s, lower, at);
        let by = Order(vec![(lower, order.into(), Place::Last.into())]);
        proof_decl! { let ghost ordered = by.formal(); }
        let param = placed::term(&self.s, Term::param("list"), at);
        let one = placed::term(&self.s, Term::constant(Constant::Int(1)), at);
        proof_decl! { let ghost (params_of, ones) = (param.formal(), one.formal()); }
        let columns = vec!["$one".to_owned()];
        let row = vec![one];
        let rows = vec![row];
        proof_decl! { let ghost (named, given) = (columns@, rows@); }
        let rows = Plan::values(columns, rows);
        proof_decl! { let ghost constants = rows.formal(); }
        let rows = placed::plan(&self.s, rows, at);
        proof_decl! { let ghost values_placed = rows.formal(); }
        let set = vec![(EACH.to_owned(), param)];
        proof_decl! { let ghost set_of = set@; }
        let rows = rows.map(set);
        proof_decl! { let ghost mapped = rows.formal(); }
        let rows = placed::plan(&self.s, rows, at);
        proof_decl! { let ghost mapped_placed = rows.formal(); }
        let pair = vec![(EACH.to_owned(), EACH.to_owned())];
        proof_decl! { let ghost columns_of = pair@; }
        let rows = rows.expand(pair, DropKeep::Drop, DropKeep::Drop, Maps::One);
        proof_decl! { let ghost expanded = rows.formal(); }
        let rows = placed::plan(&self.s, rows, at);
        proof_decl! { let ghost expanded_placed = rows.formal(); }
        let of = placed::term(&self.s, Term::field(EACH, None), at);
        proof_decl! { let ghost of_formal = of.formal(); }
        let all = Aggregate::new(SORTED, Agg::List(of));
        proof_decl! { let ghost bare = all.formal(); }
        let all = all.with("order", by);
        proof_decl! { let ghost with_order = all.formal(); }
        let all = all.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost aggregate = all.formal(); }
        let aggs = vec![all];
        proof_decl! { let ghost listed_aggs = aggs@; }
        let rows = rows.group(Keys::None, aggs, OnEmpty::Row);
        proof_decl! { let ghost grouped = rows.formal(); }
        let rows = placed::plan(&self.s, rows, at);
        proof_decl! { let ghost plan = rows.formal(); }
        let list_name = text("list");
        proof_decl! { let ghost values_formal = values.formal(); }
        let values = values.json();
        let two = vec![list_name, values];
        proof_decl! { let ghost both = two@; }
        let pair = list(two);
        let one_pair = vec![pair];
        proof_decl! { let ghost pairs = one_pair@; }
        let params = list(one_pair);
        proof! {
            assert(listed(both)->List_0 =~= seq![formal::Json::Str("list"@), values_formal]);
            assert(listed(pairs)->List_0 =~= seq![listed(both)]);
            assert(json(params) =~= formal::Json::List(
                seq![formal::Json::List(seq![formal::Json::Str("list"@), values_formal])],
            ));
        }
        let r = Term::scalar(rows, SORTED).with("params", params);
        proof! {
            letters!["node" "map" "values" "expand" "group" "input" "set" "columns" "rows" "keys" "aggs"
                "on_empty" "missing" "empty" "maps" "name" "agg" "of" "order" "where" "elements" "max"
                "estimate" "at" "via" "written" "list" "drop" "row" "params"];
            let drops = DropKeep::Drop.formal();
            let on = OnEmpty::Row.formal();
            assert forall|p: means::Plan| #[trigger] says_plan(plan, p) implies sorted_plan(
                p,
                "$each"@,
                "list"@,
                ordered,
            ) by {
                assert(says_plan(grouped, p));
                lemma_word(OnEmpty::Row, on);
                lemma_word(DropKeep::Drop, drops);
                assert(each(listed_aggs)->List_0 =~= seq![aggregate]);
                let none = Seq::<(String, Term)>::empty();
                assert(each_pair(none)->List_0 =~= Seq::<formal::Json>::empty());
                assert(seq![("input"@, expanded_placed), ("keys"@, each_pair(none))]
                    + Keys::<(String, Term)>::None.options() + seq![("aggs"@, each(listed_aggs))]
                    + seq![("on_empty"@, on)] =~= seq![
                    ("input"@, expanded_placed),
                    ("keys"@, formal::Json::List(Seq::empty())),
                    ("aggs"@, formal::Json::List(seq![aggregate])),
                    ("on_empty"@, on),
                ]);
                lemma_group_node(grouped, expanded_placed, seq![aggregate], on, p);
                if let means::Plan::Group { input, aggs: of_aggs, .. } = p {
                    assert(says_aggregate(seq![aggregate][0], of_aggs[0]));
                    let members = seq![
                        ("name"@, formal::Json::Str("$sorted"@)),
                        ("agg"@, formal::Json::Str("list"@)),
                        ("of"@, of_formal),
                    ];
                    assert(bare->Object_0 =~= members);
                    assert(members[0].0 == "name"@ && members[1].0 == "agg"@ && members[2].0
                        == "of"@);
                    lemma_there(members, 1);
                    lemma_there(members, 2);
                    lemma_absent(members);
                    assert(get(bare, "agg"@) == member(members, "agg"@));
                    assert(get(bare, "of"@) == member(members, "of"@));
                    assert(get(bare, "where"@) == member(members, "where"@));
                    assert(get(bare, "elements"@) == member(members, "elements"@));
                    assert(get(bare, "max"@) == member(members, "max"@));
                    assert(get(bare, "estimate"@) == member(members, "estimate"@));
                    assert(get(aggregate, "agg"@) == get(bare, "agg"@));
                    assert(get(aggregate, "of"@) == get(bare, "of"@));
                    assert(get(aggregate, "order"@) == Some(ordered));
                    lemma_sort_list_aggregate(aggregate, of_formal, ordered, of_aggs[0]);
                    assert(says_plan(expanded, *input));
                    assert(each_two(columns_of)->List_0 =~= seq![
                        formal::Json::List(
                            seq![formal::Json::Str("$each"@), formal::Json::Str("$each"@)],
                        ),
                    ]);
                    lemma_sort_expand_node(
                        expanded,
                        mapped_placed,
                        "$each"@,
                        drops,
                        Maps::One.formal(),
                        *input,
                    );
                    if let means::Plan::Expand { input: below, .. } = *input {
                        assert(says_plan(mapped, *below));
                        assert(each_pair(set_of)->List_0 =~= seq![
                            formal::Json::List(seq![formal::Json::Str("$each"@), params_of]),
                        ]);
                        assert(each(named)->List_0 =~= seq![formal::Json::Str("$one"@)]);
                        assert(given.len() == 1 && given[0]@.len() == 1);
                        assert(each(given[0]@)->List_0 =~= seq![ones]);
                        assert(each_row(given)->List_0 =~= seq![
                            formal::Json::List(seq![ones]),
                        ]);
                        lemma_sort_row_node(
                            mapped,
                            values_placed,
                            constants,
                            formal::Json::Str("$one"@),
                            ones,
                            "$each"@,
                            params_of,
                            "list"@,
                            *below,
                        );
                    }
                }
            }
            assert(sorts_texts(plan, ordered, values_formal, r.formal()));
        }
        r
    }
}
