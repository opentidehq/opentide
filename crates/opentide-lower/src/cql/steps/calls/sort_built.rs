//! The subquery that `array:sort()` of texts reads its elements in order with, built so
//! that its plan is read as
//! [`lemma_sorted_term`](super::super::super::flow::arrays::sort_elements::lemma_sorted_term)
//! asks for ([`sorted_plan`]).
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::form::{Agg, Aggregate, Choice, Constant, Keys, Order, Plan, Term};
use crate::placed;
use crate::words::{Dir, DropKeep, Maps, OnEmpty, Place};

#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::sort_worth::lemma_each_gives;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::lemma_group_node;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_terms::{
    either_json, folded, lemma_cast_worth, lemma_lower_worth,
};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::text_of;
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::made::Reads;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_row, each_two, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::member;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, holds, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};

#[cfg(verus_keep_ghost)]
use super::super::super::flow::arrays::sort_shape::{
    lemma_sort_expand_node, lemma_sort_list_aggregate, lemma_sort_row_node, sorted_plan,
};

verus! {

/// The column of the one row that holds every element in order.
pub(in crate::cql) const SORTED: &str = "$sorted";

/// The column of one element.
pub(in crate::cql) const EACH: &str = "$each";

/// The order of a sort of texts: by one key, which is a text without regard to case, with
/// the rows without one last.
pub(in crate::cql) open spec fn by_texts(by: Order, dir: Dir) -> bool {
    &&& by.0@.len() == 1
    &&& by.0@[0].1.formal() == dir.formal() && by.0@[0].2.formal() == Place::Last.formal()
    &&& forall|w: World, here: Scope| #[trigger] keyed_at(w, by.0@[0].0, here)
}

/// A value that is one thing with a text: what a text, a number or a boolean is.
pub(in crate::cql) open spec fn texted(v: Value) -> bool {
    &&& !(v is List) && !(v is Map) && !(v is Missing)
    &&& as_text(v) is Some
}

/// Where an element has a text, the key's term gives that without regard to case.
pub(in crate::cql) open spec fn keyed_at(w: World, key: Term, here: Scope) -> bool {
    holds(here.row, "$each"@) && texted(value_at(here.row, "$each"@)) ==> worth(
        w,
        key,
        here,
        folded(w.env, "cql:sort_case"@, Value::Str(text_of(value_at(here.row, "$each"@)))),
    )
}

/// The term is the one column of a plan of one ordered list, which is passed the list.
pub(in crate::cql) open spec fn sorts_texts(
    plan: formal::Json,
    order: formal::Json,
    values: formal::Json,
    r: formal::Json,
) -> bool {
    &&& forall|x: means::Term| #[trigger]
        says_term(r, x) ==> (x matches means::Term::Scalar(p, c, passed) && {
            &&& says_plan(plan, *p) && c == "$sorted"@
            &&& passed.len() == 1 && passed[0].0 == "list"@ && says_term(values, passed[0].1)
        })
    &&& forall|p: means::Plan| #[trigger]
        says_plan(plan, p) ==> sorted_plan(p, "$each"@, "list"@, order)
}

} // verus!
#[verus_verify]
impl Lowerer<'_> {
    /// The elements of a list in the order of their texts, without regard to case.
    #[verus_spec(r =>
        ensures
            exists|plan: formal::Json, by: Order| #[trigger]
                sorts_texts(plan, by.formal(), values.formal(), r.formal()) && by_texts(by, order),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of its lines are its proof")
    )]
    pub(in crate::cql) fn sorted_texts(&self, values: Term, order: Dir, at: ByteSpan) -> Term {
        let each_of = placed::term(&self.s, Term::field(EACH, None), at);
        proof_decl! { let ghost element = each_of; }
        let operand = vec![each_of];
        proof_decl! { let ghost cast_args = operand@; }
        let cast_call = Term::call("cast", operand);
        proof_decl! { let ghost casting = cast_call; }
        let cast_made = cast_call.with("to", "string");
        proof_decl! { let ghost cast_done = cast_made; }
        let string = placed::term(&self.s, cast_made, at);
        proof_decl! { let ghost text_of_element = string; }
        let text_in = vec![string];
        proof_decl! { let ghost lower_args = text_in@; }
        let lower_call = Term::call("lower", text_in);
        proof_decl! { let ghost lowering = lower_call; }
        let folds = self.folds();
        proof_decl! { let ghost case = folds.formal(); }
        let lower_made = lower_call.with("case", folds);
        proof_decl! { let ghost lower_done = lower_made; }
        let lower = placed::term(&self.s, lower_made, at);
        proof_decl! { let ghost key = lower; }
        let by = Order(vec![(lower, Choice::of(order), Choice::of(Place::Last))]);
        proof_decl! { let ghost by_of = by; }
        proof! {
            letters!["field" "cast" "call" "args" "to" "string" "lower" "case" "open" "id" "reason" "simple" "ascii"];
            let why = choose|why: Unknown| why.name() == "cql:sort_case"@ && #[trigger] either_json(
                why,
                formal::Json::Str("simple"@),
                formal::Json::Str("ascii"@),
            ) == case;
            Kind::Str.lemma_reads();
            assert(cast_args =~= seq![element]);
            assert(lower_args =~= seq![text_of_element]);
            assert forall|w: World, here: Scope| #[trigger] keyed_at(w, key, here) by {
                if holds(here.row, "$each"@) && texted(value_at(here.row, "$each"@)) {
                    let v = value_at(here.row, "$each"@);
                    let t = Value::Str(text_of(v));
                    assert forall|x: means::Term| #[trigger] says_term(element.formal(), x)
                        implies gives(w, x, here, v) by {
                        lemma_each_gives(w, x, here, "$each"@);
                    }
                    assert(worth(w, element, here, v));
                    lemma_cast_worth(w, casting, cast_done, Kind::Str, element, here, v);
                    assert(cast(v, Kind::Str, None, Fraction::Cut) == t) by {
                        reveal(cast);
                        reveal_with_fuel(one, 2);
                    }
                    assert(worth(w, text_of_element, here, t));
                    lemma_lower_worth(w, lowering, lower_done, why, case, text_of_element, here, t);
                }
            }
        }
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
        proof_decl! { let ghost values_formal = values.formal(); }
        let passed = vec![("list".to_owned(), values)];
        let r = Term::scalar_with(rows, SORTED, passed);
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
                    lemma_there(members, 0);
                    assert(get(bare, "name"@) == member(members, "name"@));
                    assert(get(bare, "empty"@) == member(members, "empty"@));
                    assert(get(aggregate, "name"@) == get(bare, "name"@));
                    assert(get(aggregate, "empty"@) == get(bare, "empty"@));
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
            assert(by_texts(by_of, order));
        }
        r
    }
}
