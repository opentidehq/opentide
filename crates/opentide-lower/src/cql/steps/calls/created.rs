//! `createEvents()` of strings that are written out, as the first stage of a search: the
//! plan of the search is replaced by the rows that the query writes, one `@rawstring`
//! each. Every other case is left to the code behind the entry.

use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Scope, Stop, Tuple, each as env_each, each_row as env_each_row, is_order,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::values_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table, term, terms, written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::unbacked;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_terms, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over, own, value_at};
use vstd::prelude::*;

use super::super::super::steps::written::{each_once, given, items_in, text_written};
use super::super::super::{Flow, Lowerer};
use crate::form::{Plan, Term};
use crate::placed;
use crate::session::Session;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::lemma_seen;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{array_of, seems};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::orders::lemma_is_order;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, Shape, alike, all_alike, arranged, behind, event_of, events, fit, flat, flows, in_turn,
    one_strings, sits, sound,
};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, column_of, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::create_events_means;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{items_given, rows_asked, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::staged;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_row, is_node, lemma_source_is_read, lemma_values_says};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_plan, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_all, has_plans, lemma_node, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_each, lemma_each_one};

verus! {

/// The column that the rows are written in.
spec fn raw() -> Text {
    "@rawstring"@
}

/// The row that holds one of the strings.
spec fn written_row(text: Text) -> Record {
    seq![(raw(), Value::Str(text))]
}

/// The rows of the strings, in the order they are written.
spec fn written_rows(texts: Seq<Text>) -> Seq<Tuple> {
    Seq::new(texts.len(), |i: int| Tuple { row: written_row(texts[i]), behind: Set::empty() })
}

/// Whether the terms of the rows are the strings.
spec fn cells(rows: Seq<Vec<Term>>, texts: Seq<Text>) -> bool {
    &&& rows.len() == texts.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> (#[trigger] rows[i])@.len() == 1 && forall|x: means::Term|
         #[trigger]
            says_term(rows[i]@[0].formal(), x) ==> x == means::Term::Const(Value::Str(texts[i]))
}

/// A row of one term that is a string has that string for its value.
proof fn lemma_one_value(w: World, read: Seq<means::Term>, at: Scope, text: Text)
    requires
        read == seq![means::Term::Const(Value::Str(text))],
    ensures
        terms(w, read, at) == Ok::<Seq<Value>, Stop>(seq![Value::Str(text)]),
{
    reveal(term);
    lemma_terms(w, read, at);
    let cell = |i: int|
        if 0 <= i < read.len() {
            term(w, read[i], at.part(i as nat))
        } else {
            Ok(Value::Missing)
        };
    lemma_each(read.len(), cell);
    assert(cell(0) == Ok::<Value, Stop>(Value::Str(text)));
    each_same(read.len(), nth_term(w, read, at), cell);
    let got = terms(w, read, at)->Ok_0;
    assert(got =~= seq![Value::Str(text)]);
}

/// Rows of one such term each are written as the rows of the strings.
proof fn lemma_written(w: World, read: Seq<Seq<means::Term>>, at: Scope, texts: Seq<Text>)
    requires
        read.len() == texts.len(),
        forall|r: int|
            0 <= r < read.len() ==> #[trigger] read[r] == seq![
                means::Term::Const(Value::Str(texts[r])),
            ],
    ensures
        written(w, seq![raw()], read, at) == Ok::<Seq<Tuple>, Stop>(written_rows(texts)),
{
    broadcast use each_row_same;

    reveal(written);
    let columns = seq![raw()];
    let tuples = written_rows(texts);
    let f = |i: int|
        if 0 <= i < read.len() {
            match terms(w, read[i], at.part(i as nat)) {
                Err(stop) => Err(stop),
                Ok(values) => Ok(
                    unbacked(
                        seq![
                            over(
                                Seq::empty(),
                                Seq::new(columns.len(), |c: int| (columns[c], values[c])),
                            ),
                        ],
                    ),
                ),
            }
        } else {
            Ok(Seq::empty())
        };
    assert forall|r: int| 0 <= r < read.len() implies #[trigger] f(r) == Ok::<Seq<Tuple>, Stop>(
        seq![tuples[r]],
    ) by {
        let values = seq![Value::Str(texts[r])];
        lemma_one_value(w, read[r], at.part(r as nat), texts[r]);
        let one_row = Seq::new(columns.len(), |c: int| (columns[c], values[c]));
        assert(one_row =~= written_row(texts[r]));
        assert(over(Seq::empty(), written_row(texts[r])) =~= written_row(texts[r])) by {
            reveal_with_fuel(over, 2);
            assert(written_row(texts[r]).drop_last() =~= Seq::empty());
        }
        assert(unbacked(seq![written_row(texts[r])]) =~= seq![tuples[r]]);
    }
    lemma_each_one(read.len(), f, tuples);
    assert(tuples.take(read.len() as int) =~= tuples);
    assert(written(w, columns, read, at) == env_each_row(read.len(), f));
}

/// Whether a value is the node of these rows.
spec fn values_node(j: formal::Json, columns: Seq<String>, rows: Seq<Vec<Term>>) -> bool {
    is_node(j, "values"@, seq![("columns"@, each(columns)), ("rows"@, each_row(rows))])
}

/// What such a node is read as.
proof fn lemma_values_read(
    j: formal::Json,
    p: means::Plan,
    columns: Seq<String>,
    rows: Seq<Vec<Term>>,
    texts: Seq<Text>,
)
    requires
        says_plan(j, p),
        values_node(j, columns, rows),
        columns.len() == 1,
        columns[0]@ == raw(),
        cells(rows, texts),
    ensures
        p matches means::Plan::Values { columns: names, rows: read } && names == seq![raw()]
            && read.len() == texts.len() && forall|r: int|
            0 <= r < read.len() ==> #[trigger] read[r] == seq![
                means::Term::Const(Value::Str(texts[r])),
            ],
{
    reveal_strlit("node");
    reveal_strlit("columns");
    reveal_strlit("rows");
    reveal_strlit("values");
    let of = seq![("columns"@, each(columns)), ("rows"@, each_row(rows))];
    assert("node"@.len() == 4 && "columns"@.len() == 7 && "rows"@.len() == 4);
    assert("node"@[0] == 'n' && "rows"@[0] == 'r');
    lemma_node(j, "values"@, of);
    assert(of[0].0 == "columns"@ && of[1].0 == "rows"@);
    assert(get(j, of[0].0) == Some(of[0].1));
    assert(get(j, of[1].0) == Some(of[1].1));
    lemma_values_says(j, p);
    let all = each_row(rows)->List_0;
    let names = p->Values_columns;
    let read = p->Values_rows;
    assert(names =~= seq![raw()]) by {
        assert(form::names(each(columns)) == Some(names));
        assert(each(columns)->List_0[0] == formal::Json::Str(columns[0]@));
    }
    assert forall|r: int| 0 <= r < read.len() implies #[trigger] read[r] == seq![
        means::Term::Const(Value::Str(texts[r])),
    ] by {
        assert(all[r] == each(rows[r]@));
        assert(terms_say(all[r], read[r]));
        assert(rows[r]@.len() == 1);
        assert(each(rows[r]@)->List_0[0] == rows[r]@[0].formal());
        assert(says_term(rows[r]@[0].formal(), read[r][0]));
        assert(read[r] =~= seq![means::Term::Const(Value::Str(texts[r]))]);
    }
}

/// What the node of the rows gives: the strings, one a row.
proof fn lemma_written_table(
    w: World,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    columns: Seq<String>,
    rows: Seq<Vec<Term>>,
    texts: Seq<Text>,
)
    requires
        says_plan(j, p),
        values_node(j, columns, rows),
        columns.len() == 1,
        columns[0]@ == raw(),
        cells(rows, texts),
    ensures
        table(w, p, at) == Ok::<Seq<Tuple>, Stop>(written_rows(texts)),
{
    lemma_values_read(j, p, columns, rows, texts);
    values_is(w, p, at);
    lemma_written(w, p->Values_rows, at.part(9), texts);
}

/// A column of a written row holds its string, and no other column holds anything.
proof fn lemma_written_cell(text: Text, c: Text)
    ensures
        value_at(written_row(text), c) == if c == raw() {
            Value::Str(text)
        } else {
            Value::Missing
        },
{
    let row = written_row(text);
    reveal_with_fuel(opentide_semantics::value::place, 2);
    assert(row.drop_last() =~= Seq::empty());
}

/// The layout of the flow of such rows.
spec fn plain_layout(cols: Layout) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& cols.made == Set::<Text>::empty()
    &&& cols.numbers == Set::<Text>::empty()
    &&& cols.lists == Set::<Text>::empty()
}

/// The event that such a row is: the string as `@rawstring`, and nothing else.
spec fn made_event(text: Text) -> Event {
    |name: Text|
        if name == raw() {
            Value::Str(text)
        } else {
            Value::Missing
        }
}

/// A written row is sound, and is that event in every field.
proof fn lemma_written_event(g: Ground, query: Text, cols: Layout, text: Text)
    requires
        plain_layout(cols),
    ensures
        sound(g, query, cols, written_row(text)),
        alike(made_event(text), event_of(g, query, cols, written_row(text))),
{
    let row = written_row(text);
    reveal_strlit("@rawstring");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert(raw().len() == 10 && "$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3);
    assert(raw()[0] == '@');
    lemma_written_cell(text, "$time"@);
    lemma_written_cell(text, "$arrived"@);
    lemma_written_cell(text, "$id"@);
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(row, c)) && one_string(
        value_at(row, c),
    ) by {
        lemma_written_cell(text, c);
    }
    assert(one_strings(cols, row));
    assert(seems(cols, row));
    lemma_seen(g, query, cols, row);
    assert(column_of(raw()) =~= raw());
    assert forall|name: Text| name.len() > 0 implies #[trigger] made_event(text)(name) == event_of(
        g,
        query,
        cols,
        row,
    )(name) by {
        lemma_columns_apart(name, raw());
        lemma_written_cell(text, column_of(name));
        assert(array_of(cols, name) is None);
        reveal_strlit("@timestamp");
        reveal_strlit("@ingesttimestamp");
        reveal_strlit("@id");
        assert("@timestamp"@[1] != raw()[1]);
        assert("@ingesttimestamp"@.len() != raw().len() && "@id"@.len() != raw().len());
    }
}

/// A flow whose plan can be read may have given some events.
pub(super) proof fn lemma_some_events(
    w: World,
    at: Scope,
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
)
    requires
        flows(j, names, s, may),
        exists|p: means::Plan| #[trigger] says_plan(j, p),
        has_plans(w, names),
    ensures
        exists|before: Events| #[trigger] may(ground(w), before),
{
    let p = choose|p: means::Plan| #[trigger] says_plan(j, p);
    reveal(table_of);
    let rows = table(w, p, at)->Ok_0;
    assert(sits(ground(w), s, may, rows));
    let order = choose|order: Seq<int>| #[trigger] in_turn(ground(w), s.by, rows, order);
    assert(may(ground(w), arranged(events(ground(w), s, rows), order)));
}

/// The stage of the meaning, of some strings.
spec fn created_stage(texts: Seq<Text>) -> Stage {
    |g: Ground, before: Events, after: Events|
        rows::create_events(rows_asked(g), before, texts, after)
}

/// The node of the rows is a flow of the events that the meaning's stage makes.
proof fn lemma_created_flows(
    j: formal::Json,
    old_j: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    was: May,
    columns: Seq<String>,
    rows: Seq<Vec<Term>>,
    texts: Seq<Text>,
)
    requires
        flows(old_j, names, s, was),
        exists|p: means::Plan| #[trigger] says_plan(old_j, p),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> exists|node: formal::Json|
                says_plan(node, p) && #[trigger] values_node(node, columns, rows),
        columns.len() == 1,
        columns[0]@ == raw(),
        cells(rows, texts),
        plain_layout(t.cols),
        forall|g: Ground, a: Record, b: Record| #[trigger] (t.by)(g, a, b),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
    ensures
        flows(j, names, t, behind(was, created_stage(texts))),
{
    let may = behind(was, created_stage(texts));
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(given) && sits(ground(w), t, may, given)) by {
        let node = choose|node: formal::Json|
            says_plan(node, p) && #[trigger] values_node(node, columns, rows);
        lemma_written_table(w, node, p, at, columns, rows, texts);
        let g = ground(w);
        let given = written_rows(texts);
        assert forall|i: int| 0 <= i < given.len() implies fit(g, t, (#[trigger] given[i]).row) by {
            lemma_written_event(g, t.query, t.cols, texts[i]);
        }
        let same = Seq::new(given.len(), |i: int| i);
        assert forall|x: int| #[trigger] same.contains(x) <==> 0 <= x < given.len() by {
            if 0 <= x < given.len() {
                assert(same[x] == x);
            }
        }
        lemma_is_order(same, given.len());
        assert(in_turn(g, t.by, given, same)) by {
            assert forall|i: int, k: int| 0 <= i < k < same.len() implies (t.by)(
                g,
                given[#[trigger] same[i]].row,
                given[#[trigger] same[k]].row,
            ) by {}
        }
        lemma_some_events(w, at, old_j, names, s, was);
        let before = choose|before: Events| #[trigger] was(g, before);
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, given, order) implies may(
            g,
            arranged(events(g, t, given), order),
        ) by {
            let after = arranged(events(g, t, given), order);
            let made = Seq::new(texts.len(), |i: int| made_event(texts[order[i]]));
            assert forall|i: int| 0 <= i < texts.len() implies rows::created(
                #[trigger] made[i],
                texts[order[i]],
            ) by {
                reveal_strlit("@rawstring");
            }
            assert(created_stage(texts)(g, before, made)) by {
                assert(rows::create_events(rows_asked(g), before, texts, made)) by {
                    assert(is_order(order, texts.len()));
                }
            }
            assert(all_alike(made, after)) by {
                assert forall|i: int| 0 <= i < made.len() implies alike(
                    #[trigger] made[i],
                    #[trigger] after[i],
                ) by {
                    assert(0 <= order[i] < texts.len());
                    lemma_written_event(g, t.query, t.cols, texts[order[i]]);
                }
            }
        }
    }
}

} // verus!

/// Whether a plan is a source as it is written, so that it can be read.
#[verus_spec(r =>
    ensures
        r ==> exists|p: means::Plan| #[trigger] says_plan(plan.formal(), p),
)]
pub(super) fn is_source(plan: &Plan) -> bool {
    let Is::Object(members) = &plan.draft().kind else {
        return false;
    };
    if members.len() != 2 || members[0].0.as_str() != "node" || members[1].0.as_str() != "name" {
        return false;
    }
    let (Is::Str(node), Is::Str(name)) = (&members[0].1.kind, &members[1].1.kind) else {
        return false;
    };
    if node.as_str() != "source" || name.as_str().unicode_len() == 0 {
        return false;
    }
    proof! {
        reveal_with_fuel(opentide_mir::json, 2);
        let j = plan.formal();
        let all = seq![("node"@, formal::Json::Str("source"@)), ("name"@, formal::Json::Str(name@))];
        assert(j->Object_0 =~= all);
        let of = seq![("name"@, formal::Json::Str(name@))];
        assert(seq![("node"@, formal::Json::Str("source"@))] + of =~= all);
        assert(is_node(j, "source"@, of));
        let p = lemma_source_is_read(j, name@);
    }
    true
}

/// The strings of a `createEvents()` that is written out, each as the term of a row.
#[verus_spec(r =>
    ensures
        r matches Some(made) ==> ({
            let items = items_given(args_of(*call), "rawstring"@);
            &&& forall|i: int| 0 <= i < items.len() ==> spelled(#[trigger] items[i]) is Some
            &&& cells(made@, Seq::new(items.len(), |i: int| spelled(items[i])->0))
        }),
)]
fn written_strings(s: &Session<'_>, call: &Call) -> Option<Vec<Vec<Term>>> {
    let parameters = ["rawstring"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    let arg = given(call, "rawstring")?;
    proof! {
        let args = args_of(*call);
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["rawstring"@]);
        assert(args.len() == 1) by {
            if args.len() >= 2 {
                assert(seq!["rawstring"@].contains(args[0].0));
                assert(seq!["rawstring"@].contains(args[1].0));
                assert(args[0].0 == args[1].0);
            }
        }
        assert(args.drop_last() =~= Seq::empty());
        assert(args[0].0 == "rawstring"@) by {
            assert(seq!["rawstring"@].contains(args[0].0));
        }
        reveal_with_fuel(items_given, 2);
        assert(items_given(args, "rawstring"@) =~= items_of(*arg));
    }
    let Some(items) = items_in(arg) else {
        let text = text_written(arg)?;
        let row = vec![placed::term(s, Term::text(text.as_str()), arg.at)];
        return Some(vec![row]);
    };
    let mut made: Vec<Vec<Term>> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            made@.len() == i,
            forall|k: int| 0 <= k < i ==> spelled(#[trigger] items@[k]) is Some,
            forall|k: int|
                0 <= k < i ==> (#[trigger] made@[k])@.len() == 1 && forall|x: means::Term|
                    #[trigger] says_term(made@[k]@[0].formal(), x) ==> x == means::Term::Const(
                        Value::Str(spelled(items@[k])->0),
                    ),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let text = text_written(&items[i])?;
        let row = vec![placed::term(s, Term::text(text.as_str()), items[i].at)];
        made.push(row);
        i += 1;
    }
    Some(made)
}

#[verus_verify]
impl Lowerer<'_> {
    /// `createEvents()` where it is proved; else nothing is changed.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow)),
            r ==> exists|s: Stage|
                create_events_means(*call, s)
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::needless_pass_by_ref_mut,
            reason = "the contract speaks of `self` before and after"
        )
    )]
    pub(in crate::cql) fn create_written(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        if !flow.cols.made.is_empty()
            || !flow.cols.numbers.is_empty()
            || !flow.cols.lists.is_empty()
            || !flow.cols.present.is_empty()
            || !flow.cols.no_order()
            || flow.cols.changed
            || !is_source(&flow.plan)
        {
            return false;
        }
        let Some(made) = written_strings(&self.s, call) else {
            return false;
        };
        if made.is_empty() {
            return false;
        }
        proof_decl! {
            let ghost names = self.plans();
            let ghost query = self.query@;
            let ghost (was, start) = (flow.may(), *flow);
            let ghost s = start.shape(query);
            let ghost old_j = start.plan.formal();
            let ghost items = items_given(args_of(*call), "rawstring"@);
            let ghost texts = Seq::new(items.len(), |i: int| spelled(items[i])->0);
            let ghost rows_of = made@;
        }
        let columns = vec!["@rawstring".to_owned()];
        proof_decl! { let ghost named = columns@; }
        let node = Plan::values(columns, made);
        proof_decl! { let ghost values = node.formal(); }
        flow.plan = placed::plan(&self.s, node, at);
        proof! {
            let after = flow.cols.layout();
            let t = flow.shape(query);
            let stage = created_stage(texts);
            assert(after.elements == Map::<Text, Text>::empty());
            assert(after.made =~= Set::<Text>::empty());
            assert(after.numbers =~= Set::<Text>::empty());
            assert(after.lists =~= Set::<Text>::empty());
            assert(t.by =~= super::super::super::flow::sort_nodes::any_order());
            assert forall|p: means::Plan| #[trigger] says_plan(flow.plan.formal(), p) implies exists|node: formal::Json|
                says_plan(node, p) && #[trigger] values_node(node, named, rows_of) by {
                assert(says_plan(values, p) && values_node(values, named, rows_of));
            }
            lemma_created_flows(flow.plan.formal(), old_j, names, s, t, was, named, rows_of, texts);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(create_events_means(*call, stage)) by {
                assert(stage =~= (|g: Ground, before: Events, after: Events|
                    rows::create_events(
                        rows_asked(g),
                        before,
                        Seq::new(items.len(), |i: int| spelled(items[i])->0),
                        after,
                    )));
            }
        }
        true
    }
}
