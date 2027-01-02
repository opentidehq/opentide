//! The three nodes that an `mv-apply` is lowered to whose pipeline makes its rows anew (#5243),
//! as a module reads them: [`passes_on`] of every plan that they say.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::json as formal;
use opentide_semantics::module as means_as;
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::types::Type;
use super::plan::passes_on;
use super::stands::texts_of;
use super::{hides, param_of};
use crate::cql::flow::maps::{lemma_drops, lemma_replaces};
use crate::form::{Term, Value as _};
use crate::made::nodes::{is_node, lemma_apply_says};
use crate::made::{Reads as _, each, each_pair, says_plan, says_term};
use crate::words::JoinKind;

verus! {

/// Whether these set the columns that hold what is passed on.
pub(in crate::kql) open spec fn holds_each(set: Seq<(String, Term)>, cols: Seq<(String, Type)>) -> bool {
    &&& set.len() == cols.len()
    &&& forall|c: int| 0 <= c < set.len() ==> (#[trigger] set[c]).0@ == hides(cols[c].0@)
    &&& forall|c: int, x: means_as::Term|
        0 <= c < set.len() && #[trigger] says_term(set[c].1.formal(), x) ==> x
            == means_as::Term::Held(cols[c].0@, None)
}

/// Whether these pass them on.
pub(in crate::kql) open spec fn sends_each(
    params: Seq<(String, Term)>,
    cols: Seq<(String, Type)>,
) -> bool {
    &&& params.len() == cols.len()
    &&& forall|c: int| 0 <= c < params.len() ==> (#[trigger] params[c]).0@ == param_of(cols[c].0@)
    &&& forall|c: int, x: means_as::Term|
        0 <= c < params.len() && #[trigger] says_term(params[c].1.formal(), x) ==> x
            == means_as::Term::Held(hides(cols[c].0@), None)
}

/// An `apply` that leaves no row without one is read as it is written.
proof fn lemma_apply_read(
    j: formal::Json,
    input: formal::Json,
    params: Seq<(String, Term)>,
    inner: formal::Json,
    p: means_as::Plan,
)
    requires
        is_node(
            j,
            "apply"@,
            seq![
                ("input"@, input),
                ("params"@, each_pair(params)),
                ("plan"@, inner),
                ("kind"@, JoinKind::Inner.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Apply { input: of, params: read, plan, left, max, .. } && !left
            && max is None && says_plan(input, *of) && says_plan(inner, *plan) && read.len()
            == params.len() && forall|k: int|
            0 <= k < read.len() ==> (#[trigger] read[k]).0 == params[k].0@ && says_term(
                params[k].1.formal(),
                read[k].1,
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("params");
    reveal_strlit("plan");
    reveal_strlit("kind");
    reveal_strlit("max");
    reveal_strlit("past");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "params"@.len() == 6 && "plan"@.len() == 4
        && "kind"@.len() == 4 && "max"@.len() == 3 && "past"@.len() == 4);
    assert("node"@[0] == 'n' && "plan"@[0] == 'p' && "kind"@[0] == 'k' && "past"@[1] == 'a'
        && "plan"@[1] == 'l');
    reveal_with_fuel(opentide_semantics::canonical::member, 6);
    let n = ("node"@, formal::Json::Str("apply"@));
    let i = ("input"@, input);
    let s = ("params"@, each_pair(params));
    let q = ("plan"@, inner);
    let d = ("kind"@, JoinKind::Inner.formal());
    let all = seq![n, i, s, q, d];
    assert(seq![n] + seq![i, s, q, d] =~= all);
    assert(all.drop_last() =~= seq![n, i, s, q]);
    assert(seq![n, i, s, q].drop_last() =~= seq![n, i, s]);
    assert(seq![n, i, s].drop_last() =~= seq![n, i]);
    assert(seq![n, i].drop_last() =~= seq![n]);
    assert(seq![n].drop_last() =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(opentide_semantics::canonical::get(j, "node"@) == Some(formal::Json::Str("apply"@)));
    lemma_apply_says(j, p);
    JoinKind::Inner.lemma_reads();
    let read = p->Apply_params;
    let written = each_pair(params)->List_0;
    assert(written.len() == params.len() && read.len() == params.len());
    assert forall|k: int| 0 <= k < read.len() implies (#[trigger] read[k]).0 == params[k].0@
        && says_term(params[k].1.formal(), read[k].1) by {
        assert(written[k] == formal::Json::List(
            seq![formal::Json::Str(params[k].0@), params[k].1.formal()],
        ));
    }
}

/// Every plan that the three nodes say passes the columns on.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_nodes_read(
    from: formal::Json,
    first: formal::Json,
    second: formal::Json,
    to: formal::Json,
    inner: formal::Json,
    cols: Seq<(String, Type)>,
    set: Seq<(String, Term)>,
    params: Seq<(String, Term)>,
    gone: Seq<String>,
    after: Seq<String>,
)
    requires
        is_node(
            first,
            "map"@,
            seq![("input"@, from), ("set"@, each_pair(set)), ("drop"@, each(gone))],
        ),
        is_node(
            second,
            "apply"@,
            seq![
                ("input"@, first),
                ("params"@, each_pair(params)),
                ("plan"@, inner),
                ("kind"@, JoinKind::Inner.formal()),
            ],
        ),
        is_node(
            to,
            "map"@,
            seq![("input"@, second), ("set"@, each_pair(Seq::empty())), ("drop"@, each(after))],
        ),
        holds_each(set, cols),
        sends_each(params, cols),
        after.len() == cols.len(),
        forall|c: int| 0 <= c < after.len() ==> (#[trigger] after[c])@ == hides(cols[c].0@),
    ensures
        forall|p: means_as::Plan| #[trigger]
            says_plan(to, p) ==> exists|a: means_as::Plan, b: means_as::Plan| #[trigger]
                passes_on(p, a, b, texts_of(cols), gone.map_values(|n: String| n@)) && says_plan(
                    from,
                    a,
                ) && says_plan(inner, b),
{
    let columns = texts_of(cols);
    let names = gone.map_values(|n: String| n@);
    assert forall|p: means_as::Plan| #[trigger] says_plan(to, p) implies exists|
        a: means_as::Plan,
        b: means_as::Plan,
    | #[trigger]
        passes_on(p, a, b, columns, names) && says_plan(from, a) && says_plan(inner, b) by {
        lemma_drops(to, second, after, p);
        assert(after.map_values(|n: String| n@) =~= columns.map_values(|c: Text| hides(c)));
        let run = *p->Map_input;
        lemma_apply_read(second, first, params, inner, run);
        let given = *run->Apply_input;
        assert(run->Apply_params =~= columns.map_values(
            |c: Text| (param_of(c), means_as::Term::Held(hides(c), None)),
        )) by {
            let sent = run->Apply_params;
            assert forall|k: int| 0 <= k < sent.len() implies #[trigger] sent[k] == (
                param_of(columns[k]),
                means_as::Term::Held(hides(columns[k]), None),
            ) by {
                assert(sent[k].0 == params[k].0@);
                assert(says_term(params[k].1.formal(), sent[k].1));
            }
        }
        lemma_replaces(first, from, set, gone, given);
        assert(given->Map_set =~= columns.map_values(
            |c: Text| (hides(c), means_as::Term::Held(c, None)),
        )) by {
            let made = given->Map_set;
            assert forall|k: int| 0 <= k < made.len() implies #[trigger] made[k] == (
                hides(columns[k]),
                means_as::Term::Held(columns[k], None),
            ) by {
                assert(made[k].0 == set[k].0@);
                assert(says_term(set[k].1.formal(), made[k].1));
            }
        }
        assert(passes_on(p, *given->Map_input, *run->Apply_plan, columns, names));
    }
}

} // verus!
