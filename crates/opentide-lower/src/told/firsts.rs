//! What a `keep` of the first rows is read as: the first of all the rows in an order that its
//! node writes, with no key that parts them (#5243).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::json as formal;
use opentide_semantics::module as means;
use opentide_semantics::words::{KeepTies, PastKeep};
use vstd::prelude::*;

use super::plans::lemma_node;
use crate::form::{Order, Value as _};
use crate::made::nodes::{
    is_node, lemma_count, lemma_keep_says, lemma_order, order_key, says_order_key,
};
use crate::made::says_plan;

verus! {

/// A `keep` of so many rows in an order is read as that.
pub proof fn lemma_firsts_node(
    j: formal::Json,
    input: formal::Json,
    n: u32,
    order: Order,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input: q, n: count, per, order: said, ties, past }
            && says_plan(input, *q) && count == means::Choice::Set(n as nat) && per.terms.len() == 0
            && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ) && (said matches means::Choice::Set(keys) && keys.len() == order.0@.len() && forall|
            i: int,
        |
            0 <= i < keys.len() ==> says_order_key(order_key(order.0@[i]), #[trigger] keys[i])),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("past");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    let members = seq![
        ("input"@, input),
        ("n"@, n.formal()),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(j, "keep"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "n"@ && members[2].0 == "per"@
        && members[3].0 == "order"@);
    lemma_keep_says(j, p);
    if let means::Plan::Keep { n: count, order: said, .. } = p {
        lemma_count(n, count);
        lemma_order(order, said);
    }
}

} // verus!
