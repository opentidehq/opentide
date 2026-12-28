//! What the node of a `sample` is written to say, and how the definition reads it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::get;
use opentide_semantics::json as formal;
use opentide_semantics::module as means;
use opentide_semantics::words::Word as _;
use opentide_semantics::words::{ListKey, MissingKey, PickKind, StepTies};
use vstd::prelude::*;

use crate::made::nodes::{is_node, lemma_sequence_says, steps_say};
use crate::made::{Reads as _, each as each_of, put_in, says_plan};

use crate::eql::nodes::{lemma_bool_word, lemma_turned};
use crate::form::{Step, Value as _};

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The members of a `sample` as the lowering writes them: the node of `Plan::sequence`, the
/// column list where a key is read, then `in_order` and, where one event may be two steps,
/// `reuse`.
pub(in crate::eql) proof fn lemma_sampled(
    first: formal::Json,
    second: formal::Json,
    third: formal::Json,
    fourth: formal::Json,
    steps: formal::Json,
    order: formal::Json,
    ties: formal::Json,
    pick: formal::Json,
    missing: Option<formal::Json>,
    reuse: bool,
)
    requires
        is_node(
            first,
            "sequence"@,
            seq![("steps"@, steps), ("order"@, order), ("ties"@, ties), ("pick"@, pick)] + seq![
                ("within"@, formal::Json::Null),
            ] + match missing {
                Some(missing) => seq![("missing_key"@, missing)],
                None => Seq::empty(),
            },
        ),
        if missing is Some {
            put_in(first, "list_key"@, ListKey::Each.formal(), second)
        } else {
            second == first
        },
        put_in(second, "in_order"@, formal::Json::Bool(false), third),
        if reuse {
            put_in(third, "reuse"@, formal::Json::Bool(true), fourth)
        } else {
            fourth == third
        },
    ensures
        fourth is Object,
        get(fourth, "node"@) == Some(formal::Json::Str("sequence"@)),
        get(fourth, "steps"@) == Some(steps),
        get(fourth, "order"@) == Some(order),
        get(fourth, "ties"@) == Some(ties),
        get(fourth, "pick"@) == Some(pick),
        get(fourth, "within"@) == Some(formal::Json::Null),
        get(fourth, "edge"@) is None,
        get(fourth, "missing_key"@) == missing,
        get(fourth, "list_key"@) == if missing is Some {
            Some(ListKey::Each.formal())
        } else {
            None
        },
        get(fourth, "settled"@) is None,
        get(fourth, "until"@) is None,
        get(fourth, "in_order"@) == Some(formal::Json::Bool(false)),
        get(fourth, "reuse"@) == if reuse {
            Some(formal::Json::Bool(true))
        } else {
            None
        },
{
    letters!["node" "steps" "order" "ties" "pick" "within" "edge" "missing_key" "list_key" "settled" "until" "in_order" "reuse"];
    lemma_turned(first, second, second, steps, order, ties, pick, None, missing, false);
    assert("in_order"@[0] == 'i' && "node"@[0] == 'n' && "steps"@[0] == 's' && "order"@[0] == 'o');
    assert("ties"@[0] == 't' && "pick"@[0] == 'p' && "within"@[0] == 'w' && "edge"@[0] == 'e');
    assert("missing_key"@[0] == 'm' && "list_key"@[0] == 'l' && "settled"@[0] == 's');
    assert("until"@[0] == 'u' && "reuse"@[0] == 'r');
    assert("in_order"@ != "node"@ && "in_order"@ != "steps"@ && "in_order"@ != "order"@);
    assert("in_order"@ != "ties"@ && "in_order"@ != "pick"@ && "in_order"@ != "within"@);
    assert("in_order"@ != "edge"@ && "in_order"@ != "missing_key"@ && "in_order"@ != "list_key"@);
    assert("in_order"@ != "settled"@ && "in_order"@ != "until"@ && "in_order"@ != "reuse"@);
    assert("reuse"@ != "node"@ && "reuse"@ != "steps"@ && "reuse"@ != "order"@);
    assert("reuse"@ != "ties"@ && "reuse"@ != "pick"@ && "reuse"@ != "within"@);
    assert("reuse"@ != "edge"@ && "reuse"@ != "missing_key"@ && "reuse"@ != "list_key"@);
    assert("reuse"@ != "settled"@ && "reuse"@ != "until"@);
}

/// What the definition reads of the node that `lemma_sampled` describes.
pub(in crate::eql) open(in crate::eql) spec fn is_sample_said(
    p: means::Plan,
    steps: formal::Json,
    order: Seq<means::OrderKey>,
    reuse: bool,
    missing: Option<formal::Json>,
) -> bool {
    p matches means::Plan::Sequence {
        steps: of,
        order: o,
        in_order,
        reuse: re,
        ties,
        within,
        edge,
        until,
        settled,
        pick,
        missing: m,
        list,
    } && {
        &&& steps_say(steps, of)
        &&& o == means::Choice::Set(order)
        &&& in_order == means::Choice::Set(false)
        &&& re == means::Choice::Set(reuse)
        &&& ties == means::Choice::Set(StepTies::Together)
        &&& within is None
        &&& edge is None
        &&& until is None
        &&& settled is None
        &&& pick == means::Choice::Set(PickKind::One)
        &&& match missing {
            Some(c) => m matches Some(k) && opentide_semantics::form::option::<MissingKey>(c)
                == Some(k),
            None => m is None,
        }
        &&& list == means::Choice::Set(
            if missing is Some {
                ListKey::Each
            } else {
                ListKey::Whole
            },
        )
    }
}

/// What is read of a node written so is `is_sample_said`.
pub(in crate::eql) proof fn lemma_sample_said(
    j: formal::Json,
    p: means::Plan,
    steps: formal::Json,
    order_json: formal::Json,
    order: Seq<means::OrderKey>,
    reuse: bool,
    missing: Option<formal::Json>,
)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("sequence"@)),
        get(j, "steps"@) == Some(steps),
        get(j, "order"@) == Some(order_json),
        forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
            crate::made::nodes::says_order(order_json, o) ==> o == means::Choice::Set(order),
        get(j, "ties"@) == Some(StepTies::Together.formal()),
        get(j, "pick"@) == Some(PickKind::One.formal()),
        get(j, "within"@) == Some(formal::Json::Null),
        get(j, "edge"@) is None,
        get(j, "missing_key"@) == missing,
        get(j, "list_key"@) == if missing is Some {
            Some(ListKey::Each.formal())
        } else {
            None
        },
        get(j, "settled"@) is None,
        get(j, "until"@) is None,
        get(j, "in_order"@) == Some(formal::Json::Bool(false)),
        get(j, "reuse"@) == if reuse {
            Some(formal::Json::Bool(true))
        } else {
            None
        },
    ensures
        is_sample_said(p, steps, order, reuse, missing),
{
    lemma_sequence_says(j, p);
    StepTies::Together.lemma_reads();
    PickKind::One.lemma_reads();
    ListKey::Each.lemma_reads();
    lemma_bool_word(false);
    if reuse {
        lemma_bool_word(true);
    }
}

/// What is read of the order of a sample is its time going up, those without one first.
pub(in crate::eql) proof fn lemma_time_order(
    of: crate::form::Order,
    o: means::Choice<Seq<means::OrderKey>>,
)
    requires
        crate::made::nodes::says_order(of.formal(), o),
        of.0@.len() == 1,
        crate::eql::nodes::is_key(
            of.0@[0],
            crate::eql::nodes::up_by("$time"@, opentide_semantics::words::Place::First),
        ),
    ensures
        o == means::Choice::Set(
            seq![crate::eql::nodes::up_by("$time"@, opentide_semantics::words::Place::First)],
        ),
{
    crate::made::nodes::lemma_order(of, o);
    let keys = o->Set_0;
    let said = seq![crate::eql::nodes::up_by("$time"@, opentide_semantics::words::Place::First)];
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] == said[i] by {
        let k = of.0@[i];
        assert(crate::eql::nodes::is_key(k, said[i]));
        crate::made::nodes::lemma_order_key(k, keys[i]);
        let dir = said[i].dir->Set_0;
        let missing = said[i].missing->Set_0;
        dir.lemma_reads();
        missing.lemma_reads();
        assert(crate::made::says_term(k.0.formal(), keys[i].by));
    }
    assert(keys =~= said);
}

} // verus!
