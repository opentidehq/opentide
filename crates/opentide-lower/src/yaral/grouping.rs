//! The keys of a window, and what a `group` is read as: its keys under their names, its aggregates, a row for each group
//! however many there are, a missing key like any other, and a list as one key.
//!
//! What is proved: each of those, of the `group` that `plans` makes ([`lemma_groups_by`]); and
//! that the two keys behind those of `match` are the bounds of the window that a row is in,
//! where the row has them from its block or hop ([`lemma_bounds_worth`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::get;
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::text::fits;
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::columns::reads;
use super::fits::read_term;
use super::grouped::bounds;
use super::keyed::are_ids;
use super::meaning::stages::groups::{Span, nanos};
use super::query::WindowKind;
use super::sliding::moved;
use super::{Ctx, Lowering};
use crate::form::{Aggregate, Term, Value as _};
use crate::made::nodes::{is_node, lemma_group_says, lemma_set, says_aggregate};
use crate::made::{
    dressed, each, each_pair, lemma_absent, lemma_dressed_plan, lemma_there, pair, says_plan,
    says_term,
};
use crate::told::{gives, worth};
use crate::words::{ListKey, MissingKey};

verus! {

// ---- The keys of a window
/// The width of a window as the module has it, where it has room for it.
pub(super) open spec fn is_wide(seconds: int) -> bool {
    0 < seconds && nanos(seconds) <= i64::MAX
}

/// Whether some keys are others and the start and the end of a window behind them: the start of
/// the block or hop that the row has from an input, or the time of the pivot.
pub(super) open spec fn adds_bounds(
    l: Lowering,
    first: int,
    kind: WindowKind,
    seconds: int,
    had: Seq<(String, Term)>,
    now: Seq<(String, Term)>,
) -> bool {
    let n = had.len() as int;
    let (start, end) = (now[n], now[n + 1]);
    let (a, b) = (start.1, end.1);
    &&& now.len() == n + 2
    &&& now.take(n) == had
    &&& start.0@ == "window_start"@ && end.0@ == "window_end"@
    &&& match kind {
        WindowKind::Tumbling => reads(a, read_term(l, first, "$ws"@, Ctx::Above)) && (is_wide(
            seconds,
        ) ==> moved(b, a, true, nanos(seconds))),
        WindowKind::Hop => reads(a, read_term(l, first, "$ws"@, Ctx::Above)) && reads(
            b,
            read_term(l, first, "$we"@, Ctx::Above),
        ),
        WindowKind::After(pivot) => reads(a, read_term(l, pivot as int, "$time"@, Ctx::Above)) && (
        is_wide(seconds) ==> moved(b, a, true, nanos(seconds))),
        WindowKind::Before(pivot) => reads(b, read_term(l, pivot as int, "$time"@, Ctx::Above)) && (
        is_wide(seconds) ==> moved(a, b, false, nanos(seconds))),
    }
}

/// Whether a row has the bounds of a block or a hop from an input: of a hop both, of a block
/// its start.
pub(super) open spec fn has_bounds(
    l: Lowering,
    first: int,
    kind: WindowKind,
    seconds: int,
    w: World,
    s: Scope,
    span: Span,
) -> bool {
    &&& gives(w, read_term(l, first, "$ws"@, Ctx::Above), s, Value::Time(span.start))
    &&& kind is Tumbling ==> is_wide(seconds) && span.end == span.start + nanos(seconds) && fits(
        span.end,
    )
    &&& kind is Hop ==> gives(w, read_term(l, first, "$we"@, Ctx::Above), s, Value::Time(span.end))
}

/// The last two keys of a block or a hop are the bounds of the window that the row is in.
pub(super) proof fn lemma_bounds_worth(
    l: Lowering,
    first: int,
    kind: WindowKind,
    seconds: int,
    had: Seq<(String, Term)>,
    now: Seq<(String, Term)>,
    w: World,
    s: Scope,
    span: Span,
)
    requires
        adds_bounds(l, first, kind, seconds, had, now),
        kind is Tumbling || kind is Hop,
        has_bounds(l, first, kind, seconds, w, s, span),
    ensures
        now.len() == had.len() + bounds(Some(span)).len(),
        forall|k: int|
            0 <= k < bounds(Some(span)).len() ==> worth(
                w,
                (#[trigger] now[had.len() + k]).1,
                s,
                bounds(Some(span))[k],
            ),
{
    let n = had.len() as int;
    assert(worth(w, now[n].1, s, Value::Time(span.start)));
    assert(worth(w, now[n + 1].1, s, Value::Time(span.end)));
}

// ---- The node
/// The names of some keys.
pub(super) open spec fn names_of(by: Seq<(String, Term)>) -> Seq<Text> {
    by.map_values(|one: (String, Term)| one.0@)
}

/// Whether a plan is a `group` of another by these keys, with these aggregates.
pub(super) open spec fn groups_by(
    j: formal::Json,
    from: formal::Json,
    by: Seq<(String, Term)>,
    of: Seq<Aggregate>,
) -> bool {
    forall|p: means::Plan| #[trigger] says_plan(j, p) ==> is_group(p, from, by, of)
}

/// Whether this is that `group`.
pub(super) open spec fn is_group(
    p: means::Plan,
    from: formal::Json,
    by: Seq<(String, Term)>,
    of: Seq<Aggregate>,
) -> bool {
    p matches means::Plan::Group { input, names, keys, aggs, max_groups, .. } && {
        &&& says_plan(from, *input)
        &&& names == names_of(by)
        &&& keys.terms.len() == by.len()
        &&& forall|k: int|
            0 <= k < by.len() ==> says_term((#[trigger] by[k]).1.formal(), keys.terms[k])
        &&& keys.list == means::Choice::Set(ListKey::Whole)
        &&& keys.missing matches Some(missing) ==> missing == means::Choice::Set(MissingKey::Same)
            || missing == means::Choice::Set(MissingKey::Drop)
        &&& aggs.len() == of.len()
        &&& forall|k: int|
            0 <= k < of.len() ==> says_aggregate((#[trigger] of[k]).formal(), aggs[k])
        &&& max_groups is None
    }
}

/// Whether a plan is the `group` of a query: by the keys of `match` and the bounds of its window
/// behind them, where there is one; without either by the ids of the events in a rule, and all
/// the rows together in a search.
pub(super) open spec fn is_summed(
    l: Lowering,
    j: formal::Json,
    from: formal::Json,
    had: Seq<(String, Term)>,
    window: Option<(int, WindowKind, int)>,
    of: Seq<Aggregate>,
) -> bool {
    exists|by: Seq<(String, Term)>| #[trigger]
        groups_by(j, from, by, of) && are_keys(l, had, window, by)
}

/// Whether these are the keys of a `group`: what `match` lists and the bounds of its window
/// behind them; without either the ids of the events of a rule, and none of a search.
pub(super) open spec fn are_keys(
    l: Lowering,
    had: Seq<(String, Term)>,
    window: Option<(int, WindowKind, int)>,
    by: Seq<(String, Term)>,
) -> bool {
    match window {
        Some((first, kind, seconds)) => adds_bounds(l, first, kind, seconds, had, by),
        None if had.len() > 0 => by == had,
        None => if l.search {
            by.len() == 0
        } else {
            exists|ids: Seq<int>| #[trigger] are_ids(l, by, ids, l.inputs@.len())
        },
    }
}

/// Whether the definition reads a term.
pub(super) open spec fn is_said(t: Term) -> bool {
    exists|x: means::Term| says_term(t.formal(), x)
}

/// Whether the definition reads each of some keys, as it does those of a plan that it reads.
pub(super) open spec fn are_said(by: Seq<(String, Term)>) -> bool {
    forall|k: int| 0 <= k < by.len() ==> is_said((#[trigger] by[k]).1)
}

/// The keys of a `group` that the definition reads are so.
pub(super) proof fn lemma_said(
    p: means::Plan,
    from: formal::Json,
    by: Seq<(String, Term)>,
    of: Seq<Aggregate>,
)
    requires
        is_group(p, from, by, of),
    ensures
        are_said(by),
{
    assert forall|k: int| 0 <= k < by.len() implies is_said((#[trigger] by[k]).1) by {
        if let means::Plan::Group { keys, .. } = p {
            assert(says_term(by[k].1.formal(), keys.terms[k]));
        }
    }
}

/// The node of a `group`, with a place or without one, is read as that.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_groups_by(
    j: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    by: Seq<(String, Term)>,
    of: Seq<Aggregate>,
    missing: MissingKey,
    options: Seq<(Text, formal::Json)>,
    last: Seq<(Text, formal::Json)>,
)
    requires
        dressed(j, bare),
        is_node(
            bare,
            "group"@,
            seq![("input"@, from), ("keys"@, each_pair(by))] + options + seq![("aggs"@, each(of))]
                + last,
        ),
        options =~= Seq::empty() || options =~= seq![("missing_key"@, missing.formal())],
        missing is Same || missing is Drop,
        last.len() == 0 || (last.len() == 1 && last[0].0 == "on_empty"@),
    ensures
        groups_by(j, from, by, of),
{
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies is_group(p, from, by, of) by {
        lemma_dressed_plan(j, bare, p);
        lemma_group_node(bare, from, by, of, missing, options, last, p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_group_node(
    bare: formal::Json,
    from: formal::Json,
    by: Seq<(String, Term)>,
    of: Seq<Aggregate>,
    missing: MissingKey,
    options: Seq<(Text, formal::Json)>,
    last: Seq<(Text, formal::Json)>,
    p: means::Plan,
)
    requires
        says_plan(bare, p),
        is_node(
            bare,
            "group"@,
            seq![("input"@, from), ("keys"@, each_pair(by))] + options + seq![("aggs"@, each(of))]
                + last,
        ),
        options =~= Seq::empty() || options =~= seq![("missing_key"@, missing.formal())],
        missing is Same || missing is Drop,
        last.len() == 0 || (last.len() == 1 && last[0].0 == "on_empty"@),
    ensures
        is_group(p, from, by, of),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("aggs");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    reveal_strlit("on_empty");
    reveal_strlit("group");
    let all = seq![("input"@, from), ("keys"@, each_pair(by))] + options + seq![("aggs"@, each(of))]
        + last;
    let full = seq![("node"@, formal::Json::Str("group"@))] + all;
    assert("keys"@[0] != "node"@[0] && "keys"@[0] != "aggs"@[0] && "keys"@[0] != "past"@[0]);
    assert("node"@[0] != "aggs"@[0] && "node"@[0] != "past"@[0] && "aggs"@[0] != "past"@[0]);
    lemma_there(full, 0);
    lemma_there(full, 1);
    lemma_there(full, 2);
    lemma_there(full, 3);
    if options.len() > 0 {
        lemma_there(full, 4);
    }
    lemma_absent(full);
    let k = 3 + options.len();
    assert(full[k as int] == ("aggs"@, each(of)));
    assert(get(bare, "input"@) == Some(from));
    assert(get(bare, "keys"@) == Some(each_pair(by)));
    assert(get(bare, "aggs"@) == Some(each(of)));
    assert(get(bare, "max_groups"@) is None);
    assert(get(bare, "list_key"@) is None);
    assert(get(bare, "missing_key"@) == if options.len() > 0 {
        Some(missing.formal())
    } else {
        None
    });
    lemma_group_says(bare, p);
    if let means::Plan::Group { names, keys, aggs, .. } = p {
        let pairs = names.zip_with(keys.terms);
        assert(pairs.len() == names.len());
        assert forall|k: int| 0 <= k < by.len() implies names[k] == (#[trigger] by[k]).0@
            && says_term(by[k].1.formal(), keys.terms[k]) by {
            let one = each_pair(by)->List_0[k];
            assert(one == pair(by[k]));
            assert(pairs[k] == (names[k], keys.terms[k]));
        }
        assert(names =~= names_of(by));
        assert forall|k: int| 0 <= k < of.len() implies says_aggregate(
            (#[trigger] of[k]).formal(),
            aggs[k],
        ) by {
            assert(each(of)->List_0[k] == of[k].formal());
        }
        if options.len() > 0 {
            lemma_set::<MissingKey>(missing, keys.missing->0);
        }
    }
}

} // verus!
