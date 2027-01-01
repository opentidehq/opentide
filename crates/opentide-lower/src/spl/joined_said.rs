//! Which names a list may stand under, as [`super::read`] asks it of the stages before a
//! `makemv`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::datasets::{glob_tokens, wild};
use opentide_semantics::value::Text;
use vstd::prelude::*;
use vstd::utf8::encode_utf8;

use super::plain::{Does, Item, Reads, Stage};
use super::times::small;

verus! {

/// Whether a function, in any letter case, is one that puts a list together.
pub(super) open spec fn lists(function: Text) -> bool {
    small(function) == "values"@ || small(function) == "list"@
}

/// Whether an aggregate writes under `name`, or may. One without the shape of an aggregate, such
/// as `values(*) as *`, may write any field where it is `values` or `list`. One of them with that
/// shape writes under its `as`, or the function around what it reads; it may write any field
/// where what it reads is no name and no call, or a pattern with `*`.
pub(super) open spec fn may_list(item: Item, name: Text) -> bool {
    match item.asks {
        None => item.same matches Some(same) && lists(same.0@),
        Some(asks) => lists(asks.function@) && match asks.of {
            Some(Reads::Name(_, of)) => of@.contains('*') || written_under(
                asks.function@,
                asks.alias,
                of@,
            ) == name,
            Some(Reads::Call { text, .. }) => text@.contains('*') || written_under(
                asks.function@,
                asks.alias,
                text@,
            ) == name,
            _ => true,
        },
    }
}

/// The name an aggregate writes under.
pub(super) open spec fn written_under(function: Text, alias: Option<String>, of: Text) -> Text {
    match alias {
        Some(alias) => alias@,
        None => function + "("@ + of + ")"@,
    }
}

/// Whether one of the aggregates writes a list under `name`, or may.
pub(super) open spec fn listed_under(items: Seq<Item>, name: Text) -> bool {
    exists|i: int| 0 <= i < items.len() && may_list(#[trigger] items[i], name)
}

/// What one stage says of a name after it: a list may stand there; or none does, whatever stands
/// before it; or it is what stood before it under this name.
pub(super) enum Back {
    Listed,
    Not,
    Before(Text),
}

/// A name followed backwards through the first `n` pairs of a `rename`, the last one first. A new
/// name with `*` that matches may be a list, for which field is moved there is not worked out.
pub(super) open spec fn renamed_back(pairs: Seq<(String, String)>, n: int, name: Text) -> Back
    decreases n,
{
    if 0 < n <= pairs.len() {
        let (old, new) = pairs[n - 1];
        if new@.contains('*') {
            if wild(glob_tokens(encode_utf8(new@)), encode_utf8(name)) {
                Back::Listed
            } else {
                renamed_back(pairs, n - 1, name)
            }
        } else if new@ == name {
            renamed_back(pairs, n - 1, old@)
        } else if old@ == name {
            Back::Not
        } else {
            renamed_back(pairs, n - 1, name)
        }
    } else {
        Back::Before(name)
    }
}

/// Whether `name` may hold, after the first `n` stages, a list that one of them put together with
/// something else than a line feed.
pub(super) open spec fn list_joined(stages: Seq<Stage>, n: int, name: Text) -> bool
    decreases stages, n,
{
    if 0 < n <= stages.len() {
        let stage = stages[n - 1];
        let before = list_joined(stages, n - 1, name);
        match stage.does {
            Does::Counts(counts) => listed_under(counts.items@, name) || (stage.name@ != "stats"@
                && stage.name@ != "chart"@ && before),
            Does::Tstats(tstats) => listed_under(tstats.items@, name),
            Does::Makemv(makemv) => (makemv.field matches Some(field) && field@ == name) || before,
            Does::Rename(Some(pairs)) => match renamed_back(pairs@, pairs@.len() as int, name) {
                Back::Listed => true,
                Back::Not => false,
                Back::Before(old) => list_joined(stages, n - 1, old),
            },
            Does::Eval(Some(parts)) => !(exists|i: int|
                0 <= i < parts@.len() && (#[trigger] parts@[i]).name@ == name) && before,
            Does::Mvexpand(Some(field)) => field@ != name && before,
            Does::Nomv(Some(field)) => field@ != name && before,
            Does::Append(Some(sub)) => list_joined(sub.stages@, sub.stages@.len() as int, name)
                || before,
            Does::Join(Some(sub), ..) => list_joined(sub.stages@, sub.stages@.len() as int, name)
                || before,
            Does::Multisearch(Some(parts)) => (exists|i: int|
                0 <= i < parts@.len() && (#[trigger] parts@[i] matches Some(sub) && list_joined(
                    sub.stages@,
                    sub.stages@.len() as int,
                    name,
                ))) || before,
            Does::Unread => stage.name@ == "transaction"@ || (stage.name@ == "mvcombine"@ && (
            exists|i: int| 0 <= i < stage.given@.len() && (#[trigger] stage.given@[i]).1@ == name))
                || before,
            _ => before,
        }
    } else {
        false
    }
}

} // verus!
