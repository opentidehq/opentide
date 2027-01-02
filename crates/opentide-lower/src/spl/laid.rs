//! What each stage makes of the columns and of the order, said of the search alone.
//!
//! What a stage is proved for goes by the columns before it ([`told_stage`](super::staged)), so
//! that a whole search is proved only where those are known. [`cols_next`] and [`order_next`] say
//! them from the stage as it is written, and [`laid`] that the table of the lowering has them:
//! under no premise of what its plan gives, so that no table can be made up of which it is false.
//!
//! [`lays_out`] names the stages of which this is said: each that a proved search may have. After
//! a `convert`, a `top` or a `rare` nothing is said of the order.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::beside_rows::beside_cols;
use super::beside_seen::is_beside_stage;
#[cfg(verus_keep_ghost)]
use super::binned::into_of;
#[cfg(verus_keep_ghost)]
use super::boxed::{box_cols, boxed_name};
#[cfg(verus_keep_ghost)]
use super::charted::chart_by;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted_said::{ask_column, clock_column, clocked_cols, grouped_cols, has_clock};
#[cfg(verus_keep_ghost)]
use super::counted_turns::by_order;
#[cfg(verus_keep_ghost)]
use super::extracted::rex_reads;
#[cfg(verus_keep_ghost)]
use super::flows::cols_of;
#[cfg(verus_keep_ghost)]
use super::kept::kept_layout;
#[cfg(verus_keep_ghost)]
use super::looked_said::{looks_of, texts_after};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::file_cols;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    conversions, converted_layout, eval_layout, group_names, known_names, rename_items,
    rename_layout, texts_written,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::shown_only;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Asked, Ranked, all_asked, names_of, ranked};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of, stages::of_events};
#[cfg(verus_keep_ghost)]
use super::pins::set_layout;
#[cfg(verus_keep_ghost)]
use super::plain::{Columns, Does, Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::ranked_said::counts_all;
#[cfg(verus_keep_ghost)]
use super::ranked_share_said::{all_asks, part_asks};
#[cfg(verus_keep_ghost)]
use super::revalued::lined_column;
#[cfg(verus_keep_ghost)]
use super::spread_told::spread_cols;
#[cfg(verus_keep_ghost)]
use super::staged::runs_for;
#[cfg(verus_keep_ghost)]
use super::started::made_cols;
#[cfg(verus_keep_ghost)]
use super::table::{Clock, Kind, Running, Table, any_text, one_of};
#[cfg(verus_keep_ghost)]
use super::tallied::spanning;
#[cfg(verus_keep_ghost)]
use super::turned::turns;

verus! {

// ---- The columns
/// Whether the columns after a stage are said here.
pub(in crate::spl) open spec fn lays_out(of: Stage) -> bool {
    match of.does {
        Does::Search(_) | Does::Where(_) | Does::Regex(_) | Does::Head(_) => true,
        Does::Sort(_) | Does::Dedup(_) | Does::Unread | Does::Eval(_) => true,
        Does::Columns(_) | Does::Fill(_) | Does::Rename(_) | Does::Rex(_) => true,
        Does::Makemv(_) | Does::Mvexpand(_) | Does::Convert(_) => true,
        Does::Nomv(_) | Does::Lookup(_) | Does::Bin(_) | Does::Top(_) | Does::Macro(_) => true,
        Does::Counts(_) => of.name@ == "stats"@ || of.name@ == "chart"@ || is_beside_stage(of),
        _ => false,
    }
}

/// The columns after a `stats`: its groups and its aggregates, and no other.
pub(in crate::spl) open spec fn stats_layout(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
) -> Layout {
    let known = Map::new(
        by.to_set().union(names_of(asks).to_set()),
        |n: Text|
            if by.contains(n) {
                clock_column(known_of(cols, n))
            } else {
                let j = choose|j: int| 0 <= j < asks.len() && (#[trigger] asks[j]).name == n;
                ask_column(cols, asks[j])
            },
    );
    Layout {
        known,
        closed: true,
        clock: if known.contains_key("_time"@) {
            Clock::Column
        } else {
            Clock::Gone
        },
        arrival: false,
        elements: cols.elements,
    }
}

/// The columns after a `top` or a `rare` that shows the share: the values, their count and their
/// share, which stands for a while as how many rows there are.
pub(in crate::spl) open spec fn share_layout(cols: Layout, asks: Ranked) -> Layout {
    stats_layout(
        beside_cols(cols, Seq::empty(), all_asks(asks), 1),
        asks.by + asks.fields,
        part_asks(asks),
    )
}

/// The columns after a stage that [`lays_out`] names, where those before it are `cols`.
pub(in crate::spl) open spec fn cols_next(cols: Layout, of: Stage) -> Layout {
    match of.does {
        Does::Eval(Some(parts)) => eval_layout(cols, parts@, parts@.len()),
        Does::Columns(Columns { minus, names: Some(names) }) => kept_layout(
            cols,
            of.name@ == "table"@,
            minus,
            texts_of(names@),
        ),
        Does::Fill(Some(names)) => texts_written(
            cols,
            if names@.len() > 0 {
                texts_of(names@)
            } else {
                known_names(cols)
            },
            false,
        ),
        Does::Rename(Some(pairs)) => rename_layout(
            cols,
            rename_items(pairs@),
            rename_items(pairs@).len(),
        ),
        Does::Rex(Some(pattern)) => {
            let reads = rex_reads(of, pattern@)->0;
            texts_written(cols, group_names(reads.pattern), reads.all)
        },
        Does::Makemv(makemv) => set_layout(cols, makemv.field->0@, any_text()),
        Does::Mvexpand(Some(name)) => spread_cols(cols, name@),
        Does::Macro(_) => box_cols(),
        Does::Unread => if boxed_name(of.name@) {
            box_cols()
        } else {
            cols
        },
        Does::Convert(words) => {
            let all = conversions(words@)->0;
            converted_layout(cols, all, all.len())
        },
        Does::Nomv(Some(name)) => set_layout(cols, name@, lined_column(known_of(cols, name@))),
        Does::Lookup(Some(asks)) => texts_after(cols, looks_of(asks).into),
        Does::Bin(words) => set_layout(cols, into_of(of, words@), one_of(Kind::Time)),
        Does::Top(words) => {
            let asks = ranked(of, words@)->0;
            if asks.has_percent {
                share_layout(cols, asks)
            } else {
                stats_layout(cols, asks.by + asks.fields, seq![counts_all(asks, Seq::empty())])
            }
        },
        Does::Counts(counts) => {
            let (by, asks) = (texts_of(counts.by->0@), all_asked(counts.items@));
            if of.name@ == "stats"@ {
                stats_layout(cols, by, asks)
            } else if of.name@ == "chart"@ {
                stats_layout(cols, chart_by(counts), asks)
            } else {
                beside_cols(cols, by, asks, asks.len())
            }
        },
        _ => cols,
    }
}

// ---- The order
/// What is known of an order: nothing (0), that there is one (1), or that it is one that `reverse`
/// turns round too (2).
pub(in crate::spl) open spec fn order_kind(order: Running) -> nat {
    if turns(order) {
        2
    } else if order is By {
        1
    } else {
        0
    }
}

/// What is known after one that is turned round.
pub(in crate::spl) open spec fn turned_kind(before: nat) -> nat {
    if before >= 2 {
        1
    } else {
        0
    }
}

/// What is known of the order after a stage.
pub(in crate::spl) open spec fn order_next(before: nat, of: Stage) -> nat {
    match of.does {
        Does::Head(_) => if of.name@ == "head"@ {
            before
        } else {
            turned_kind(before)
        },
        Does::Unread => if boxed_name(of.name@) {
            0
        } else if shown_only(of.name@) {
            before
        } else {
            turned_kind(before)
        },
        Does::Dedup(dedup) => if dedup.keys@.len() == 0 {
            before
        } else {
            1
        },
        Does::Counts(_) => if of.name@ == "stats"@ {
            1
        } else if of.name@ == "chart"@ {
            0
        } else {
            before
        },
        Does::Sort(_) => 1,
        Does::Mvexpand(_) => if before >= 1 {
            1
        } else {
            0
        },
        Does::Convert(_) | Does::Top(_) | Does::Macro(_) => 0,
        _ => before,
    }
}

/// Whether a stage is told of a table of whose order this is known (`staged::runs_for`).
pub(in crate::spl) open spec fn runs_at(kind: nat, of: Stage) -> bool {
    match of.does {
        Does::Head(_) => kind >= 1 && (of.name@ == "head"@ || kind >= 2),
        Does::Unread => shown_only(of.name@) || kind >= 2 || boxed_name(of.name@),
        Does::Dedup(dedup) => dedup.keys@.len() == 0 ==> kind >= 1,
        Does::Counts(counts) => kind >= 1 || of.name@ != "streamstats"@ && forall|j: int|
            0 <= j < counts.items@.len() ==> !by_order(
                (#[trigger] all_asked(counts.items@)[j]).function,
            ),
        _ => true,
    }
}

/// An order of which no less is known is one that it is told of.
pub(in crate::spl) proof fn lemma_runs_for(kind: nat, order: Running, of: Stage)
    requires
        runs_at(kind, of),
        kind <= order_kind(order),
    ensures
        runs_for(order, of),
{
}

/// No less is known after an order of which no less is known.
pub(in crate::spl) proof fn lemma_order_more(less: nat, more: nat, of: Stage)
    requires
        less <= more,
    ensures
        order_next(less, of) <= order_next(more, of),
{
}

/// Whether two orders are of as many keys, or both of none that is known.
pub(in crate::spl) open spec fn runs_like(a: Running, b: Running) -> bool {
    match (a, b) {
        (Running::By(x), Running::By(y)) => x@.len() == y@.len(),
        (Running::Unknown, Running::Unknown) => true,
        _ => false,
    }
}

// ---- What a stage promises of both
/// Whether a table after a stage has the columns and the order that the search says.
pub(in crate::spl) open spec fn laid(from: Table, to: Table, of: Stage) -> bool {
    lays_out(of) ==> {
        &&& cols_of(to) == cols_next(cols_of(from), of)
        &&& order_next(order_kind(from.order), of) <= order_kind(to.order)
    }
}

/// What is known of the columns after a `stats` leaves no other.
pub(in crate::spl) proof fn lemma_stats_layout(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
)
    requires
        clocked_cols(cols, by, asks, after),
    ensures
        after == stats_layout(cols, by, asks),
{
    let said = stats_layout(cols, by, asks);
    assert forall|n: Text| after.known.contains_key(n) implies #[trigger] after.known[n]
        == said.known[n] by {
        if by.contains(n) {
            let i = choose|i: int| 0 <= i < by.len() && by[i] == n;
            assert(after.known[by[i]] == clock_column(known_of(cols, by[i])));
        } else {
            assert(names_of(asks).contains(n));
            let k = choose|k: int| 0 <= k < names_of(asks).len() && names_of(asks)[k] == n;
            assert(asks[k].name == n);
            let j = choose|j: int| 0 <= j < asks.len() && (#[trigger] asks[j]).name == n;
            assert(after.known[asks[j].name] == ask_column(cols, asks[j]));
        }
    }
    assert(after.known =~= said.known);
}

/// The same where no key is a time.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_grouped_layout(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
)
    requires
        grouped_cols(cols, by, asks, after),
        !has_clock(cols, by),
    ensures
        after == stats_layout(cols, by, asks),
{
    hide(known_of);
    hide(ask_column);
    hide(stats_layout);
    assert forall|i: int| 0 <= i < by.len() implies after.known[#[trigger] by[i]] == clock_column(
        known_of(cols, by[i]),
    ) by {
        assert(!(known_of(cols, by[i]).kind is Time));
    }
    lemma_stats_layout(cols, by, asks, after);
}

/// The same of a `top` or a `rare`, whose count is written in no text.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_top_layout(cols: Layout, asks: Ranked, text: Text, after: Layout)
    requires
        grouped_cols(cols, asks.by + asks.fields, seq![counts_all(asks, text)], after),
        !has_clock(cols, asks.by + asks.fields),
    ensures
        after == stats_layout(cols, asks.by + asks.fields, seq![counts_all(asks, Seq::empty())]),
{
    let (a, b) = (seq![counts_all(asks, text)], seq![counts_all(asks, Seq::empty())]);
    assert(names_of(a) =~= names_of(b));
    assert(ask_column(cols, a[0]) == ask_column(cols, b[0]));
    assert(grouped_cols(cols, asks.by + asks.fields, b, after)) by {
        assert(a[0].name == b[0].name);
        assert(after.known[a[0].name] == ask_column(cols, a[0]));
    }
    lemma_grouped_layout(cols, asks.by + asks.fields, b, after);
}

// ---- A whole search
/// The columns after the first stage: those of the events, or the groups and the aggregates of a
/// `tstats`.
pub(in crate::spl) open spec fn cols_first(of: Stage) -> Layout {
    match of.does {
        Does::Unread => box_cols(),
        Does::Makeresults(_) => made_cols(),
        Does::Inputlookup(_) => file_cols(),
        Does::Macro(_) => box_cols(),
        Does::Tstats(tstats) => stats_layout(
            of_events(),
            texts_of(tstats.by->0@),
            all_asked(tstats.items@),
        ),
        _ => of_events(),
    }
}

/// What is known of the order after the first stage: the events come newest first, and the groups
/// of a `tstats` by their keys.
pub(in crate::spl) open spec fn order_first(of: Stage) -> nat {
    if of.does is Tstats && spanning(of) is Some {
        0
    } else if of.does is Tstats {
        1
    } else if of.does is Makeresults && super::started::made_n(of) <= 1 {
        2
    } else if of.does is Makeresults || of.does is Inputlookup || of.does is Macro
        || of.does is Unread {
        0
    } else {
        2
    }
}

/// The columns before the stage at `n`, as the search alone says them, where [`lays_out`] names
/// each stage between the first and it.
pub(in crate::spl) open spec fn cols_at(of: Pipeline, n: nat) -> Layout
    decreases n,
{
    if n <= 1 {
        cols_first(of.stages@[0])
    } else {
        cols_next(cols_at(of, (n - 1) as nat), of.stages@[n - 1])
    }
}

/// What is known of the order there.
pub(in crate::spl) open spec fn order_at(of: Pipeline, n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        order_first(of.stages@[0])
    } else {
        order_next(order_at(of, (n - 1) as nat), of.stages@[n - 1])
    }
}

/// Whether the columns are said of each stage after the first and before the one at `n`.
pub(in crate::spl) open spec fn laid_to(of: Pipeline, n: nat) -> bool {
    forall|i: int| 0 < i < n ==> lays_out(#[trigger] of.stages@[i])
}

} // verus!
