//! The commands that make rows of rows one for one, or keep some of them: `filter`,
//! `columns`, `let`, `sort`, `limit` and `parse`, and what an expression reads of the
//! whole table.

use opentide_core::ByteSpan;
use opentide_s1ql::hunt::{Flag, Piece, Set, Stage, Whole, Window};
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::Does;
use opentide_s1ql::reading::{Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_s1ql::reading::Against;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;
use crate::form::{Agg, Aggregate, Frame, From, Keys as Per, Limit, Plan, Predicate, Term, Why, int};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_pair};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::told::plans::ground;
use crate::words::{DropKeep, Maps};
use super::{Known, Making, Refused};
use super::flows::{does_so, lemma_placed};
#[cfg(verus_keep_ghost)]
use super::flows::{
    Knows, after_knows, carries, commands, flow_of, found_at, gives_kept, gives_value, goes_on,
    hunted, hunting, is_plain, keeps_order, knows, lemma_asked, lemma_commands, lemma_filtered,
    lemma_itself, lemma_made_less, lemma_then, makes, may_be_put, meets, names_of, neat, nth_name,
    plain, put_in_order, puts_beside, reads_written, starts, widens, windows_read,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Flow, cell, is_box, on};
#[cfg(verus_keep_ghost)]
use super::meaning::rows::{
    column_names, group_at, groups_before, has_unsaid, is_expanded, mentions, reads_window,
    set_names, unusable,
};
use super::order::{has, numbered, size};
#[cfg(verus_keep_ghost)]
use super::order_told::{
    firsts, lemma_count_set, lemma_count_stated, lemma_field_read, lemma_kept_again,
    lemma_kept_in_order, lemma_limit, reads_column,
};
#[cfg(verus_keep_ghost)]
use super::rows_told::{
    at_most, capture_of, column_places, column_with, format_with, lemma_column_places,
    lemma_groups_bound, lemma_groups_grow, opening, piece_name,
};
#[cfg(verus_keep_ghost)]
use super::rows_told::commands::{
    assigned_term, fields_of, lemma_assign, lemma_columns, lemma_parse, lemma_parsed_one,
    lemma_parsed_open, lemma_parsed_placed, lemma_sort, lemma_sort_step, lemma_usable, open_as,
    parsed_term, picked, sort_made, values_made,
};
use super::super::{aside, inside};
#[cfg(verus_keep_ghost)]
use super::super::{meaning, parts_of};
use super::super::kind::kind_of;
use super::super::lists::groups;
use super::windows_told::*;

/// The most rows a query gives, whatever its `limit`.
#[verus_verify]
const MOST_RESULTS: u32 = 100_000;

/// The rows `limit` with no number keeps.
#[verus_verify]
const LIMIT_ROWS: u32 = 10;

/// The most fields one format of `parse` may name.
#[verus_verify]
const FIELDS_MOST: usize = 32;

/// The largest value that is written a second time. A larger one is a column of its own
/// first.
#[verus_verify]
const MOST_COPIED: usize = 48;

/// The names of the columns that are set.
#[verus_spec(r =>
    ensures
        r@.map_values(|n: String| n@) == set_names(sets@),
)]
pub(super) fn names(sets: &[Set]) -> Vec<String> {
    let mut names: Vec<String> = Vec::with_capacity(sets.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= sets@.len(),
            names@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == sets@[k].name@,
        decreases sets@.len() - i,
    ))]
    while i < sets.len() {
        names.push(sets[i].name.clone());
        i += 1;
    }
    proof! { assert(names@.map_values(|n: String| n@) =~= set_names(sets@)); }
    names
}

/// Whether every column that a command makes has a name, and each a name of its
/// own. What a query gives otherwise is not known here: nor of one that begins with
/// `$`, which the module's own columns do.
#[verus_spec(r =>
    ensures
        r == !unusable(names@.map_values(|n: String| n@)),
)]
pub(super) fn named_once(names: &[String]) -> bool {
    proof_decl! { let ghost all = names@.map_values(|n: String| n@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == names@.map_values(|n: String| n@),
            forall|a: int| 0 <= a < i ==> (#[trigger] all[a]).len() > 0 && all[a][0] != '$',
            forall|a: int, b: int| 0 <= a < b < i ==> #[trigger] all[a] != #[trigger] all[b],
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! { assert(all[i as int] == names@[i as int]@); }
        if names[i].is_empty() || names[i].as_str().get_char(0) == '$' {
            proof! { assert(unusable(all)); }
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < names@.len(),
                all == names@.map_values(|n: String| n@),
                forall|a: int| 0 <= a < j ==> #[trigger] all[a] != all[i as int],
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(all[j as int] == names@[j as int]@); }
            if names[j] == names[i] {
                proof! {
                    assert(all[j as int] == all[i as int]);
                    assert(unusable(all));
                }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// The columns that a format takes.
#[verus_spec(r =>
    ensures
        r@.map_values(|n: String| n@) == column_names(pieces@),
)]
pub(super) fn captured(pieces: &[Piece]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(names@.map_values(|n: String| n@) =~= column_names(pieces@.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces@.len(),
            names@.map_values(|n: String| n@) == column_names(pieces@.take(i as int)),
        decreases pieces@.len() - i,
    ))]
    while i < pieces.len() {
        proof_decl! { let ghost before = names@; }
        proof! {
            reveal(Seq::filter);
            assert(pieces@.take(i + 1).drop_last() =~= pieces@.take(i as int));
        }
        if let Piece::Column(name, _) = &pieces[i] {
            names.push(name.clone());
            proof! {
                assert(names@.map_values(|n: String| n@) =~= before.map_values(|n: String| n@).push(
                    name@,
                ));
            }
        }
        i += 1;
        proof! {
            assert(names@.map_values(|n: String| n@) =~= column_names(pieces@.take(i as int)));
        }
    }
    proof! { assert(pieces@.take(i as int) =~= pieces@); }
    names
}

/// The regular expression of a format, and each column with the group that holds
/// it. `second` takes the other candidate of what no page says.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.0@ == format_with(of@, second, of@.len()),
        r.1@.len() == column_places(of@, of@.len()).len(),
        forall|j: int|
            0 <= j < r.1@.len() ==> (#[trigger] r.1@[j]).0@ == piece_name(
                of@[column_places(of@, of@.len())[j]],
            ),
        forall|j: int|
            0 <= j < r.1@.len() ==> (#[trigger] r.1@[j]).1 == group_at(
                of@,
                column_places(of@, of@.len())[j],
            ),
)]
pub(super) fn pattern(of: &[Piece], second: bool) -> (String, Vec<(String, usize)>) {
    let mut out = String::new();
    let mut fields: Vec<(String, usize)> = Vec::new();
    let mut group: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ == format_with(of@, second, i as nat),
            group == at_most(groups_before(of@, i as nat)),
            groups_before(of@, i as nat) <= out@.len(),
            fields@.len() == column_places(of@, i as nat).len(),
            forall|j: int|
                0 <= j < fields@.len() ==> 0 <= #[trigger] column_places(of@, i as nat)[j] < i,
            forall|j: int|
                0 <= j < fields@.len() ==> (#[trigger] fields@[j]).0@ == piece_name(
                    of@[column_places(of@, i as nat)[j]],
                ),
            forall|j: int|
                0 <= j < fields@.len() ==> (#[trigger] fields@[j]).1 == at_most(
                    group_at(of@, column_places(of@, i as nat)[j]),
                ),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! {
            let ghost (was, places, before) = (out@, column_places(of@, i as nat), fields@);
            let ghost count = groups_before(of@, i as nat);
        }
        match &of[i] {
            Piece::Text(text) => {
                group = group.saturating_add(groups(text));
                out.push_str(text);
                proof! {
                    lemma_groups_bound(
                        text@,
                        meaning::Within { classes: 0, first: false, quoted: false },
                    );
                    assert(out@ =~= format_with(of@, second, (i + 1) as nat));
                }
            }
            Piece::Column(name, flag) => {
                group = group.saturating_add(1);
                fields.push((name.clone(), group));
                let inner = match flag {
                    Flag::Digits => "\\d+",
                    Flag::Identifier if second => "[A-Za-z_][A-Za-z0-9_]*",
                    Flag::Identifier => "\\w+",
                    Flag::Unsaid if second => "\\S*",
                    // At the end of the format a lazy match would take nothing.
                    Flag::Unsaid if i + 1 == of.len() => ".*",
                    Flag::Unsaid => ".*?",
                    Flag::Regex(inner) => inner,
                };
                if let Flag::Regex(inner) = flag {
                    group = group.saturating_add(groups(inner));
                }
                out.push('(');
                out.push_str(inner);
                out.push(')');
                proof! {
                    reveal_strlit("(");
                    reveal_strlit(")");
                    assert(inner@ == column_with(*flag, second, i == of@.len() - 1));
                    if let Flag::Regex(pattern) = flag {
                        lemma_groups_bound(
                            pattern@,
                            meaning::Within { classes: 0, first: false, quoted: false },
                        );
                    }
                    assert(out@ =~= was + ("("@ + inner@ + ")"@));
                    assert forall|j: int| 0 <= j < fields@.len() implies (#[trigger] fields@[j]).1
                        == at_most(group_at(of@, column_places(of@, (i + 1) as nat)[j])) by {
                        if j < before.len() {
                            assert(fields@[j] == before[j]);
                            assert(column_places(of@, (i + 1) as nat)[j] == places[j]);
                        }
                    }
                }
            }
        }
        proof! {
            assert forall|j: int| 0 <= j < fields@.len() implies (#[trigger] fields@[j]).0@
                == piece_name(of@[column_places(of@, (i + 1) as nat)[j]]) by {
                if j < before.len() {
                    assert(fields@[j] == before[j]);
                    assert(column_places(of@, (i + 1) as nat)[j] == places[j]);
                }
            }
            assert forall|j: int| 0 <= j < fields@.len() implies (#[trigger] fields@[j]).1
                == at_most(group_at(of@, column_places(of@, (i + 1) as nat)[j])) by {
                if j < before.len() {
                    assert(fields@[j] == before[j]);
                    assert(column_places(of@, (i + 1) as nat)[j] == places[j]);
                }
            }
        }
        i += 1;
    }
    // A `String` in memory has at most `usize::MAX` characters, and no more groups.
    let length = out.as_str().unicode_len();
    proof! {
        assert(groups_before(of@, of@.len()) <= length);
        assert forall|j: int| 0 <= j < fields@.len() implies (#[trigger] fields@[j]).1 == group_at(
            of@,
            column_places(of@, of@.len())[j],
        ) by {
            let n = column_places(of@, of@.len())[j];
            lemma_groups_grow(of@, (n + 1) as nat, of@.len());
            lemma_column_places(of@, of@.len());
        }
    }
    let _ = length;
    (out, fields)
}

/// Whether a format has a column of which no page says what it takes.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == has_unsaid(of@),
)]
fn unsaid(of: &[Piece]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int|
                0 <= j < i ==> !(#[trigger] of@[j] matches Piece::Column(_, Flag::Unsaid)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if matches!(of[i], Piece::Column(_, Flag::Unsaid)) {
            return true;
        }
        i += 1;
    }
    false
}

/// How many of a command's aggregates over the table each is made of, one inside the
/// other. One inside another stands before it.
#[verus_spec(r =>
    requires
        windows_read(windows@),
    ensures
        r@.len() == windows@.len(),
        forall|k: int| 0 <= k < windows@.len() ==> #[trigger] r@[k] <= k,
        forall|k: int, j: int|
            0 <= k < windows@.len() && 0 <= j < windows@.len() && #[trigger] reads_window(
                windows@,
                k,
                j,
            ) ==> r@[j] < r@[k],
)]
fn levels(windows: &[Window]) -> Vec<usize> {
    let mut levels: Vec<usize> = Vec::with_capacity(windows.len());
    let mut k = 0;
    #[verus_spec(
        invariant
            windows_read(windows@),
            k <= windows@.len(),
            levels@.len() == k,
            forall|a: int| 0 <= a < k ==> #[trigger] levels@[a] <= a,
            forall|a: int, j: int|
                0 <= a < k && 0 <= j < windows@.len() && #[trigger] reads_window(windows@, a, j)
                    ==> levels@[j] < levels@[a],
        decreases windows@.len() - k,
    )]
    while k < windows.len() {
        let mut level = 0;
        let mut open: Vec<&Part> = Vec::new();
        if let Some(of) = &windows[k].of {
            open.push(of);
        }
        proof! {
            if let Some(root) = windows@[k as int].of {
                assert forall|j: int|
                    0 <= j < k && mentions(root, (#[trigger] windows@[j]).column@) implies exists|
                    i: int,
                |
                    0 <= i < open@.len() && mentions(
                        *#[trigger] open@[i],
                        windows@[j].column@,
                    ) by {
                    assert(*open@[0] == root);
                }
            }
        }
        #[verus_spec(
            invariant
                windows_read(windows@),
                k < windows@.len(),
                levels@.len() == k,
                level <= k,
                forall|a: int| 0 <= a < k ==> #[trigger] levels@[a] <= a,
                // What an expression reads is counted, or is still on the stack.
                forall|j: int|
                    0 <= j < k && (windows@[k as int].of matches Some(root) && mentions(
                        root,
                        (#[trigger] windows@[j]).column@,
                    )) ==> level > levels@[j] || exists|i: int|
                        0 <= i < open@.len() && mentions(
                            *#[trigger] open@[i],
                            windows@[j].column@,
                        ),
            decreases load(open@),
        )]
        while open.len() > 0 {
            proof_decl! { let ghost before = open@; }
            if let Some(next) = open.pop() {
                proof_decl! { let ghost rest = open@; }
                if let Says::Column(name, _) = &next.says {
                    let mut j = 0;
                    proof_decl! { let ghost level_before = level; }
                    #[verus_spec(
                        invariant
                            k < windows@.len(),
                            levels@.len() == k,
                            j <= k,
                            level_before <= level <= k,
                            forall|a: int| 0 <= a < k ==> #[trigger] levels@[a] <= a,
                            forall|a: int|
                                0 <= a < j && (#[trigger] windows@[a]).column@ == name@ ==> level
                                    > levels@[a],
                        decreases k - j,
                    )]
                    while j < levels.len() {
                        if windows[j].column == *name && level <= levels[j] {
                            level = levels[j] + 1;
                        }
                        j += 1;
                    }
                }
                let mut more = inside(next);
                proof_decl! { let ghost inner = more@; }
                open.append(&mut more);
                proof! {
                    assert(open@ =~= rest + inner);
                    assert(before =~= rest.push(next));
                    assert(before.drop_last() =~= rest);
                    lemma_load_add(rest, inner);
                    lemma_load_parts(*next, inner);
                    assert forall|j: int|
                        0 <= j < k && (windows@[k as int].of matches Some(root) && mentions(
                            root,
                            (#[trigger] windows@[j]).column@,
                        )) implies level > levels@[j] || exists|i: int|
                        0 <= i < open@.len() && mentions(
                            *#[trigger] open@[i],
                            windows@[j].column@,
                        ) by {
                        let column = windows@[j].column@;
                        if level <= levels@[j] {
                            let i = choose|i: int|
                                0 <= i < before.len() && mentions(*#[trigger] before[i], column);
                            if i < rest.len() {
                                assert(open@[i] == before[i]);
                            } else {
                                assert(before[i] == next);
                                lemma_mentions_parts(*next, column);
                                let a = choose|a: int|
                                    0 <= a < parts_of(*next).len() && mentions(
                                        #[trigger] parts_of(*next)[a],
                                        column,
                                    );
                                assert(inner.map_values(|part: &Part| *part)[a] == *inner[a]);
                                assert(open@[rest.len() + a] == inner[a]);
                            }
                        }
                    }
                }
            }
        }
        levels.push(level);
        proof! {
            assert forall|j: int|
                0 <= j < windows@.len() && #[trigger] reads_window(windows@, k as int, j)
                    implies levels@[j]
                < level by {
                assert(j < k);
                let root = windows@[k as int].of->Some_0;
                assert(mentions(root, windows@[j].column@));
                assert(open@.len() == 0);
            }
            assert forall|a: int, j: int|
                0 <= a < k + 1 && 0 <= j < windows@.len() && #[trigger] reads_window(windows@, a, j)
                    implies levels@[j]
                < levels@[a] by {
                assert(j < a);
            }
        }
        k += 1;
    }
    levels
}

#[verus_verify]
impl Making<'_, '_> {
    /// A value of a command that only copies, orders or is a key.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            gives_kept(*final(self), found@, r, *part),
    )]
    pub(super) fn kept(&mut self, part: &Part, found: &[Term]) -> Term {
        aside(part, self.session);
        let lower = self.lower(found);
        let r = lower.kept(part);
        proof! {
            let of = hunting(*self);
            assert forall|w: World, here: Scope, values: Seq<Value>|
                carries(w, names_of(*self)) && plain(here) && #[trigger] found_at(w, found@, values)
            implies #[trigger] worth(
                w,
                r,
                here,
                meaning::kept(on(hunted(ground(w), of), here.row, values), *part),
            ) by {
                lemma_asked(lower, of, w, here, values);
            }
        }
        r
    }

    /// A value of a command that is computed with.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            gives_value(*final(self), found@, r, *part),
    )]
    pub(super) fn computed(&mut self, part: &Part, found: &[Term]) -> Term {
        aside(part, self.session);
        let lower = self.lower(found);
        let r = lower.value(part);
        proof! {
            let of = hunting(*self);
            assert forall|w: World, here: Scope, values: Seq<Value>|
                carries(w, names_of(*self)) && plain(here) && #[trigger] found_at(w, found@, values)
            implies #[trigger] worth(
                w,
                r,
                here,
                meaning::value(on(hunted(ground(w), of), here.row, values), *part),
            ) by {
                lemma_asked(lower, of, w, here, values);
            }
        }
        r
    }

    /// The condition of an expression, which is all of a filter or `alone` in one.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            meets(*final(self), found@, r, *part, alone),
    )]
    pub(super) fn condition(&mut self, part: &Part, alone: bool, found: &[Term]) -> Predicate {
        aside(part, self.session);
        let lower = self.lower(found);
        let r = lower.holds(part, alone);
        proof! {
            let of = hunting(*self);
            assert forall|w: World, here: Scope, values: Seq<Value>|
                carries(w, names_of(*self)) && plain(here) && #[trigger] found_at(w, found@, values)
            implies #[trigger] true_when(
                w,
                r,
                here,
                meaning::holds(on(hunted(ground(w), of), here.row, values), *part, alone),
            ) by {
                lemma_asked(lower, of, w, here, values);
            }
        }
        r
    }

    /// Sets columns beside those of a table.
    #[verus_spec(r =>
        ensures
            set@.len() == 0 ==> r == plan,
            set@.len() > 0
                ==> exists|bare: opentide_semantics::json::Json| #[trigger] dressed(r.formal(),
                    bare)
                && is_node(bare, "map"@, seq![("input"@, plan.formal()), ("set"@,
                    each_pair(set@))]),
    )]
    pub(super) fn with(&self, plan: Plan, set: Vec<(String, Term)>, at: ByteSpan) -> Plan {
        if set.is_empty() {
            return plan;
        }
        proof_decl! { let ghost (from, all) = (plan.formal(), set@); }
        let made = plan.map(set);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert(is_node(bare, "map"@, seq![("input"@, from), ("set"@, each_pair(all))]));
        }
        r
    }

    /// Puts what a command's expressions read of the whole table below it, an aggregate
    /// after those it reads.
    // Proved in `stepped`, but where a window gives the least or the greatest over the table:
    // there every row of the node picks for itself among values that stand alike, and the
    // meaning has one order for all of them.
    // unproved(pending #5731): `overall_min` and `overall_max`, see `lemma_agg_value`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
        ensures
            goes_on(*final(self), *old(self)),
            neat(knows(*final(known))),
            may_be_put(knows(*old(known)), knows(*final(known))),
            makes(r.formal(), plan.formal(), names_of(*final(self)), found@,
                widens(hunting(*final(self)), stage.windows@, knows(*old(known)),
                    knows(*final(known)))),
    )]
    pub(super) fn windowed(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        found: &[Term],
    ) -> Plan {
        self.stepped(plan, known, stage, found)
    }

    /// The same, level by level.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
        ensures
            goes_on(*final(self), *old(self)),
            neat(knows(*final(known))),
            may_be_put(knows(*old(known)), knows(*final(known))),
            (forall|k: int|
                0 <= k < stage.windows@.len() ==> !((#[trigger] stage.windows@[k]).gives is Min
                    || stage.windows@[k].gives is Max)) ==> makes(
                r.formal(),
                plan.formal(),
                names_of(*final(self)),
                found@,
                widens(
                    hunting(*final(self)),
                    stage.windows@,
                    knows(*old(known)),
                    knows(*final(known)),
                ),
            ),
    )]
    fn stepped(&mut self, plan: Plan, known: &mut Known, stage: &Stage, found: &[Term]) -> Plan {
        let at = stage.at;
        let levels = levels(&stage.windows);
        proof_decl! {
            let ghost from = plan.formal();
            let ghost k0 = knows(*known);
            let ghost windows = stage.windows@;
            let ghost names = names_of(*self);
            let ghost of = hunting(*self);
            let ghost terms = found@;
            // A level has four steps: the columns of an order, the whole table, the same
            // columns again, and the rows up to each.
            let ghost steps = Seq::new(
                windows.len(),
                |k: int|
                    (4 * levels@[k] + if windows[k].so_far {
                        3int
                    } else {
                        1int
                    }) as nat,
            );
            let ghost plain_ones = forall|k: int|
                0 <= k < windows.len() ==> !((#[trigger] windows[k]).gives is Min
                    || windows[k].gives is Max);
        }
        let mut plan = plan;
        let mut left = stage.windows.len();
        let mut level: usize = 0;
        proof! {
            lemma_waiting_all(levels@, levels@.len());
            lemma_none_made(of, windows, steps, k0);
            lemma_itself(from, names, terms, done(of, windows, steps, 0, k0, k0));
        }
        #[verus_spec(
            invariant
                goes_on(*self, *old(self)),
                names == names_of(*self),
                of == hunting(*self),
                terms == found@,
                windows == stage.windows@,
                windows_read(windows),
                neat(knows(*known)),
                may_be_put(k0, knows(*known)),
                levels@.len() == windows.len(),
                forall|k: int| 0 <= k < windows.len() ==> #[trigger] levels@[k] <= k,
                steps == Seq::new(
                    windows.len(),
                    |k: int|
                        (4 * levels@[k] + if windows[k].so_far {
                            3int
                        } else {
                            1int
                        }) as nat,
                ),
                plain_ones == forall|k: int|
                    0 <= k < windows.len() ==> !((#[trigger] windows[k]).gives is Min
                        || windows[k].gives is Max),
                level <= windows.len(),
                left == waiting(levels@, level as int, 0, levels@.len()),
                plain_ones ==> makes(
                    plan.formal(),
                    from,
                    names,
                    terms,
                    done(of, windows, steps, (4 * level) as nat, k0, knows(*known)),
                ),
            decreases windows.len() + 1 - level,
        )]
        while left > 0 {
            proof! {
                lemma_waiting_some(levels@, level as int, levels@.len());
                let k = choose|k: int| 0 <= k < levels@.len() && #[trigger] levels@[k] >= level;
                assert(levels@[k] <= k);
            }
            let mut all: Vec<Aggregate> = Vec::new();
            let mut so_far: Vec<Aggregate> = Vec::new();
            let mut unread: Vec<(String, Term)> = Vec::new();
            proof_decl! {
                let ghost mut whole_batch = Seq::<Window>::empty();
                let ghost mut whole_ids = Seq::<int>::empty();
                let ghost mut run_batch = Seq::<Window>::empty();
                let ghost mut run_ids = Seq::<int>::empty();
            }
            let mut i = 0;
            #[verus_spec(
                invariant
                    goes_on(*self, *old(self)),
                    names == names_of(*self),
                    of == hunting(*self),
                    terms == found@,
                    windows == stage.windows@,
                    windows_read(windows),
                    levels@.len() == windows.len(),
                    i <= windows.len(),
                    level < windows.len(),
                    left == waiting(levels@, level as int, i as int, levels@.len()),
                    unread@.len() == 0,
                    taken_of(windows, levels@, level, false, i as int, whole_batch, whole_ids),
                    taken_of(windows, levels@, level, true, i as int, run_batch, run_ids),
                    all@.len() == whole_batch.len(),
                    so_far@.len() == run_batch.len(),
                    forall|a: int|
                        0 <= a < all@.len() ==> aggregates(
                            names,
                            of,
                            terms,
                            (#[trigger] all@[a]).formal(),
                            whole_batch[a],
                        ),
                    forall|a: int|
                        0 <= a < so_far@.len() ==> aggregates(
                            names,
                            of,
                            terms,
                            (#[trigger] so_far@[a]).formal(),
                            run_batch[a],
                        ),
                decreases windows.len() - i,
            )]
            while i < stage.windows.len() {
                let window = &stage.windows[i];
                proof! { lemma_waiting_step(levels@, level as int, i as int, levels@.len()); }
                if levels[i] == level {
                    left = left.saturating_sub(1);
                    match self.table_wide(window, found) {
                        Some(made) => {
                            proof_decl! { let ghost bare = made.formal(); }
                            let made = made.at(self.session.place(at), self.session.via());
                            proof! {
                                lemma_agg_dressed(names, of, terms, made.formal(), bare, *window);
                            }
                            if window.so_far {
                                proof! {
                                    lemma_picked_more(
                                        windows, levels@, level, true, i as int, run_batch, run_ids,
                                    );
                                    lemma_picked_same(
                                        windows,
                                        levels@,
                                        level,
                                        false,
                                        i as int,
                                        whole_batch,
                                        whole_ids,
                                    );
                                    run_batch = run_batch.push(*window);
                                    run_ids = run_ids.push(i as int);
                                }
                                so_far.push(made);
                            } else {
                                proof! {
                                    lemma_picked_more(
                                        windows,
                                        levels@,
                                        level,
                                        false,
                                        i as int,
                                        whole_batch,
                                        whole_ids,
                                    );
                                    lemma_picked_same(
                                        windows, levels@, level, true, i as int, run_batch, run_ids,
                                    );
                                    whole_batch = whole_batch.push(*window);
                                    whole_ids = whole_ids.push(i as int);
                                }
                                all.push(made);
                            }
                        }
                        None => {
                            proof! {
                                assert(windows[i as int].of is Some
                                    || windows[i as int].gives is Count);
                            }
                            let of = self.box_term(&window.name, Why::Unsupported, at);
                            unread.push((window.column.clone(), of));
                        }
                    }
                } else {
                    proof! {
                        lemma_picked_same(
                            windows, levels@, level, false, i as int, whole_batch, whole_ids,
                        );
                        lemma_picked_same(
                            windows, levels@, level, true, i as int, run_batch, run_ids,
                        );
                    }
                }
                i += 1;
            }
            proof! { lemma_waiting_end(levels@, level as int, levels@.len()); }
            plan = self.with(plan, unread, at);
            proof_decl! { let ghost (all_aggs, run_aggs) = (all@, so_far@); }
            proof_decl! {
                let ghost (first, k1) = (plan.formal(), knows(*known));
            }
            plan = self.over(plan, known, all, Frame::All, at);
            proof_decl! {
                let ghost (second, k2) = (plan.formal(), knows(*known));
            }
            // What the first `over` says is about the names of the lowering as it left it.
            proof! { assert(names_of(*self) == names && hunting(*self) == of); }
            plan = self.over(plan, known, so_far, Frame::Rows(None, Some(0)), at);
            proof! { assert(names_of(*self) == names && hunting(*self) == of); }
            proof! {
                let k3 = knows(*known);
                if plain_ones {
                    lemma_picked_batch(
                        names, of, terms, all_aggs, windows, levels@, level, false, Frame::All,
                        whole_batch, whole_ids,
                    );
                    lemma_picked_batch(
                        names, of, terms, run_aggs, windows, levels@, level, true,
                        Frame::Rows(None, Some(0i64)), run_batch, run_ids,
                    );
                    assert(batch_of(names, of, terms, all_aggs, whole_batch, Frame::All));
                    assert(batch_of(
                        names,
                        of,
                        terms,
                        run_aggs,
                        run_batch,
                        Frame::Rows(None, Some(0i64)),
                    ));
                    lemma_level(
                        plan.formal(), second, first, from, names, terms, of, windows, levels@,
                        level, steps, k0, k1, k2, k3, whole_batch, whole_ids, run_batch, run_ids,
                    );
                }
            }
            level = level.saturating_add(1);
        }
        proof! {
            lemma_waiting_some(levels@, level as int, levels@.len());
            if plain_ones {
                let kn = knows(*known);
                let m = (4 * level) as nat;
                let last = widens(of, windows, k0, kn);
                assert forall|w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
                    carries(w, names) && #[trigger] done(of, windows, steps, m, k0, kn)(
                        w,
                        found,
                        rows,
                        out,
                    ) implies last(w, found, rows, out) by {
                    let s = hunted(ground(w), of);
                    assert forall|k: int| 0 <= k < windows.len() implies #[trigger] steps[k]
                        < m by {
                        assert(levels@[k] < level);
                    }
                    assert forall|k: int, j: int|
                        0 <= k < windows.len() && 0 <= j < windows.len()
                            && #[trigger] reads_window(windows, k, j) implies steps[j]
                        < steps[k] by {
                        assert(levels@[j] < levels@[k]);
                    }
                    lemma_all_made(
                        s,
                        windows,
                        found,
                        steps,
                        m,
                        flow_of(s, k0, rows),
                        flow_of(s, kn, out),
                    );
                }
                lemma_made_less(
                    plan.formal(),
                    from,
                    names,
                    terms,
                    done(of, windows, steps, m, k0, kn),
                    last,
                );
            }
        }
        plan
    }

    /// One aggregate over the table; `None` where it has no value to read.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            r is None <==> !(of.gives is Count) && of.of is None,
            r matches Some(made) ==> aggregates(
                names_of(*final(self)),
                hunting(*final(self)),
                found@,
                made.formal(),
                *of,
            ),
    )]
    fn table_wide(&mut self, of: &Window, found: &[Term]) -> Option<Aggregate> {
        let mut value = None;
        if let Some(part) = &of.of {
            value = Some(self.computed(part, found));
        }
        proof_decl! { let ghost read = value; }
        let gives = match (of.gives, value) {
            (Whole::Count, _) => Agg::Rows,
            (Whole::Sum, Some(value)) => Agg::Sum(value),
            (Whole::Min, Some(value)) => Agg::Min(value),
            (Whole::Max, Some(value)) => Agg::Max(value),
            (Whole::Mean, Some(value)) => Agg::Avg(value),
            _ => return None,
        };
        proof_decl! { let ghost word = gives; }
        let made = Aggregate::new(&of.column, gives);
        proof_decl! { let ghost bare = made.formal(); }
        // The sum of nothing is 0.
        let made = if matches!(of.gives, Whole::Sum) {
            made.with("empty", int(0))
        } else {
            made
        };
        proof! {
            lemma_made_aggregate(made.formal(), bare, *of, word);
            let (names, hunt) = (names_of(*self), hunting(*self));
            let term = if of.gives is Count {
                None
            } else {
                read
            };
            if !(of.gives is Count) {
                let (value, part) = (read->Some_0, of.of->Some_0);
                assert(gives_value(*self, found@, value, part));
                assert(reads_value(names, hunt, found@, value, part)) by {
                    assert forall|w: World, here: Scope, values: Seq<Value>|
                        carries(w, names) && plain(here) && #[trigger] found_at(w, found@, values)
                        implies #[trigger] worth(
                        w,
                        value,
                        here,
                        meaning::value(on(hunted(ground(w), hunt), here.row, values), part),
                    ) by {}
                }
            }
            assert(agg_is(made.formal(), *of, term));
        }
        Some(made)
    }

    /// The aggregates of one reach, in the order of the table.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            frame == Frame::All || frame == Frame::Rows(None, Some(0i64)),
        ensures
            goes_on(*final(self), *old(self)),
            neat(knows(*final(known))),
            knows(*final(known)) == if aggs@.len() == 0 {
                knows(*old(known))
            } else {
                put_in_order(knows(*old(known)))
            },
            forall|terms: Seq<Term>, batch: Seq<Window>| #[trigger] batch_of(names_of(*final(self)),
                hunting(*final(self)), terms, aggs@, batch, frame)
                ==> makes(r.formal(), plan.formal(), names_of(*final(self)), terms,
                    put_then_batched(
                        hunting(*final(self)),
                        batch,
                        knows(*old(known)),
                        knows(*final(known)),
                    )),
    )]
    fn over(
        &mut self,
        plan: Plan,
        known: &mut Known,
        aggs: Vec<Aggregate>,
        frame: Frame,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (from, k, list) = (plan.formal(), knows(*known), aggs@);
            let ghost (names, of) = (names_of(*self), hunting(*self));
        }
        if aggs.is_empty() {
            proof! {
                assert forall|terms: Seq<Term>, batch: Seq<Window>| #[trigger] batch_of(
                    names,
                    of,
                    terms,
                    list,
                    batch,
                    frame,
                ) implies makes(from, from, names, terms, put_then_batched(of, batch, k, k)) by {
                    lemma_unchanged(from, names, terms, of, batch, k);
                }
            }
            return plan;
        }
        let plan = self.ordered(plan, known, at);
        proof_decl! { let ghost (mid, l) = (plan.formal(), knows(*known)); }
        let order = self.order(known, at);
        proof_decl! { let ghost by = order; }
        let node = plan.window(Per::None, order, frame, aggs);
        proof_decl! { let ghost bare = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|terms: Seq<Term>, batch: Seq<Window>| #[trigger] batch_of(
                names,
                of,
                terms,
                list,
                batch,
                frame,
            ) implies makes(r.formal(), from, names, terms, put_then_batched(of, batch, k, l)) by {
                assert(seq![
                    ("input"@, mid),
                    ("partition"@, crate::made::each(Seq::<Term>::empty())),
                ]
                    + Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty()
                    + seq![("order"@, by.formal())]
                    + seq![("frame"@, frame.formal())] + seq![("aggs"@, crate::made::each(list))]
                    =~= seq![
                    ("input"@, mid),
                    ("partition"@, crate::made::each(Seq::<Term>::empty())),
                    ("order"@, by.formal()),
                    ("frame"@, frame.formal()),
                    ("aggs"@, crate::made::each(list)),
                ]);
                lemma_window_makes(
                    r.formal(), bare, mid, names, of, terms, l, by, frame, frame is Rows, list,
                    batch,
                );
                assert(makes(mid, from, names, terms, puts_beside(of, k, l)));
                lemma_put_and_batched(r.formal(), mid, from, names, terms, of, batch, k, l);
            }
        }
        r
    }

    /// `filter x`: the rows that meet it.
    // unproved(pending #5731): a hunt's stages come next
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
            stage.does == Does::Filter(*part),
        ensures
            goes_on(*final(self), *old(self)),
            neat(knows(*final(known))),
            may_be_put(knows(*old(known)), knows(*final(known))),
            makes(r.formal(), plan.formal(), names_of(*final(self)), found@,
                commands(hunting(*final(self)), *stage, knows(*old(known)), knows(*final(known)))),
    )]
    pub(super) fn filter(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        part: &Part,
        found: &[Term],
    ) -> Plan {
        proof_decl! { let ghost (from, k) = (plan.formal(), knows(*old(known))); }
        let meets = self.condition(part, true, found);
        let plan = self.windowed(plan, known, stage, found);
        proof_decl! { let ghost (wide, test) = (plan.formal(), meets); }
        let made = plan.filter(meets);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(self.session.place(stage.at), self.session.via());
        proof! {
            let (of, all, terms, l) = (hunting(*self), names_of(*self), found@, knows(*known));
            lemma_filtered(r.formal(), bare, wide, all, terms, of, test, *part, l);
            lemma_commands(r.formal(), wide, from, all, terms, of, *stage, k, l, l);
        }
        r
    }

    /// `columns a, b = x`: these columns and no others.
    #[verifier::spinoff_prover]
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
            stage.does matches Does::Columns(of) && of@ == sets@,
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& may_be_put(knows(*old(known)), knows(*final(known)))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    pub(super) fn columns(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        sets: &[Set],
        found: &[Term],
    ) -> Result<Plan, Refused> {
        let listed = names(sets);
        proof! {
            assert(listed@.map_values(|name: String| name@) =~= set_names(sets@));
        }
        if !named_once(&listed) {
            return Err((plan, "columns", Why::Unsupported));
        }
        let mut set: Vec<(String, Term)> = Vec::with_capacity(sets.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sets@.len(),
                set@.len() == i,
                goes_on(*self, *old(self)),
                *known == *old(known),
                forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == sets@[k].name@,
                forall|k: int|
                    0 <= k < i ==> gives_kept(*self, found@, (#[trigger] set@[k]).1,
                        sets@[k].value),
            decreases sets@.len() - i,
        ))]
        while i < sets.len() {
            set.push((sets[i].name.clone(), self.kept(&sets[i].value, found)));
            i += 1;
        }
        proof_decl! { let ghost (from, k, mine) = (plan.formal(), knows(*known), set@); }
        let plan = self.windowed(plan, known, stage, found);
        proof_decl! { let ghost (wide, l) = (plan.formal(), knows(*known)); }
        // What orders the rows stays beside them.
        let mut keep = Vec::new();
        self.carried(known, &mut set, &mut keep, stage.at);
        proof_decl! { let ghost (all, keeps) = (set@, keep@); }
        proof! { assert(keeps.skip(0) =~= keeps); }
        let made = plan.project(set, keep);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(self.session.place(stage.at), self.session.via());
        proof! {
            lemma_columns(
                r.formal(), bare, wide, from, names_of(*self), found@, hunting(*self), *stage,
                sets@, mine, all, keeps, k, l,
            );
        }
        Ok(r)
    }

    /// `let a = x`: new columns beside the row's own.
    #[verifier::spinoff_prover]
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
            stage.does matches Does::Let(of, expanded) && of@ == sets@ && expanded@ == expand@,
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    pub(super) fn assign(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        sets: &[Set],
        expand: &[String],
        found: &[Term],
    ) -> Result<Plan, Refused> {
        let names = names(sets);
        proof! {
            assert(names@.map_values(|name: String| name@) =~= set_names(sets@));
        }
        if !named_once(&names) {
            return Err((plan, "let", Why::Unsupported));
        }
        let mut set: Vec<(String, Term)> = Vec::with_capacity(sets.len());
        let mut expanded: Vec<(String, String)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= sets@.len(),
                set@.len() == i,
                goes_on(*self, *old(self)),
                *known == *old(known),
                forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == sets@[k].name@,
                forall|k: int|
                    0 <= k < i ==> assigned_term(*self, found@, (#[trigger] set@[k]).1, sets@[k],
                        expand@),
                opening(expanded@).columns == picked(sets@, expand@, i as nat),
            decreases sets@.len() - i,
        ))]
        while i < sets.len() {
            let name = &sets[i].name;
            proof_decl! { let ghost before = expanded@; }
            let made = if has(expand, name) {
                expanded.push((name.clone(), name.clone()));
                self.computed(&sets[i].value, found)
            } else {
                self.kept(&sets[i].value, found)
            };
            proof! {
                assert(is_expanded(expand@, sets@[i as int].name@) == exists|j: int|
                    0 <= j < expand@.len() && (#[trigger] expand@[j])@ == name@);
                assert(opening(expanded@).columns =~= picked(sets@, expand@, (i + 1) as nat));
            }
            set.push((name.clone(), made));
            i += 1;
        }
        proof_decl! { let ghost (from, k, all) = (plan.formal(), knows(*known), set@); }
        let plan = self.windowed(plan, known, stage, found);
        proof_decl! { let ghost (wide, l) = (plan.formal(), knows(*known)); }
        proof! {
            assert forall|i: int| 0 <= i < names@.len() implies
                is_plain((#[trigger] names@[i])@) by {
                lemma_usable(set_names(sets@), i);
                assert(set_names(sets@)[i] == names@[i]@);
            }
        }
        let plan = self.shield(plan, known, &names, stage.at);
        proof_decl! { let ghost (shielded, m) = (plan.formal(), knows(*known)); }
        let made = plan.map(set);
        proof_decl! { let ghost bare = made.formal(); }
        let mut plan = made.at(self.session.place(stage.at), self.session.via());
        proof_decl! { let ghost mapped_plan = plan.formal(); }
        proof_decl! { let ghost mut spread_bare = mapped_plan; }
        proof_decl! { let ghost columns = expanded@; }
        if !expanded.is_empty() {
            // Measured: an empty array leaves no row.
            let made = plan.expand(expanded, DropKeep::Drop, DropKeep::Drop, Maps::One);
            proof! { spread_bare = made.formal(); }
            plan = made.at(self.session.place(stage.at), self.session.via());
        }
        proof! {
            assert(keeps_order(m, names@));
            assert forall|j: int| 0 <= j < sets@.len() implies (#[trigger] names@[j])@
                == sets@[j].name@ by {
                assert(names@.map_values(|n: String| n@)[j] == names@[j]@);
                assert(set_names(sets@)[j] == sets@[j].name@);
            }
            lemma_assign(
                plan.formal(), spread_bare, mapped_plan, bare, shielded, wide, from,
                    names_of(*self),
                found@, hunting(*self), *stage, sets@, expand@, all, columns, names@, k, l, m,
            );
        }
        Ok(plan)
    }

    /// `sort a, -b`: each key is a column of its own.
    // unproved(pending #5731): a key over MOST_COPIED, of no known kind, that gives a list of
    // one text is lower-cased, which the meaning does not (`rows_told::commands::large_alike`)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
            stage.does matches Does::Sort(of) && of@ == keys@,
            forall|i: int| 0 <= i < keys@.len() ==> reads_written((#[trigger] keys@[i]).0),
        ensures
            goes_on(*final(self), *old(self)),
            neat(knows(*final(known))),
            neat(after_knows(knows(*final(known)), stage.does)),
            may_be_put(knows(*old(known)), knows(*final(known))),
            makes(r.formal(), plan.formal(), names_of(*final(self)), found@,
                commands(hunting(*final(self)), *stage, knows(*old(known)),
                    after_knows(knows(*final(known)), stage.does))),
    )]
    pub(super) fn sort(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        keys: &[(Part, bool)],
        found: &[Term],
    ) -> Plan {
        let at = stage.at;
        let mut values = Vec::new();
        let mut set: Vec<(String, Term)> = Vec::with_capacity(keys.len());
        let mut i = 0;
        proof_decl! {
            let ghost mut places: Seq<int> = Seq::empty();
            let ghost mut large: Seq<bool> = Seq::empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                set@.len() == i,
                large.len() == i,
                goes_on(*self, *old(self)),
                *known == *old(known),
                forall|k: int| 0 <= k < i
                    ==> (#[trigger] set@[k]).0@ == nth_name("$sort"@, k as nat),
                forall|k: int|
                    0 <= k < i ==> sort_made(*self, found@, (#[trigger] set@[k]).1, keys@[k].0,
                        k as nat, large[k]),
                values_made(*self, found@, values@, places, keys@, i as int),
                forall|k: int| 0 <= k < i && #[trigger] large[k] ==> places.contains(k),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let part = &keys[i].0;
            let kind = kind_of(part);
            let value = self.kept(part, found);
            proof_decl! { let ghost (given, before, was) = (value, values@, places); }
            let value = self.once(value, kind.is_none(), i, at, &mut values);
            proof_decl! { let ghost read = value; }
            let term = self.sort_term(value, kind, at);
            proof! {
                let big = values@.len() != before.len();
                if big {
                    places = was.push(i as int);
                }
                lemma_sort_step(
                    *self, found@, given, read, term, kind, keys@, i as int, before, values@, was,
                    places,
                );
                let old_large = large;
                large = large.push(big);
                assert forall|k: int| 0 <= k < i + 1 && #[trigger] large[k] implies places.contains(
                    k,
                ) by {
                    if k < i {
                        assert(old_large[k]);
                        let j = choose|j: int| 0 <= j < was.len() && was[j] == k;
                        assert(places[j] == k);
                    } else {
                        assert(places[was.len() as int] == k);
                    }
                }
            }
            set.push((numbered("$sort", i), term));
            i += 1;
        }
        proof_decl! { let ghost (from, k, mine, some) = (plan.formal(), knows(*known), set@,
            values@); }
        let plan = self.windowed(plan, known, stage, found);
        proof_decl! { let ghost (wide, l) = (plan.formal(), knows(*known)); }
        let plan = self.with(plan, values, at);
        proof_decl! { let ghost beside = plan.formal(); }
        let made = plan.map(set);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            lemma_sort(
                r.formal(), bare, beside, wide, from, names_of(*self), found@, hunting(*self),
                *stage, keys@, mine, some, places, large, k, l,
            );
        }
        r
    }

    /// A value that a command writes `twice`: one that is large is a column of its own
    /// before the command, which `n` tells from the others.
    #[verus_spec(r =>
        ensures
            r == value && final(values)@ == old(values)@ || {
                let column = nth_name("$value"@, n as nat);
                &&& final(values)@ == old(values)@.push((final(values)@.last().0, value))
                &&& final(values)@.last().0@ == column
                &&& reads_column(r, column)
            },
    )]
    pub(super) fn once(
        &self,
        value: Term,
        twice: bool,
        n: usize,
        at: ByteSpan,
        values: &mut Vec<(String, Term)>,
    ) -> Term {
        if !twice || size(value.draft()) <= MOST_COPIED {
            return value;
        }
        let column = numbered("$value", n);
        let field = Term::field(&column, None);
        proof_decl! { let ghost (name, bare) = (column@, field.formal()); }
        let read = self.term_at(field, at);
        values.push((column, value));
        proof! {
            assert(values@.drop_last() =~= old(values)@);
            lemma_field_read(read, bare, name);
        }
        read
    }

    /// `limit n`, 10 with no number: the first rows in the order of the table.
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
        ensures
            goes_on(*final(self), *old(self)),
            neat(knows(*final(known))),
            neat(after_knows(knows(*final(known)), Does::Limit(number))),
            may_be_put(knows(*old(known)), knows(*final(known))),
            forall|terms: Seq<Term>|
                #[trigger] makes(r.formal(), plan.formal(), names_of(*final(self)),
                terms, does_so(hunting(*final(self)), Does::Limit(number), knows(*old(known)),
                    after_knows(knows(*final(known)), Does::Limit(number)))),
    )]
    pub(super) fn limit(
        &mut self,
        plan: Plan,
        known: &mut Known,
        number: Option<u32>,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (from, k) = (plan.formal(), knows(*known));
        }
        let (limit, over) = match number {
            Some(n) => (Limit::stated(n), n > MOST_RESULTS),
            None => (Limit::by(From::Default, LIMIT_ROWS), false),
        };
        proof_decl! {
            let ghost count = limit.formal();
            let ghost first: nat = match number {
                Some(n) => n as nat,
                None => 10,
            };
        }
        proof! {
            match number {
                Some(n) => { lemma_count_stated(n, count); },
                None => { lemma_count_set(LIMIT_ROWS, From::Default, count); },
            }
        }
        let plan = self.ordered(plan, known, at);
        proof_decl! { let ghost (wide, l) = (plan.formal(), knows(*known)); }
        let order = self.order(known, at);
        proof_decl! { let ghost by = order; }
        let node = plan.keep(limit, Per::None, order);
        proof_decl! { let ghost bare = node.formal(); }
        let mut plan = node.at(self.session.place(at), self.session.via());
        proof! {
            let (names, of) = (names_of(*self), hunting(*self));
            lemma_kept_in_order(bare, wide, names, of, l, count, first, by);
            assert forall|terms: Seq<Term>| #[trigger]
                makes(plan.formal(), wide, names, terms, firsts(of, l, first)) by {
                lemma_placed(plan.formal(), bare, wide, names, terms, firsts(of, l, first));
            }
        }
        proof_decl! { let ghost once = plan.formal(); }
        if over && !self.nolimit {
            let order = self.order(known, at);
            proof_decl! { let ghost by = order; }
            let most = Limit::by(From::Engine, MOST_RESULTS);
            proof_decl! { let ghost count = most.formal(); }
            proof! { lemma_count_set(MOST_RESULTS, From::Engine, count); }
            let node = plan.keep(most, Per::None, order);
            proof_decl! { let ghost bare = node.formal(); }
            plan = node.at(self.session.place(at), self.session.via());
            proof! {
                let (names, of) = (names_of(*self), hunting(*self));
                let m = MOST_RESULTS as nat;
                lemma_kept_in_order(bare, once, names, of, l, count, m, by);
                assert forall|terms: Seq<Term>| #[trigger]
                    makes(plan.formal(), wide, names, terms, firsts(of, l, m)) by {
                    lemma_placed(plan.formal(), bare, once, names, terms, firsts(of, l, m));
                    lemma_kept_again(plan.formal(), once, wide, names, terms, of, l, first, m);
                }
            }
        }
        proof! {
            let (names, of) = (names_of(*self), hunting(*self));
            let most: nat = if !of.nolimit && (number matches Some(n) && n > 100_000) {
                100_000
            } else {
                first
            };
            assert forall|terms: Seq<Term>| #[trigger]
                makes(plan.formal(), from, names, terms, does_so(of, Does::Limit(number), k,
                    after_knows(l, Does::Limit(number)))) by {
                lemma_limit(plan.formal(), wide, from, names, terms, of, k, l, number, most);
            }
        }
        plan
    }

    /// `parse "format" from x`: the columns that the format takes of a text.
    #[verifier::spinoff_prover]
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            windows_read(stage.windows@),
            stage.does matches Does::Parse(of, format) && of == *source && format@ == pieces@,
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    pub(super) fn parse(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        source: &Part,
        pieces: &[Piece],
        found: &[Term],
    ) -> Result<Plan, Refused> {
        let at = stage.at;
        let names = captured(pieces);
        proof! {
            assert(names@.map_values(|name: String| name@).len() == names@.len());
        }
        // Two placeholders of one name would set one column twice.
        if names.is_empty() || names.len() > FIELDS_MOST || !named_once(&names) {
            return Err((plan, "parse", Why::Closed));
        }
        let (first, fields) = pattern(pieces, false);
        let (second, _) = pattern(pieces, true);
        let open = if first == second {
            None
        } else {
            let name = if unsaid(pieces) {
                "placeholder"
            } else {
                "identifier-pattern"
            };
            Some(self.session.unknown(name))
        };
        let text = self.computed(source, found);
        proof! {
            lemma_column_places(pieces@, pieces@.len());
            assert(pieces@.take(pieces@.len() as int) =~= pieces@);
        }
        let mut set: Vec<(String, Term)> = Vec::with_capacity(fields.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                set@.len() == i,
                goes_on(*self, *old(self)),
                *known == *old(known),
                gives_value(*self, found@, text, *source),
                open_as(*self, open, pieces@, first@, second@),
                fields_of(fields@, pieces@),
                first@ == format_with(pieces@, false, pieces@.len()),
                second@ == format_with(pieces@, true, pieces@.len()),
                forall|j: int|
                    0 <= j < i ==> (#[trigger] set@[j]).0@ == fields@[j].0@,
                forall|j: int|
                    0 <= j < i ==> parsed_term(*self, found@, (#[trigger] set@[j]).1, *source,
                        pieces@, column_places(pieces@, pieces@.len())[j]),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            let (name, group) = &fields[i];
            proof_decl! {
                let ghost place = column_places(pieces@, pieces@.len())[i as int];
            }
            let made = match &open {
                Some(why) => {
                    let one = self.capture(text.again(), &first, *group, at);
                    let other = self.capture(text.again(), &second, *group, at);
                    proof_decl! { let ghost (a, b) = (one, other); }
                    let made = Term::open(why, one, other);
                    proof! {
                        lemma_parsed_open(*self, found@, made, a, b, text, *why, *source, pieces@,
                            first@, second@, place);
                    }
                    made
                }
                None => {
                    let made = self.capture(text.again(), &first, *group, at);
                    proof! {
                        lemma_parsed_one(*self, found@, made, text, *source, pieces@, first@,
                            second@, place);
                    }
                    made
                }
            };
            let term = self.term_at(made, at);
            proof! { lemma_parsed_placed(*self, found@, term, made, *source, pieces@, place); }
            set.push((name.clone(), term));
            i += 1;
        }
        proof_decl! { let ghost (from, k, all) = (plan.formal(), knows(*known), set@); }
        let plan = self.windowed(plan, known, stage, found);
        proof_decl! { let ghost (wide, l) = (plan.formal(), knows(*known)); }
        proof! {
            assert forall|i: int| 0 <= i < names@.len() implies
                is_plain((#[trigger] names@[i])@) by {
                lemma_usable(names@.map_values(|name: String| name@), i);
                assert(names@.map_values(|name: String| name@)[i] == names@[i]@);
            }
        }
        let plan = self.shield(plan, known, &names, at);
        proof_decl! { let ghost (shielded, m) = (plan.formal(), knows(*known)); }
        let made = plan.map(set);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert(keeps_order(m, names@));
            lemma_parse(
                r.formal(), bare, shielded, wide, from, names_of(*self), found@, hunting(*self),
                *stage, *source, pieces@, all, names@, k, l, m,
            );
        }
        Ok(r)
    }

    // unproved(vendor): the dialect of the pattern is Java's
    #[verus_verify(external_body)] // TEMP
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, same: Term|
                carries(w, names_of(*self)) && same.formal() == text.formal()
                    && #[trigger] worth(w, same, here, v) ==> worth(w, r, here,
                    capture_of(w, hunting(*self), pattern@, group as nat, v)),
    )]
    fn capture(&self, text: Term, pattern: &str, group: usize, at: ByteSpan) -> Term {
        let case = self.lower(&[]).folding(false);
        let group = i64::try_from(group).unwrap_or(i64::MAX);
        let made = Term::call("capture", vec![text])
            .with("pattern", pattern)
            .with("dialect", "java")
            .with("case", case)
            .with("group", int(group));
        self.term_at(made, at)
    }
}
