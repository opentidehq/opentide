//! `regex`: the rows in which a pattern is found in a field, or is not with `!=`.
//!
//! What is proved: the rows that `regex_command` keeps, as they were. The meaning takes any table
//! where the pattern is not one that is read, and there the module has the test as it is written.
//!
//! Left out of what is said, by name ([`told_regex`]): a `regex` with spaces around its `=`, of
//! which the meaning takes the spaces as a part of the name and of the pattern, and this lowering
//! does not; and one without a pattern or a name, which is a box.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::expression::as_splunk_holds;
use super::expression::lines::tested;
#[cfg(verus_keep_ghost)]
use super::expression::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, is_among, is_row, lemma_asked, lemma_filtered_flow,
    lemma_goes_on_itself, names,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    field_of, regex_parts, same_rows, some_match, unquoted, unslashed,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command, on_row};
use super::plain::Tested;
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::Table;
use super::time::characters;
use super::words::piece;
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::true_when;

verus! {

// ---- What is said
/// Whether something is said of a `regex` that tests this.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_regex(of: Tested) -> bool {
    &&& regex_parts(of) matches Some((name, _, _)) && name.len() > 0
    &&& of matches Tested::Compared(t) ==> find(t@, "="@, 0) matches Some(at) && is_tight(
        t@.take(name_end(t@, at)),
    ) && is_tight(t@.skip(at + 1int))
}

/// Where the name ends that stands before `=` or `!=`.
pub(in crate::spl) open spec fn name_end(t: Text, at: nat) -> int {
    if at > 0 && t[at - 1] == '!' {
        at - 1
    } else {
        at as int
    }
}

/// Whether a text has no space at its ends.
pub(in crate::spl) open spec fn is_tight(t: Text) -> bool {
    t.len() > 0 ==> t[0] != ' ' && t.last() != ' '
}

} // verus!

// ---- The code
/// A pattern as Splunk reads what is written: without the double quotes around it, `\\` and `\"`
/// one character each.
#[verus_spec(r => ensures r@ == unslashed(unquoted(of@)))]
fn pattern_of(of: &[char]) -> String {
    let (from, to) = inside(of);
    unslash(of, from, to)
}

/// The places between the double quotes around a text, or all of it.
#[verus_spec(r =>
    ensures
        r.0 <= r.1 <= of@.len(),
        of@.subrange(r.0 as int, r.1 as int) == unquoted(of@),
)]
fn inside(of: &[char]) -> (usize, usize) {
    let n = of.len();
    if n >= 2 && of[0] == '"' && of[n - 1] == '"' {
        (1, n - 1)
    } else {
        proof! { assert(of@.subrange(0, of@.len() as int) =~= of@); }
        (0, n)
    }
}

/// `\\` and `\"` as one character, and every other backslash as itself.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == unslashed(of@.subrange(from as int, to as int)),
)]
pub(super) fn unslash(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    proof_decl! { let ghost all = of@.subrange(from as int, to as int); }
    proof! { assert(out@ + unslashed(all) =~= unslashed(all)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            all == of@.subrange(from as int, to as int),
            out@ + unslashed(of@.subrange(i as int, to as int)) == unslashed(all),
        decreases to - i,
    ))]
    while i < to {
        proof_decl! { let ghost (before, rest) = (out@, of@.subrange(i as int, to as int)); }
        let mut c = of[i];
        i += 1;
        if c == '\\' && i < to && (of[i] == '\\' || of[i] == '"') {
            c = of[i];
            i += 1;
        }
        out.push(c);
        proof! {
            let left = of@.subrange(i as int, to as int);
            if rest.len() >= 2 && rest[0] == '\\' && (rest[1] == '\\' || rest[1] == '"') {
                assert(rest.skip(2) =~= left);
            } else {
                assert(rest.skip(1) =~= left);
            }
            assert(unslashed(rest) == seq![c] + unslashed(left));
            assert(before.push(c) + unslashed(left) =~= before + (seq![c] + unslashed(left)));
        }
    }
    proof! {
        assert(of@.subrange(i as int, to as int) =~= Seq::<char>::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    out
}

/// The places of a text without the spaces at its ends.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        from <= r.0 <= r.1 <= to,
        is_tight(of@.subrange(from as int, to as int)) ==> r.0 == from && r.1 == to,
)]
fn without_spaces(of: &[char], from: usize, to: usize) -> (usize, usize) {
    let (mut i, mut j) = (from, to);
    proof_decl! { let ghost all = of@.subrange(from as int, to as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            all == of@.subrange(from as int, to as int),
            is_tight(all) ==> i == from,
        decreases to - i,
    ))]
    while i < to && of[i] == ' ' {
        proof! { assert(i == from ==> all[0] == ' '); }
        i += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= j <= to <= of@.len(),
            all == of@.subrange(from as int, to as int),
            is_tight(all) ==> i == from && j == to,
        decreases j,
    ))]
    while i < j && of[j - 1] == ' ' {
        proof! { assert(j == to ==> all.last() == ' '); }
        j -= 1;
    }
    (i, j)
}

/// Where the first `=` stands.
#[verus_spec(r => ensures find(of@, "="@, 0) == (match r { Some(at) => Some(at as nat), None => None }), r matches Some(at) ==> at < of@.len())]
fn first_equals(of: &[char]) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            find(of@, "="@, 0) == find(of@, "="@, i as nat),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_equals_here(of@, i as nat); }
        if of[i] == '=' {
            return Some(i);
        }
        i += 1;
    }
    proof! {
        reveal_strlit("=");
        assert(find(of@, "="@, of@.len() + 1) is None);
    }
    None
}

/// The field, whether the test is `!=`, and the pattern.
#[verus_spec(r =>
    ensures
        match r {
            Some((name, not, pattern)) => told_regex(*of) ==> regex_parts(*of) == Some((name@, not, pattern@)),
            None => !told_regex(*of),
        },
)]
fn parts(of: &Tested) -> Option<(String, bool, String)> {
    proof! { reveal(told_regex); }
    let written = match of {
        Tested::Text(t) => {
            let t = characters(t.as_str());
            return Some(("_raw".to_owned(), false, pattern_of(t.as_slice())));
        }
        Tested::Compared(t) => characters(t.as_str()),
    };
    let t = written.as_slice();
    let at = first_equals(t)?;
    let not = at > 0 && t[at - 1] == '!';
    let end = if not { at - 1 } else { at };
    let (from, to) = without_spaces(t, 0, end);
    let named = characters(piece(t, from, to).as_str());
    let (first, last) = inside(named.as_slice());
    if first == last {
        proof! {
            if told_regex(*of) {
                assert(t@.subrange(0, end as int) =~= t@.take(end as int));
                assert(unquoted(named@).len() == 0);
            }
        }
        return None;
    }
    let name = piece(named.as_slice(), first, last);
    let (from, to) = without_spaces(t, at + 1, t.len());
    let rest = characters(piece(t, from, to).as_str());
    let pattern = pattern_of(rest.as_slice());
    proof! {
        if told_regex(*of) {
            assert(t@.subrange(0, end as int) =~= t@.take(end as int));
            assert(t@.subrange(at + 1, t@.len() as int) =~= t@.skip(at + 1));
        }
    }
    Some((name, not, pattern))
}

/// `regex`: the rows in which the pattern is found, or is not.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*me, table, *me, to) && forall|of: Stage, first: bool| #![trigger stage_said(*me, table, *me, to, of, first)]
                of.does == Does::Regex(Some(*what)) ==> stage_said(*me, table, *me, to, of, first),
            Err(from) => from == table && !told_regex(*what),
        },
)]
pub(super) fn regexed(me: &Lowering<'_>, what: &Tested, table: Table) -> Result<Table, Table> {
    let Some((name, not, pattern)) = parts(what) else {
        return Err(table);
    };
    let field = me.field(name.as_str(), &table);
    let test = tested(&field, pattern.as_str(), not);
    proof_decl! { let ghost (from, told) = (table, test); }
    let to = table.filtered(test);
    proof! {
        lemma_goes_on_itself(*me);
        super::stopped::lemma_carries_over(*me, from, *me, to);
        assert forall|of: Stage, first: bool| #![trigger stage_said(*me, from, *me, to, of, first)]
            of.does == Does::Regex(Some(*what)) implies stage_said(*me, from, *me, to, of, first) by {
            lemma_goes_on_itself(*me);
            if told_stage(cols_of(from), of) {
                assert forall|w: World, here: Scope|
                    super::expression::asked(*me, from, on_row(asks_of(ground(w), me.whole()), cols_of(from), here.row), w, here)
                    && me.elements() == Map::<Text, Text>::empty()
                    implies #[trigger] true_when(
                        w, told, here,
                        stays(*me, cols_of(from), *what, ground(w), here.row),
                    ) by {
                    let on = on_row(asks_of(ground(w), me.whole()), cols_of(from), here.row);
                    lemma_field_told(*me, from, on, w, here, name@, field);
                    assert(as_splunk_holds(super::meaning::field(on, name@)));
                }
                lemma_regexed(*me, from, to, of, first, *what, told);
            }
        }
    }
    Ok(to)
}

verus! {

/// Whether a `=` stands at a place, or is looked for from the next.
proof fn lemma_equals_here(t: Text, at: nat)
    requires
        at < t.len(),
    ensures
        find(t, "="@, at) == if t[at as int] == '=' {
            Some(at)
        } else {
            find(t, "="@, at + 1)
        },
{
    reveal_strlit("=");
    let rest = t.skip(at as int);
    if t[at as int] == '=' {
        assert(rest.take(1) =~= "="@);
    } else if starts(rest, "="@) {
        assert(rest.take(1)[0] == '=');
    }
}

/// The stage has done what it promises.
#[verifier::spinoff_prover]
proof fn lemma_regexed(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    what: Tested,
    test: Predicate,
)
    requires
        of.does == Does::Regex(Some(what)),
        told_regex(what),
        to == (Table { plan: to.plan, ..from }),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && says(test.formal(), condition)),
        forall|w: World, here: Scope|
            super::expression::asked(
                me,
                from,
                on_row(asks_of(ground(w), me.whole()), cols_of(from), here.row),
                w,
                here,
            ) && me.elements() == Map::<Text, Text>::empty() ==> #[trigger] true_when(
                w,
                test,
                here,
                stays(me, cols_of(from), what, ground(w), here.row),
            ),
    ensures
        stage_said(me, from, me, to, of, first),
{
    let (whole, cols) = (me.whole(), cols_of(from));
    lemma_goes_on_itself(me);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(me, from, may) implies flows(
        me,
        to,
        given(whole, of, first, may),
    ) by {
        let holds = |g: Ground, row: Record| stays(me, cols, what, g, row);
        let more = given(whole, of, first, may);
        assert(me.elements() == Map::<Text, Text>::empty()) by {
            reveal(flows);
        }
        assert forall|w: World, here: Scope|
            has_plans(w, names(me)) && is_row(ground(w), whole, cols, here.row) && is_among(
                may,
                ground(w),
                cols,
                here.row,
            ) implies #[trigger] true_when(w, test, here, holds(ground(w), here.row)) by {
            lemma_asked(me, from, w, here);
        }
        assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies more(
            g,
            Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols },
        ) by {
            let after = Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols };
            lemma_regex_command(me, of, what, first, g, f, after, |row: Record| holds(g, row));
        }
        lemma_filtered_flow(me, from, to, test, holds, may, more);
    }
}

/// Whether a row stays.
spec fn stays(me: Lowering, cols: Layout, what: Tested, g: Ground, row: Record) -> bool {
    let (name, not, pattern) = regex_parts(what)->0;
    some_match(pattern, field_of(asks_of(g, me.whole()), cols, row, name)) != not
}

/// What a `regex` gives.
proof fn lemma_regex_command(
    me: Lowering,
    of: Stage,
    what: Tested,
    first: bool,
    g: Ground,
    before: Flow,
    after: Flow,
    held: spec_fn(Record) -> bool,
)
    requires
        of.does == Does::Regex(Some(what)),
        forall|row: Record| #[trigger] held(row) == stays(me, before.cols, what, g, row),
        after == (Flow { rows: before.rows.filter(held), cols: before.cols }),
    ensures
        command(asks_of(g, me.whole()), of, first, before, after),
{
    let s = asks_of(g, me.whole());
    if let Some((name, not, pattern)) = regex_parts(what) {
        let keep = |row: Record| some_match(pattern, field_of(s, before.cols, row, name)) != not;
        super::cells::lemma_same_filter(before.rows, held, keep);
        assert(same_rows(after.cols, after.rows, before.rows.filter(keep)));
    }
}

} // verus!
