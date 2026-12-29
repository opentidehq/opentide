//! What the parts of SPL that keep rows of a table, `search`'s window and a `where` that a
//! generating command takes, say of the rows they give.
//!
//! The proof of a part says what its plan gives in any world: the rows of the plan's input, those
//! for which the condition holds, in order. A condition is told of a row that is laid out as the
//! table's columns say; the premise [`rows_read`] is that of every row the input gives, which the
//! proof of the stage before it has to show (`held`).
//!
//! Only ghost code: a normal build has none of it.
use vstd::prelude::*;

use super::Lowering;
use super::asked::{asked_holds, heard_asked};
use super::held::{asked_of, laid_out};
use super::meaning::{On, terms};
use super::plain::{Asked, Asks, Pipeline, Search, When};
use super::times::{
    held_args, lemma_leading, lemma_leading_is, lemma_more_digits, lemma_one_digit, reachable,
};
use super::asked::lemma_smaller;
use opentide_semantics::text::{digits_value, leading};
use opentide_semantics::value::{Order, texts};
use vstd::std_specs::char::is_ascii_digit;
use super::table::Table;
use crate::told::kept;
use opentide_semantics::env::{Fate, Scope, Stop, Table as Rows};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value as Held};

verus! {

/// What a condition is asked of for a row that the table's plan gives.
pub(in crate::spl) open spec fn on_row(me: Lowering, table: Table, w: World, row: Record) -> On {
    asked_of(w, me.whole(), table.layout(me.elements()), row)
}

/// Whether each of some rows is laid out as the table says, and holds what a condition takes for
/// granted of it.
pub(in crate::spl) open spec fn rows_read(
    me: Lowering,
    cuts: Map<Text, Text>,
    table: Table,
    w: World,
    of: Asked,
    rows: Rows,
) -> bool {
    forall|k: int|
        0 <= k < rows.len() ==> {
            let on = on_row(me, table, w, (#[trigger] rows[k]).row);
            &&& laid_out(on)
            &&& heard_asked(cuts, on, w, of, me.loose)
        }
}

/// Whether a row has what a condition holds for, in the search that reads it.
pub(in crate::spl) open spec fn row_holds(me: Lowering, table: Table, w: World, of: Asked) -> spec_fn(
    Record,
) -> bool {
    |row: Record| asked_holds(on_row(me, table, w, row), of, me.loose, me.negated)
}

/// Whether a filter gives the rows of its input for which something holds, in order.
pub(in crate::spl) open spec fn keeps(
    w: World,
    p: means::Plan,
    at: Scope,
    holds: spec_fn(Record) -> bool,
) -> bool {
    p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
        w,
        *input,
        at.part(0),
    ) {
        Err(stop) => Err(stop),
        Ok(rows) => Ok::<Rows, Stop>(kept(rows, holds)),
    }
}

// ---- The columns of a `return`
/// Whether a character stands in a word of a `return` that is no field's: `$x` is the value of
/// `x`, `a=x` names a column, and a quote or a backtick makes a search.
pub(in crate::spl) open spec fn is_marker(c: char) -> bool {
    c == '$' || c == '=' || c == '"' || c == '`'
}

/// Whether a word of a `return` names a field that is no word of the window and gives no search:
/// `return 5 src` has the column `src`.
pub(in crate::spl) open spec fn plain_field(word: Text) -> bool {
    &&& forall|k: int| 0 <= k < word.len() ==> !is_marker(#[trigger] word[k])
    &&& !terms::gives_text(word)
    &&& !terms::window_word(word)
}

/// Whether a character parts the words of what a `return` is given.
pub(in crate::spl) open spec fn is_sep(c: char) -> bool {
    c == ' ' || c == ','
}

/// Where the first word of a text ends.
pub(in crate::spl) open spec fn first_sep(s: Text) -> nat
    decreases s.len(),
{
    if s.len() == 0 || is_sep(s[0]) {
        0
    } else {
        1 + first_sep(s.skip(1))
    }
}

/// Whether every word of a text, as it is split at a space or a comma, is a plain field.
pub(in crate::spl) open spec fn plain_fields(s: Text) -> bool
    decreases s.len(),
{
    let n = first_sep(s) as int;
    if n >= s.len() {
        plain_field(s)
    } else {
        plain_field(s.take(n)) && plain_fields(s.skip(n + 1))
    }
}

// ---- The terms that set the window from within a condition
/// The texts that were noted of the terms that set the window.
pub(in crate::spl) open spec fn noted(timed: Seq<(String, bool)>) -> Seq<Held> {
    timed.map_values(|p: (String, bool)| Held::Str(p.0@))
}

/// Whether the reader marks every word of the window that stands in a comparison of a
/// condition: what it takes for granted (`heard_compare`).
pub(in crate::spl) open spec fn reader_marks(of: Asked) -> bool
    decreases of,
{
    match of.asks {
        Asks::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> reader_marks(#[trigger] parts@[i]),
        Asks::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> reader_marks(#[trigger] parts@[i]),
        Asks::Not(part) => reader_marks(*part),
        Asks::Compare(c) => c.field matches Some(name) && terms::window_word(name@) ==> c.is_time,
        _ => true,
    }
}

/// What a term that holds no other sets of the window: its own text where it does.
pub(in crate::spl) proof fn lemma_inside_leaf(of: Asked)
    requires
        !(of.asks is All || of.asks is Any || of.asks is Not),
    ensures
        terms::inside_setters(of) == (if terms::sets_window(of) {
            seq![Held::Str(terms::term_text(of))]
        } else {
            Seq::<Held>::empty()
        }),
{
    assert(terms::count_inside(of) == 0);
    assert(terms::inside_first(of, 0) =~= Seq::<Held>::empty());
}

/// What a group of terms sets of the window is what its terms do, in turn.
pub(in crate::spl) proof fn lemma_inside_group(of: Asked)
    requires
        of.asks is All || of.asks is Any || of.asks is Not,
    ensures
        terms::inside_setters(of) == terms::inside_first(of, terms::count_inside(of)),
{
    assert(!terms::sets_window(of));
    assert(terms::inside_setters(of) =~= Seq::<Held>::empty() + terms::inside_first(
        of,
        terms::count_inside(of),
    ));
}

/// The terms of a group, one more.
pub(in crate::spl) proof fn lemma_inside_more(of: Asked, n: int)
    requires
        0 < n <= terms::count_inside(of),
    ensures
        terms::inside_first(of, n) == terms::inside_first(of, n - 1) + (match of.asks {
            Asks::All(parts) => terms::inside_setters(parts@[n - 1]),
            Asks::Any(parts) => terms::inside_setters(parts@[n - 1]),
            Asks::Not(part) => terms::inside_setters(*part),
            _ => Seq::<Held>::empty(),
        }),
{
    match of.asks {
        Asks::Not(_) => {
            assert(n == 1);
        },
        _ => {},
    }
}

/// Whether a subsearch ends in a `return` of plain fields alone.
pub(in crate::spl) open spec fn returns_fields_of(of: Pipeline) -> bool {
    of.stages@.len() > 0 && ({
        let last = of.stages@.last();
        last.name@ == "return"@ && forall|i: int|
            0 <= i < last.given@.len() ==> {
                let given = #[trigger] last.given@[i];
                given.0 is None && plain_fields(given.1@)
            }
    })
}

/// Where a word ends is where a separator is, after plain characters.
pub(in crate::spl) proof fn lemma_first_sep(s: Text, n: int)
    requires
        0 <= n <= s.len(),
        forall|k: int| 0 <= k < n ==> !is_sep(#[trigger] s[k]),
        n == s.len() || is_sep(s[n]),
    ensures
        first_sep(s) as int == n,
    decreases n,
{
    if n > 0 {
        let rest = s.skip(1);
        assert forall|k: int| 0 <= k < n - 1 implies !is_sep(#[trigger] rest[k]) by {
            assert(rest[k] == s[k + 1]);
        }
        if n < s.len() {
            assert(rest[n - 1] == s[n]);
        }
        lemma_first_sep(rest, n - 1);
    }
}

/// The words of a text from `start`, where a separator ends the first.
pub(in crate::spl) proof fn lemma_piece(s: Text, start: int, end: int)
    requires
        0 <= start <= end < s.len(),
        forall|k: int| start <= k < end ==> !is_sep(#[trigger] s[k]),
        is_sep(s[end]),
    ensures
        plain_fields(s.skip(start)) == (plain_field(s.subrange(start, end)) && plain_fields(
            s.skip(end + 1),
        )),
{
    let t = s.skip(start);
    assert forall|k: int| 0 <= k < end - start implies !is_sep(#[trigger] t[k]) by {
        assert(t[k] == s[start + k]);
    }
    assert(t[end - start] == s[end]);
    lemma_first_sep(t, end - start);
    assert(t.take(end - start) =~= s.subrange(start, end));
    assert(t.skip(end - start + 1) =~= s.skip(end + 1));
}

/// The last word of a text from `start`, where no separator follows.
pub(in crate::spl) proof fn lemma_last_piece(s: Text, start: int)
    requires
        0 <= start <= s.len(),
        forall|k: int| start <= k < s.len() ==> !is_sep(#[trigger] s[k]),
    ensures
        plain_fields(s.skip(start)) == plain_field(s.subrange(start, s.len() as int)),
{
    let t = s.skip(start);
    assert forall|k: int| 0 <= k < t.len() implies !is_sep(#[trigger] t[k]) by {
        assert(t[k] == s[start + k]);
    }
    lemma_first_sep(t, t.len() as int);
    assert(t =~= s.subrange(start, s.len() as int));
}

// ---- `0`, which is no time
/// Digits that are all `0` write 0.
proof fn lemma_zero_value(v: Text, n: int)
    requires
        0 <= n <= v.len(),
        forall|k: int| 0 <= k < n ==> v[k] == '0',
    ensures
        digits_value(v.take(n)) == 0,
    decreases n,
{
    if n > 0 {
        lemma_zero_value(v, n - 1);
        assert(is_ascii_digit(v[n - 1]));
        lemma_one_digit(v, n - 1);
    } else {
        assert(v.take(0) =~= Seq::<char>::empty());
    }
}

/// Some `0` alone is the start of time.
pub(in crate::spl) proof fn lemma_zeros(v: Text)
    requires
        v.len() > 0,
        forall|k: int| 0 <= k < v.len() ==> v[k] == '0',
    ensures
        terms::all_time(v),
{
    assert forall|k: int| 0 <= k < v.len() implies is_ascii_digit(#[trigger] v[k]) by {}
    lemma_leading_is(v, v.len() as int);
    lemma_zero_value(v, v.len() as int);
    assert(v.take(v.len() as int) =~= v);
}

/// Where a character is not `0`, the text is no `0` alone.
pub(in crate::spl) proof fn lemma_not_zero(v: Text, i: int)
    requires
        0 <= i < v.len(),
        v[i] != '0',
    ensures
        !terms::all_time(v),
{
    lemma_leading(v);
    if v.len() > 0 && leading(v) == v.len() {
        assert(is_ascii_digit(v[i]));
        lemma_one_digit(v, i);
        lemma_more_digits(v, i + 1, v.len() as int);
        assert(v.take(v.len() as int) =~= v);
    }
}

// ---- The order of texts
/// A text that is not empty is its first character and the rest.
pub(in crate::spl) proof fn lemma_texts_head(a: Text, b: Text)
    requires
        a.len() > 0,
        b.len() > 0,
    ensures
        texts(a, b) == opentide_semantics::value::then(
            opentide_semantics::value::numbers(a[0] as int, b[0] as int),
            texts(a.skip(1), b.skip(1)),
        ),
{
}

/// Where one of two texts has no more, the shorter is before.
pub(in crate::spl) proof fn lemma_texts_end(a: Text, b: Text)
    requires
        a.len() == 0 || b.len() == 0,
    ensures
        texts(a, b) == opentide_semantics::value::numbers(a.len() as int, b.len() as int),
{
}

// ---- The values that a box of the window is asked
/// What a box of the window is asked of the terms written and those within the condition.
pub(in crate::spl) open spec fn args_of(by: Seq<&When>, inside: Seq<String>) -> Seq<Text> {
    by.map_values(|t: &When| t.value@) + inside.map_values(|s: String| s@)
}

/// What the terms that stand inside the condition of a search set of the window, as the texts
/// they are written as.
pub(in crate::spl) open spec fn inside_values(of: Search) -> Seq<Held> {
    match of.terms {
        Some(terms) => terms::inside_setters(terms),
        None => Seq::empty(),
    }
}

/// The texts of some terms, as values.
pub(in crate::spl) open spec fn inside_held(inside: Seq<String>) -> Seq<Held> {
    inside.map_values(|s: String| Held::Str(s@))
}

/// The values of some terms of the window.
pub(in crate::spl) open spec fn by_held(by: Seq<&When>) -> Seq<Held> {
    by.map_values(|t: &When| Held::Str(t.value@))
}

/// What a box of the window is given is the values of what is written, those within the
/// condition and the start of the run.
pub(in crate::spl) proof fn lemma_args_held(by: Seq<&When>, inside: Seq<String>, now: int)
    ensures
        held_args(args_of(by, inside), now) =~= (by_held(by) + inside_held(inside)).push(
            Held::Time(now),
        ),
{
    let values = args_of(by, inside);
    let held = held_args(values, now);
    let other = (by_held(by) + inside_held(inside)).push(Held::Time(now));
    assert(held.len() == other.len());
    assert forall|i: int| 0 <= i < held.len() implies held[i] == other[i] by {
        if i < by.len() {
            assert(values[i] == by[i].value@);
        } else if i < values.len() {
            assert(values[i] == inside[i - by.len()]@);
        }
    }
}

/// What the lowering asks of a time that a search writes: it starts at a whole second, the
/// user's time zone is known as the meaning has it, and each value is one that it reads.
pub(in crate::spl) open spec fn window_asked(
    me: Lowering,
    on: On,
    w: World,
    of: Search,
) -> bool {
    &&& me.timely(on, w)
    &&& terms::whole_run(on)
    &&& forall|i: int|
        0 <= i < of.times@.len() ==> reachable(on, (#[trigger] of.times@[i]).value@)
}

// ---- What sets the window from within a condition
/// Whether a term sets the window is whether the texts it sets are none.
pub(in crate::spl) proof fn lemma_somewhere(of: Asked, so: spec_fn(Asked) -> bool)
    requires
        forall|p: Asked| #[trigger] so(p) == terms::sets_window(p),
    ensures
        terms::somewhere(of, so) == (terms::inside_setters(of).len() > 0),
    decreases of, terms::count_inside(of) + 1,
{
    match of.asks {
        Asks::All(parts) => {
            lemma_group_len(of, so, parts@.len() as int);
            lemma_inside_group(of);
        },
        Asks::Any(parts) => {
            lemma_group_len(of, so, parts@.len() as int);
            lemma_inside_group(of);
        },
        Asks::Not(part) => {
            lemma_group_len(of, so, 1);
            lemma_inside_group(of);
        },
        _ => {
            lemma_inside_leaf(of);
        },
    }
}

/// The same of the first terms of a group.
proof fn lemma_group_len(of: Asked, so: spec_fn(Asked) -> bool, n: int)
    requires
        of.asks is All || of.asks is Any || of.asks is Not,
        0 <= n <= terms::count_inside(of),
        forall|p: Asked| #[trigger] so(p) == terms::sets_window(p),
    ensures
        (terms::inside_first(of, n).len() > 0) == (match of.asks {
            Asks::All(parts) => exists|i: int|
                0 <= i < n && terms::somewhere(#[trigger] parts@[i], so),
            Asks::Any(parts) => exists|i: int|
                0 <= i < n && terms::somewhere(#[trigger] parts@[i], so),
            Asks::Not(part) => n >= 1 && terms::somewhere(*part, so),
            _ => false,
        }),
    decreases of, n,
{
    if n > 0 {
        lemma_group_len(of, so, n - 1);
        lemma_inside_more(of, n);
        match of.asks {
            Asks::All(parts) => {
                lemma_smaller(of, n - 1);
                lemma_somewhere(parts@[n - 1], so);
            },
            Asks::Any(parts) => {
                lemma_smaller(of, n - 1);
                lemma_somewhere(parts@[n - 1], so);
            },
            Asks::Not(part) => {
                lemma_somewhere(*part, so);
            },
            _ => {},
        }
    } else {
        assert(terms::inside_first(of, 0) =~= Seq::<Held>::empty());
    }
}

/// Where no end is Splunk's to say, the start is what the written `earliest` counts as.
pub(in crate::spl) proof fn lemma_from_is(on: On, of: Search, last: bool)
    requires
        !terms::window_replaced(of),
        !terms::tstats_unmeasured(of, last),
    ensures
        terms::window_from(on, of, last) == match terms::counting(
            of.times@,
            "earliest"@,
            last,
            of.times@.len() as int,
        ) {
            Some(v) => if !terms::all_time(v) {
                Some(terms::end_of(on, "earliest"@, v))
            } else if last {
                None
            } else {
                Some(Held::Missing)
            },
            None => None,
        },
{
}

/// The same of the end.
pub(in crate::spl) proof fn lemma_to_is(on: On, of: Search, last: bool)
    requires
        !terms::window_replaced(of),
        !terms::tstats_unmeasured(of, last),
    ensures
        terms::window_to(on, of, last) == match terms::counting(
            of.times@,
            "latest"@,
            last,
            of.times@.len() as int,
        ) {
            Some(v) => if last && terms::all_time(v) {
                Some(Held::Missing)
            } else {
                Some(terms::end_of(on, "latest"@, v))
            },
            None => match terms::counting(
                of.times@,
                "earliest"@,
                last,
                of.times@.len() as int,
            ) {
                Some(v) => if terms::all_time(v) {
                    None
                } else if last {
                    Some(Held::Missing)
                } else {
                    Some(Held::Time(on.now))
                },
                None => None,
            },
        },
{
}

/// A window is replaced where a term that is not read stands among the written ones, or where
/// some term within the condition sets one.
pub(in crate::spl) proof fn lemma_replaced(of: Search)
    ensures
        terms::window_replaced(of) == ((exists|i: int|
            0 <= i < of.times@.len() && !terms::known_word((#[trigger] of.times@[i]).word@))
            || inside_values(of).len() > 0),
{
    if let Some(t) = of.terms {
        assert forall|so: spec_fn(Asked) -> bool|
            (forall|p: Asked| #[trigger] so(p) == terms::sets_window(p)) implies terms::somewhere(
            t,
            so,
        ) == (terms::inside_setters(t).len() > 0) by {
            lemma_somewhere(t, so);
        }
    }
}

} // verus!
