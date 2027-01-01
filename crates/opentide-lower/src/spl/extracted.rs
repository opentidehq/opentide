//! `rex`: a column for each named group of a pattern, of what it holds in a field.
//!
//! What is proved: the rows and columns that `rex_command` allows, of a pattern without
//! `mode=sed`, with the first match or, by `max_match=0`, with every one.
//!
//! Left out of what is said, by name ([`told_rex`], [`rex_in_reach`]):
//! - `mode=sed`: what `replace` gives is not proved (`expression/texts.rs`);
//! - another `max_match`, which no option of `capture` says: its `max` counts what the group holds
//!   and not the matches;
//! - a pattern whose named groups are not the ones that [`named_in`] finds in its text, such as one
//!   with a group in a class of characters or in `\Q…\E`: which groups a pattern has is what its
//!   reader says, and that is the evaluator's;
//! - a group named `named`, which a module cannot ask for, and one of a name that `fillnull` does
//!   not fill either ([`is_filled`](super::filled::is_filled));
//! - the first match in a field that may hold several values, where the column of a group is known
//!   to hold one: the meaning gives it several there and says that it holds one;
//! - a pattern so long, and of so many groups, that the module would write more than
//!   [`MOST_WRITTEN`] characters of it: each group's column has the whole pattern;
//! - rows of an event that has several `_raw`, rows whose lists get too long to count, and rows
//!   that hold a list of one null in the column of a group.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, Match, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column as column_at, listed, one, own as is_own, with,
};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_put, lemma_reads_itself,
    lemma_same_row, lemma_written,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::expression::captured::group;
#[cfg(verus_keep_ghost)]
use super::expression::captured::{
    caught_in, had, held_in, lemma_plain_field, names_apart, written,
};
#[cfg(verus_keep_ghost)]
use super::expression::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::expression::sides::of_a_list;
#[cfg(verus_keep_ghost)]
use super::expression::texted::{in_order, text_at};
#[cfg(verus_keep_ghost)]
use super::expression::{Val, as_tested};
#[cfg(verus_keep_ghost)]
use super::extracted_said::{
    alike_at, apart, are_old, each_put, is_old, lemma_alike_at, lemma_allowed, lemma_each_put,
    lemma_field_cell, lemma_held_side, lemma_no_matches, lemma_normal_flat, lemma_put_alike,
    lemma_put_row, lemma_term_normal, normal, values_of, writer,
};
use super::filled::own_all;
#[cfg(verus_keep_ghost)]
use super::filled::{columns_of, is_filled};
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, is_among, is_given, is_mapped, is_row, is_run, lemma_asked,
    lemma_goes_on_itself, lemma_mapped_flow, lemma_wider_flow, made_flow, names, names_field,
    rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::is_flat;
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_all_stay, lemma_made_row, lemma_maps, lemma_maps_made, made_row, maps, no_names, sets,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    added, at, first_matches, found, group_names, group_of, group_values, group_written, option,
    options_in, put, rex_added, rex_row, rex_written, same_row, texts_held, texts_written,
    unslashed, with_text,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::text_of;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Layout, On, column_of, field, known_of, may_have, place_of, plain as as_splunk_has,
};
use super::pins::pinned;
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_held, is_read, lemma_alike_row, lemma_pinned_flow, lemma_pinned_keys,
    lemma_set_row, loosely, pins, row_alike, runs_by_none, set_layout,
};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::Stage;
use super::regexed::unslash;
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
#[cfg(verus_keep_ghost)]
use super::table::Running;
use super::table::{Column, Kind, Table, own};
use super::time::characters;
use super::words::piece;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{there, worth};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Each group's column writes the whole pattern again: how many characters that may be in all.
pub(in crate::spl) const MOST_WRITTEN: usize = 200_000;

// ---- What is said
/// What a `rex` reads: the field, its pattern as Splunk reads it, and whether every match counts.
#[cfg(verus_keep_ghost)]
pub(in crate::spl) ghost struct Reads {
    pub(in crate::spl) source: Text,
    pub(in crate::spl) pattern: Text,
    pub(in crate::spl) all: bool,
}

/// What a stage says of it; none where it has an option that is not proved.
pub(in crate::spl) open spec fn rex_reads(of: Stage, pattern: Text) -> Option<Reads> {
    let most = option(of, "max_match"@);
    if options_in(of, seq!["field"@, "mode"@, "max_match"@]) && option(of, "mode"@) is None && (
    most is None || most == Some("1"@) || most == Some("0"@)) {
        Some(
            Reads {
                source: match option(of, "field"@) {
                    Some(f) => f,
                    None => "_raw"@,
                },
                pattern: unslashed(pattern),
                all: most == Some("0"@),
            },
        )
    } else {
        None
    }
}

/// Whether the field may hold several values. An event has one `_raw`, until a stage sets it.
pub(in crate::spl) open spec fn may_be_several(cols: Layout, source: Text) -> bool {
    known_of(cols, source).list && !is_the_event(cols, source)
}

/// Whether a field is the event as it was indexed.
pub(in crate::spl) open spec fn is_the_event(cols: Layout, source: Text) -> bool {
    source == "_raw"@ && !cols.known.contains_key(source)
}

/// Whether something is said of a `rex`.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_rex(cols: Layout, of: Stage, pattern: Text) -> bool {
    &&& of.name@ == "rex"@
    &&& rex_reads(of, pattern) matches Some(reads) && told_reads(cols, reads)
}

/// The same of what it reads.
pub(in crate::spl) open spec fn told_reads(cols: Layout, of: Reads) -> bool {
    let names = group_names(of.pattern);
    &&& of.source.len() > 0
    &&& names.len() > 0
    &&& names == named_in(of.pattern, Seq::empty())
    &&& names_apart(of.pattern)
    &&& of.pattern.len() * names.len() <= MOST_WRITTEN
    &&& forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i])
    &&& forall|i: int| 0 <= i < names.len() ==> #[trigger] names[i] != "named"@
    &&& !of.all && may_be_several(cols, of.source) ==> forall|i: int|
        0 <= i < names.len() ==> known_of(cols, #[trigger] names[i]).list
}

/// Whether a row has what is taken for granted: one `_raw` in an event, lists that can be counted,
/// and no list of one null where a group is written.
#[verifier::opaque]
pub(in crate::spl) open spec fn rex_in_reach(
    s: Searched,
    cols: Layout,
    of: Stage,
    pattern: Text,
    row: Record,
) -> bool {
    rex_reads(of, pattern) matches Some(reads) ==> {
        &&& holds_or_not(cols, row, group_names(reads.pattern))
        &&& row_in_reach(
            reads,
            field(on_row(s, cols, row), reads.source),
            |name: Text| at(row, place_of(cols, name)),
            cols,
        )
    }
}

/// Whether no column of these holds a list of one null, which a search sees but does not read.
pub(in crate::spl) open spec fn holds_or_not(cols: Layout, row: Record, names: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < names.len() && one(cell(row, column_of(#[trigger] names[i]))) is Missing ==> cell(
            row,
            column_of(names[i]),
        ) is Missing
}

/// The same of what the field and the columns hold.
pub(in crate::spl) open spec fn row_in_reach(
    of: Reads,
    v: Value,
    old: spec_fn(Text) -> Value,
    cols: Layout,
) -> bool {
    let names = group_names(of.pattern);
    &&& is_the_event(cols, of.source) ==> !(v is List)
    &&& forall|i: int|
        0 <= i < names.len() ==> can_be_counted(of, v, old(#[trigger] names[i]), names[i])
}

pub(in crate::spl) open spec fn can_be_counted(
    of: Reads,
    v: Value,
    old: Value,
    name: Text,
) -> bool {
    !(v is Missing) ==> listed(old).len() + held_in(
        caught_in(of.pattern, of.all, listed(as_splunk_has(v))),
        name,
    ).len() <= 0x7fff_ffff_ffff_ffff
}

// ---- The names of a pattern
/// Whether a character may stand in the name of a group.
pub(in crate::spl) open spec fn in_a_name(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_'
}

/// How many such characters a text begins with.
pub(in crate::spl) open spec fn name_run(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && in_a_name(s[0]) {
        1 + name_run(s.skip(1))
    } else {
        0
    }
}

/// The name of the group that a text begins with, after its `(?`.
pub(in crate::spl) open spec fn name_here(s: Text) -> Option<Text> {
    let at: int = if s.len() > 0 && s[0] == 'P' {
        1
    } else {
        0
    };
    if at < s.len() && s[at] == '<' {
        let rest = s.skip(at + 1);
        let n = name_run(rest);
        if 0 < n < rest.len() && rest[n as int] == '>' {
            Some(rest.take(n as int))
        } else {
            None
        }
    } else {
        None
    }
}

/// The names of the groups that are written in a pattern, each once, after those before it. What
/// stands behind a backslash begins no group.
pub(in crate::spl) open spec fn named_in(s: Text, before: Seq<Text>) -> Seq<Text>
    decreases s.len(),
{
    if s.len() < 2 {
        before
    } else if s[0] == '\\' {
        named_in(s.skip(2), before)
    } else if s[0] == '(' && s[1] == '?' {
        match name_here(s.skip(2)) {
            Some(name) if !before.contains(name) => named_in(s.skip(1), before.push(name)),
            _ => named_in(s.skip(1), before),
        }
    } else {
        named_in(s.skip(1), before)
    }
}

} // verus!

// ---- The code
/// What the options of a `rex` say: the field, and `max_match`. None where another is written, or
/// one twice.
#[verus_spec(r =>
    ensures
        match r {
            Some((source, most)) => {
                &&& options_in(*of, seq!["field"@, "mode"@, "max_match"@])
                &&& option(*of, "mode"@) is None
                &&& source@ == match option(*of, "field"@) { Some(f) => f, None => "_raw"@ }
                &&& option(*of, "max_match"@) == match most { Some(t) => Some(t@), None => None }
            },
            None => !(options_in(*of, seq!["field"@, "mode"@, "max_match"@]) && option(*of, "mode"@) is None),
        },
)]
fn options_of(of: &Stage) -> Option<(&str, Option<&str>)> {
    let (mut source, mut most): (Option<&str>, Option<&str>) = (None, None);
    let mut i = 0;
    proof! { letters!["field" "mode" "max_match"]; }
    proof_decl! { let ghost names = seq!["field"@, "mode"@, "max_match"@]; let ghost all = of.options@; }
    proof! {
        assert(names[0] == "field"@ && names[1] == "mode"@ && names[2] == "max_match"@);
        assert("field"@.len() == 5 && "mode"@.len() == 4 && "max_match"@.len() == 9);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            all == of.options@,
            names == seq!["field"@, "mode"@, "max_match"@],
            names[0] == "field"@ && names[1] == "mode"@ && names[2] == "max_match"@,
            "field"@.len() == 5 && "mode"@.len() == 4 && "max_match"@.len() == 9,
            forall|k: int| 0 <= k < i ==> !(#[trigger] all[k]).joins && (all[k].name@ == "field"@ || all[k].name@ == "max_match"@),
            forall|k: int, j: int| 0 <= k < j < i ==> (#[trigger] all[k]).name@ != (#[trigger] all[j]).name@,
            match source {
                Some(v) => exists|k: int| 0 <= k < i && (#[trigger] all[k]).name@ == "field"@ && all[k].value@ == v@,
                None => forall|k: int| 0 <= k < i ==> (#[trigger] all[k]).name@ != "field"@,
            },
            match most {
                Some(v) => exists|k: int| 0 <= k < i && (#[trigger] all[k]).name@ == "max_match"@ && all[k].value@ == v@,
                None => forall|k: int| 0 <= k < i ==> (#[trigger] all[k]).name@ != "max_match"@,
            },
        decreases all.len() - i,
    ))]
    while i < of.options.len() {
        let one = &of.options[i];
        let name = one.name.as_str();
        proof! { assert(all[i as int] == *one); }
        let known = if name == "field" {
            source.is_none()
        } else {
            name == "max_match" && most.is_none()
        };
        if one.joins || !known {
            proof! { lemma_not_these(*of, i as int); }
            return None;
        }
        if name == "field" {
            source = Some(one.value.as_str());
        } else {
            most = Some(one.value.as_str());
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < all.len() implies names.contains((#[trigger] all[k]).name@) by {
            assert(names[0] == "field"@ && names[2] == "max_match"@);
        }
        assert forall|k: int, j: int| 0 <= k < all.len() && 0 <= j < all.len() && j != k
            implies (#[trigger] all[j]).name@ != (#[trigger] all[k]).name@ by {
            if j < k { assert(all[j].name@ != all[k].name@); } else { assert(all[k].name@ != all[j].name@); }
        }
    }
    Some((source.unwrap_or("_raw"), most))
}

/// The names of the groups that are written in a pattern, each once.
#[verus_spec(r => ensures texts_of(r@) == named_in(pattern@, Seq::empty()))]
fn named_groups(pattern: &str) -> Vec<String> {
    let s = characters(pattern);
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(texts_of(names@) =~= Seq::<Text>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            named_in(s@.skip(i as int), texts_of(names@)) == named_in(s@, Seq::empty()),
        decreases s@.len() - i,
    ))]
    while s.len() - i >= 2 {
        proof_decl! { let ghost (rest, before) = (s@.skip(i as int), names@); }
        proof! {
            assert(rest.skip(1) =~= s@.skip(i + 1));
            assert(rest.skip(2) =~= s@.skip(i + 2));
        }
        if s[i] == '\\' {
            i += 2;
            continue;
        }
        if s[i] == '(' && s[i + 1] == '?' {
            let here = name_at(s.as_slice(), i + 2);
            if let Some(name) = here {
                proof_decl! { let ghost new = name@; }
                if !is_one(names.as_slice(), &name) {
                    names.push(name);
                    proof! { assert(texts_of(names@) =~= texts_of(before).push(new)); }
                }
            }
        }
        i += 1;
    }
    names
}

/// The name of the group that begins at a place, after its `(?`.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        name_here(s@.skip(from as int)) == (match r { Some(n) => Some(n@), None => None }),
)]
fn name_at(s: &[char], from: usize) -> Option<String> {
    let mut at = from;
    if at < s.len() && s[at] == 'P' {
        at += 1;
    }
    if at >= s.len() || s[at] != '<' {
        return None;
    }
    at += 1;
    let mut to = at;
    proof_decl! { let ghost rest = s@.skip(at as int); }
    proof! {
        assert(s@.skip(from as int).skip(at - from) =~= rest);
        assert(rest.skip(0) =~= rest);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= to <= s@.len(),
            rest == s@.skip(at as int),
            name_run(rest) == (to - at) + name_run(rest.skip(to - at)),
        decreases s@.len() - to,
    ))]
    while to < s.len() && (s[to].is_ascii_alphanumeric() || s[to] == '_') {
        proof! {
            assert(rest.skip(to - at)[0] == s@[to as int]);
            assert(rest.skip(to - at).skip(1) =~= rest.skip(to + 1 - at));
        }
        to += 1;
    }
    proof! {
        if to < s@.len() { assert(rest.skip(to - at)[0] == s@[to as int]); }
        assert(name_run(rest.skip(to - at)) == 0);
        assert(rest.take(to - at) =~= s@.subrange(at as int, to as int));
    }
    if to > at && to < s.len() && s[to] == '>' {
        Some(piece(s, at, to))
    } else {
        None
    }
}

/// Whether a name is one of some.
#[verus_spec(r => ensures r == texts_of(names@).contains(name@))]
fn is_one(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] texts_of(names@)[k] != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! { assert(texts_of(names@)[i as int] == names@[i as int]@); }
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// What is known of a column that may be given what a group holds.
#[verus_spec(r => ensures r == with_text(of, list))]
fn texted(of: Column, list: bool) -> Column {
    let kind = if matches!(of.kind, Kind::Str) {
        Kind::Str
    } else {
        Kind::Text
    };
    Column {
        kind,
        list: of.list || list,
        evaluated: of.evaluated,
    }
}

/// What is known of the columns after it. A field of several values gives several.
#[verus_spec(r =>
    ensures
        r.plan == table.plan && r.order == table.order,
        (forall|i: int| 0 <= i < names@.len() ==> is_filled(cols_of(table), #[trigger] texts_of(names@)[i]) && (several && !all ==> known_of(cols_of(table), texts_of(names@)[i]).list))
            ==> cols_of(r) == texts_written(cols_of(table), texts_of(names@), all),
)]
fn known(table: Table, names: &[String], all: bool, several: bool) -> Table {
    proof_decl! { let ghost (from, named) = (table, texts_of(names@)); }
    proof_decl! { let ghost so = forall|i: int| 0 <= i < named.len() ==> is_filled(cols_of(from), #[trigger] named[i]) && (several && !all ==> known_of(cols_of(from), named[i]).list); }
    let mut table = table;
    let mut i = 0;
    proof! { assert(named.skip(0) =~= named); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            named == texts_of(names@),
            table.plan == from.plan && table.order == from.order,
            so ==> {
                &&& texts_written(cols_of(table), named.skip(i as int), all) == texts_written(cols_of(from), named, all)
                &&& forall|k: int| 0 <= k < named.len() ==> is_filled(cols_of(table), #[trigger] named[k]) && (several && !all ==> known_of(cols_of(table), named[k]).list)
            },
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof_decl! { let ghost before = cols_of(table); }
        let column = texted(table.column(name), all || several);
        table.set(name, column);
        proof! {
            assert(named[i as int] == name@);
            assert(named.skip(i as int).skip(1) =~= named.skip(i + 1));
            assert(named.skip(i as int)[0] == name@);
            if so {
                assert(is_filled(before, name@));
                let next = Layout { known: before.known.insert(name@, with_text(known_of(before, name@), all)), ..before };
                assert(cols_of(table) == next);
                assert forall|k: int| 0 <= k < named.len() implies is_filled(cols_of(table), #[trigger] named[k])
                    && (several && !all ==> known_of(cols_of(table), named[k]).list) by {
                    assert(is_filled(before, named[k]));
                }
            }
        }
        i += 1;
    }
    proof! { assert(named.skip(named.len() as int) =~= Seq::<Text>::empty()); }
    table
}

/// Whether each group is one that can be asked for, and written.
#[verus_spec(r =>
    ensures
        !r ==> !(names@.len() > 0 && forall|i: int| 0 <= i < names@.len() ==> is_filled(cols_of(*table), #[trigger] texts_of(names@)[i]) && texts_of(names@)[i] != "named"@),
        r ==> forall|i: int| 0 <= i < names@.len() ==> !(known_of(cols_of(*table), #[trigger] texts_of(names@)[i]).kind is Time),
)]
fn are_written(names: &[String], table: &Table) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> !(known_of(cols_of(*table), #[trigger] texts_of(names@)[k]).kind is Time),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! { assert(texts_of(names@)[i as int] == name@); }
        // A module reads `named` as every group that has a name.
        if name == "named" || matches!(table.column(name).kind, Kind::Time) {
            return false;
        }
        i += 1;
    }
    !names.is_empty()
}

/// What each column gets.
#[verus_spec(r =>
    ensures
        ({
            let reads = Reads { source: source@, pattern: pattern@, all };
            forall|i: int| 0 <= i < texts_of(names@).len() ==> !(known_of(cols_of(*table), #[trigger] texts_of(names@)[i]).kind is Time) && texts_of(names@)[i] != "named"@
        }) && names_apart(pattern@) && several == may_be_several(cols_of(*table), source@)
            ==> are_groups(*me, *table, Reads { source: source@, pattern: pattern@, all }, texts_of(names@), r@.map_values(|one: (String, Term)| one.1), sets(r@)),
)]
fn groups(
    me: &Lowering<'_>,
    table: &Table,
    source: &str,
    pattern: &str,
    names: &[String],
    all: bool,
    several: bool,
) -> Vec<(String, Term)> {
    let field = me.field(source, table);
    let read = field.plain();
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    proof_decl! {
        let ghost reads = Reads { source: source@, pattern: pattern@, all };
        let ghost named = texts_of(names@);
        let ghost so = (forall|i: int| 0 <= i < named.len() ==> !(known_of(cols_of(*table), #[trigger] named[i]).kind is Time) && named[i] != "named"@)
            && names_apart(pattern@) && several == may_be_several(cols_of(*table), source@);
    }
    proof! {
        assert forall|w: World, here: Scope| #[trigger] stands_at(*me, *table, reads, w, here)
            implies worth(w, read, here, side_of(cols_of(*table), reads, here.row)) by {
            lemma_told_at(*me, *table, reads, w, here, source@, field, read);
        }
        assert(named.take(0) =~= Seq::<Text>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            named == texts_of(names@),
            reads == (Reads { source: source@, pattern: pattern@, all }),
            so ==> (forall|i: int| 0 <= i < named.len() ==> !(known_of(cols_of(*table), #[trigger] named[i]).kind is Time) && named[i] != "named"@)
                && names_apart(pattern@) && several == may_be_several(cols_of(*table), source@),
            so ==> forall|w: World, here: Scope| #[trigger] stands_at(*me, *table, reads, w, here) ==> worth(w, read, here, side_of(cols_of(*table), reads, here.row)),
            set@.len() == i,
            so ==> are_groups(*me, *table, reads, named.take(i as int), set@.map_values(|one: (String, Term)| one.1), sets(set@)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        let old = if table.may_have(name) {
            let had = me.field(name, table);
            let plain = had.plain();
            proof! {
                if so {
                    assert(texts_of(names@)[i as int] == name@);
                    assert forall|w: World, here: Scope| #[trigger] stands_at(*me, *table, reads, w, here)
                        implies worth(w, plain, here, one(cell(here.row, column_of(name@)))) by {
                        lemma_field_worth(*me, *table, reads, w, here, name@, had, plain);
                    }
                }
            }
            Some(plain)
        } else {
            None
        };
        proof_decl! { let ghost (had_it, before) = (old, set@); }
        let term = group(&read, pattern, name, all, several, old);
        proof_decl! { let ghost made = term; }
        set.push((own(name), term));
        proof! {
            assert(set@.drop_last() =~= before);
            assert(named[i as int] == name@);
            if so {
                assert forall|w: World, here: Scope| stands_at(*me, *table, reads, w, here)
                    implies #[trigger] worth(w, made, here, group_value(cols_of(*table), reads, here.row, name@)) by {
                    let (cols, g) = (cols_of(*table), ground(w));
                    let side = side_of(cols, reads, here.row);
                    let was = one(cell(here.row, column_of(name@)));
                    assert(worth(w, read, here, side));
                    lemma_side_order(*me, *table, reads, w, here);
                    lemma_not_had(*me, *table, reads, w, here, name@);
                    assert(had(w, had_it, here, was));
                }
                lemma_one_group(*me, *table, reads, named, i as int, before, set@, made);
            }
        }
        i += 1;
    }
    proof! { assert(named.take(named.len() as int) =~= named); }
    set
}

/// A `rex` without `mode=sed`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*me, table, *me, to) && forall|first: bool| #![trigger stage_said(*me, table, *me, to, *of, first)]
                (of.does matches Does::Rex(Some(p)) && p@ == inside@) ==> stage_said(*me, table, *me, to, *of, first),
            Err(from) => from == table && !told_rex(cols_of(table), *of, inside@),
        },
)]
pub(super) fn extracted(
    me: &Lowering<'_>,
    of: &Stage,
    inside: &str,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_rex); }
    if of.name.as_str() != "rex" {
        return Err(table);
    }
    let Some((source, most)) = options_of(of) else {
        return Err(table);
    };
    let most = most.unwrap_or("1");
    let all = most == "0";
    if !all && most != "1" {
        return Err(table);
    }
    let written = characters(inside);
    let pattern = unslash(written.as_slice(), 0, written.len());
    proof! { assert(written@.subrange(0, written@.len() as int) =~= written@); }
    let names = named_groups(pattern.as_str());
    let long = characters(pattern.as_str()).len();
    if !matches!(long.checked_mul(names.len()), Some(all) if all <= MOST_WRITTEN) {
        return Err(table);
    }
    if !are_written(names.as_slice(), &table) || super::time::characters(source).is_empty() {
        return Err(table);
    }
    proof_decl! { let ghost (from, named) = (table, texts_of(names@)); }
    let is_set = source != "_raw" || table.columns.contains_key(source);
    let several = table.column(source).list && is_set;
    let lost = own_all(names.as_slice());
    let pin = pinned(table, lost.as_slice());
    proof_decl! { let ghost pinned = pin; }
    let set = groups(
        me,
        &pin,
        source,
        pattern.as_str(),
        names.as_slice(),
        all,
        several,
    );
    proof_decl! { let ghost made = set@; }
    let to = known(pin, names.as_slice(), all, several);
    let r = Table {
        plan: to.plan.map(set),
        columns: to.columns,
        closed: to.closed,
        clock: to.clock,
        arrival: to.arrival,
        order: to.order,
        listed: to.listed,
    };
    proof! {
        lemma_maps(r.plan.formal(), pinned.plan.formal(), made);
        lemma_goes_on_itself(*me);
        super::stopped::lemma_carries_through(*me, from, pinned, *me, r);
        let terms = made.map_values(|one: (String, Term)| one.1);
        let reads = Reads { source: source@, pattern: pattern@, all };
        assert forall|first: bool| #![trigger stage_said(*me, from, *me, r, *of, first)]
            (of.does matches Does::Rex(Some(p)) && p@ == inside@) implies stage_said(*me, from, *me, r, *of, first) by {
            lemma_goes_on_itself(*me);
            if told_stage(cols_of(from), *of) {
                assert(cols_of(pinned) == cols_of(from));
                assert(told_reads(cols_of(from), reads));
                assert(extracted_from(*me, from, pinned, reads, named, terms, sets(made), r));
                lemma_extracted(*me, from, pinned, r, *of, first, inside@, reads, terms, sets(made));
            }
        }
    }
    Ok(r)
}

verus! {

proof fn lemma_not_these(of: Stage, i: int)
    requires
        0 <= i < of.options@.len(),
        ({
            let o = of.options@[i];
            ||| o.joins
            ||| o.name@ != "field"@ && o.name@ != "max_match"@
            ||| exists|k: int| 0 <= k < i && (#[trigger] of.options@[k]).name@ == o.name@
        }),
    ensures
        !(options_in(of, seq!["field"@, "mode"@, "max_match"@]) && option(of, "mode"@) is None),
{
    let names = seq!["field"@, "mode"@, "max_match"@];
    if options_in(of, names) {
        let o = of.options@[i];
        assert(names.contains(o.name@));
        let n = choose|n: int| 0 <= n < names.len() && names[n] == o.name@;
        assert(n == 0 || n == 1 || n == 2);
        if exists|k: int| 0 <= k < i && (#[trigger] of.options@[k]).name@ == o.name@ {
            let k = choose|k: int| 0 <= k < i && (#[trigger] of.options@[k]).name@ == o.name@;
            assert(of.options@[k].name@ != of.options@[i].name@);
        }
        assert(o.name@ == "mode"@);
        assert(option(of, "mode"@) is Some);
    }
}

// ---- What a term has
/// What the field holds, as Splunk has it.
spec fn side_of(cols: Layout, of: Reads, row: Record) -> Value {
    as_splunk_has(one(cell(row, place_of(cols, of.source))))
}

/// Whether a row is one that the terms are asked of.
spec fn stands_at(me: Lowering, table: Table, of: Reads, w: World, here: Scope) -> bool {
    let cols = cols_of(table);
    &&& me.elements() == Map::<Text, Text>::empty()
    &&& has_plans(w, names(me))
    &&& is_row(ground(w), me.whole(), cols, here.row)
    &&& one(cell(here.row, place_of(cols, of.source))) is List ==> may_be_several(cols, of.source)
}

/// What the term of a group has.
spec fn group_value(cols: Layout, of: Reads, row: Record, name: Text) -> Value {
    written(
        of.pattern,
        name,
        of.all,
        may_be_several(cols, of.source),
        side_of(cols, of, row),
        one(cell(row, column_of(name))),
        may_have(cols, name),
    )
}

/// Whether these are the columns to write, and their terms.
spec fn are_groups(
    me: Lowering,
    table: Table,
    of: Reads,
    names: Seq<Text>,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
) -> bool {
    &&& terms.len() == names.len()
    &&& set.len() == names.len()
    &&& forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0 == column_of(names[i]) && set[i].1
            == terms[i].formal()
    &&& forall|i: int, w: World, here: Scope|
        0 <= i < terms.len() && stands_at(me, table, of, w, here) ==> #[trigger] worth(
            w,
            terms[i],
            here,
            group_value(cols_of(table), of, here.row, names[i]),
        )
}

/// What is said of the table after it.
spec fn extracted_from(
    me: Lowering,
    table: Table,
    pin: Table,
    of: Reads,
    names: Seq<Text>,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    r: Table,
) -> bool {
    &&& pins(table, pin) || pin == table && runs_by_none(table.order, columns_of(names))
    &&& names == group_names(of.pattern)
    &&& cols_of(pin) == cols_of(table)
    &&& cols_of(r) == texts_written(cols_of(table), names, of.all)
    &&& r.order == pin.order
    &&& maps(r.plan.formal(), pin.plan.formal(), set, None, no_names())
    &&& are_groups(me, pin, of, names, terms, set)
}

/// A field's term has what stands in its place.
proof fn lemma_told_at(
    me: Lowering,
    table: Table,
    of: Reads,
    w: World,
    here: Scope,
    name: Text,
    read: Val,
    plain: Term,
)
    requires
        stands_at(me, table, of, w, here),
        read.types.field,
        read.whole_of is None,
        crate::made::plainly(read.term.formal()),
        read.kind == known_of(cols_of(table), name).kind,
        read.list == known_of(cols_of(table), name).list,
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) ==> worth(w, read.term, at, field(on, name)),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, read.term, at, v) ==> worth(w, plain, at, as_tested(read.kind, v)),
    ensures
        worth(w, plain, here, as_splunk_has(one(cell(here.row, place_of(cols_of(table), name))))),
{
    let cols = cols_of(table);
    let s = asks_of(ground(w), me.whole());
    let on = on_row(s, cols, here.row);
    lemma_asked(me, table, w, here);
    assert(me.fits(table, on, w, here));
    assert(worth(w, read.term, here, field(on, name)));
    lemma_field_told(me, table, on, w, here, name, read);
    lemma_plain_field(read, w, here, field(on, name));
    lemma_field_cell(s, cols, here.row, name);
}

/// Of what a column had, where its term is there.
proof fn lemma_field_worth(
    me: Lowering,
    table: Table,
    of: Reads,
    w: World,
    here: Scope,
    name: Text,
    read: Val,
    plain: Term,
)
    requires
        stands_at(me, table, of, w, here),
        !(known_of(cols_of(table), name).kind is Time),
        read.types.field,
        read.whole_of is None,
        crate::made::plainly(read.term.formal()),
        read.kind == known_of(cols_of(table), name).kind,
        read.list == known_of(cols_of(table), name).list,
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) ==> worth(w, read.term, at, field(on, name)),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, read.term, at, v) ==> worth(w, plain, at, as_tested(read.kind, v)),
    ensures
        worth(w, plain, here, one(cell(here.row, column_of(name)))),
{
    let cols = cols_of(table);
    lemma_told_at(me, table, of, w, here, name, read, plain);
    lemma_known_held(ground(w), me.whole(), cols, here.row, name);
    let v = one(cell(here.row, place_of(cols, name)));
    assert(place_of(cols, name) == column_of(name));
    assert(!(v is Time)) by {
        if v is Time {
            assert(listed(v)[0] == v);
        }
    }
}

/// A column that the rows may not have has nothing.
proof fn lemma_not_had(me: Lowering, table: Table, of: Reads, w: World, here: Scope, name: Text)
    requires
        stands_at(me, table, of, w, here),
    ensures
        !may_have(cols_of(table), name) ==> one(cell(here.row, column_of(name))) is Missing,
{
    let on = on_row(asks_of(ground(w), me.whole()), cols_of(table), here.row);
    lemma_reads_itself(here.row, column_of(name));
    if !may_have(cols_of(table), name) {
        assert(super::meaning::read(on, column_of(name)) is Missing);
    }
}

/// What the field holds is in the order that the terms ask for.
proof fn lemma_side_order(me: Lowering, table: Table, of: Reads, w: World, here: Scope)
    requires
        stands_at(me, table, of, w, here),
    ensures
        in_order(side_of(cols_of(table), of, here.row)),
        side_of(cols_of(table), of, here.row) is List ==> may_be_several(cols_of(table), of.source),
{
    let cols = cols_of(table);
    lemma_known_held(ground(w), me.whole(), cols, here.row, of.source);
    let v = one(cell(here.row, place_of(cols, of.source)));
    if !(v is Missing) {
        lemma_held_side(known_of(cols, of.source), v);
    }
}

/// One group more.
proof fn lemma_one_group(
    me: Lowering,
    table: Table,
    of: Reads,
    names: Seq<Text>,
    i: int,
    before: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
    made: Term,
)
    requires
        0 <= i < names.len(),
        before.len() == i,
        after.len() == i + 1,
        after.drop_last() == before,
        after.last().0@ == column_of(names[i]),
        after.last().1 == made,
        are_groups(
            me,
            table,
            of,
            names.take(i),
            before.map_values(|one: (String, Term)| one.1),
            sets(before),
        ),
        forall|w: World, here: Scope|
            stands_at(me, table, of, w, here) ==> #[trigger] worth(
                w,
                made,
                here,
                group_value(cols_of(table), of, here.row, names[i]),
            ),
    ensures
        are_groups(
            me,
            table,
            of,
            names.take(i + 1),
            after.map_values(|one: (String, Term)| one.1),
            sets(after),
        ),
{
    let (terms, set) = (after.map_values(|one: (String, Term)| one.1), sets(after));
    let (less, old) = (before.map_values(|one: (String, Term)| one.1), sets(before));
    let (some, all) = (names.take(i), names.take(i + 1));
    assert forall|k: int| 0 <= k < i implies #[trigger] set[k] == old[k] && terms[k] == less[k]
        && all[k] == some[k] by {
        assert(after.drop_last()[k] == after[k]);
    }
    assert(set[i].0 == column_of(names[i]) && terms[i] == made && all[i] == names[i]);
    assert forall|k: int, w: World, here: Scope|
        0 <= k < terms.len() && stands_at(me, table, of, w, here) implies #[trigger] worth(
        w,
        terms[k],
        here,
        group_value(cols_of(table), of, here.row, all[k]),
    ) by {
        if k < i {
            assert(worth(w, less[k], here, group_value(cols_of(table), of, here.row, some[k])));
        }
    }
}

// ---- The table
/// The values of the terms on a row.
spec fn group_values_at(cols: Layout, of: Reads, row: Record) -> Seq<Value> {
    group_names(of.pattern).map_values(|name: Text| group_value(cols, of, row, name))
}

/// The row that the module makes.
spec fn made_at(cols: Layout, of: Reads, set: Seq<(Text, formal::Json)>, row: Record) -> Record {
    made_row(row, set, None, no_names(), group_values_at(cols, of, row))
}

/// What is so of a row that the terms are asked of, and that has what is taken for granted.
spec fn is_read_row(g: Ground, me: Lowering, cols: Layout, of: Reads, row: Record) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& is_row(g, me.whole(), cols, row)
    &&& told_reads(cols, of)
    &&& holds_or_not(cols, row, group_names(of.pattern))
    &&& row_in_reach(
        of,
        one(cell(row, place_of(cols, of.source))),
        |name: Text| one(cell(row, column_of(name))),
        cols,
    )
}

/// The names are those of fields that may be written.
proof fn lemma_read_names(g: Ground, me: Lowering, cols: Layout, of: Reads, row: Record)
    requires
        is_read_row(g, me, cols, of, row),
    ensures
        apart(group_names(of.pattern)),
        are_old(cols, row, group_names(of.pattern)),
        one(cell(row, place_of(cols, of.source))) is List ==> may_be_several(cols, of.source),
{
    let names = group_names(of.pattern);
    assert(apart(names)) by {
        assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
            != #[trigger] names[j] by {}
    }
    assert forall|i: int| 0 <= i < names.len() implies is_filled(cols, #[trigger] names[i])
        && is_old(one(cell(row, column_of(names[i])))) by {
        assert(place_of(cols, names[i]) == column_of(names[i]));
        lemma_known_held(g, me.whole(), cols, row, names[i]);
    }
    lemma_known_held(g, me.whole(), cols, row, of.source);
}

/// What stands in the row of the module.
#[verifier::spinoff_prover]
proof fn lemma_made_at(
    g: Ground,
    me: Lowering,
    cols: Layout,
    of: Reads,
    set: Seq<(Text, formal::Json)>,
    row: Record,
)
    requires
        is_read_row(g, me, cols, of, row),
        set.len() == group_names(of.pattern).len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0 == column_of(group_names(of.pattern)[i]),
    ensures
        alike_at(
            made_at(cols, of, set, row),
            each_put(
                cols,
                row,
                group_names(of.pattern),
                writer(of.pattern, of.all, side_of(cols, of, row)),
            ),
        ),
        forall|c: Text|
            !columns_of(group_names(of.pattern)).contains(c) ==> #[trigger] cell(
                made_at(cols, of, set, row),
                c,
            ) == cell(row, c),
{
    hide(normal);
    hide(written);
    hide(told_reads);
    lemma_read_names(g, me, cols, of, row);
    let names = group_names(of.pattern);
    let values = group_values_at(cols, of, row);
    let side = side_of(cols, of, row);
    let f = writer(of.pattern, of.all, side);
    let v = one(cell(row, place_of(cols, of.source)));
    lemma_known_held(g, me.whole(), cols, row, of.source);
    if !(v is Missing) {
        lemma_held_side(known_of(cols, of.source), v);
    }
    let on = on_row(asks_of(g, me.whole()), cols, row);
    assert forall|i: int| 0 <= i < names.len() implies {
        let n = f(#[trigger] names[i], one(cell(row, column_of(names[i]))));
        one(values[i]) == n && (values[i] is Missing <==> n is Missing) && one(n) == n && is_flat(n)
    } by {
        let old = one(cell(row, column_of(names[i])));
        assert(is_old(old));
        lemma_reads_itself(row, column_of(names[i]));
        if !may_have(cols, names[i]) {
            assert(super::meaning::read(on, column_of(names[i])) is Missing);
        }
        lemma_term_normal(
            of.pattern,
            names[i],
            of.all,
            may_be_several(cols, of.source),
            side,
            old,
            may_have(cols, names[i]),
        );
        lemma_normal_flat(of.pattern, names[i], of.all, side, old);
        assert(values[i] == group_value(cols, of, row, names[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[j]).0 by {
        lemma_column_of(names[i], names[j]);
        assert(names[i] != names[j]);
    }
    assert forall|i: int| 0 <= i < set.len() implies is_flat(one(#[trigger] values[i])) by {
        assert(is_flat(f(names[i], one(cell(row, column_of(names[i]))))));
    }
    lemma_made_row(row, set, None, no_names(), values);
    lemma_all_stay();
    lemma_each_put(cols, row, names, f);
    let (a, b) = (made_at(cols, of, set, row), each_put(cols, row, names, f));
    assert forall|c: Text| !columns_of(names).contains(c) implies #[trigger] cell(a, c) == cell(
        row,
        c,
    ) by {
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != c by {
            assert(columns_of(names)[i] == set[i].0);
        }
    }
    assert forall|c: Text| #[trigger] is_read(c) implies one(cell(a, c)) == one(cell(b, c)) && (
    cell(a, c) is Missing <==> cell(b, c) is Missing) by {
        if columns_of(names).contains(c) {
            let i = choose|i: int| 0 <= i < names.len() && columns_of(names)[i] == c;
            assert(column_of(names[i]) == c);
            assert(cell(a, set[i].0) == values[i]);
            assert(cell(b, column_of(names[i])) == f(names[i], one(cell(row, c))));
        }
    }
}

/// The row that the module makes is one that a stage after it may be asked of.
#[verifier::spinoff_prover]
proof fn lemma_made_is_row(
    g: Ground,
    me: Lowering,
    cols: Layout,
    of: Reads,
    set: Seq<(Text, formal::Json)>,
    row: Record,
)
    requires
        is_read_row(g, me, cols, of, row),
        set.len() == group_names(of.pattern).len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0 == column_of(group_names(of.pattern)[i]),
    ensures
        is_row(
            g,
            me.whole(),
            texts_written(cols, group_names(of.pattern), of.all),
            made_at(cols, of, set, row),
        ),
{
    let names = group_names(of.pattern);
    let side = side_of(cols, of, row);
    let v = one(cell(row, place_of(cols, of.source)));
    lemma_read_names(g, me, cols, of, row);
    lemma_known_held(g, me.whole(), cols, row, of.source);
    if !(v is Missing) {
        lemma_held_side(known_of(cols, of.source), v);
    }
    assert forall|i: int| 0 <= i < names.len() implies (side is List ==> of.all || known_of(
        cols,
        #[trigger] names[i],
    ).list) && listed(one(cell(row, column_of(names[i])))).len() + held_in(
        caught_in(of.pattern, of.all, values_of(side)),
        names[i],
    ).len() <= 0x7fff_ffff_ffff_ffff by {
        let old = one(cell(row, column_of(names[i])));
        assert(can_be_counted(of, v, old, names[i]));
        assert(is_old(old));
        if v is Missing {
            lemma_no_matches(names[i]);
            assert(caught_in(of.pattern, of.all, values_of(side)) =~= Seq::empty());
        }
    }
    lemma_put_row(g, me.whole(), cols, row, names, of.pattern, of.all, side);
    lemma_made_at(g, me, cols, of, set, row);
    lemma_alike_at(
        g,
        me.whole(),
        texts_written(cols, names, of.all),
        each_put(cols, row, names, writer(of.pattern, of.all, side)),
        made_at(cols, of, set, row),
    );
}

/// And it is one that the meaning allows.
#[verifier::spinoff_prover]
proof fn lemma_made_allowed(
    g: Ground,
    me: Lowering,
    cols: Layout,
    of: Reads,
    set: Seq<(Text, formal::Json)>,
    row: Record,
    was: Record,
)
    requires
        is_read_row(g, me, cols, of, row),
        row_alike(row, was),
        set.len() == group_names(of.pattern).len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0 == column_of(group_names(of.pattern)[i]),
    ensures
        rex_row(
            asks_of(g, me.whole()),
            cols,
            of.source,
            of.pattern,
            if of.all {
                0
            } else {
                1
            },
            was,
            made_at(cols, of, set, row),
        ),
{
    hide(rex_row);
    hide(normal);
    hide(made_at);
    let names = group_names(of.pattern);
    lemma_read_names(g, me, cols, of, row);
    lemma_made_at(g, me, cols, of, set, row);
    lemma_known_held(g, me.whole(), cols, row, of.source);
    let f = writer(of.pattern, of.all, side_of(cols, of, row));
    super::pins::lemma_places_read(cols);
    let source = place_of(cols, of.source);
    assert(is_read(source));
    assert(cell(row, source) == cell(was, source));
    assert forall|i: int| 0 <= i < names.len() implies cell(row, column_of(#[trigger] names[i]))
        == cell(was, column_of(names[i])) by {
        assert(is_read(column_of(names[i])));
    }
    assert(are_old(cols, was, names)) by {
        assert forall|i: int| 0 <= i < names.len() implies is_filled(cols, #[trigger] names[i])
            && is_old(one(cell(was, column_of(names[i])))) by {
            assert(is_old(one(cell(row, column_of(names[i])))));
        }
    }
    lemma_put_alike(cols, row, was, names, of.pattern, of.all, side_of(cols, of, row));
    let (a, b, c) = (
        made_at(cols, of, set, row),
        each_put(cols, row, names, f),
        each_put(cols, was, names, f),
    );
    assert(alike_at(a, c)) by {
        assert forall|n: Text| #[trigger] is_read(n) implies one(cell(a, n)) == one(cell(c, n)) && (
        cell(a, n) is Missing <==> cell(c, n) is Missing) by {}
    }
    lemma_allowed(
        asks_of(g, me.whole()),
        cols,
        of.source,
        of.pattern,
        of.all,
        known_of(cols, of.source),
        was,
        a,
    );
}

/// What `rex` gives.
#[verifier::spinoff_prover]
proof fn lemma_rex_command(
    s: Searched,
    of: Stage,
    first: bool,
    inside: Text,
    reads: Reads,
    before: Flow,
    after: Flow,
)
    requires
        told_rex(before.cols, of, inside),
        rex_reads(of, inside) == Some(reads),
        of.does matches Does::Rex(Some(p)) && p@ == inside,
        after.cols == texts_written(before.cols, group_names(reads.pattern), reads.all),
        after.rows.len() == before.rows.len(),
        forall|i: int|
            0 <= i < after.rows.len() ==> rex_row(
                s,
                before.cols,
                reads.source,
                reads.pattern,
                if reads.all {
                    0
                } else {
                    1
                },
                #[trigger] before.rows[i],
                after.rows[i],
            ),
    ensures
        command(s, of, first, before, after),
{
    hide(rex_row);
    hide(texts_written);
    hide(unslashed);
    reveal(told_rex);
    reveal_strlit("0");
    reveal_strlit("1");
    let names = group_names(reads.pattern);
    let most: nat = if reads.all {
        0
    } else {
        1
    };
    assert(super::meaning::stages::rows::most_matches(of) == Some(most)) by {
        reveal_with_fuel(opentide_semantics::text::leading, 2);
        reveal_with_fuel(opentide_semantics::text::digits_value, 2);
    }
    assert forall|i: int| 0 <= i < names.len() implies super::meaning::stages::rows::writable(
        before.cols,
        #[trigger] names[i],
    ) by {
        assert(is_filled(before.cols, names[i]));
    }
    assert(super::meaning::stages::rows::rex_command(
        s,
        of,
        match of.does {
            Does::Rex(p) => p,
            _ => None,
        },
        first,
        before,
        after,
    ));
}

/// The stage has done what it promises.
#[verifier::spinoff_prover]
proof fn lemma_extracted(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    of: Stage,
    first: bool,
    inside: Text,
    reads: Reads,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
)
    requires
        of.does matches Does::Rex(Some(p)) && p@ == inside,
        told_rex(cols_of(from), of, inside),
        told_reads(cols_of(from), reads),
        rex_reads(of, inside) == Some(reads),
        extracted_from(me, from, pin, reads, group_names(reads.pattern), terms, set, to),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(me.whole(), cols_of(from), of, may) implies flows(
        me,
        to,
        given(me.whole(), of, first, may),
    ) by {
        lemma_extracted_flow(me, from, pin, to, of, first, inside, reads, terms, set, may);
    }
}

/// A row that is alike one of a table that is allowed is one that is read.
#[verifier::spinoff_prover]
proof fn lemma_reached_row(
    g: Ground,
    me: Lowering,
    cols: Layout,
    of: Stage,
    inside: Text,
    reads: Reads,
    row: Record,
    was: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        is_row(g, me.whole(), cols, row),
        row_alike(row, was),
        told_reads(cols, reads),
        rex_reads(of, inside) == Some(reads),
        rex_in_reach(asks_of(g, me.whole()), cols, of, inside, was),
    ensures
        is_read_row(g, me, cols, reads, row),
{
    reveal(rex_in_reach);
    super::pins::lemma_places_read(cols);
    let s = asks_of(g, me.whole());
    lemma_field_cell(s, cols, was, reads.source);
    assert(is_read(place_of(cols, reads.source)));
    let names = group_names(reads.pattern);
    let v = one(cell(row, place_of(cols, reads.source)));
    let old = |name: Text| at(was, place_of(cols, name));
    assert(row_in_reach(reads, v, old, cols));
    assert forall|i: int|
        0 <= i < names.len() && one(
            cell(row, column_of(#[trigger] names[i])),
        ) is Missing implies cell(row, column_of(names[i])) is Missing by {
        assert(is_read(column_of(names[i])));
    }
    assert forall|i: int| 0 <= i < names.len() implies can_be_counted(
        reads,
        v,
        one(cell(row, column_of(#[trigger] names[i]))),
        names[i],
    ) by {
        assert(is_filled(cols, names[i]));
        assert(place_of(cols, names[i]) == column_of(names[i]));
        assert(is_read(column_of(names[i])));
        lemma_reads_itself(was, column_of(names[i]));
        assert(can_be_counted(reads, v, old(names[i]), names[i]));
    }
}

/// The tables alike one that is allowed, each of whose rows is one that is read.
spec fn read_tables(
    me: Lowering,
    cols: Layout,
    reads: Reads,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        loosely(may)(g, f) && (f.cols == cols ==> forall|i: int|
            0 <= i < f.rows.len() ==> is_read_row(g, me, cols, reads, #[trigger] f.rows[i]))
}

/// The table that is read, with the columns that the groups write over kept aside, is one of those.
#[verifier::spinoff_prover]
proof fn lemma_read_tables(
    me: Lowering,
    from: Table,
    pin: Table,
    of: Stage,
    inside: Text,
    reads: Reads,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
        of.does matches Does::Rex(Some(p)) && p@ == inside,
        told_rex(cols_of(from), of, inside),
        told_reads(cols_of(from), reads),
        rex_reads(of, inside) == Some(reads),
        pins(from, pin) || pin == from,
    ensures
        flows(me, pin, read_tables(me, cols_of(from), reads, may)),
{
    let (whole, cols) = (me.whole(), cols_of(from));
    let some = read_tables(me, cols, reads, may);
    let near = loosely(may);
    assert(flows(me, pin, near)) by {
        if pins(from, pin) {
            lemma_pinned_flow(me, from, pin, may);
        } else {
            assert forall|g: Ground, f: Flow| #[trigger]
                may(g, f) && rows_in(g, whole, f) implies near(g, f) by {
                assert(flow_alike(f, f));
            }
            lemma_wider_flow(me, pin, may, near);
        }
    }
    assert forall|g: Ground, f: Flow| #[trigger] near(g, f) && rows_in(g, whole, f) implies some(
        g,
        f,
    ) by {
        if f.cols == cols {
            let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(f, was);
            assert forall|i: int| 0 <= i < f.rows.len() implies is_read_row(
                g,
                me,
                cols,
                reads,
                #[trigger] f.rows[i],
            ) by {
                assert(row_alike(f.rows[i], was.rows[i]));
                assert(in_reach(asks_of(g, whole), cols, of, was.rows[i]));
                lemma_reached_row(g, me, cols, of, inside, reads, f.rows[i], was.rows[i]);
            }
        }
    }
    lemma_wider_flow(me, pin, near, some);
}

/// No key of the order names a column that the groups write.
#[verifier::spinoff_prover]
proof fn lemma_extracted_keys(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    reads: Reads,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    some: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
)
    requires
        forall|g: Ground, row: Record| #[trigger]
            made(g, row) == made_at(cols_of(from), reads, set, row),
        told_reads(cols_of(from), reads),
        extracted_from(me, from, pin, reads, group_names(reads.pattern), terms, set, to),
        forall|g: Ground, f: Flow, i: int|
            #![trigger some(g, f), f.rows[i]]
            some(g, f) && f.cols == cols_of(from) && 0 <= i < f.rows.len() ==> is_read_row(
                g,
                me,
                cols_of(from),
                reads,
                f.rows[i],
            ),
    ensures
        pin.order matches Running::By(keys) ==> forall|g: Ground, row: Record, k: int, n: Text|
            is_given(me, pin, some, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                n,
            ) ==> column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
                Value::Map(row),
                n,
            ),
{
    let names = group_names(reads.pattern);
    let cols = cols_of(from);
    if let Running::By(keys) = pin.order {
        assert forall|g: Ground, row: Record, k: int, n: Text|
            is_given(me, pin, some, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                n,
            ) implies column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
            Value::Map(row),
            n,
        ) by {
            let lost = columns_of(names);
            assert(!lost.contains(n)) by {
                if lost.contains(n) {
                    let i = choose|i: int| 0 <= i < lost.len() && lost[i] == n;
                    lemma_column_of(names[i], names[i]);
                    if pins(from, pin) {
                        lemma_pinned_keys(from, pin);
                    } else {
                        assert(runs_by_none(pin.order, lost));
                        assert(!names_field(keys@[k].0.formal(), lost[i]));
                    }
                }
            }
            lemma_among_read(me, cols, reads, some, g, row);
            lemma_made_at(g, me, cols, reads, set, row);
            lemma_reads_itself(row, n);
            lemma_reads_itself(made(g, row), n);
        }
    }
}

/// What the groups make of a table that is read is a table that the command gives.
#[verifier::spinoff_prover]
proof fn lemma_extracted_given(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    inside: Text,
    reads: Reads,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
)
    requires
        of.does matches Does::Rex(Some(p)) && p@ == inside,
        told_rex(cols_of(from), of, inside),
        told_reads(cols_of(from), reads),
        rex_reads(of, inside) == Some(reads),
        exists|pin: Table| #[trigger]
            extracted_from(me, from, pin, reads, group_names(reads.pattern), terms, set, to),
        forall|g: Ground, row: Record| #[trigger]
            made(g, row) == made_at(cols_of(from), reads, set, row),
    ensures
        forall|g: Ground, f: Flow| #[trigger]
            read_tables(me, cols_of(from), reads, may)(g, f) && f.cols == cols_of(from) && is_run(
                me,
                g,
            ) && rows_in(g, me.whole(), f) ==> given(me.whole(), of, first, may)(
                g,
                made_flow(g, made, cols_of(to), f),
            ),
{
    hide(command);
    hide(rex_row);
    hide(told_reads);
    hide(rex_reads);
    let (whole, cols, after) = (me.whole(), cols_of(from), cols_of(to));
    let some = read_tables(me, cols, reads, may);
    let more = given(whole, of, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, whole, f) implies more(
        g,
        made_flow(g, made, after, f),
    ) by {
        let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(f, was);
        let r = made_flow(g, made, after, f);
        assert forall|i: int| 0 <= i < r.rows.len() implies rex_row(
            asks_of(g, whole),
            cols,
            reads.source,
            reads.pattern,
            if reads.all {
                0
            } else {
                1
            },
            #[trigger] was.rows[i],
            r.rows[i],
        ) by {
            assert(row_alike(f.rows[i], was.rows[i]));
            assert(is_read_row(g, me, cols, reads, f.rows[i]));
            assert(r.rows[i] == made(g, f.rows[i]));
            lemma_made_allowed(g, me, cols, reads, set, f.rows[i], was.rows[i]);
        }
        lemma_rex_command(asks_of(g, whole), of, first, inside, reads, was, r);
    }
}

/// Each row that is read is mapped to one with what its groups have, which is a row of the table
/// after.
#[verifier::spinoff_prover]
proof fn lemma_extracted_rows(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    reads: Reads,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    some: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        forall|g: Ground, row: Record| #[trigger]
            made(g, row) == made_at(cols_of(from), reads, set, row),
        extracted_from(me, from, pin, reads, group_names(reads.pattern), terms, set, to),
        forall|g: Ground, f: Flow, i: int|
            #![trigger some(g, f), f.rows[i]]
            some(g, f) && f.cols == cols_of(from) && 0 <= i < f.rows.len() ==> is_read_row(
                g,
                me,
                cols_of(from),
                reads,
                f.rows[i],
            ),
    ensures
        forall|p: opentide_semantics::module::Plan| #[trigger]
            crate::made::says_plan(to.plan.formal(), p) ==> is_mapped(me, pin, to, some, made, p),
        forall|g: Ground, row: Record|
            is_given(me, pin, some, g, row) ==> is_row(
                g,
                me.whole(),
                cols_of(to),
                #[trigger] made(g, row),
            ),
{
    hide(told_reads);
    hide(row_in_reach);
    hide(group_value);
    let names = group_names(reads.pattern);
    let (whole, cols, after) = (me.whole(), cols_of(from), cols_of(to));
    let values = |g: Ground, row: Record| group_values_at(cols, reads, row);
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, super::flows::names(me)) && is_row(ground(w), whole, cols, here.row)
            && is_among(some, ground(w), cols, here.row) && 0 <= i
            < terms.len() implies #[trigger] worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        let g = ground(w);
        lemma_among_read(me, cols, reads, some, g, here.row);
        lemma_read_names(g, me, cols, reads, here.row);
        assert(stands_at(me, pin, reads, w, here));
        assert(worth(w, terms[i], here, group_value(cols, reads, here.row, names[i])));
    }
    lemma_maps_made(me, pin, to, some, terms, set, None, no_names(), values, made);
    assert forall|g: Ground, row: Record| is_given(me, pin, some, g, row) implies is_row(
        g,
        whole,
        after,
        #[trigger] made(g, row),
    ) by {
        lemma_among_read(me, cols, reads, some, g, row);
        lemma_made_is_row(g, me, cols, reads, set, row);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_extracted_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    of: Stage,
    first: bool,
    inside: Text,
    reads: Reads,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
        of.does matches Does::Rex(Some(p)) && p@ == inside,
        told_rex(cols_of(from), of, inside),
        told_reads(cols_of(from), reads),
        rex_reads(of, inside) == Some(reads),
        extracted_from(me, from, pin, reads, group_names(reads.pattern), terms, set, to),
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    hide(command);
    hide(told_reads);
    hide(rex_reads);
    hide(row_in_reach);
    let (whole, cols) = (me.whole(), cols_of(from));
    let some = read_tables(me, cols, reads, may);
    assert(me.elements() == Map::<Text, Text>::empty()) by {
        reveal(flows);
    }
    assert(cols.elements == Map::<Text, Text>::empty());
    lemma_read_tables(me, from, pin, of, inside, reads, may);
    assert(cols_of(pin) == cols);
    let made = |g: Ground, row: Record| made_at(cols, reads, set, row);
    lemma_extracted_rows(me, from, pin, to, reads, terms, set, some, made);
    let more = given(whole, of, first, may);
    lemma_extracted_given(me, from, to, of, first, inside, reads, terms, set, may, made);
    lemma_extracted_keys(me, from, pin, to, reads, terms, set, some, made);
    lemma_mapped_flow(me, pin, to, made, some, more);
}

/// A row of a table that is read is one that is.
proof fn lemma_among_read(
    me: Lowering,
    cols: Layout,
    reads: Reads,
    some: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    row: Record,
)
    requires
        is_among(some, g, cols, row),
        forall|f: Flow, i: int|
            some(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> is_read_row(
                g,
                me,
                cols,
                reads,
                #[trigger] f.rows[i],
            ),
    ensures
        is_read_row(g, me, cols, reads, row),
{
    let f = choose|f: Flow| #[trigger] some(g, f) && f.cols == cols && f.rows.contains(row);
    let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == row;
    assert(is_read_row(g, me, cols, reads, f.rows[i]));
}

} // verus!
