//! `top` and `rare`.
//!
//! What is proved: the values that are there most, or least, with how many rows each has, in an
//! order that Splunk allows (the meaning's `ranking`), and the share of each, of the rows of its
//! `by` ([`super::ranked_share`]). With a limit and a `by`, the first of each `by`
//! ([`super::ranked_each`]).
//!
//! Left out of what is said, by name ([`told_top`]):
//! - a stage that shows the share (`percent`), as one does without `showperc=f`, with `_time` or
//!   `_indextime` as a field of `by` that may hold a list, and a `percentfield` that
//!   [`super::ranked_share`] leaves out;
//! - one that does not show the count;
//! - a limit above 32 bits;
//! - a field that holds a time, and a `countfield` with a `*`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fold, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::counted::{among, counted, is_name};
#[cfg(verus_keep_ghost)]
use super::counted::{groups_said, is_plain_item, is_plain_name, told_stats};
#[cfg(verus_keep_ghost)]
use super::counted_flow::{all_few, groups_of};
#[cfg(verus_keep_ghost)]
use super::counted_said::{
    counts_always, grouped_cols, is_told, lemma_after_place, texts_found, told_groups,
};
#[cfg(verus_keep_ghost)]
use super::counted_table::{all_ready, few_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::rows_reached;
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{asks_of, cols_of, flows, lemma_goes_on_same, lemma_wider_flow, rows_in};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{flag, option, options_in, whole};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Of, Ranked, all_asked, all_names, asked, by_at, held_in, keys_said, names_of, ranked,
    word_names,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::opened_by::{
    are_openable, lemma_open_cols, lemma_opened_from, lemma_ranking_back, open_cols, opened_may,
    opens_tables, same_counts,
};
use super::opened_by::{may_open, opened};
use super::plain::{Aggregation, At, Counts, Does, Item, Stage, Word, WordKind};
use super::ranked_each::cut_each;
#[cfg(verus_keep_ghost)]
use super::ranked_each::{
    each_of, is_each_of, is_some_each, lemma_each_flow, lemma_each_ranking, unlimited,
};
#[cfg(verus_keep_ghost)]
use super::ranked_flow::{cut_names, is_cut, lemma_picked_flow, picked_of};
#[cfg(verus_keep_ghost)]
use super::ranked_said::{counts_all, is_counted, lemma_ranking, picks};
#[cfg(verus_keep_ghost)]
use super::ranked_share::{Way, is_made_so, is_part, is_shared, lemma_shared, ranked_of};
use super::ranked_share::{may_share, shared};
#[cfg(verus_keep_ghost)]
use super::ranked_share_said::shares_fit;
#[cfg(verus_keep_ghost)]
use super::ranked_share_said::{all_asks, part_asks};
#[cfg(verus_keep_ghost)]
use super::staged::{given, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, has_no_element};
#[cfg(verus_keep_ghost)]
use super::table::reads;
#[cfg(verus_keep_ghost)]
use super::table::{Column, Kind};
use super::table::{Running, Table, own, read_column};
use super::time::{characters, lowered};
#[cfg(verus_keep_ghost)]
use super::times::small;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
use crate::form::{Choice, From as Who, Keys, Limit, Order};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    by_whom, is_node, lemma_count, lemma_keep_says, lemma_order, lemma_order_key, lemma_set,
};
#[cfg(verus_keep_ghost)]
use crate::made::{each, lemma_absent, lemma_there, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::rows::directions;
use crate::words::{Dir, Place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;

verus! {

/// The options that are read.
pub(in crate::spl) open spec fn rank_options() -> Seq<Text> {
    seq!["limit"@, "countfield"@, "percentfield"@, "showcount"@, "showperc"@, "useother"@]
}

/// Whether a `top` or `rare` is one that is read: what it asks is said, and its limit has 32 bits.
pub(in crate::spl) open spec fn is_read_top(of: Stage, words: Seq<Word>) -> bool {
    &&& ranked(of, words) matches Some(asks) && asks.most <= u32::MAX
    &&& nothing_past(rest_of(words))
}

/// The words without a number before them.
pub(in crate::spl) open spec fn rest_of(words: Seq<Word>) -> Seq<Word> {
    if words.len() > 0 && words[0].kind is Number {
        words.skip(1)
    } else {
        words
    }
}

/// Whether nothing is past the word after the last, which is where the meaning looks for the
/// fields after a `by` that is not there. It is so of every list, and `vstd` does not say it.
/// Asked only where there is no `by`.
pub(in crate::spl) open spec fn nothing_past(words: Seq<Word>) -> bool {
    by_at(words) == words.len() ==> words.skip((words.len() + 1) as int).len() == 0
}

/// Whether the words after the command are fields, and others after a `by`.
pub(in crate::spl) open spec fn are_fields(words: Seq<Word>) -> bool {
    let rest = rest_of(words);
    let split = by_at(rest) as int;
    &&& all_names(rest.take(split))
    &&& all_names(rest.skip(split + 1))
    &&& split < rest.len() ==> rest.skip(split + 1).len() > 0
}

/// Whether these are the fields, and those after `by`.
pub(in crate::spl) open spec fn words_say(
    words: Seq<Word>,
    fields: Seq<Text>,
    by: Seq<Text>,
) -> bool {
    let rest = rest_of(words);
    let split = by_at(rest) as int;
    &&& are_fields(words)
    &&& fields == word_names(rest.take(split))
    &&& by == word_names(rest.skip(split + 1))
}

/// A longer text of digits writes no less.
proof fn lemma_value_grows(s: Text, n: nat)
    requires
        n <= s.len(),
    ensures
        digits_value(s.take(n as int)) <= digits_value(s),
    decreases s.len() - n,
{
    if n < s.len() {
        lemma_value_grows(s, n + 1);
        let more = s.take((n + 1) as int);
        assert(more.drop_last() =~= s.take(n as int));
    } else {
        assert(s.take(n as int) =~= s);
    }
}

/// `by` stands no later than the words are many.
proof fn lemma_by_at(words: Seq<Word>)
    ensures
        by_at(words) <= words.len(),
    decreases words.len(),
{
    if words.len() > 0 {
        lemma_by_at(words.skip(1));
    }
}

} // verus!

/// What a `top` or `rare` is asked, as it is read.
#[verus_verify]
pub(super) struct Asks {
    /// How many values, and whether the search says so; 0 is all.
    pub(super) most: (u32, bool),
    /// The fields.
    pub(super) fields: Vec<String>,
    /// Those after `by`.
    pub(super) by: Vec<String>,
    /// The column of the counts, and whether it is there.
    pub(super) count: (String, bool),
    /// The column of the shares, and whether it is there.
    pub(super) percent: (String, bool),
}

verus! {

impl Asks {
    /// The meaning's.
    pub(super) open spec fn said(self) -> Ranked {
        Ranked {
            most: self.most.0 as nat,
            fields: texts_of(self.fields@),
            by: texts_of(self.by@),
            count: self.count.0@,
            has_count: self.count.1,
            percent: self.percent.0@,
            has_percent: self.percent.1,
        }
    }
}

} // verus!

/// The number that a text of digits writes. None where it is no such text, or the number has more
/// than 32 bits.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => whole(of@) == Some(n as nat),
            None => whole(of@) matches Some(n) ==> n > u32::MAX,
        },
)]
fn number_of(of: &str) -> Option<u32> {
    let s = characters(of);
    if s.is_empty() {
        return None;
    }
    let mut n: u32 = 0;
    let mut i = 0;
    proof! {
        assert(s@.take(0) =~= Seq::empty());
        assert(s@.skip(0) =~= s@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == of@,
            n == digits_value(s@.take(i as int)),
            leading(s@) == i + leading(s@.skip(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let c = s[i];
        proof! {
            let rest = s@.skip(i as int);
            assert(rest[0] == c);
            assert(rest.skip(1) =~= s@.skip(i + 1));
            let upto = s@.take(i + 1);
            assert(upto.drop_last() =~= s@.take(i as int));
            assert(upto.last() == c);
        }
        if !c.is_ascii_digit() {
            proof! { assert(leading(s@.skip(i as int)) == 0); }
            return None;
        }
        let one = c as u32 - 48;
        let ten = n.checked_mul(10);
        let more = match ten {
            Some(ten) => ten.checked_add(one),
            None => None,
        };
        #[expect(
            clippy::question_mark,
            reason = "the proof stands where nothing is given"
        )]
        let Some(more) = more else {
            proof! {
                lemma_value_grows(s@, (i + 1) as nat);
                assert(s@.take(s@.len() as int) =~= s@);
            }
            return None;
        };
        n = more;
        i += 1;
    }
    proof! {
        assert(s@.take(s@.len() as int) =~= s@);
        assert(s@.skip(s@.len() as int) =~= Seq::empty());
    }
    Some(n)
}

/// A yes or a no as an option writes it.
#[verus_spec(r => ensures r == flag(of@))]
fn says_yes(of: &str) -> Option<bool> {
    if of == "t" || of == "true" || of == "1" {
        Some(true)
    } else if of == "f" || of == "false" || of == "0" {
        Some(false)
    } else {
        None
    }
}

/// Whether a word is `by`, in any letter case.
#[verus_spec(r =>
    ensures
        r == (of.kind is Name && fold(Case::Ascii, of.name@) == "by"@),
)]
fn is_by(of: &Word) -> bool {
    let all = characters(of.name.as_str());
    let small_ones = lowered(&all, 0, all.len());
    proof! {
        assert(all@.subrange(0, all@.len() as int) =~= all@);
        assert(fold(Case::Ascii, of.name@) =~= small(of.name@));
    }
    matches!(of.kind, WordKind::Name) && small_ones.as_str() == "by"
}

/// Whether every option is one that is read, each once.
#[verus_spec(r => ensures r == options_in(*of, rank_options()))]
fn are_options(of: &Stage) -> bool {
    let all = of.options.as_slice();
    let mut i = 0;
    proof! {
        assert(rank_options()[0] == "limit"@ && rank_options()[1] == "countfield"@ && rank_options()[2] == "percentfield"@);
        assert(rank_options()[3] == "showcount"@ && rank_options()[4] == "showperc"@ && rank_options()[5] == "useother"@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of.options@,
            rank_options().len() == 6,
            rank_options()[0] == "limit"@ && rank_options()[1] == "countfield"@ && rank_options()[2] == "percentfield"@,
            rank_options()[3] == "showcount"@ && rank_options()[4] == "showperc"@ && rank_options()[5] == "useother"@,
            forall|k: int| 0 <= k < i ==> !(#[trigger] of.options@[k]).joins && rank_options().contains(of.options@[k].name@),
            forall|k: int, j: int| 0 <= j < k < i ==> (#[trigger] of.options@[k]).name@ != (#[trigger] of.options@[j]).name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let one = &all[i];
        proof! { assert(of.options@[i as int] == *one); }
        let name = one.name.as_str();
        let known = name == "limit"
            || name == "countfield"
            || name == "percentfield"
            || name == "showcount"
            || name == "showperc"
            || name == "useother";
        proof! {
            if rank_options().contains(name@) {
                let k = choose|k: int| 0 <= k < 6 && rank_options()[k] == name@;
                assert(k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 5);
            }
        }
        if one.joins || !known {
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < all@.len(),
                all@ == of.options@,
                name@ == of.options@[i as int].name@,
                forall|k: int| 0 <= k < j ==> (#[trigger] of.options@[k]).name@ != name@,
            decreases i - j,
        ))]
        while j < i {
            if all[j].name.as_str() == name {
                proof! { assert(of.options@[j as int].name@ == of.options@[i as int].name@); }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// The value of an option, where a stage has it.
#[verus_spec(r =>
    requires
        options_in(*of, rank_options()),
    ensures
        option(*of, name@) == match r { Some(t) => Some(t@), None => None },
)]
fn value_of<'a>(of: &'a Stage, name: &str) -> Option<&'a str> {
    let all = of.options.as_slice();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of.options@,
            options_in(*of, rank_options()),
            forall|k: int| 0 <= k < i ==> (#[trigger] of.options@[k]).name@ != name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].name.as_str() == name {
            proof! {
                let at = choose|k: int| 0 <= k < of.options@.len() && (#[trigger] of.options@[k]).name@ == name@;
                assert(of.options@[i as int].name@ == name@);
                assert(at == i);
            }
            return Some(all[i].value.as_str());
        }
        i += 1;
    }
    None
}

/// An option that is a name, or the name that there is without it.
#[verus_spec(r =>
    requires
        options_in(*of, rank_options()),
    ensures
        r@ == match option(*of, name@) { Some(t) => t, None => without@ },
)]
fn name_of(of: &Stage, name: &str, without: &str) -> String {
    match value_of(of, name) {
        Some(value) => value.to_owned(),
        None => without.to_owned(),
    }
}

/// An option that is a yes or a no, yes where it is not written. None where it is neither.
#[verus_spec(r =>
    requires
        options_in(*of, rank_options()),
    ensures
        match option(*of, name@) { Some(t) => r == flag(t), None => r == Some(true) },
)]
fn shown(of: &Stage, name: &str) -> Option<bool> {
    match value_of(of, name) {
        Some(value) => says_yes(value),
        None => Some(true),
    }
}

/// The names of some words, from one on. None where one of them is no name.
#[verus_spec(r =>
    requires
        from <= to <= words@.len(),
    ensures
        match r {
            Some(all) => all_names(words@.subrange(from as int, to as int)) && texts_of(all@) == word_names(words@.subrange(from as int, to as int)),
            None => !all_names(words@.subrange(from as int, to as int)),
        },
)]
fn names_in(words: &[Word], from: usize, to: usize) -> Option<Vec<String>> {
    let mut all: Vec<String> = Vec::new();
    let mut i = from;
    proof_decl! { let ghost part = words@.subrange(from as int, to as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= words@.len(),
            part == words@.subrange(from as int, to as int),
            all@.len() == i - from,
            forall|k: int| 0 <= k < i - from ==> (#[trigger] all@[k])@ == part[k].name@,
            forall|k: int| 0 <= k < i - from ==> (#[trigger] part[k]).kind is Name || part[k].kind is Quoted || part[k].kind is Call,
        decreases to - i,
    ))]
    while i < to {
        let one = &words[i];
        proof! { assert(part[i - from] == *one); }
        if !matches!(
            one.kind,
            WordKind::Name | WordKind::Quoted | WordKind::Call(_)
        ) {
            return None;
        }
        all.push(one.name.clone());
        i += 1;
    }
    proof! { assert(texts_of(all@) =~= word_names(part)); }
    Some(all)
}

/// Where `by` stands from a word on, or how many words there are.
#[verus_spec(r =>
    requires
        from <= words@.len(),
    ensures
        r == from + by_at(words@.skip(from as int)),
        from <= r <= words@.len(),
)]
fn by_from(words: &[Word], from: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= words@.len(),
            from + by_at(words@.skip(from as int)) == i + by_at(words@.skip(i as int)),
        decreases words@.len() - i,
    ))]
    while i < words.len() {
        proof! {
            assert(words@.skip(i as int)[0] == words@[i as int]);
            assert(words@.skip(i as int).skip(1) =~= words@.skip(i + 1));
        }
        if is_by(&words[i]) {
            return i;
        }
        i += 1;
    }
    i
}

/// The fields and those after `by`, and whether a number is before them.
#[verus_spec(r =>
    ensures
        match r {
            Some((number, fields, by)) => {
                &&& number == (words@.len() > 0 && words@[0].kind is Number)
                &&& nothing_past(rest_of(words@)) ==> words_say(words@, texts_of(fields@), texts_of(by@))
            },
            None => !are_fields(words@),
        },
)]
fn parts(words: &[Word]) -> Option<(bool, Vec<String>, Vec<String>)> {
    let number = !words.is_empty() && matches!(words[0].kind, WordKind::Number);
    #[expect(
        clippy::bool_to_int_with_if,
        reason = "the prover knows nothing of `usize::from`"
    )]
    let from = if number { 1 } else { 0 };
    let split = by_from(words, from);
    proof_decl! {
        let ghost rest = rest_of(words@);
        let ghost at = by_at(rest) as int;
    }
    proof! {
        assert(rest =~= words@.skip(from as int));
        assert(split == from + at);
        assert(rest.take(at) =~= words@.subrange(from as int, split as int));
    }
    let fields = names_in(words, from, split)?;
    let by = if split < words.len() {
        proof! { assert(rest.skip(at + 1) =~= words@.subrange(split + 1, words@.len() as int)); }
        let by = names_in(words, split + 1, words.len())?;
        proof! {
            assert(texts_of(by@).len() == by@.len());
            assert(word_names(rest.skip(at + 1)).len() == rest.skip(at + 1).len());
        }
        if by.is_empty() {
            return None;
        }
        by
    } else {
        Vec::new()
    };
    proof! {
        if split >= words@.len() && nothing_past(rest) {
            lemma_by_at(rest);
            assert(at + 1 == rest.len() + 1);
            assert(rest.skip(at + 1).len() == 0);
            assert(texts_of(by@) =~= word_names(rest.skip(at + 1)));
        }
    }
    Some((number, fields, by))
}

/// Whether the names are each of a field, and no two are one.
#[verus_spec(r => ensures r == keys_said(texts_of(names@)))]
fn are_different(names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> is_plain_name(#[trigger] texts_of(names@)[k]),
            forall|k: int, j: int| 0 <= j < k < i ==> #[trigger] texts_of(names@)[k] != #[trigger] texts_of(names@)[j],
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! { assert(texts_of(names@)[i as int] == name@); }
        if !is_name(name) {
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i < names@.len(),
                name@ == texts_of(names@)[i as int],
                forall|k: int| 0 <= k < j ==> #[trigger] texts_of(names@)[k] != name@,
            decreases i - j,
        ))]
        while j < i {
            proof! { assert(texts_of(names@)[j as int] == names@[j as int]@); }
            if names[j].as_str() == name {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

/// Some names and then others.
#[verus_spec(r => ensures texts_of(r@) == texts_of(a@) + texts_of(b@))]
pub(super) fn joined(a: &[String], b: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k])@ == a@[k]@,
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        r.push(a[i].clone());
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= b@.len(),
            r@.len() == a@.len() + i,
            forall|k: int| 0 <= k < a@.len() ==> (#[trigger] r@[k])@ == a@[k]@,
            forall|k: int| a@.len() <= k < a@.len() + i ==> (#[trigger] r@[k])@ == b@[k - a@.len()]@,
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        r.push(b[i].clone());
        i += 1;
    }
    proof! { assert(texts_of(r@) =~= texts_of(a@) + texts_of(b@)); }
    r
}

/// What a `top` or `rare` is asked. None where the search fails, or nothing is said of it.
#[verus_spec(r =>
    ensures
        match r {
            Some(a) => {
                &&& options_in(*of, rank_options())
                &&& nothing_past(rest_of(words@)) ==> ranked(*of, words@) == Some(a.said())
            },
            None => !is_read_top(*of, words@),
        },
)]
fn read_top(of: &Stage, words: &[Word]) -> Option<Asks> {
    if !are_options(of) {
        return None;
    }
    proof! {
        if is_read_top(*of, words@) {
            assert(are_fields(words@));
        }
    }
    let (number, fields, by) = parts(words)?;
    let most = match (value_of(of, "limit"), number) {
        (Some(_), true) => return None,
        (Some(limit), false) => (number_of(limit)?, true),
        (None, true) => (number_of(words[0].text.as_str())?, true),
        (None, false) => (10, false),
    };
    let has_count = shown(of, "showcount")?;
    let has_percent = shown(of, "showperc")?;
    let other = match value_of(of, "useother") {
        Some(value) => says_yes(value)?,
        None => false,
    };
    let count = name_of(of, "countfield", "count");
    let percent = name_of(of, "percentfield", "percent");
    let names = joined(&fields, &by);
    if other
        || fields.is_empty()
        || count.is_empty()
        || percent.is_empty()
        || count.as_str() == percent.as_str()
        || !are_different(&names)
        || among(&names, &count)
        || among(&names, &percent)
    {
        return None;
    }
    Some(Asks {
        most,
        fields,
        by,
        count: (count, has_count),
        percent: (percent, has_percent),
    })
}

verus! {

// ---- What is said
/// Whether something is said of a `top` or a `rare`, as the head of this module says.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_top(cols: Layout, of: Stage, words: Seq<Word>) -> bool {
    &&& is_read_top(of, words)
    &&& of.name@ == "top"@ || of.name@ == "rare"@ && option(of, "useother"@) is None
    &&& ({
        let asks = ranked(of, words)->0;
        &&& asks.has_count
        &&& asks.has_percent ==> is_shared(cols, asks.percent) && are_openable(cols, asks.by)
        &&& is_plain_name(asks.count)
        &&& forall|i: int|
            0 <= i < (asks.by + asks.fields).len() ==> !(known_of(
                cols,
                #[trigger] (asks.by + asks.fields)[i],
            ).kind is Time)
    })
}

/// Names that are said are so the other way round.
proof fn lemma_turned_names(a: Seq<Text>, b: Seq<Text>)
    requires
        keys_said(a + b),
    ensures
        keys_said(b + a),
        forall|t: Text| (b + a).contains(t) ==> (a + b).contains(t),
{
    let (x, y) = (a + b, b + a);
    let to = |i: int|
        if i < b.len() {
            a.len() + i
        } else {
            i - b.len()
        };
    assert forall|i: int| 0 <= i < y.len() implies #[trigger] y[i] == x[to(i)] by {}
    assert forall|i: int, j: int| 0 <= i < j < y.len() implies y[i] != y[j] by {
        assert(y[i] == x[to(i)] && y[j] == x[to(j)]);
    }
}

/// The stage that counts the groups is one that is proved.
#[verifier::spinoff_prover]
proof fn lemma_counts_told(
    cols: Layout,
    of: Stage,
    words: Seq<Word>,
    stats: Stage,
    counts: Counts,
    text: Text,
)
    requires
        told_top(cols, of, words),
        stats.name@ == "stats"@ && stats.options@.len() == 0,
        is_counting(counts, ranked(of, words)->0, text),
    ensures
        told_stats(cols, stats, counts),
{
    hide(known_of);
    reveal(told_top);
    reveal(told_stats);
    let asks = ranked(of, words)->0;
    let all = all_asked(counts.items@);
    lemma_counting(counts, asks, text);
    lemma_turned_names(asks.fields, asks.by);
    let by = asks.by + asks.fields;
    assert(names_of(all) =~= seq![asks.count]);
    assert(all[0] == counts_all(asks, text));
    assert(!by.contains(asks.count));
    assert(is_told(cols, all[0]));
    assert(counts_always(all[0].function));
    assert(told_groups(cols, by, all));
    assert(is_plain_item(counts.items@[0])) by {
        reveal_strlit("count");
    }
}

/// Whether some counts are of all rows of each group.
pub(in crate::spl) open spec fn is_counting(counts: Counts, asks: Ranked, text: Text) -> bool {
    &&& !counts.has_where && counts.over@.len() == 0
    &&& counts.by matches Some(by) && texts_of(by@) == asks.by + asks.fields
    &&& counts.items@.len() == 1
    &&& counts.items@[0].same matches Some((_, same)) && same@ == text
    &&& counts.items@[0].asks matches Some(a) && a.function@ == "count"@ && a.of is None && (
    a.alias matches Some(name) && name@ == asks.count)
}

/// What they ask.
proof fn lemma_counting(counts: Counts, asks: Ranked, text: Text)
    requires
        is_counting(counts, asks, text),
    ensures
        all_asked(counts.items@) == seq![counts_all(asks, text)],
        texts_of(counts.by->0@) == asks.by + asks.fields,
{
    super::counted::lemma_words();
    let item = counts.items@[0];
    assert(asked(item) == Some(counts_all(asks, text)));
    assert(all_asked(counts.items@) =~= seq![counts_all(asks, text)]);
}

/// A count of rows reads no value.
proof fn lemma_reads_none(s: Searched, cols: Layout, rows: Seq<Record>)
    ensures
        held_in(s, cols, rows, Of::Rows) == Seq::<Value>::empty(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_reads_none(s, cols, rows.drop_last());
        assert(held_in(s, cols, rows, Of::Rows) =~= Seq::<Value>::empty());
    }
}

/// So each table is one that it can count.
proof fn lemma_few(
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Ranked,
    text: Text,
    may: spec_fn(Ground, Flow) -> bool,
)
    ensures
        all_few(whole, cols, by, seq![counts_all(asks, text)], may),
{
    let all = seq![counts_all(asks, text)];
    assert(super::counted_lists::lists_settled(whole, cols, all, may)) by {
        reveal(counts_all);
    }
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies few_texts(
        asks_of(g, whole),
        cols,
        all,
        f.rows,
    ) && all_ready(asks_of(g, whole), cols, by, all, f.rows) && rows_reached(
        asks_of(g, whole),
        cols,
        all,
        f.rows,
    ) by {
        let s = asks_of(g, whole);
        lemma_reads_none(s, cols, f.rows);
        assert(texts_found(s, cols, f.rows, Of::Rows) =~= Set::<Text>::empty());
    }
}

/// Whether no limit stands beside a `by`.
pub(in crate::spl) open spec fn is_whole_cut(asks: Ranked) -> bool {
    asks.most > 0 ==> asks.by.len() == 0
}

/// What is picked of the groups is what the command gives.
#[verifier::spinoff_prover]
proof fn lemma_top_given(
    whole: Whole,
    cols: Layout,
    mid: Layout,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    text: Text,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        of.does == Does::Top(words),
        told_top(cols, of, words@),
        !(ranked(of, words@)->0).has_percent,
        is_whole_cut(ranked(of, words@)->0),
        forall|n: Text| #[trigger] place_of(mid, n) == column_of(n),
        ({
            let asks = ranked(of, words@)->0;
            picked_of(
                whole,
                mid,
                asks,
                of.name@ == "rare"@,
                groups_of(whole, cols, asks.by + asks.fields, seq![counts_all(asks, text)], may),
            )(g, f)
        }),
    ensures
        given(whole, of, first, may)(g, f),
{
    hide(super::meaning::stages::statistics::grouped);
    hide(super::meaning::stages::statistics::ranking);
    hide(picks);
    hide(ranked);
    reveal(told_top);
    let asks = ranked(of, words@)->0;
    let rare = of.name@ == "rare"@;
    let by = asks.by + asks.fields;
    let all = seq![counts_all(asks, text)];
    let s = asks_of(g, whole);
    let less = groups_of(whole, cols, by, all, may);
    let (groups, found) = choose|groups: Flow, found: Seq<int>| #[trigger]
        less(g, groups) && groups.cols == mid && #[trigger] picks(
            mid,
            asks,
            rare,
            groups.rows,
            found,
            f.rows,
        );
    let before = choose|before: Flow| #[trigger]
        may(g, before) && before.cols == cols && super::meaning::stages::statistics::grouped(
            s,
            cols,
            before.rows,
            super::meaning::stages::statistics::cells_of(s, cols, by),
            by,
            all,
            super::ranked_said::plainly(),
            groups,
        );
    assert(all[0] == counts_all(asks, text));
    assert forall|i: int| 0 <= i < groups.rows.len() implies is_counted(
        mid,
        asks,
        #[trigger] groups.rows[i],
    ) by {
        let row = groups.rows[i];
        assert(super::meaning::stages::rows::at(row, column_of(all[0].name)) is Int);
    }
    assert(asks.fields.len() > 0) by {
        reveal(ranked);
    }
    lemma_ranking(s, before, asks, rare, text, groups, f, found);
    assert(command(s, of, first, before, f)) by {
        letters!["top" "rare"];
    }
}

/// Whether a table is that of the groups, sorted and cut.
pub(in crate::spl) open spec fn is_cut_of(
    mid: Table,
    to: Table,
    asks: Ranked,
    rare: bool,
    keys: Seq<Term>,
) -> bool {
    &&& cols_of(to) == cols_of(mid)
    &&& to.order is Unknown
    &&& asks.most == 0 ==> to.plan == mid.plan
    &&& asks.most > 0 ==> {
        &&& keys.len() == cut_names(asks).len()
        &&& forall|k: int|
            0 <= k < keys.len() ==> reads(#[trigger] keys[k], column_of(cut_names(asks)[k]))
        &&& forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_cut(mid, asks, rare, keys, p)
    }
}

/// Whether it is so by some terms.
pub(in crate::spl) open spec fn is_some_cut(
    mid: Table,
    to: Table,
    asks: Ranked,
    rare: bool,
) -> bool {
    exists|keys: Seq<Term>| #[trigger] is_cut_of(mid, to, asks, rare, keys)
}

/// Each field of the groups stands under its own name.
proof fn lemma_plain_places(cols: Layout, by: Seq<Text>, all: Seq<Asked>, mid: Layout)
    requires
        grouped_cols(cols, by, all, mid),
    ensures
        forall|n: Text| #[trigger] place_of(mid, n) == column_of(n),
{
    assert forall|n: Text| #[trigger] place_of(mid, n) == column_of(n) by {
        lemma_after_place(cols, by, all, mid, n);
    }
}

/// The groups, sorted and cut, are picked of them.
#[verifier::spinoff_prover]
proof fn lemma_cut_flow(
    me: Lowering,
    cols: Layout,
    mid: Table,
    to: Table,
    asks: Ranked,
    rare: bool,
    text: Text,
    keys: Seq<Term>,
    less: spec_fn(Ground, Flow) -> bool,
)
    requires
        is_cut_of(mid, to, asks, rare, keys),
        flows(me, mid, less),
        asks.most > 0 ==> asks.by.len() == 0,
        grouped_cols(cols, asks.by + asks.fields, seq![counts_all(asks, text)], cols_of(mid)),
    ensures
        flows(me, to, picked_of(me.whole(), cols_of(mid), asks, rare, less)),
        cols_of(to) == cols_of(mid),
{
    hide(picked_of);
    hide(cols_of);
    hide(is_cut);
    hide(grouped_cols);
    hide(reads);
    lemma_plain_places(cols, asks.by + asks.fields, seq![counts_all(asks, text)], cols_of(mid));
    lemma_picked_flow(me, mid, to, asks, rare, keys, less);
}

/// The groups, sorted and cut, say what the command gives of each table that is allowed.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_top_flow(
    me: Lowering,
    cols: Layout,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    text: Text,
    keys: Seq<Term>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Top(words),
        told_top(cols, of, words@),
        !(ranked(of, words@)->0).has_percent,
        is_whole_cut(ranked(of, words@)->0),
        is_cut_of(mid, to, ranked(of, words@)->0, of.name@ == "rare"@, keys),
        ({
            let asks = ranked(of, words@)->0;
            let (by, all) = (asks.by + asks.fields, seq![counts_all(asks, text)]);
            &&& flows(me, mid, groups_of(me.whole(), cols, by, all, may))
            &&& grouped_cols(cols, by, all, cols_of(mid))
        }),
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    hide(groups_of);
    hide(picked_of);
    hide(given);
    hide(ranked);
    hide(cols_of);
    hide(rows_in);
    hide(is_cut);
    hide(grouped_cols);
    hide(place_of);
    hide(column_of);
    hide(is_cut_of);
    hide(counts_all);
    let whole = me.whole();
    let asks = ranked(of, words@)->0;
    let rare = of.name@ == "rare"@;
    let by = asks.by + asks.fields;
    let all = seq![counts_all(asks, text)];
    let less = groups_of(whole, cols, by, all, may);
    lemma_cut_flow(me, cols, mid, to, asks, rare, text, keys, less);
    let some = picked_of(whole, cols_of(mid), asks, rare, less);
    let more = given(whole, of, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies more(g, f) by {
        lemma_plain_places(cols, by, all, cols_of(mid));
        lemma_top_given(whole, cols, cols_of(mid), of, first, words, text, may, g, f);
    }
    lemma_wider_flow(me, to, some, more);
}

/// What a table of groups says of the tables that `may` allows.
#[verifier::spinoff_prover]
proof fn lemma_groups_of(
    was: Lowering,
    me: Lowering,
    from: Table,
    mid: Table,
    counts: Counts,
    by: Seq<Text>,
    all: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        groups_said(was, from, me, mid, counts),
        texts_of(counts.by->0@) == by,
        !super::counted_said::has_clock(cols_of(from), by),
        all_asked(counts.items@) == all,
        super::counted_turns::turns_known(from.order, all),
        cut_free(me, was),
        flows(was, from, may),
        all_few(was.whole(), cols_of(from), by, all, may),
    ensures
        flows(me, mid, groups_of(was.whole(), cols_of(from), by, all, may)),
        grouped_cols(cols_of(from), by, all, cols_of(mid)),
{
    hide(all_few);
    hide(groups_of);
    hide(grouped_cols);
    hide(cols_of);
    hide(all_asked);
}

/// The lowering goes on.
pub(in crate::spl) proof fn lemma_groups_go_on(
    was: Lowering,
    me: Lowering,
    from: Table,
    mid: Table,
    counts: Counts,
)
    requires
        groups_said(was, from, me, mid, counts),
    ensures
        super::flows::goes_on(me, was),
        me.whole() == was.whole(),
{
    lemma_goes_on_same(me, was);
}

/// So it is what the stage promises of each of them.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_top_may(
    was: Lowering,
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    counts: Counts,
    text: Text,
    keys: Seq<Term>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Top(words),
        told_top(cols_of(from), of, words@),
        !(ranked(of, words@)->0).has_percent,
        is_whole_cut(ranked(of, words@)->0),
        groups_said(was, from, me, mid, counts),
        is_counting(counts, ranked(of, words@)->0, text),
        is_cut_of(mid, to, ranked(of, words@)->0, of.name@ == "rare"@, keys),
        cut_free(me, was),
        flows(was, from, may),
    ensures
        flows(me, to, given(was.whole(), of, first, may)),
{
    hide(groups_said);
    hide(groups_of);
    hide(all_few);
    hide(given);
    hide(ranked);
    hide(cols_of);
    hide(grouped_cols);
    hide(is_cut_of);
    hide(is_counting);
    hide(counts_all);
    hide(all_asked);
    let (whole, cols) = (was.whole(), cols_of(from));
    let asks = ranked(of, words@)->0;
    lemma_counting(counts, asks, text);
    lemma_groups_go_on(was, me, from, mid, counts);
    lemma_few(whole, cols, asks.by + asks.fields, asks, text, may);
    let all = seq![counts_all(asks, text)];
    assert(super::counted_turns::turns_known(from.order, all)) by {
        reveal(counts_all);
    }
    assert(!super::counted_said::has_clock(cols, asks.by + asks.fields)) by {
        reveal(told_top);
    }
    lemma_groups_of(was, me, from, mid, counts, asks.by + asks.fields, all, may);
    lemma_top_flow(me, cols, mid, to, of, first, words, text, keys, may);
}

/// So it is what the stage promises.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_top(
    was: Lowering,
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    counts: Counts,
    text: Text,
    keys: Seq<Term>,
)
    requires
        of.does == Does::Top(words),
        told_top(cols_of(from), of, words@),
        !(ranked(of, words@)->0).has_percent,
        is_whole_cut(ranked(of, words@)->0),
        groups_said(was, from, me, mid, counts),
        is_counting(counts, ranked(of, words@)->0, text),
        is_cut_of(mid, to, ranked(of, words@)->0, of.name@ == "rare"@, keys),
    ensures
        stage_said(was, from, me, to, of, first),
{
    hide(groups_said);
    hide(given);
    hide(super::staged::reached);
    hide(ranked);
    hide(cols_of);
    hide(is_cut_of);
    hide(is_counting);
    hide(super::staged::told_stage);
    hide(super::staged::stands);
    lemma_groups_go_on(was, me, from, mid, counts);
    assert(cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() ==> super::laid::laid(
        from,
        to,
        of,
    )) by {
        reveal(groups_said);
        reveal(is_cut_of);
        reveal(super::staged::told_stage);
        if cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() {
            let asks = ranked(of, words@)->0;
            lemma_counting(counts, asks, text);
            lemma_top_no_clock(cols_of(from), of, words@);
            super::laid::lemma_top_layout(cols_of(from), asks, text, cols_of(mid));
        }
    }
    if cut_free(me, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) implies flows(me, to, given(was.whole(), of, first, may)) by {
            lemma_top_may(was, me, from, mid, to, of, first, words, counts, text, keys, may);
        }
    }
}

/// No key of it is a time.
#[verifier::spinoff_prover]
proof fn lemma_top_no_clock(cols: Layout, of: Stage, words: Seq<Word>)
    requires
        told_top(cols, of, words),
    ensures
        !super::counted_said::has_clock(
            cols,
            (ranked(of, words)->0).by + (ranked(of, words)->0).fields,
        ),
{
    reveal(told_top);
}

/// What is read of a stage has fields, each once, and its columns are others.
proof fn lemma_asked_apart(of: Stage, words: Seq<Word>)
    requires
        ranked(of, words) is Some,
    ensures
        ({
            let asks = ranked(of, words)->0;
            let all = asks.by + asks.fields;
            &&& asks.fields.len() > 0 && keys_said(all)
            &&& asks.count != asks.percent
            &&& !all.contains(asks.count) && !all.contains(asks.percent)
        }),
{
    let asks = ranked(of, words)->0;
    lemma_turned_names(asks.fields, asks.by);
}

/// What the command gives with the shares is what the stage may give.
#[verifier::spinoff_prover]
proof fn lemma_share_given(
    whole: Whole,
    cols: Layout,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        of.does == Does::Top(words),
        told_top(cols, of, words@),
        ranked_of(whole, cols, ranked(of, words@)->0, of.name@ == "rare"@, may)(g, f),
    ensures
        given(whole, of, first, may)(g, f),
{
    hide(super::meaning::stages::statistics::ranking);
    hide(ranked);
    reveal(told_top);
    let asks = ranked(of, words@)->0;
    let s = asks_of(g, whole);
    let before = choose|before: Flow| #[trigger]
        may(g, before) && before.cols == cols && super::meaning::stages::statistics::ranking(
            s,
            before,
            asks,
            of.name@ == "rare"@,
            f,
        );
    assert(command(s, of, first, before, f)) by {
        letters!["top" "rare"];
    }
}

/// What is said of the shares is what the stage may give of the tables that are allowed.
#[verifier::spinoff_prover]
proof fn lemma_shared_may(
    was: Lowering,
    me: Lowering,
    start: Table,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    by: Way,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Top(words),
        told_top(cols_of(start), of, words@),
        ranked(of, words@) is Some,
        is_part(cols_of(from), ranked(of, words@)->0),
        cut_free(me, was),
        me.whole() == was.whole(),
        is_made_so(was, from, me, to, ranked(of, words@)->0, of.name@ == "rare"@, by),
        is_opened(was, start, from, (ranked(of, words@)->0).by, may),
        are_openable(cols_of(start), (ranked(of, words@)->0).by),
        ((ranked(of, words@)->0).by + (ranked(of, words@)->0).fields).no_duplicates(),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(start) ==> shares_fit(
                asks_of(g, was.whole()),
                cols_of(start),
                ranked(of, words@)->0,
                f.rows,
            ),
    ensures
        flows(me, to, given(was.whole(), of, first, may)),
{
    hide(ranked);
    hide(cols_of);
    hide(rows_in);
    hide(shares_fit);
    hide(given);
    hide(ranked_of);
    hide(is_part);
    hide(opened_may);
    hide(open_cols);
    let (whole, cols) = (was.whole(), cols_of(start));
    let asks = ranked(of, words@)->0;
    let rare = of.name@ == "rare"@;
    let under = opened_may(whole, cols, asks.by, asks.by.len(), may);
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    assert forall|g: Ground, f: Flow| #[trigger]
        under(g, f) && f.cols == cols_of(from) implies shares_fit(
        asks_of(g, whole),
        cols_of(from),
        asks,
        f.rows,
    ) by {
        lemma_opened_fits(g, whole, cols, asks, may, f);
    }
    lemma_shared(was, from, me, to, asks, rare, by, under);
    let some = ranked_of(whole, cols_of(from), asks, rare, under);
    let more = given(whole, of, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies more(g, f) by {
        lemma_ranked_back(g, whole, cols, cols_of(from), asks, rare, may, f);
        lemma_share_given(whole, cols, of, first, words, may, g, f);
    }
    lemma_wider_flow(me, to, some, more);
}

/// Whether a table is the one before it with the fields of `by` opened.
pub(in crate::spl) open spec fn is_opened(
    was: Lowering,
    start: Table,
    from: Table,
    by: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    &&& cols_of(from) == open_cols(cols_of(start), by, by.len())
    &&& flows(was, from, opened_may(was.whole(), cols_of(start), by, by.len(), may))
}

/// The opened tables are in reach as those before them are.
#[verifier::spinoff_prover]
proof fn lemma_opened_fits(
    g: Ground,
    whole: Whole,
    cols: Layout,
    asks: Ranked,
    may: spec_fn(Ground, Flow) -> bool,
    f: Flow,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        (asks.by + asks.fields).no_duplicates(),
        are_openable(cols, asks.by),
        opened_may(whole, cols, asks.by, asks.by.len(), may)(g, f),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> shares_fit(asks_of(g, whole), cols, asks, f.rows),
    ensures
        shares_fit(asks_of(g, whole), f.cols, asks, f.rows),
{
    hide(opened_may);
    hide(super::opened_by::open_all);
    hide(super::opened_by::open_cols);
    hide(rows_in);
    hide(known_of);
    hide(super::meaning::stages::statistics::members);
    hide(super::meaning::stages::statistics::cells_of);
    hide(super::meaning::stages::statistics::rows_with);
    let s = asks_of(g, whole);
    let was = lemma_opened_from(g, whole, cols, asks, may, f);
    assert(shares_fit(s, cols, asks, was.rows));
    assert(was.cols == cols);
    let all = asks.by + asks.fields;
    assert forall|k: Seq<Text>| k.len() == all.len() implies fits(
        (#[trigger] super::meaning::stages::statistics::members(
            f.rows,
            super::meaning::stages::statistics::cells_of(s, f.cols, all),
            k,
            false,
        ).len() * 100) as int,
    ) by {
        assert(super::meaning::stages::statistics::members(
            was.rows,
            super::meaning::stages::statistics::cells_of(s, was.cols, all),
            k,
            false,
        ).len() == super::meaning::stages::statistics::members(
            f.rows,
            super::meaning::stages::statistics::cells_of(s, f.cols, all),
            k,
            false,
        ).len());
    }
    super::opened_by::lemma_open_none(f.cols, asks.by, f.rows, asks.by.len());
    assert(super::opened_by::all_open(f.cols, asks.by, f.rows));
}

/// What is ranked of an opened table is ranked of the table before it.
#[verifier::spinoff_prover]
proof fn lemma_ranked_back(
    g: Ground,
    whole: Whole,
    cols: Layout,
    to: Layout,
    asks: Ranked,
    rare: bool,
    may: spec_fn(Ground, Flow) -> bool,
    after: Flow,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        (asks.by + asks.fields).no_duplicates(),
        are_openable(cols, asks.by),
        ranked_of(whole, to, asks, rare, opened_may(whole, cols, asks.by, asks.by.len(), may))(
            g,
            after,
        ),
    ensures
        ranked_of(whole, cols, asks, rare, may)(g, after),
{
    hide(opened_may);
    hide(super::meaning::stages::statistics::ranking);
    hide(same_counts);
    hide(super::opened_by::same_shape);
    let s = asks_of(g, whole);
    let under = opened_may(whole, cols, asks.by, asks.by.len(), may);
    let mid = choose|mid: Flow| #[trigger]
        under(g, mid) && mid.cols == to && super::meaning::stages::statistics::ranking(
            s,
            mid,
            asks,
            rare,
            after,
        );
    let was = lemma_opened_from(g, whole, cols, asks, may, mid);
    lemma_ranking_back(s, was, mid, asks, rare, after);
    assert(may(g, was));
}

/// What is asked of a stage that shows the shares is what they are proved of.
#[verifier::spinoff_prover]
proof fn lemma_told_part(cols: Layout, of: Stage, words: Seq<Word>)
    requires
        told_top(cols, of, words),
        (ranked(of, words)->0).has_percent,
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        ranked(of, words) is Some,
        ({
            let asks = ranked(of, words)->0;
            is_part(open_cols(cols, asks.by, asks.by.len()), asks)
        }),
        are_openable(cols, (ranked(of, words)->0).by),
        (ranked(of, words)->0).by.no_duplicates(),
        ((ranked(of, words)->0).by + (ranked(of, words)->0).fields).no_duplicates(),
{
    hide(is_shared);
    reveal(told_top);
    let asks = ranked(of, words)->0;
    lemma_asked_apart(of, words);
    let all = asks.by + asks.fields;
    assert(asks.by.no_duplicates()) by {
        assert forall|x: int, y: int|
            0 <= x < asks.by.len() && 0 <= y < asks.by.len() && x != y implies asks.by[x]
            != asks.by[y] by {
            assert(all[x] == asks.by[x] && all[y] == asks.by[y]);
        }
    }
    lemma_part_opened(cols, asks);
}

/// What is proved of a table is so once the fields of `by` are opened.
#[verifier::spinoff_prover]
proof fn lemma_part_opened(cols: Layout, asks: Ranked)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        asks.by.no_duplicates(),
        are_openable(cols, asks.by),
        asks.fields.len() > 0 && keys_said(asks.by + asks.fields),
        asks.has_count && asks.has_percent && asks.count != asks.percent,
        !(asks.by + asks.fields).contains(asks.count),
        !(asks.by + asks.fields).contains(asks.percent),
        is_plain_name(asks.count) && is_shared(cols, asks.percent),
        forall|i: int|
            0 <= i < (asks.by + asks.fields).len() ==> !(known_of(
                cols,
                #[trigger] (asks.by + asks.fields)[i],
            ).kind is Time),
    ensures
        is_part(open_cols(cols, asks.by, asks.by.len()), asks),
{
    hide(known_of);
    hide(open_cols);
    hide(is_plain_name);
    let n = asks.by.len();
    let to = open_cols(cols, asks.by, n);
    let all = asks.by + asks.fields;
    lemma_open_cols(cols, asks.by, n);
    assert(super::ranked_share_by::flat(asks).fields == all);
    assert forall|i: int| 0 <= i < all.len() implies !(known_of(
        to,
        #[trigger] all[i],
    ).kind is Time) by {
        assert(known_of(to, all[i]).kind == known_of(cols, all[i]).kind);
        assert(!(known_of(cols, all[i]).kind is Time));
    }
    assert(known_of(to, asks.percent).kind == known_of(cols, asks.percent).kind);
}

/// The columns after are the same, whether the fields of `by` were opened first or not.
#[verifier::spinoff_prover]
proof fn lemma_same_share_layout(cols: Layout, asks: Ranked)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        asks.by.no_duplicates(),
        are_openable(cols, asks.by),
        !asks.by.contains(asks.percent),
    ensures
        super::laid::share_layout(open_cols(cols, asks.by, asks.by.len()), asks)
            == super::laid::share_layout(cols, asks),
{
    hide(open_cols);
    let n = asks.by.len();
    let to = open_cols(cols, asks.by, n);
    lemma_open_cols(cols, asks.by, n);
    assert(asks.by.take(n as int) =~= asks.by);
    assert(known_of(to, asks.percent) == known_of(cols, asks.percent));
    let one = all_asks(asks);
    let (x, y) = (
        super::beside_rows::beside_cols(cols, Seq::empty(), one, 1),
        super::beside_rows::beside_cols(to, Seq::empty(), one, 1),
    );
    assert(one.len() == 1 && one[0].name == asks.percent);
    let c = Column { kind: Kind::Num, list: false, evaluated: false };
    assert(x == super::pins::set_layout(cols, asks.percent, c) && y == super::pins::set_layout(
        to,
        asks.percent,
        c,
    )) by {
        reveal(super::beside_rows::beside_column);
        reveal_with_fuel(super::beside_rows::beside_cols, 2);
        assert(super::beside_rows::is_always(Seq::empty(), one[0]));
    }
    assert forall|name: Text|
        super::counted_said::clock_column(#[trigger] known_of(x, name))
            == super::counted_said::clock_column(known_of(y, name)) by {
        if name != asks.percent {
            assert(known_of(to, name).kind == known_of(cols, name).kind);
            assert(known_of(to, name).evaluated == known_of(cols, name).evaluated);
            assert(known_of(x, name) == known_of(cols, name));
            assert(known_of(y, name) == known_of(to, name));
        }
    }
    let asked = part_asks(asks);
    assert(known_of(x, asks.percent) == known_of(y, asks.percent));
    assert forall|j: int| 0 <= j < asked.len() implies super::counted_said::ask_column(
        x,
        #[trigger] asked[j],
    ) == super::counted_said::ask_column(y, asked[j]) by {
        assert(j == 0 || j == 1);
    }
    let (p, q) = (super::laid::share_layout(cols, asks), super::laid::share_layout(to, asks));
    assert(p.known =~= q.known) by {
        assert forall|name: Text| #[trigger] p.known.contains_key(name) implies p.known[name]
            == q.known[name] by {
            let names = super::meaning::stages::statistics::names_of(asked);
            let by = asks.by + asks.fields;
            if !by.contains(name) {
                assert(names.contains(name));
                let j = choose|j: int| 0 <= j < names.len() && names[j] == name;
                assert(asked[j].name == name);
            }
        }
    }
}

/// So it is of the tables that are in reach.
#[verifier::spinoff_prover]
proof fn lemma_reached_may(
    was: Lowering,
    me: Lowering,
    start: Table,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    by: Way,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Top(words),
        told_top(cols_of(start), of, words@),
        ranked(of, words@) is Some,
        (ranked(of, words@)->0).has_percent,
        is_part(cols_of(from), ranked(of, words@)->0),
        cut_free(me, was),
        me.whole() == was.whole(),
        is_made_so(was, from, me, to, ranked(of, words@)->0, of.name@ == "rare"@, by),
        cols_of(from) == open_cols(
            cols_of(start),
            (ranked(of, words@)->0).by,
            (ranked(of, words@)->0).by.len(),
        ),
        opens_tables(cols_of(start), (ranked(of, words@)->0).by, may) ==> flows(
            was,
            from,
            opened_may(
                was.whole(),
                cols_of(start),
                (ranked(of, words@)->0).by,
                (ranked(of, words@)->0).by.len(),
                may,
            ),
        ),
        are_openable(cols_of(start), (ranked(of, words@)->0).by),
        ((ranked(of, words@)->0).by + (ranked(of, words@)->0).fields).no_duplicates(),
        super::staged::reached(was.whole(), cols_of(start), of, may),
    ensures
        flows(me, to, given(was.whole(), of, first, may)),
{
    hide(ranked);
    hide(cols_of);
    hide(shares_fit);
    hide(super::staged::in_reach);
    hide(super::staged::table_in_reach);
    hide(super::filed::file_reached);
    hide(given);
    hide(is_part);
    hide(opened_may);
    hide(open_cols);
    let (whole, cols) = (was.whole(), cols_of(start));
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies shares_fit(
        asks_of(g, whole),
        cols,
        ranked(of, words@)->0,
        f.rows,
    ) by {
        assert(super::staged::table_in_reach(asks_of(g, whole), cols, of, f.rows));
        lemma_reach_fits(asks_of(g, whole), cols, of, words, f.rows);
    }
    let asks = ranked(of, words@)->0;
    assert(opens_tables(cols, asks.by, may)) by {
        assert forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols implies super::opened_by::all_open(
            cols,
            asks.by,
            f.rows,
        ) by {
            assert(shares_fit(asks_of(g, whole), cols, asks, f.rows));
            reveal(shares_fit);
        }
    }
    lemma_shared_may(was, me, start, from, to, of, first, words, by, may);
}

/// What is said of the shares is what the stage promises.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_top_shared(
    was: Lowering,
    me: Lowering,
    start: Table,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    by: Way,
)
    requires
        of.does == Does::Top(words),
        told_top(cols_of(start), of, words@),
        (ranked(of, words@)->0).has_percent,
        super::flows::goes_on(me, was),
        is_made_so(was, from, me, to, ranked(of, words@)->0, of.name@ == "rare"@, by),
        cols_of(from) == open_cols(
            cols_of(start),
            (ranked(of, words@)->0).by,
            (ranked(of, words@)->0).by.len(),
        ),
        forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, start, may) && opens_tables(cols_of(start), (ranked(of, words@)->0).by, may)
                ==> flows(
                was,
                from,
                opened_may(
                    was.whole(),
                    cols_of(start),
                    (ranked(of, words@)->0).by,
                    (ranked(of, words@)->0).by.len(),
                    may,
                ),
            ),
    ensures
        stage_said(was, start, me, to, of, first),
{
    hide(ranked);
    hide(cols_of);
    hide(super::staged::reached);
    hide(super::staged::told_stage);
    hide(super::staged::stands);
    hide(super::staged::runs_for);
    hide(super::converted::writes_the_zone);
    hide(given);
    hide(is_part);
    hide(super::laid::laid);
    hide(opened_may);
    hide(open_cols);
    let (whole, cols) = (was.whole(), cols_of(start));
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    lemma_told_part(cols, of, words@);
    lemma_goes_on_same(me, was);
    if cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() {
        lemma_shared_laid(was, me, start, from, to, of, words, by);
    }
    if cut_free(me, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, start, may) && super::staged::reached(whole, cols, of, may) implies flows(
            me,
            to,
            given(whole, of, first, may),
        ) by {
            lemma_reached_may(was, me, start, from, to, of, first, words, by, may);
        }
    }
}

/// A table that is made so has the columns that the search says.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_shared_laid(
    was: Lowering,
    me: Lowering,
    start: Table,
    from: Table,
    to: Table,
    of: Stage,
    words: Vec<Word>,
    by: Way,
)
    requires
        of.does == Does::Top(words),
        (ranked(of, words@)->0).has_percent,
        is_part(cols_of(from), ranked(of, words@)->0),
        cut_free(me, was),
        was.elements() == Map::<Text, Text>::empty(),
        is_made_so(was, from, me, to, ranked(of, words@)->0, of.name@ == "rare"@, by),
        cols_of(from) == open_cols(
            cols_of(start),
            (ranked(of, words@)->0).by,
            (ranked(of, words@)->0).by.len(),
        ),
        are_openable(cols_of(start), (ranked(of, words@)->0).by),
        ranked(of, words@) is Some,
    ensures
        super::laid::laid(start, to, of),
{
    hide(ranked);
    hide(cols_of);
    hide(is_part);
    hide(super::laid::laid);
    hide(super::laid::share_layout);
    hide(open_cols);
    let asks = ranked(of, words@)->0;
    assert(cols_of(start).elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    lemma_asked_apart(of, words@);
    let all = asks.by + asks.fields;
    assert(asks.by.no_duplicates() && !asks.by.contains(asks.percent)) by {
        assert forall|x: int, y: int|
            0 <= x < asks.by.len() && 0 <= y < asks.by.len() && x != y implies asks.by[x]
            != asks.by[y] by {
            assert(all[x] == asks.by[x] && all[y] == asks.by[y]);
        }
        if asks.by.contains(asks.percent) {
            let i = choose|i: int| 0 <= i < asks.by.len() && asks.by[i] == asks.percent;
            assert(all[i] == asks.percent);
        }
    }
    lemma_same_share_layout(cols_of(start), asks);
    super::ranked_share::lemma_share_layout(
        was,
        from,
        me,
        to,
        ranked(of, words@)->0,
        of.name@ == "rare"@,
        by,
    );
    lemma_laid_share(start, to, of, words);
}

/// A table with the share has the columns that the search says.
#[verifier::spinoff_prover]
proof fn lemma_laid_share(from: Table, to: Table, of: Stage, words: Vec<Word>)
    requires
        of.does == Does::Top(words),
        (ranked(of, words@)->0).has_percent,
        cols_of(to) == super::laid::share_layout(cols_of(from), ranked(of, words@)->0),
    ensures
        super::laid::laid(from, to, of),
{
    hide(ranked);
    hide(cols_of);
    hide(super::laid::share_layout);
}

/// What a table in reach is.
#[verifier::spinoff_prover]
proof fn lemma_reach_fits(s: Searched, cols: Layout, of: Stage, words: Vec<Word>, rows: Seq<Record>)
    requires
        of.does == Does::Top(words),
        ranked(of, words@) is Some,
        (ranked(of, words@)->0).has_percent,
        super::staged::table_in_reach(s, cols, of, rows),
    ensures
        shares_fit(s, cols, ranked(of, words@)->0, rows),
{
    hide(ranked);
    hide(shares_fit);
    hide(super::counted::stats_in_reach);
    hide(super::beside_table::beside_in_reach);
}

/// The first of each `by` of the groups are what the command gives.
#[verifier::spinoff_prover]
proof fn lemma_each_given(
    whole: Whole,
    cols: Layout,
    mid: Layout,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    text: Text,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        of.does == Does::Top(words),
        told_top(cols, of, words@),
        !(ranked(of, words@)->0).has_percent,
        (ranked(of, words@)->0).most > 0 && (ranked(of, words@)->0).by.len() > 0,
        forall|n: Text| #[trigger] place_of(mid, n) == column_of(n),
        ({
            let asks = ranked(of, words@)->0;
            each_of(
                whole,
                mid,
                asks,
                of.name@ == "rare"@,
                groups_of(whole, cols, asks.by + asks.fields, seq![counts_all(asks, text)], may),
            )(g, f)
        }),
    ensures
        given(whole, of, first, may)(g, f),
{
    hide(super::meaning::stages::statistics::grouped);
    hide(super::meaning::stages::statistics::ranking);
    hide(picks);
    hide(ranked);
    hide(super::firsts::first_each);
    hide(super::ranked_each::by_values);
    reveal(told_top);
    let asks = ranked(of, words@)->0;
    let rare = of.name@ == "rare"@;
    let by = asks.by + asks.fields;
    let all = seq![counts_all(asks, text)];
    let s = asks_of(g, whole);
    let less = groups_of(whole, cols, by, all, may);
    let run = choose|run: Flow| #[trigger]
        picked_of(whole, mid, unlimited(asks), rare, less)(g, run) && f == (Flow {
            rows: super::firsts::first_each(
                run.rows,
                |row: Record| super::ranked_each::by_values(mid, asks, row),
                asks.most,
            ),
            cols: mid,
        });
    let (groups, found) = choose|groups: Flow, found: Seq<int>| #[trigger]
        less(g, groups) && groups.cols == mid && #[trigger] picks(
            mid,
            unlimited(asks),
            rare,
            groups.rows,
            found,
            run.rows,
        );
    let before = choose|before: Flow| #[trigger]
        may(g, before) && before.cols == cols && super::meaning::stages::statistics::grouped(
            s,
            cols,
            before.rows,
            super::meaning::stages::statistics::cells_of(s, cols, by),
            by,
            all,
            super::ranked_said::plainly(),
            groups,
        ) && super::counted_flow::are_shaped(by, all, groups.rows);
    assert(all[0] == counts_all(asks, text));
    assert forall|i: int| 0 <= i < groups.rows.len() implies is_counted(
        mid,
        asks,
        #[trigger] groups.rows[i],
    ) by {
        let row = groups.rows[i];
        assert(super::meaning::stages::rows::at(row, column_of(all[0].name)) is Int);
    }
    lemma_each_ranking(s, before, asks, rare, text, groups, run.rows, found, f);
    assert(command(s, of, first, before, f)) by {
        letters!["top" "rare"];
    }
}

/// So it is of the tables that are allowed.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_each_may(
    was: Lowering,
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    counts: Counts,
    text: Text,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Top(words),
        told_top(cols_of(from), of, words@),
        !(ranked(of, words@)->0).has_percent,
        (ranked(of, words@)->0).most > 0 && (ranked(of, words@)->0).by.len() > 0,
        groups_said(was, from, me, mid, counts),
        is_counting(counts, ranked(of, words@)->0, text),
        is_some_each(mid, to, ranked(of, words@)->0, of.name@ == "rare"@),
        cut_free(me, was),
        me.whole() == was.whole(),
        flows(was, from, may),
    ensures
        flows(me, to, given(was.whole(), of, first, may)),
{
    hide(groups_said);
    hide(groups_of);
    hide(all_few);
    hide(given);
    hide(ranked);
    hide(cols_of);
    hide(grouped_cols);
    hide(is_counting);
    hide(counts_all);
    hide(all_asked);
    hide(each_of);
    hide(place_of);
    hide(column_of);
    hide(super::firsts::keeps);
    hide(super::ranked_each::sorts_each);
    hide(rows_in);
    let (whole, cols) = (was.whole(), cols_of(from));
    let asks = ranked(of, words@)->0;
    let rare = of.name@ == "rare"@;
    let by = asks.by + asks.fields;
    let all = seq![counts_all(asks, text)];
    lemma_counting(counts, asks, text);
    lemma_few(whole, cols, by, asks, text, may);
    assert(super::counted_turns::turns_known(from.order, all)) by {
        reveal(counts_all);
    }
    lemma_top_no_clock(cols, of, words@);
    lemma_groups_of(was, me, from, mid, counts, by, all, may);
    lemma_plain_places(cols, by, all, cols_of(mid));
    let less = groups_of(whole, cols, by, all, may);
    let (order, per) = choose|order: Running, per: Seq<Term>| #[trigger]
        is_each_of(mid, to, asks, rare, order, per);
    lemma_each_flow(me, mid, to, asks, rare, order, per, less);
    let some = each_of(whole, cols_of(mid), asks, rare, less);
    let more = given(whole, of, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies more(g, f) by {
        lemma_each_given(whole, cols, cols_of(mid), of, first, words, text, may, g, f);
    }
    lemma_wider_flow(me, to, some, more);
}

/// So it is what the stage promises.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_top_each(
    was: Lowering,
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    counts: Counts,
    text: Text,
)
    requires
        of.does == Does::Top(words),
        told_top(cols_of(from), of, words@),
        !(ranked(of, words@)->0).has_percent,
        (ranked(of, words@)->0).most > 0 && (ranked(of, words@)->0).by.len() > 0,
        groups_said(was, from, me, mid, counts),
        is_counting(counts, ranked(of, words@)->0, text),
        is_some_each(mid, to, ranked(of, words@)->0, of.name@ == "rare"@),
    ensures
        stage_said(was, from, me, to, of, first),
{
    hide(groups_said);
    hide(given);
    hide(super::staged::reached);
    hide(ranked);
    hide(cols_of);
    hide(is_counting);
    hide(is_some_each);
    hide(super::staged::told_stage);
    hide(super::staged::stands);
    lemma_groups_go_on(was, me, from, mid, counts);
    if cut_free(me, was) && was.elements() == Map::<Text, Text>::empty() {
        assert(super::laid::laid(from, to, of)) by {
            reveal(groups_said);
            reveal(is_some_each);
            reveal(super::staged::told_stage);
            let asks = ranked(of, words@)->0;
            lemma_counting(counts, asks, text);
            lemma_top_no_clock(cols_of(from), of, words@);
            super::laid::lemma_top_layout(cols_of(from), asks, text, cols_of(mid));
        }
    }
    if cut_free(me, was) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) implies flows(me, to, given(was.whole(), of, first, may)) by {
            lemma_each_may(was, me, from, mid, to, of, first, words, counts, text, may);
        }
    }
}

// ---- Where the rows before it stop
/// The first groups stop where the groups do.
pub(in crate::spl) proof fn lemma_cut_stops(
    me: Lowering,
    mid: Table,
    to: Table,
    asks: Ranked,
    rare: bool,
    keys: Seq<Term>,
)
    requires
        is_cut_of(mid, to, asks, rare, keys),
    ensures
        carries(me, mid, me, to),
{
    super::flows::lemma_goes_on_itself(me);
    if asks.most == 0 {
        super::stopped::lemma_carries_placed(me, mid, to);
    } else {
        super::stopped::lemma_carries_over(me, mid, me, to);
    }
}

/// So do the first of each `by`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_each_stops(
    me: Lowering,
    mid: Table,
    to: Table,
    asks: Ranked,
    rare: bool,
)
    requires
        is_some_each(mid, to, asks, rare),
    ensures
        carries(me, mid, me, to),
{
    super::flows::lemma_goes_on_itself(me);
    let (order, per) = choose|order: Running, per: Seq<Term>| #[trigger]
        is_each_of(mid, to, asks, rare, order, per);
    super::firsts::lemma_keeps_rests(
        to.plan.formal(),
        mid.plan.formal(),
        asks.most,
        crate::made::each(per)->List_0,
        opentide_semantics::words::MissingKey::Drop,
        super::table::keys_of(order),
    );
    super::stopped::lemma_carries_rests(me, mid, me, to);
}

// ---- How a cut is read
/// Whether a key of an order is read by a term, in this direction, and what lacks it last.
pub open spec fn is_key(k: (Term, Choice<Dir>, Choice<Place>), name: Text, rare: bool) -> bool {
    &&& reads(k.0, column_of(name))
    &&& k.1.formal() == super::ranked_said::rank_way(rare).0.formal()
    &&& k.2.formal() == Place::Last.formal()
}

/// A cut is read as what it says.
#[verifier::spinoff_prover]
proof fn lemma_cut_read(
    mid: Table,
    j: formal::Json,
    n_of: formal::Json,
    asks: Ranked,
    rare: bool,
    order: Order,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, mid.plan.formal()),
                ("n"@, n_of),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
            ],
        ),
        n_of == (asks.most as u32).formal() || n_of == by_whom(
            (asks.most as u32).formal(),
            Who::Default,
        ),
        asks.most <= u32::MAX,
        order.0@.len() == 1 + asks.fields.len(),
        forall|k: int|
            0 <= k < order.0@.len() ==> is_key(#[trigger] order.0@[k], cut_names(asks)[k], rare),
        says_plan(j, p),
    ensures
        is_cut(
            mid,
            asks,
            rare,
            order.0@.map_values(|k: (Term, Choice<Dir>, Choice<Place>)| k.0),
            p,
        ),
{
    letters!["node" "input" "n" "per" "order" "past" "ties" "keep" "missing_key" "list_key"];
    let all = seq![
        ("node"@, formal::Json::Str("keep"@)),
        ("input"@, mid.plan.formal()),
        ("n"@, n_of),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order.formal()),
    ];
    assert(all =~= seq![("node"@, formal::Json::Str("keep"@))] + seq![
        ("input"@, mid.plan.formal()),
        ("n"@, n_of),
        ("per"@, formal::Json::List(Seq::empty())),
        ("order"@, order.formal()),
    ]);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "n"@) == member(all, "n"@));
    assert(get(j, "per"@) == member(all, "per"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "past"@) == member(all, "past"@));
    assert(get(j, "ties"@) == member(all, "ties"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    lemma_keep_says(j, p);
    lemma_count(asks.most as u32, p->Keep_n);
    lemma_order(order, p->Keep_order);
    let keys = p->Keep_order->Set_0;
    let way = super::ranked_said::rank_way(rare);
    assert forall|i: int| 0 <= i < keys.len() implies says_term(
        order.0@[i].0.formal(),
        (#[trigger] keys[i]).by,
    ) && keys[i].dir == means::Choice::Set(way.0) && keys[i].missing == means::Choice::Set(
        Place::Last,
    ) by {
        assert(is_key(order.0@[i], cut_names(asks)[i], rare));
        lemma_order_key(order.0@[i], keys[i]);
        lemma_set(way.0, keys[i].dir);
        lemma_set(Place::Last, keys[i].missing);
    }
    let ways = super::ranked_said::rank_ways(0, asks.fields.len(), rare);
    assert forall|e: opentide_semantics::env::Env| #[trigger] directions(e, keys) == ways by {
        assert(directions(e, keys) =~= ways);
    }
}

} // verus!

/// The order of the groups: by the count, and then by the fields.
#[verus_spec(r =>
    ensures
        r.0@.len() == 1 + asks.fields@.len(),
        forall|k: int| 0 <= k < r.0@.len() ==> is_key(#[trigger] r.0@[k], cut_names(asks.said())[k], !top),
)]
fn order_of(asks: &Asks, top: bool) -> Order {
    let mut all = Vec::new();
    all.push((
        read_column(&own(asks.count.0.as_str())),
        Choice::of(if top { Dir::Desc } else { Dir::Asc }),
        Choice::of(Place::Last),
    ));
    let fields = asks.fields.as_slice();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            fields@ == asks.fields@,
            all@.len() == 1 + i,
            forall|k: int| 0 <= k < all@.len() ==> is_key(#[trigger] all@[k], cut_names(asks.said())[k], !top),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        proof! { assert(cut_names(asks.said())[i + 1] == fields@[i as int]@); }
        all.push((
            read_column(&own(fields[i].as_str())),
            Choice::of(if top { Dir::Desc } else { Dir::Asc }),
            Choice::of(Place::Last),
        ));
        i += 1;
    }
    Order(all)
}

/// The counts that `stats` would be asked: how many rows each group has.
#[verus_spec(r =>
    ensures
        is_counting(r, asks.said(), "count"@),
)]
fn counting(asks: &Asks, at: &At) -> Counts {
    let item = Item {
        at: at.clone(),
        same: Some(("count".to_owned(), "count".to_owned())),
        asks: Some(Aggregation {
            function: "count".to_owned(),
            alias: Some(asks.count.0.clone()),
            of: None,
        }),
    };
    Counts {
        items: vec![item],
        by: Some(joined(&asks.by, &asks.fields)),
        over: Vec::new(),
        has_where: false,
    }
}

/// The groups in their order, of which the first are kept where there is a limit.
#[verus_spec(r =>
    ensures
        is_some_cut(mid, r, asks.said(), !top),
)]
pub(super) fn cut(asks: &Asks, top: bool, mid: Table) -> Table {
    proof_decl! { let ghost groups = mid; }
    proof_decl! { let ghost mut keys: Seq<Term> = Seq::empty(); }
    let mid = Table {
        order: Running::Unknown,
        ..mid
    };
    let to = if asks.most.0 == 0 {
        mid
    } else {
        let order = order_of(asks, top);
        let limit = if asks.most.1 {
            Limit::stated(asks.most.0)
        } else {
            Limit::by(Who::Default, asks.most.0)
        };
        proof_decl! { let ghost (given, n_of) = (order, limit.formal()); }
        let plan = mid.plan.keep(limit, Keys::None, order);
        proof! {
            keys = given.0@.map_values(|k: (Term, Choice<Dir>, Choice<Place>)| k.0);
            let said = asks.said();
            let of_node = seq![
                ("input"@, groups.plan.formal()),
                ("n"@, n_of),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, given.formal()),
            ];
            assert(is_node(plan.formal(), "keep"@, of_node)) by {
                assert(each(Keys::<Term>::None.of())->List_0 =~= Seq::<formal::Json>::empty());
                assert(seq![("input"@, groups.plan.formal()), ("n"@, n_of), ("per"@, each(Keys::<Term>::None.of()))] + Keys::<Term>::None.options() + seq![("order"@, given.chosen())] =~= of_node);
            }
            assert forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) implies is_cut(groups, said, !top, keys, p) by {
                lemma_cut_read(groups, plan.formal(), n_of, said, !top, given, p);
            }
            assert forall|k: int| 0 <= k < keys.len() implies reads(#[trigger] keys[k], column_of(cut_names(said)[k])) by {
                assert(is_key(given.0@[k], cut_names(said)[k], !top));
            }
        }
        Table { plan, ..mid }
    };
    proof! { assert(is_cut_of(groups, to, asks.said(), !top, keys)); }
    to
}

/// `top` and `rare` of what is proved; any other table as it was.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => (forall|first: bool| #[trigger] stage_said(*old(me), table, *final(me), to, *of, first))
                && (of.does matches Does::Top(words) && told_top(cols_of(table), *of, words@) && has_no_element(*old(me))
                    && cut_free(*final(me), *old(me)) ==> carries(*old(me), table, *final(me), to)),
            Err(from) => from == table && !(of.does matches Does::Top(words) && told_top(cols_of(table), *of, words@)) && *final(me) == *old(me),
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
pub(super) fn topped(me: &mut Lowering, of: &Stage, table: Table) -> Result<Table, Table> {
    proof! { reveal(told_top); }
    let Does::Top(words) = &of.does else {
        return Err(table);
    };
    let top = of.name.as_str() == "top";
    if !top && of.name.as_str() != "rare" {
        return Err(table);
    }
    let Some(asks) = read_top(of, words) else {
        return Err(table);
    };
    if !asks.count.1 || !is_name(asks.count.0.as_str()) || !top && has_option(of, "useother") {
        return Err(table);
    }
    proof_decl! { let ghost (was, from) = (*me, table); }
    if asks.percent.1 {
        let names = joined(&asks.by, &asks.fields);
        if !may_open(&asks.by, &table) || !may_share(&asks.percent.0, &names, &table) {
            proof! {
                if told_top(cols_of(from), *of, words@) {
                    reveal(told_top);
                    assert(is_read_top(*of, words@) ==> ranked(*of, words@) == Some(asks.said()));
                    assert(texts_of(names@) =~= asks.said().by + asks.said().fields);
                }
            }
            return Err(table);
        }
        proof! {
            assert(texts_of(asks.by@).len() == asks.by@.len());
            assert(texts_of(names@) =~= asks.said().by + asks.said().fields);
            assert(texts_of(asks.fields@).len() == asks.fields@.len());
            assert(is_read_top(*of, words@) ==> ranked(*of, words@) == Some(asks.said()));
        }
        if !are_different(&names)
            || asks.fields.is_empty()
            || among(&names, &asks.count.0)
            || among(&names, &asks.percent.0)
            || asks.count.0 == asks.percent.0
        {
            proof! {
                if told_top(cols_of(from), *of, words@) {
                    lemma_asked_apart(*of, words@);
                }
            }
            return Err(table);
        }
        proof! {
            let said = asks.said();
            let all = said.by + said.fields;
            assert(texts_of(names@) =~= all);
            assert(texts_of(asks.by@).len() == asks.by@.len());
            assert(said.by.no_duplicates()) by {
                assert forall|x: int, y: int|
                    0 <= x < said.by.len() && 0 <= y < said.by.len() && x != y implies said.by[x]
                    != said.by[y] by {
                    assert(all[x] == said.by[x] && all[y] == said.by[y]);
                }
            }
            assert(cols_of(from).elements == Map::<Text, Text>::empty());
            lemma_part_opened(cols_of(from), said);
        }
        let open = opened(asks.by.as_slice(), table);
        proof_decl! { let ghost under = open; }
        let to = shared(me, of, &asks, top, open);
        proof! {
            letters!["top" "rare"];
            let (said, rare) = (asks.said(), !top);
            let by = choose|by: Way| #[trigger] is_made_so(was, under, *me, to, said, rare, by);
            assert forall|first: bool| #[trigger] stage_said(was, from, *me, to, *of, first) by {
                if told_top(cols_of(from), *of, words@) {
                    lemma_top_shared(was, *me, from, under, to, *of, first, *words, by);
                }
            }
            if has_no_element(was) && cut_free(*me, was) {
                assert(carries(was, from, was, under));
                assert(carries(was, under, *me, to));
                assert(carries(was, from, *me, to));
            }
        }
        return Ok(to);
    }
    let counts = counting(&asks, &of.at);
    let stats = Stage {
        at: of.at.clone(),
        starts: of.starts,
        name: "stats".to_owned(),
        given: Vec::new(),
        options: Vec::new(),
        does: Does::Top(Vec::new()),
    };
    let mid = match counted(me, &stats, &counts, table) {
        Ok(mid) => mid,
        Err(table) => {
            proof! {
                if told_top(cols_of(from), *of, words@) {
                    lemma_counts_told(cols_of(from), *of, words@, stats, counts, "count"@);
                }
            }
            return Err(table);
        }
    };
    proof_decl! { let ghost groups = mid; }
    if asks.most.0 > 0 && !asks.by.is_empty() {
        let to = cut_each(me, &asks, top, mid);
        proof! {
            letters!["top" "rare"];
            let (said, rare) = (asks.said(), !top);
            assert(said.by.len() > 0);
            if told_top(cols_of(from), *of, words@) && has_no_element(was) && cut_free(*me, was) {
                lemma_counts_told(cols_of(from), *of, words@, stats, counts, "count"@);
                lemma_each_stops(*me, groups, to, said, rare);
            }
            assert forall|first: bool| #[trigger] stage_said(was, from, *me, to, *of, first) by {
                if told_top(cols_of(from), *of, words@) {
                    lemma_counts_told(cols_of(from), *of, words@, stats, counts, "count"@);
                    lemma_top_each(was, *me, from, groups, to, *of, first, *words, counts, "count"@);
                }
            }
        }
        return Ok(to);
    }
    let to = cut(&asks, top, mid);
    proof_decl! {
        let ghost (said, rare) = (asks.said(), !top);
        let ghost keys = choose|keys: Seq<Term>| #[trigger] is_cut_of(groups, to, said, rare, keys);
    }
    proof! {
        letters!["top" "rare"];
        if told_top(cols_of(from), *of, words@) && has_no_element(was) && cut_free(*me, was) {
            lemma_counts_told(cols_of(from), *of, words@, stats, counts, "count"@);
            lemma_cut_stops(*me, groups, to, said, rare, keys);
        }
        assert forall|first: bool| #[trigger] stage_said(was, from, *me, to, *of, first) by {
            if told_top(cols_of(from), *of, words@) {
                lemma_counts_told(cols_of(from), *of, words@, stats, counts, "count"@);
                lemma_top(was, *me, from, groups, to, *of, first, *words, counts, "count"@, keys);
            }
        }
    }
    Ok(to)
}

/// Whether a stage has an option.
#[verus_spec(r =>
    requires
        options_in(*of, rank_options()),
    ensures
        r == option(*of, name@) is Some,
)]
fn has_option(of: &Stage, name: &str) -> bool {
    value_of(of, name).is_some()
}
