//! What is said of a `stats` with a `range` is said of some, and of ordinary rows: whole numbers
//! below 2^52 are such as its premise asks ([`range_fits`]). A definition there that is emptied
//! fails this.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::number::{nearest, nearest_size, real_value};
use opentide_semantics::value::{Key, Text, Value, key, scaled, two_to};
use vstd::prelude::*;

use super::columns::texts_of;
use super::counted::{is_plain_item, told_stats};
use super::counted_percents::{lemma_percents, percents};
use super::counted_range::{double, gap, is_double, range_fits};
use super::counted_said::told_groups;
use super::covers_stats::is_of;
use super::meaning::stages::statistics::{
    Asked, Function, Of, all_asked, function, names_of, said_again,
};
use super::meaning::values::known;
use super::meaning::{Layout, known_of};
use super::plain::{Does, Item, Stage};
use super::staged::told_stage;
use crate::told::doubles::{lemma_scaled, lemma_small, lemma_two_to_above, size_of};

/// The names, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// `stats range(b) as c, p50(b) as d by h`.
#[verifier::spinoff_prover]
proof fn check_range(cols: Layout, of: Stage, items: Seq<Item>)
    requires
        of.name@ == "stats"@,
        of.options@.len() == 0,
        of.does matches Does::Counts(counts) && counts.items@ == items && !counts.has_where
            && counts.over@.len() == 0 && (counts.by matches Some(by) && texts_of(by@) == seq![
            "h"@,
        ]),
        items.len() == 2,
        is_of(items[0], "range"@, "b"@, "c"@),
        is_of(items[1], "p50"@, "b"@, "d"@),
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(told_groups);
    hide(said_again);
    hide(function);
    hide(percents);
    reveal(told_stats);
    letters!["a" "b" "c" "d" "h" "eval" "count" "*"];
    lemma_two_words();
    let all = all_asked(items);
    assert(all[0].name == "c"@ && all[0].of == Of::Field("b"@) && all[0].function is Range);
    assert(all[1].name == "d"@ && all[1].of == Of::Field("b"@) && all[1].function is Percentile);
    assert(is_plain_item(items[0]) && is_plain_item(items[1]));
    lemma_range_groups(cols, all);
}

/// The two words.
proof fn lemma_two_words()
    ensures
        function("range"@) == Some(Function::Range),
        percents("p50"@) == Some(50int),
        function("p50"@) is Some && function("p50"@)->0 is Percentile,
{
    hide(function);
    super::counted::lemma_words();
    reveal_strlit("p50");
    assert("p50"@.skip(1) =~= seq!['5', '0']);
    lemma_percents("p50"@);
}

/// Its groups are said, where `h` and `b` hold no times.
#[verifier::spinoff_prover]
proof fn lemma_range_groups(cols: Layout, all: Seq<Asked>)
    requires
        all.len() == 2,
        all[0].name == "c"@ && all[0].function is Range && all[0].of == Of::Field("b"@),
        all[1].name == "d"@ && all[1].function is Percentile && all[1].of == Of::Field("b"@),
        !cols.known.contains_key("h"@),
        !cols.known.contains_key("b"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_groups(cols, seq!["h"@], all),
        !said_again(all, 0) && !said_again(all, 1),
{
    hide(known);
    letters!["a" "b" "c" "d" "h"];
    let by = seq!["h"@];
    assert(names_of(all) =~= seq!["c"@, "d"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(!(known_of(cols, "b"@).kind is Time));
}

/// A whole number below 2^53 and its double are one.
#[verifier::spinoff_prover]
proof fn lemma_whole_double(n: int)
    requires
        0 <= n < two_to(53),
    ensures
        is_double(Value::Int(n)),
        !(real_value(n, 1) is Missing),
        !(real_value(-n, 1) is Missing),
{
    hide(nearest_size);
    hide(size_of);
    hide(scaled);
    lemma_small(n as nat);
    let size = nearest_size(n as nat, 1);
    assert(two_to(52) == 0x10_0000_0000_0000 && two_to(63) == 0x8000_0000_0000_0000) by (compute);
    lemma_scaled(size as u64);
    assert(nearest(n, 1) == Some(size as u64));
    assert(key(Value::Int(n)) == Key::Number(n * two_to(1074))) by {
        lemma_two_to_above(1074);
    }
    assert(double()(Value::Int(n)) == Value::Real(size as u64));
}

/// Whole numbers below 2^53 are such as the premise asks.
#[verifier::spinoff_prover]
proof fn check_fits(numbers: Seq<Value>)
    requires
        forall|i: int|
            0 <= i < numbers.len() ==> ((#[trigger] numbers[i]) matches Value::Int(n) && 0 <= n
                < two_to(53)),
    ensures
        range_fits(numbers),
{
    hide(is_double);
    hide(two_to);
    hide(real_value);
    assert forall|i: int| 0 <= i < numbers.len() implies is_double(#[trigger] numbers[i]) by {
        lemma_whole_double(numbers[i]->Int_0);
    }
    assert forall|i: int, j: int| 0 <= i < numbers.len() && 0 <= j < numbers.len() implies !(
    #[trigger] gap(numbers[i], numbers[j]) is Missing) by {
        let n = numbers[i]->Int_0 - numbers[j]->Int_0;
        assert(numbers[i]->Int_0 * 1 - numbers[j]->Int_0 * 1 == n);
        lemma_whole_double(
            if n < 0 {
                -n
            } else {
                n
            },
        );
    }
}

} // verus!
