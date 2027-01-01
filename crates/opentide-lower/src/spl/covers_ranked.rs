//! What is said of `top` and `rare` is said of some: `told_top` has a `top limit=0 showperc=f a by
//! h` over fields that the events may have. A definition there that is emptied fails this.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fold, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{flag, option, options_in, whole};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{all_names, by_at, keys_said, ranked, word_names};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Stage, Word};
#[cfg(verus_keep_ghost)]
use super::ranked::{nothing_past, rest_of, told_top};
#[cfg(verus_keep_ghost)]
use super::staged::told_stage;

verus! {

/// The stage.
spec fn is_all_of(of: Stage, words: Seq<Word>) -> bool {
    &&& of.name@ == "top"@
    &&& of.options@.len() == 2
    &&& !of.options@[0].joins && of.options@[0].name@ == "limit"@ && of.options@[0].value@ == "0"@
    &&& !of.options@[1].joins && of.options@[1].name@ == "showperc"@ && of.options@[1].value@
        == "f"@
    &&& words.len() == 3
    &&& words[0].kind is Name && words[0].name@ == "a"@
    &&& words[1].kind is Name && words[1].name@ == "by"@
    &&& words[2].kind is Name && words[2].name@ == "h"@
}

/// The letters of the names.
proof fn letters()
    ensures
        "a"@ =~= seq!['a'],
        "h"@ =~= seq!['h'],
        "by"@ =~= seq!['b', 'y'],
        "0"@ =~= seq!['0'],
        "1"@ =~= seq!['1'],
        "f"@ =~= seq!['f'],
        "t"@ =~= seq!['t'],
        "true"@.len() == 4,
        "count"@ =~= seq!['c', 'o', 'u', 'n', 't'],
        "percent"@.len() == 7,
        "_time"@ =~= seq!['_', 't', 'i', 'm', 'e'],
        "_indextime"@.len() == 10,
        "limit"@ =~= seq!['l', 'i', 'm', 'i', 't'],
        "countfield"@.len() == 10,
        "percentfield"@.len() == 12,
        "showcount"@.len() == 9,
        "showperc"@.len() == 8,
        "useother"@ =~= seq!['u', 's', 'e', 'o', 't', 'h', 'e', 'r'],
        "showperc"@[0] == 's',
{
    reveal_strlit("a");
    reveal_strlit("h");
    reveal_strlit("by");
    reveal_strlit("0");
    reveal_strlit("1");
    reveal_strlit("f");
    reveal_strlit("t");
    reveal_strlit("true");
    reveal_strlit("count");
    reveal_strlit("percent");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    reveal_strlit("limit");
    reveal_strlit("countfield");
    reveal_strlit("percentfield");
    reveal_strlit("showcount");
    reveal_strlit("showperc");
    reveal_strlit("useother");
}

/// Its options.
#[verifier::spinoff_prover]
proof fn lemma_options(of: Stage, words: Seq<Word>)
    requires
        is_all_of(of, words),
    ensures
        options_in(of, super::ranked::rank_options()),
        option(of, "limit"@) == Some("0"@) && whole("0"@) == Some(0nat),
        option(of, "showperc"@) == Some("f"@) && flag("f"@) == Some(false),
        option(of, "countfield"@) is None && option(of, "percentfield"@) is None,
        option(of, "showcount"@) is None && option(of, "useother"@) is None,
{
    letters();
    let all = super::ranked::rank_options();
    assert(all[0] == "limit"@ && all[4] == "showperc"@);
    assert(of.options@[0].name@ == "limit"@ && of.options@[1].name@ == "showperc"@);
    assert("limit"@ != "showperc"@ && "useother"@ != "showperc"@);
    let t = "0"@;
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(t.skip(1) =~= Seq::<char>::empty());
    assert(t.drop_last() =~= Seq::<char>::empty());
    assert(leading(t) == 1 && digits_value(t) == 0);
}

/// Its words.
#[verifier::spinoff_prover]
proof fn lemma_words(of: Stage, words: Seq<Word>)
    requires
        is_all_of(of, words),
    ensures
        rest_of(words) == words,
        by_at(words) == 1,
        words.take(1).len() == 1 && word_names(words.take(1)) == seq!["a"@],
        words.skip(2).len() == 1 && word_names(words.skip(2)) == seq!["h"@],
        all_names(words.take(1)) && all_names(words.skip(2)),
        nothing_past(words),
{
    letters();
    assert(fold(Case::Ascii, words[0].name@).len() == 1);
    assert(fold(Case::Ascii, words[1].name@) =~= "by"@);
    assert(words.skip(1)[0] == words[1]);
    reveal_with_fuel(by_at, 3);
    assert(word_names(words.take(1)) =~= seq!["a"@]);
    assert(word_names(words.skip(2)) =~= seq!["h"@]);
}

/// It is said, where neither field is known to hold times.
#[verifier::spinoff_prover]
proof fn lemma_a_top(cols: Layout, of: Stage, words: Vec<Word>)
    requires
        of.does == Does::Top(words),
        is_all_of(of, words@),
        !cols.known.contains_key("a"@) && !cols.known.contains_key("h"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    hide(option);
    hide(options_in);
    hide(by_at);
    lemma_options(of, words@);
    lemma_words(of, words@);
    letters();
    reveal(told_top);
    let (a, h) = ("a"@, "h"@);
    let names = seq![a] + seq![h];
    assert(names.len() == 2 && names[0] == a && names[1] == h);
    assert(keys_said(names));
    assert(!names.contains("count"@) && !names.contains("percent"@));
    assert(ranked(of, words@) is Some);
    let by = seq![h] + seq![a];
    assert(by[0] == h && by[1] == a && by.len() == 2);
    assert(!(known_of(cols, a).kind is Time) && !(known_of(cols, h).kind is Time));
}

} // verus!
