//! What is said of `top` and `rare` is said of some: `told_top` has a `top limit=0 showperc=f a by
//! h`, a `top limit=3 showperc=f h by u`, and a `top h` and a `rare h` with their shares, over fields
//! that the events may have. A definition there that is emptied fails this.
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

/// A `top h` or a `rare h` as everybody writes it.
spec fn is_bare(of: Stage, words: Seq<Word>) -> bool {
    &&& of.name@ == "top"@ || of.name@ == "rare"@
    &&& of.options@.len() == 0
    &&& words.len() == 1
    &&& words[0].kind is Name && words[0].name@ == "h"@
}

/// Its words.
#[verifier::spinoff_prover]
proof fn lemma_bare_words(words: Seq<Word>)
    requires
        words.len() == 1,
        words[0].kind is Name && words[0].name@ == "h"@,
        nothing_past(words),
    ensures
        rest_of(words) == words,
        by_at(words) == 1,
        words.take(1) == words && word_names(words) == seq!["h"@] && all_names(words),
        words.skip(2).len() == 0 && word_names(words.skip(2)) == Seq::<Text>::empty(),
        all_names(words.skip(2)),
{
    letters();
    assert(fold(Case::Ascii, words[0].name@).len() == 1);
    reveal_with_fuel(by_at, 3);
    assert(words.take(1) =~= words);
    assert(word_names(words) =~= seq!["h"@]);
    assert(words.skip(2).len() == 0);
    assert(word_names(words.skip(2)) =~= Seq::<Text>::empty());
}

/// It is said with its shares, where the field is not known to hold times.
#[verifier::spinoff_prover]
proof fn lemma_a_bare(cols: Layout, of: Stage, words: Vec<Word>)
    requires
        of.does == Does::Top(words),
        is_bare(of, words@),
        nothing_past(words@),
        !cols.known.contains_key("h"@) && !cols.known.contains_key("percent"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        (ranked(of, words@)->0).has_percent,
{
    hide(by_at);
    lemma_bare_words(words@);
    letters();
    reveal(told_top);
    reveal_strlit("percent");
    assert(option(of, "limit"@) is None && option(of, "useother"@) is None);
    assert(option(of, "countfield"@) is None && option(of, "percentfield"@) is None);
    assert(option(of, "showcount"@) is None && option(of, "showperc"@) is None);
    assert(options_in(of, super::ranked::rank_options()));
    let h = "h"@;
    let names = seq![h];
    assert(names + Seq::<Text>::empty() =~= names && Seq::<Text>::empty() + names =~= names);
    assert(names.len() == 1 && names[0] == h);
    assert(keys_said(names));
    assert(!names.contains("count"@) && !names.contains("percent"@));
    assert(ranked(of, words@) is Some);
    let asks = ranked(of, words@)->0;
    assert(asks.fields == names && asks.by == Seq::<Text>::empty());
    assert(asks.by + asks.fields =~= names);
    assert(asks.percent == "percent"@ && asks.count == "count"@ && asks.most == 10);
    assert(!(known_of(cols, h).kind is Time) && !(known_of(cols, "percent"@).kind is Time));
    assert(super::counted::is_plain_name("percent"@) && super::counted::is_plain_name("count"@));
    assert(super::ranked_share::is_shared(cols, "percent"@));
}

/// A `top limit=3 showperc=f h by u`.
spec fn is_first_of(of: Stage, words: Seq<Word>) -> bool {
    &&& of.name@ == "top"@
    &&& of.options@.len() == 2
    &&& !of.options@[0].joins && of.options@[0].name@ == "limit"@ && of.options@[0].value@ == "3"@
    &&& !of.options@[1].joins && of.options@[1].name@ == "showperc"@ && of.options@[1].value@
        == "f"@
    &&& words.len() == 3
    &&& words[0].kind is Name && words[0].name@ == "h"@
    &&& words[1].kind is Name && words[1].name@ == "by"@
    &&& words[2].kind is Name && words[2].name@ == "u"@
}

/// Its options.
#[verifier::spinoff_prover]
proof fn lemma_first_options(of: Stage, words: Seq<Word>)
    requires
        is_first_of(of, words),
    ensures
        options_in(of, super::ranked::rank_options()),
        option(of, "limit"@) == Some("3"@) && whole("3"@) == Some(3nat),
        option(of, "showperc"@) == Some("f"@) && flag("f"@) == Some(false),
        option(of, "countfield"@) is None && option(of, "percentfield"@) is None,
        option(of, "showcount"@) is None && option(of, "useother"@) is None,
{
    letters();
    reveal_strlit("3");
    let all = super::ranked::rank_options();
    assert(all[0] == "limit"@ && all[4] == "showperc"@);
    assert(of.options@[0].name@ == "limit"@ && of.options@[1].name@ == "showperc"@);
    assert("limit"@ != "showperc"@ && "useother"@ != "showperc"@);
    let t = "3"@;
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(t.skip(1) =~= Seq::<char>::empty());
    assert(t.drop_last() =~= Seq::<char>::empty());
    assert(leading(t) == 1 && digits_value(t) == 3);
}

/// Its words.
#[verifier::spinoff_prover]
proof fn lemma_first_words(of: Stage, words: Seq<Word>)
    requires
        is_first_of(of, words),
    ensures
        rest_of(words) == words,
        by_at(words) == 1,
        words.take(1).len() == 1 && word_names(words.take(1)) == seq!["h"@],
        words.skip(2).len() == 1 && word_names(words.skip(2)) == seq!["u"@],
        all_names(words.take(1)) && all_names(words.skip(2)),
        nothing_past(words),
{
    letters();
    assert(fold(Case::Ascii, words[0].name@).len() == 1);
    assert(fold(Case::Ascii, words[1].name@) =~= "by"@);
    assert(words.skip(1)[0] == words[1]);
    reveal_with_fuel(by_at, 3);
    assert(word_names(words.take(1)) =~= seq!["h"@]);
    assert(word_names(words.skip(2)) =~= seq!["u"@]);
}

/// It is said, where neither field is known to hold times.
#[verifier::spinoff_prover]
proof fn lemma_a_first(cols: Layout, of: Stage, words: Vec<Word>)
    requires
        of.does == Does::Top(words),
        is_first_of(of, words@),
        !cols.known.contains_key("h"@) && !cols.known.contains_key("u"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        (ranked(of, words@)->0).most == 3 && (ranked(of, words@)->0).by.len() == 1,
{
    hide(option);
    hide(options_in);
    hide(by_at);
    lemma_first_options(of, words@);
    lemma_first_words(of, words@);
    letters();
    reveal_strlit("u");
    reveal(told_top);
    let (h, u) = ("h"@, "u"@);
    let names = seq![h] + seq![u];
    assert(names.len() == 2 && names[0] == h && names[1] == u);
    assert(h[0] != u[0]);
    assert(keys_said(names));
    assert(!names.contains("count"@) && !names.contains("percent"@));
    assert(ranked(of, words@) is Some);
    let by = seq![u] + seq![h];
    assert(by[0] == u && by[1] == h && by.len() == 2);
    assert(!(known_of(cols, h).kind is Time) && !(known_of(cols, u).kind is Time));
}

} // verus!
