//! What is said of `top` and `rare` is said of some: `told_top` has a `top limit=0 showperc=f a by
//! h`, a `top limit=3 showperc=f h by u`, and a `top h` and a `rare h` with their shares, over fields
//! that the events may have; and a `top h by u` with its shares, where `u` holds one value, over rows
//! with two of them. A definition there that is emptied fails this.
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
use super::cells::{cell, is_plain_row, lemma_column_of, lemma_written};
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::held::is_flat;
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{flag, option, options_in, whole};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Ranked, cells_of, members, times_in};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{all_names, by_at, keys_said, ranked, word_names};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, known_of};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Stage, Word};
#[cfg(verus_keep_ghost)]
use super::ranked::{nothing_past, rest_of, told_top};
#[cfg(verus_keep_ghost)]
use super::ranked_share::{are_scalar, lemma_times_scalar};
#[cfg(verus_keep_ghost)]
use super::ranked_share_said::shares_fit;
#[cfg(verus_keep_ghost)]
use super::staged::told_stage;
#[cfg(verus_keep_ghost)]
use super::table::{Column, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::as_map;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, one, with};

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
    assert(options_in(of, super::ranked::rank_options())) by {
        reveal(options_in);
    }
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
proof fn lemma_first_words(words: Seq<Word>)
    requires
        words.len() == 3,
        words[0].kind is Name && words[0].name@ == "h"@,
        words[1].kind is Name && words[1].name@ == "by"@,
        words[2].kind is Name && words[2].name@ == "u"@,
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
    lemma_first_words(words@);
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

// ---- With a `by`
/// It is said with its shares beside a `by` whose field holds one value, over rows with two of
/// them.
#[verifier::spinoff_prover]
proof fn lemma_a_share_by(cols: Layout, of: Stage, words: Vec<Word>)
    requires
        of.does == Does::Top(words),
        of.name@ == "top"@,
        of.options@.len() == 0,
        words@.len() == 3,
        words@[0].kind is Name && words@[0].name@ == "h"@,
        words@[1].kind is Name && words@[1].name@ == "by"@,
        words@[2].kind is Name && words@[2].name@ == "u"@,
        !cols.known.contains_key("h"@) && !cols.known.contains_key("percent"@),
        cols.known.contains_key("u"@),
        cols.known["u"@] == (Column { kind: Kind::Str, list: false, evaluated: false }),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
        (ranked(of, words@)->0).has_percent,
        (ranked(of, words@)->0).most == 10 && (ranked(of, words@)->0).by.len() == 1,
        !(known_of(cols, (ranked(of, words@)->0).by[0])).list,
{
    hide(option);
    hide(options_in);
    hide(by_at);
    assert(options_in(of, super::ranked::rank_options())) by {
        reveal(options_in);
    }
    assert(option(of, "limit"@) is None && option(of, "showperc"@) is None) by {
        reveal(option);
    }
    assert(option(of, "countfield"@) is None && option(of, "percentfield"@) is None) by {
        reveal(option);
    }
    assert(option(of, "showcount"@) is None && option(of, "useother"@) is None) by {
        reveal(option);
    }
    lemma_first_words(words@);
    letters();
    reveal_strlit("u");
    reveal_strlit("percent");
    reveal(told_top);
    let (h, u) = ("h"@, "u"@);
    let names = seq![h] + seq![u];
    assert(names.len() == 2 && names[0] == h && names[1] == u);
    assert(h[0] != u[0]);
    assert(keys_said(names));
    assert(!names.contains("count"@) && !names.contains("percent"@));
    assert(ranked(of, words@) is Some);
    let asks = ranked(of, words@)->0;
    assert(asks.by =~= seq![u] && asks.fields =~= seq![h]);
    let by = asks.by + asks.fields;
    assert(by[0] == u && by[1] == h && by.len() == 2);
    assert(!(known_of(cols, h).kind is Time) && !(known_of(cols, u).kind is Time));
    assert(!known_of(cols, u).list);
    assert(!(known_of(cols, "percent"@).kind is Time));
    assert(super::counted::is_plain_name("percent"@) && super::counted::is_plain_name("count"@));
    assert(super::ranked_share::is_shared(cols, "percent"@));
}

/// And it is in reach of two rows with two values of `by`.
#[verifier::spinoff_prover]
proof fn lemma_a_share_by_rows(s: Searched, cols: Layout, of: Ranked)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        of.by == seq!["u"@] && of.fields == seq!["h"@],
        !super::meaning::known_of(cols, "u"@).list,
    ensures
        exists|rows: Seq<Record>| #[trigger]
            shares_fit(s, cols, of, rows) && rows.len() == 2 && cell(rows[0], column_of("u"@))
                != cell(rows[1], column_of("u"@)),
{
    let (u, h) = (column_of("u"@), column_of("h"@));
    let (one_by, other, value) = (
        Value::Str(seq!['a']),
        Value::Str(seq!['b']),
        Value::Str(seq!['x']),
    );
    assert(u != h) by {
        reveal_strlit("u");
        reveal_strlit("h");
        assert("u"@[0] != "h"@[0]);
        lemma_column_of("u"@, "h"@);
    }
    let empty = Seq::<(Text, Value)>::empty();
    assert(is_plain_row(empty)) by {
        assert(as_map(empty) =~= Map::<Text, Value>::empty());
    }
    assert(is_flat(one(one_by)) && is_flat(one(other)) && is_flat(one(value)));
    let (first, second) = (with(empty, u, one_by), with(empty, u, other));
    lemma_written(empty, u, one_by);
    lemma_written(empty, u, other);
    let (a, b) = (with(first, h, value), with(second, h, value));
    lemma_written(first, h, value);
    lemma_written(second, h, value);
    assert(cell(a, u) == one_by && cell(b, u) == other);
    assert(one_by != other) by {
        assert(seq!['a'][0] != seq!['b'][0]);
    }
    let rows = seq![a, b];
    let all = of.by + of.fields;
    assert(all =~= seq!["u"@, "h"@]);
    let cells = cells_of(s, cols, all);
    assert forall|k: Seq<Text>| k.len() == all.len() implies fits(
        (#[trigger] members(rows, cells, k, false).len() * 100) as int,
    ) by {
        assert forall|i: int| 0 <= i < 2 implies #[trigger] times_in(cells(rows[i]), k, false)
            <= 1 by {
            let row = rows[i];
            lemma_field_cell(s, cols, row, "u"@);
            lemma_field_cell(s, cols, row, "h"@);
            assert(cells(row).len() == 2);
            assert(cells(row)[0] == one(cell(row, u)) && cells(row)[1] == one(cell(row, h)));
            assert(are_scalar(cells(row)));
            lemma_times_scalar(cells(row), k);
        }
        assert(times_in(cells(rows[0]), k, false) <= 1);
        assert(times_in(cells(rows[1]), k, false) <= 1);
        reveal_with_fuel(members, 3);
        assert(rows.drop_last() =~= seq![a]);
        assert(seq![a].drop_last() =~= Seq::<Record>::empty());
        assert(members(rows, cells, k, false).len() <= 2);
    }
    assert(shares_fit(s, cols, of, rows)) by {
        assert(of.by.len() == 1 && of.by[0] == "u"@);
        super::opened_by::lemma_open_none(cols, of.by, rows, of.by.len());
        assert(super::opened_by::all_open(cols, of.by, rows));
    }
    assert(rows[0] == a && rows[1] == b);
}

} // verus!
