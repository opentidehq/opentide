//! What is said of the commands that order, cut or repeat the rows is said of some: each has a
//! stage that `staged::told_stage` names, over a table whose order `staged::runs_for` takes. A
//! definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::cells::cell;
#[cfg(verus_keep_ghost)]
use super::converted::{
    all_times, dates_in_reach, each_time_read, read_next, reads_as_time, shares_letters,
    told_convert,
};
#[cfg(verus_keep_ghost)]
use super::deduped::{dedup_in_reach, told_dedup};
#[cfg(verus_keep_ghost)]
use super::headed::told_cut;
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    Converted, blanks, conversions, field_of, is_hex, key_order, number_length, number_start, octets,
    options_in, rows_order, sort_count, sort_keys as sort_keys_said, sort_number, sort_text, starred,
    text_order, time_format, whole,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{column_of, known_of};
#[cfg(verus_keep_ghost)]
use super::mixed::{HUGE, LONG_HEX};
#[cfg(verus_keep_ghost)]
use super::mixed_order::{kinds_in, looked};
#[cfg(verus_keep_ghost)]
use super::mixed_said::lemma_find_char;
#[cfg(verus_keep_ghost)]
use super::mixed_told::{goes_together, sort_in_reach, told_any_sort};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Makemv, Sort, Stage, Word, WordKind};
#[cfg(verus_keep_ghost)]
use super::revalued::{
    full_parts, lemma_all_kept, lemma_has_text, nomv_in_reach, split_in_reach, told_makemv,
    told_nomv,
};
#[cfg(verus_keep_ghost)]
use super::sorted::{keys_in_reach, told_key};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, runs_for, stands, told_stage};
#[cfg(verus_keep_ghost)]
use super::table::Running;
#[cfg(verus_keep_ghost)]
use super::text_kinds::{circles, kind_of};
#[cfg(verus_keep_ghost)]
use super::text_shapes::{decimal_start, found_by, in_double, is_long, unread};
#[cfg(verus_keep_ghost)]
use super::turned::tells_unread;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, find, leading, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, two_to};
use vstd::prelude::*;

verus! {

/// `5` is a whole number.
proof fn check_five()
    ensures
        whole("5"@) == Some(5nat),
{
    reveal_strlit("5");
    let t = "5"@;
    assert(t =~= seq!['5']);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(t.drop_last().len() == 0);
}

/// `head`, and `head 5`, over events, whatever is known of the columns.
proof fn check_head(cols: Layout, of: Stage, order: Running)
    requires
        of.name@ == "head"@,
        of.does matches Does::Head(cut) && !cut.other && (cut.number is None && !cut.parts || (
        cut.number matches Some(n) && n@ == "5"@)),
        of.options@.len() == 0,
        order is By,
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, false),
{
    reveal(told_cut);
    check_five();
}

/// `dedup user`, whatever is known of the columns; and a row with a text there is one that it is
/// told of.
proof fn check_dedup(s: Searched, cols: Layout, of: Stage, order: Running, row: Record)
    requires
        of.does matches Does::Dedup(dedup) && !dedup.other && dedup.names@.len() == 1
            && dedup.names@[0]@ == "user"@ && dedup.keys@.len() == 0 && dedup.number is None,
        of.options@.len() == 0,
        order is By,
        field_of(s, cols, row, "user"@) == Value::Str("a"@),
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_dedup);
    reveal(dedup_in_reach);
    reveal(keys_in_reach);
}

/// `10000` is a whole number.
proof fn check_no_number(of: Stage, sort: Sort)
    requires
        of.options@.len() == 0,
        sort.number is None,
    ensures
        sort_count(of, sort) == Some(10000nat),
        options_in(of, seq!["limit"@]),
{
}

/// The text of 5 starts with the number 5.
proof fn check_digit()
    ensures
        super::sorted::counted(Value::Int(5)),
{
    let t = opentide_semantics::text::int_text(5);
    assert(t =~= seq!['5']);
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(t.drop_last().len() == 0);
    assert(t.skip(1).len() == 0);
}

/// `sort - count` where `count` is a number, and a row with a 5 there is one that it is told of.
proof fn check_sort(s: Searched, cols: Layout, of: Stage, sort: Sort, order: Running, row: Record)
    requires
        of.does == Does::Sort(sort),
        !sort.turned && sort.number is None && sort.keys@.len() == 1 && (sort.keys@[0] matches Some(
            k,
        ) && k.name@ == "count"@ && k.how is None && k.sign == Some(true)),
        of.options@.len() == 0,
        known_of(cols, "count"@).kind is Num,
        field_of(s, cols, row, "count"@) == Value::Int(5),
    ensures
        told_stage(cols, of),
        runs_for(order, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_any_sort);
    reveal(sort_in_reach);
    check_no_number(of, sort);
    let keys = sort.keys@;
    assert(told_key(cols, keys[0]));
    check_digit();
}

/// `makemv delim="," user`, whatever is known of the columns; and a row with a text without a comma
/// there is one that it is told of.
proof fn check_makemv(s: Searched, cols: Layout, of: Stage, makemv: Makemv, row: Record)
    requires
        of.does == Does::Makemv(makemv),
        makemv.by matches Some(by) && by@ == seq![','],
        !makemv.joined,
        makemv.field matches Some(name) && name@ == "user"@,
        of.options@.len() == 0,
        !(known_of(cols, "user"@).kind is Time),
        field_of(s, cols, row, "user"@) == Value::Str(seq!['a']),
        cell(row, column_of("user"@)) == Value::Str(seq!['a']),
    ensures
        told_stage(cols, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_makemv);
    reveal(split_in_reach);
    check_user();
    let (t, by) = (seq!['a'], seq![',']);
    let v = Value::Str(t);
    lemma_has_text(super::table::any_text(), v);
    reveal_with_fuel(find, 3);
    assert(t.skip(0)[0] != by[0]);
    assert(find(t, by, 0) is None);
    assert(split(t, by) =~= seq![t]);
    let full = |s: Text| s.len() > 0;
    lemma_all_kept(seq![t], full);
    assert(full_parts(t, by) == seq![t]);
}

/// `user` is the name of a field.
proof fn check_user()
    ensures
        !starred("user"@),
        "user"@.len() > 0,
        "user"@ != "_time"@,
        "user"@ != "_indextime"@,
{
    reveal_strlit("user");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
}

/// `nomv user` of a column that `eval` made, and of one with one value.
proof fn check_nomv(s: Searched, cols: Layout, of: Stage, field: Option<String>, row: Record)
    requires
        of.does == Does::Nomv(field),
        field matches Some(name) && name@ == "user"@,
        of.options@.len() == 0,
        !(known_of(cols, "user"@).kind is Time),
        known_of(cols, "user"@).evaluated || !known_of(cols, "user"@).list,
        field_of(s, cols, row, "user"@) == Value::List(seq![Value::Str("a"@), Value::Str("b"@)]),
        cell(row, column_of("user"@)) == field_of(s, cols, row, "user"@),
    ensures
        told_stage(cols, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    reveal(told_nomv);
    reveal(nomv_in_reach);
    check_user();
}

/// `ctime(user)` is one function, which reads and writes `user`.
proof fn check_one_time(words: Seq<Word>)
    requires
        words.len() == 1,
        words[0].kind matches WordKind::Call(Some((f, x))) && f@ == "ctime"@ && x@ == "user"@,
    ensures
        conversions(words) == Some(seq![Converted { ctime: true, from: "user"@, to: "user"@ }]),
{
    check_user();
    reveal_with_fuel(conversions, 2);
    let c = Converted { ctime: true, from: "user"@, to: "user"@ };
    assert(words.skip(1).len() == 0);
    assert(seq![c] + Seq::<Converted>::empty() =~= seq![c]);
}

/// The epoch is a time to both.
proof fn check_epoch()
    ensures
        reads_as_time(Value::Time(0)),
{
}

/// `%Y` has no letter of its own.
proof fn check_year()
    ensures
        shares_letters(seq!['%', 'Y']),
{
    reveal_with_fuel(shares_letters, 3);
    assert(seq!['%', 'Y'].skip(2).len() == 0);
}

/// The one function reads the epoch.
proof fn check_reads(s: Searched, cols: Layout, c: Converted, format: Text, row: Record)
    requires
        reads_as_time(field_of(s, cols, row, c.from)),
    ensures
        each_time_read(s, cols, seq![c], format, row),
{
    hide(reads_as_time);
    assert forall|k: nat| k < 1 implies #[trigger] read_next(s, cols, seq![c], format, k, row) by {
        assert(k == 0);
    }
}

/// `convert timeformat="%Y" ctime(user)`, where the zone of the user is known; and a row with the
/// epoch there is one that it is told of.
proof fn check_convert(s: Searched, cols: Layout, of: Stage, words: Vec<Word>, row: Record)
    requires
        of.does == Does::Convert(words),
        words@.len() == 1,
        words@[0].kind matches WordKind::Call(Some((f, x))) && f@ == "ctime"@ && x@ == "user"@,
        of.options@.len() == 1,
        of.options@[0].name@ == "timeformat"@ && of.options@[0].value@ == seq!['%', 'Y'],
        !of.options@[0].joins,
        !(known_of(cols, "user"@).kind is Time),
        s.zone is Some,
        field_of(s, cols, row, "user"@) == Value::Time(0),
    ensures
        told_stage(cols, of),
        stands(of, false),
        in_reach(s, cols, of, row),
{
    check_one_time(words@);
    check_epoch();
    check_year();
    let c = Converted { ctime: true, from: "user"@, to: "user"@ };
    assert(time_format(of) == seq!['%', 'Y']);
    check_reads(s, cols, c, seq!['%', 'Y'], row);
    assert(told_convert(cols, of, words@)) by {
        reveal(told_convert);
        check_user();
        assert(seq!["timeformat"@][0] == "timeformat"@);
        assert(all_times(cols, seq![c]));
    }
    assert(dates_in_reach(s, cols, of, words@, row)) by {
        reveal(dates_in_reach);
    }
}

/// `tail`, `reverse` and `noop` over events, whatever is known of the columns.
proof fn check_from_end(cols: Layout, tail: Stage, reverse: Stage, noop: Stage, order: Running)
    requires
        tail.name@ == "tail"@,
        tail.does matches Does::Head(cut) && !cut.other && cut.number is None && !cut.parts,
        tail.options@.len() == 0,
        reverse.name@ == "reverse"@ && reverse.does is Unread && reverse.options@.len() == 0,
        noop.name@ == "noop"@ && noop.does is Unread,
        order matches Running::By(keys) && keys@.len() == 1,
    ensures
        told_stage(cols, tail) && runs_for(order, tail) && stands(tail, false),
        told_stage(cols, reverse) && runs_for(order, reverse) && stands(reverse, false),
        told_stage(cols, noop) && runs_for(Running::Unknown, noop) && stands(noop, true),
{
    reveal(told_cut);
    reveal(tells_unread);
    reveal_strlit("tail");
    reveal_strlit("reverse");
    reveal_strlit("noop");
}

// ---- `sort` by a field of no known kind
/// `9` and `10` are whole numbers that a double holds, where `HUGE` and `LONG_HEX`, which no lemma
/// reads, are not found in them.
proof fn check_whole_text(t: Text, n: nat)
    requires
        (t == seq!['9'] && n == 9) || (t == seq!['1', '0'] && n == 10),
        !found_by(HUGE@, t),
        !found_by(LONG_HEX@, t),
    ensures
        in_double(t),
        kind_of(t) == Some("whole"@),
        octets(t) is None,
        sort_number(t) == Some((Value::Int(n as int), true)),
{
    assert(blanks(t) == 0);
    assert(t.skip(0) =~= t);
    assert(opentide_semantics::text::unsigned(t) == t);
    assert(t.skip(t.len() as int) =~= Seq::<char>::empty());
    assert(leading(t) == t.len() && digits_value(t) == n) by {
        reveal_with_fuel(leading, 3);
        reveal_with_fuel(digits_value, 3);
        if n == 10 {
            assert(t.skip(1) =~= seq!['0']);
            assert(t.skip(1).skip(1) =~= Seq::<char>::empty());
            assert(t.drop_last() =~= seq!['1']);
            assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
        } else {
            assert(t.skip(1) =~= Seq::<char>::empty());
            assert(t.drop_last() =~= Seq::<char>::empty());
        }
    }
    assert(opentide_semantics::text::is_number(t));
    assert(opentide_semantics::text::read_number(t) == Some(Value::Int(n as int)));
    assert(t.take(t.len() as int) =~= t);
    assert(number_length(t, t.len()) == t.len());
    assert(number_start(t) == Some(t));
    assert(!is_hex(t));
    assert(decimal_start(t) == Some(t)) by {
        assert(super::text_shapes::rest(t) =~= t);
    }
    assert(octets(t) is None) by {
        reveal_strlit(".");
        assert("."@ =~= seq!['.']);
        lemma_find_char(t, '.', 0);
        assert(opentide_semantics::text::find(t, "."@, 0) is None);
        assert(opentide_semantics::text::split(t, "."@).len() == 1);
    }
    let unit = two_to(1074) as int;
    crate::told::doubles::lemma_two_to_above(1074);
    assert(0 < n * unit < 0x20_0000_0000_0000 * unit) by (nonlinear_arith)
        requires
            unit > 0,
            0 < n <= 10,
    ;
    assert(super::text_shapes::counts(super::text_shapes::past_zeros(t))) by {
        assert(super::text_shapes::zeros(t) == 0);
        assert(super::text_shapes::past_zeros(t) =~= t);
    }
    assert(!is_long(t));
    assert(super::text_shapes::plain(t));
}

/// `b` is a text of no kind that a double holds, where none of the patterns is found in it.
proof fn check_word_text(t: Text)
    requires
        t == seq!['b'],
        !found_by(HUGE@, t),
        !found_by(LONG_HEX@, t),
        !unread(t),
    ensures
        in_double(t),
        kind_of(t) is None,
        octets(t) is None,
        sort_number(t) is None,
{
    assert(blanks(t) == 0);
    assert(t.skip(0) =~= t);
    assert(super::text_shapes::rest(t) =~= t);
    assert(opentide_semantics::text::unsigned(t) == t);
    assert(leading(t) == 0);
    assert(t.skip(0).len() == 1);
    assert(!opentide_semantics::text::is_number(t));
    assert(t.take(1) =~= t);
    assert(opentide_semantics::text::read_number(t) is None);
    assert(number_length(t, 0) == 0);
    assert(number_length(t, 1) == 0);
    assert(number_start(t) is None);
    assert(!is_hex(t));
    assert(super::text_shapes::decimal_length(t) == 0);
    assert(decimal_start(t) is None);
    assert(octets(t) is None) by {
        reveal_strlit(".");
        assert("."@ =~= seq!['.']);
        lemma_find_char(t, '.', 0);
        assert(opentide_semantics::text::find(t, "."@, 0) is None);
        assert(opentide_semantics::text::split(t, "."@).len() == 1);
    }
    assert(!is_long(t));
    assert(!super::text_shapes::plain(t)) by {
        assert(t != seq!['0']) by {
            assert(t[0] != seq!['0'][0]);
        }
    }
    assert(!super::text_kinds::spelled(t)) by {
        reveal_strlit("inf");
        reveal_strlit("INF");
        reveal_strlit("Inf");
        reveal_strlit("Infinity");
        reveal_strlit("INFINITY");
    }
    reveal_strlit("0");
    assert("0"@ =~= seq!['0']);
    assert(opentide_semantics::value::texts(t, "0"@) is After);
}

/// `sort a`, where nothing is known of `a`, is told; rows with the texts `9`, `10` and `b` there,
/// and one without the field, are told of, alone and together; and the meaning has them in that
/// order and no other way round: so the theorem allows no other.
proof fn check_sort_mixed(
    s: Searched,
    cols: Layout,
    of: Stage,
    sort: Sort,
    nine: Record,
    ten: Record,
    word: Record,
    bare: Record,
)
    requires
        of.does == Does::Sort(sort),
        !sort.turned && sort.number is None && sort.keys@.len() == 1 && (sort.keys@[0] matches Some(
            k,
        ) && k.name@ == "a"@ && k.how is None && k.sign is None),
        of.options@.len() == 0,
        !cols.elements.contains_key("a"@),
        !cols.known.contains_key("a"@),
        field_of(s, cols, nine, "a"@) == Value::Str(seq!['9']),
        field_of(s, cols, ten, "a"@) == Value::Str(seq!['1', '0']),
        field_of(s, cols, word, "a"@) == Value::Str(seq!['b']),
        field_of(s, cols, bare, "a"@) == Value::Missing,
        !found_by(HUGE@, seq!['9']) && !found_by(LONG_HEX@, seq!['9']),
        !found_by(HUGE@, seq!['1', '0']) && !found_by(LONG_HEX@, seq!['1', '0']),
        !found_by(HUGE@, seq!['b']) && !found_by(LONG_HEX@, seq!['b']) && !unread(seq!['b']),
    ensures
        told_any_sort(cols, of, sort),
        sort_in_reach(s, cols, sort, nine),
        sort_in_reach(s, cols, sort, ten),
        sort_in_reach(s, cols, sort, word),
        sort_in_reach(s, cols, sort, bare),
        goes_together(s, cols, sort, seq![nine, ten, word, bare]),
        ({
            let by = sort_keys_said(sort.keys@, sort.turned)->0;
            let rows = seq![nine, ten, word, bare];
            forall|i: int, j: int|
                0 <= i < j < 4 ==> #[trigger] rows_order(s, cols, by, 1, rows[i], rows[j]) is Before
                    && rows_order(s, cols, by, 1, rows[j], rows[i]) is After
        }),
{
    reveal_strlit("a");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    let name = "a"@;
    assert(name != "_time"@ && name != "_indextime"@);
    assert(looked(cols, name));
    let by = sort_keys_said(sort.keys@, sort.turned)->0;
    assert(sort_keys_said(sort.keys@, sort.turned) is Some);
    assert(by.len() == 1 && by[0].0 == name && !by[0].1) by {
        reveal_with_fuel(super::meaning::stages::rows::sign_before, 2);
    }
    assert(told_any_sort(cols, of, sort)) by {
        reveal(told_any_sort);
        check_no_number(of, sort);
    }
    let (a, b, c) = (seq!['9'], seq!['1', '0'], seq!['b']);
    check_whole_text(a, 9);
    check_whole_text(b, 10);
    check_word_text(c);
    assert(sort_text(Value::Str(a)) == Some(a));
    assert(sort_text(Value::Str(b)) == Some(b));
    assert(sort_text(Value::Str(c)) == Some(c));
    assert(sort_text(Value::Missing) is None);
    let rows = seq![nine, ten, word, bare];
    assert(sort_in_reach(s, cols, sort, nine) && sort_in_reach(s, cols, sort, ten)
        && sort_in_reach(s, cols, sort, word) && sort_in_reach(s, cols, sort, bare)) by {
        reveal(sort_in_reach);
    }
    let has = kinds_in(s, cols, rows, name);
    assert forall|kind: Text| #[trigger] has(kind) implies kind == "whole"@ by {
        let i = choose|i: int|
            0 <= i < rows.len() && (super::mixed_order::text_in(
                s,
                cols,
                #[trigger] rows[i],
                name,
            ) matches Some(t) && kind_of(t) == Some(kind));
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    assert(!circles(has)) by {
        reveal_strlit("whole");
        reveal_strlit("unread");
        reveal_strlit("address");
        reveal_strlit("padded address");
        reveal_strlit("started");
        reveal_strlit("long started");
        reveal_strlit("early");
        reveal_strlit("signed");
        reveal_strlit("signed started");
        reveal_strlit("signed long started");
        reveal_strlit("long");
        reveal_strlit("inf");
        reveal_strlit("INF");
        reveal_strlit("Inf");
        reveal_strlit("Infinity");
        reveal_strlit("INFINITY");
        reveal_strlit("number");
        reveal_strlit("huge");
        assert("whole"@.len() == 5 && "whole"@[0] == 'w');
    }
    assert(goes_together(s, cols, sort, rows)) by {
        reveal(goes_together);
    }
    let unit = two_to(1074) as int;
    crate::told::doubles::lemma_two_to_above(1074);
    assert(9 * unit < 10 * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(text_order(a, b) is Before && text_order(b, a) is After);
    assert(opentide_semantics::value::texts(a, c) is Before);
    assert(opentide_semantics::value::texts(b, c) is Before);
    assert(opentide_semantics::value::texts(c, a) is After);
    assert(opentide_semantics::value::texts(c, b) is After);
    assert forall|i: int, j: int| 0 <= i < j < 4 implies #[trigger] rows_order(
        s,
        cols,
        by,
        1,
        rows[i],
        rows[j],
    ) is Before && rows_order(s, cols, by, 1, rows[j], rows[i]) is After by {
        reveal_with_fuel(rows_order, 2);
        assert(i == 0 || i == 1 || i == 2);
        assert(j == 1 || j == 2 || j == 3);
    }
}

} // verus!
