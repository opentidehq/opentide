//! What is said of a command is said of some: each kind of stage that `staged::told_stage` names
//! has a stage. A definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::assigned::told_eval;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_column_of, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::{told_condition, told_covered};
#[cfg(verus_keep_ghost)]
use super::extracted::{name_here, name_run, named_in, told_rex};
#[cfg(verus_keep_ghost)]
use super::filled::{is_filled, told_fill};
#[cfg(verus_keep_ghost)]
use super::kept::told_columns;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, columns_filled, some_has, stays_name};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    eval_layout, eval_refused, eval_said, group_names, rename_items, unslashed,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, place_of};
#[cfg(verus_keep_ghost)]
use super::plain::{Assigned, Does, Expr, Says, Stage, Tested};
#[cfg(verus_keep_ghost)]
use super::regexed::told_regex;
#[cfg(verus_keep_ghost)]
use super::renamed::told_rename;
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, stands, told_stage};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

verus! {

/// `where 'a'="b"`, whatever is known of the columns.
proof fn check_where(cols: Layout, of: Stage)
    requires
        of.does matches Does::Where(Some(c)) && (c.says matches Says::Compare(_, _, a, b)
            && a.says is Field && b.says is Text),
    ensures
        told_stage(cols, of),
{
    reveal(told_covered);
    reveal(told_condition);
    if let Does::Where(Some(c)) = of.does {
        if let Says::Compare(_, _, a, b) = c.says {
            assert(told_covered(cols, *a) && !told_condition(*a));
            assert(told_covered(cols, *b) && !told_condition(*b));
            assert(told_covered(cols, c) && told_condition(c));
        }
    }
}

/// A field is taken as a value.
#[verifier::spinoff_prover]
proof fn check_field(cols: Layout, x: Expr)
    requires
        x.says is Field,
    ensures
        told_covered(cols, x),
        !eval_refused(cols, x),
{
    reveal(told_covered);
}

/// `eval a=b`, whatever is known of the columns.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_eval(cols: Layout, of: Stage, parts: Seq<Assigned>)
    requires
        of.does matches Does::Eval(Some(all)) && all@ == parts,
        parts.len() == 1,
        parts[0].name@ == "a"@,
        !parts[0].minus,
        parts[0].value matches Some(x) && x.says is Field,
    ensures
        told_stage(cols, of),
{
    hide(eval_refused);
    hide(eval_layout);
    reveal_strlit("a");
    let x = parts[0].value->0;
    check_field(cols, x);
    assert(eval_layout(cols, parts, 0) == cols) by {
        reveal(eval_layout);
    }
    assert(eval_said(cols, parts));
    reveal(told_eval);
    assert(parts[0].name@.len() == 1);
}

/// `fields a`, `fields - a` and, where `_time` is no more the event's own, `table a`.
proof fn check_columns(cols: Layout, of: Stage, names: Seq<Text>)
    requires
        of.does matches Does::Columns(columns) && (columns.names matches Some(all) && texts_of(all@)
            == names) && (of.name@ == "fields"@ || of.name@ == "table"@ && !columns.minus),
        names == seq!["a"@],
        !(cols.clock is Own),
    ensures
        told_stage(cols, of),
{
    reveal(told_columns);
    reveal_strlit("a");
    reveal_strlit("table");
    reveal_strlit("fields");
    assert("table"@.len() == 5 && "fields"@.len() == 6);
}

/// `rename a as b, c as d`, whatever is known of the columns.
proof fn check_rename(cols: Layout, of: Stage)
    requires
        of.does matches Does::Rename(Some(all)) && rename_items(all@) == seq![
            ("a"@, "b"@),
            ("c"@, "d"@),
        ],
    ensures
        told_stage(cols, of),
{
    reveal(told_rename);
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("c");
    reveal_strlit("d");
    assert("a"@[0] == 'a' && "d"@[0] == 'd');
}

/// `search a=b`, whatever is known of the columns.
proof fn check_search(cols: Layout, of: Stage)
    requires
        of.does matches Does::Search(Some(search)) && search.times@.len() == 0 && (
        search.terms matches Some(terms) && terms.asks is Compare),
    ensures
        told_stage(cols, of),
        stands(of, false),
        !stands(of, true),
{
}

/// `fillnull a`, where `a` holds no times.
proof fn check_fill(cols: Layout, of: Stage)
    requires
        of.does matches Does::Fill(Some(names)) && texts_of(names@) == seq!["a"@],
        of.options@.len() == 0,
        !cols.known.contains_key("a"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    reveal(told_fill);
    reveal_strlit("a");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("a"@.len() == 1 && "_time"@.len() == 5 && "_indextime"@.len() == 10);
    assert("a"@[0] == 'a');
}

/// `fillnull`, where the search says that `a` and `b` are all there are: `b`, which no row
/// has a value in, is filled only where the run says it is still a column, and the row without `a`
/// gets its 0.
#[verifier::spinoff_prover]
proof fn check_fill_every(s: Searched, cols: Layout, of: Stage, row: Record, bare: Record)
    requires
        of.does matches Does::Fill(Some(names)) && names@.len() == 0,
        of.options@.len() == 0,
        cols.closed && !cols.arrival,
        cols.known.dom() == set!["a"@, "b"@],
        !(cols.known["a"@].kind is Time) && !(cols.known["b"@].kind is Time),
        cols.elements == Map::<Text, Text>::empty(),
        is_plain_row(row) && is_plain_row(bare),
        cell(row, column_of("a"@)) == Value::Str("x"@),
        cell(row, column_of("b"@)) is Missing,
        cell(bare, column_of("a"@)) is Missing,
        cell(bare, column_of("b"@)) is Missing,
    ensures
        told_stage(cols, of),
        in_reach(s, cols, of, row),
        in_reach(s, cols, of, bare),
        columns_filled(s, of, cols, seq!["a"@, "b"@], false, seq![row, bare]) == if (s.env.opened)(
            stays_name("fillnull"@, of.starts, "b"@),
        ).nth == 1 {
            seq!["a"@, "b"@]
        } else {
            seq!["a"@]
        },
{
    reveal(told_fill);
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("a"@.len() == 1 && "b"@.len() == 1 && "_time"@.len() == 5 && "_indextime"@.len() == 10);
    assert("a"@[0] == 'a' && "b"@[0] == 'b');
    assert(cols.known.contains_key("a"@));
    assert(is_filled(cols, "a"@) && is_filled(cols, "b"@));
    assert forall|name: Text| #[trigger] cols.known.contains_key(name) implies is_filled(cols, name)
        && (cell(row, column_of(name)) is Missing <==> at(row, column_of(name)) is Missing) && (
    cell(bare, column_of(name)) is Missing <==> at(bare, column_of(name)) is Missing) by {
        assert(name == "a"@ || name == "b"@);
        lemma_column_of(name, name);
        lemma_reads_itself(row, column_of(name));
        lemma_reads_itself(bare, column_of(name));
    }
    let rows = seq![row, bare];
    assert(some_has(rows, place_of(cols, "a"@))) by {
        lemma_column_of("a"@, "a"@);
        lemma_reads_itself(row, column_of("a"@));
        assert(rows[0] == row);
    }
    assert(!some_has(rows, place_of(cols, "b"@))) by {
        lemma_column_of("b"@, "b"@);
        lemma_reads_itself(row, column_of("b"@));
        lemma_reads_itself(bare, column_of("b"@));
    }
    let listed = seq!["a"@, "b"@];
    let only = (s.env.opened)(stays_name("fillnull"@, of.starts, "b"@)).nth != 1;
    assert(columns_filled(s, of, cols, listed, false, rows) =~= if only {
        seq!["a"@]
    } else {
        listed
    }) by {
        reveal_with_fuel(Seq::filter, 3);
        assert(listed.drop_last() =~= seq!["a"@]);
        assert(seq!["a"@].drop_last() =~= Seq::<Text>::empty());
    }
}

/// `regex a=b`, whatever is known of the columns.
proof fn check_regex(cols: Layout, of: Stage)
    requires
        of.does matches Does::Regex(Some(Tested::Compared(t))) && t@ == "a=b"@,
    ensures
        told_stage(cols, of),
{
    reveal(told_regex);
    reveal_strlit("a=b");
    reveal_strlit("=");
    let t = "a=b"@;
    assert(t.skip(0)[0] == 'a' && "="@[0] == '=');
    assert(t.skip(1).take(1) =~= "="@);
    reveal_with_fuel(find, 3);
    assert(starts(t.skip(1), "="@));
    assert(!starts(t.skip(0), "="@)) by {
        if starts(t.skip(0), "="@) {
            assert(t.skip(0).take(1)[0] == '=');
        }
    }
    assert(find(t, "="@, 0) == Some(1nat));
    assert(t.take(1) =~= seq!['a'] && t.skip(2) =~= seq!['b']);
}

/// `rex "(?<x>a)"`, whatever is known of the columns but that `x` holds no times. That its group
/// is `x` is what the reader of patterns says.
proof fn check_rex(cols: Layout, of: Stage)
    requires
        of.name@ == "rex"@,
        of.does matches Does::Rex(Some(p)) && p@ == "(?<x>a)"@,
        of.options@.len() == 0,
        group_names("(?<x>a)"@) == seq!["x"@],
        !cols.known.contains_key("x"@),
        !cols.known.contains_key("_raw"@),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        told_stage(cols, of),
{
    reveal(told_rex);
    letters();
    let p = "(?<x>a)"@;
    assert(unslashed(p) =~= p) by {
        reveal_with_fuel(unslashed, 8);
    }
    let (after, rest) = (p.skip(2), p.skip(2).skip(1));
    assert(name_here(after) == Some("x"@)) by {
        reveal_with_fuel(name_run, 3);
        assert(rest.skip(1)[0] == '>');
        assert(name_run(rest) == 1);
        assert(rest.take(1) =~= "x"@);
    }
    assert(named_in(p, Seq::empty()) =~= seq!["x"@]) by {
        reveal_with_fuel(named_in, 8);
        assert(Seq::<Text>::empty().push("x"@) =~= seq!["x"@]);
    }
    assert(is_filled(cols, "x"@));
}

/// The letters of the texts above.
proof fn letters()
    ensures
        "x"@ =~= seq!['x'],
        "(?<x>a)"@ =~= seq!['(', '?', '<', 'x', '>', 'a', ')'],
        "_time"@.len() == 5,
        "_indextime"@.len() == 10,
        "_raw"@.len() == 4,
        "named"@.len() == 5,
{
    reveal_strlit("x");
    reveal_strlit("(?<x>a)");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    reveal_strlit("_raw");
    reveal_strlit("named");
}

} // verus!
