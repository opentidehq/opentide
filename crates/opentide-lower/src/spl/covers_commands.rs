//! What is said of a command is said of some: each kind of stage that `staged::told_stage` names
//! has a stage. A definition there that is emptied fails these.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::assigned::told_eval;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::{told_condition, told_covered};
#[cfg(verus_keep_ghost)]
use super::filled::told_fill;
#[cfg(verus_keep_ghost)]
use super::kept::told_columns;
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{eval_layout, eval_refused, eval_said, rename_items};
#[cfg(verus_keep_ghost)]
use super::plain::{Assigned, Does, Expr, Says, Stage, Tested};
#[cfg(verus_keep_ghost)]
use super::regexed::told_regex;
#[cfg(verus_keep_ghost)]
use super::renamed::told_rename;
#[cfg(verus_keep_ghost)]
use super::staged::{stands, told_stage};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{find, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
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
proof fn check_eval(cols: Layout, of: Stage, parts: Seq<Assigned>)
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

} // verus!
