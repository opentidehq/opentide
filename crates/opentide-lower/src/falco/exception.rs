//! What Falco writes into the condition of a rule for one of its exceptions
//! (`build_rule_exception_infos` in `rule_loader_compiler.cpp`).
//!
//! What is proved: it is what [`meaning::exception_text`](super::meaning) says.
use opentide_falco::exceptions::{Exception, Item, Strs};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{self, Wrote, exception_text};
use super::number::letters;
use crate::form::Why;
#[cfg(verus_keep_ghost)]
use crate::pattern::views;

verus! {

/// Whether that is what Falco writes.
pub open spec fn is_wrote(r: Result<Option<String>, Why>, of: Wrote) -> bool {
    match of {
        Wrote::Nothing => r matches Ok(None),
        Wrote::Refused => r == Err::<Option<String>, Why>(Why::Closed),
        Wrote::NotGiven => r == Err::<Option<String>, Why>(Why::Unresolved),
        Wrote::Text(text) => r matches Ok(Some(it)) && it@ == text,
    }
}

/// What a list holds is smaller than the list, which ends the recursion over it.
/// It names the list as a part of the item, which the facts about it are
/// found by.
proof fn lemma_held(item: Item, of: Vec<Item>, i: int)
    requires
        item == Item::List(of),
        0 <= i < of@.len(),
    ensures
        is_smaller_than(of@[i], item),
        match item {
            Item::List(all) => all@[i] == of@[i],
            Item::Scalar(_) => false,
        },
{
    assert(match item {
        Item::List(all) => is_smaller_than(all, item) && is_smaller_than(all[i], all),
        Item::Scalar(_) => false,
    });
}

} // verus!

/// Where the first blank is, or the length.
#[verus_spec(r =>
    ensures
        r == meaning::first_blank(of@),
        r <= of@.len(),
        (r < of@.len()) == of@.contains(' '),
)]
fn blank(of: &[char]) -> usize {
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            meaning::first_blank(of@) == i + meaning::first_blank(of@.skip(i as int)),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != ' ',
        decreases of@.len() - i
    ))]
    while i < of.len() {
        if of[i] == ' ' {
            proof! { assert(of@[i as int] == ' '); }
            return i;
        }
        proof! { assert(of@.skip(i as int).skip(1) =~= of@.skip(i + 1)); }
        i += 1;
    }
    i
}

/// The characters from one place to another, as a text.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
fn piece(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    proof! { assert(of@.subrange(from as int, from as int) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ == of@.subrange(from as int, i as int),
        decreases to - i
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
        proof! { assert(out@ =~= of@.subrange(from as int, i as int)); }
    }
    out
}

/// An item as Falco writes it: in quotes when it has a blank.
#[verus_spec(r =>
    ensures
        r@ == meaning::quoted_item(item@),
)]
fn quoted(item: &str) -> String {
    let all = letters(item);
    let has_blank = blank(&all) < all.len();
    let has_quote = !all.is_empty() && (all[0] == '"' || all[0] == '\'');
    if has_blank && !has_quote {
        let mut out = String::new();
        proof! {
            reveal_strlit("\"");
            assert("\""@ =~= seq!['"']);
        }
        out.push('"');
        out.push_str(item);
        out.push('"');
        proof! { assert(out@ =~= "\""@ + item@ + "\""@); }
        out
    } else {
        item.to_owned()
    }
}

/// The text of a value that is one.
#[verus_spec(r =>
    ensures
        match *item {
            Item::Scalar(of) => r matches Some(it) && it@ == of@,
            Item::List(_) => r is None,
        },
)]
fn scalar(item: &Item) -> Option<&str> {
    match item {
        Item::Scalar(of) => Some(of),
        Item::List(_) => None,
    }
}

/// Whether a value is an empty text, or holds one.
#[verus_spec(r =>
    ensures
        r == meaning::holds_empty(*item),
    decreases *item,
)]
fn holds_empty(item: &Item) -> bool {
    match item {
        Item::Scalar(of) => of.is_empty(),
        Item::List(of) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    *item == Item::List(*of),
                    i <= of@.len(),
                    forall|k: int| 0 <= k < i ==> !meaning::holds_empty(#[trigger] of@[k]),
                decreases of@.len() - i
            ))]
            while i < of.len() {
                proof! { lemma_held(*item, *of, i as int); }
                if holds_empty(&of[i]) {
                    proof! { assert(meaning::holds_empty(of@[i as int])); }
                    return true;
                }
                i += 1;
            }
            false
        }
    }
}

/// Whether a `fields` or a `comps` has an empty text.
#[expect(clippy::ref_option, reason = "the contract names the field as it is")]
#[verus_spec(r =>
    ensures
        r == meaning::has_empty_text(*of),
)]
fn has_empty_text(of: &Option<Strs>) -> bool {
    match of {
        Some(Strs::One(of)) => of.is_empty(),
        Some(Strs::Many(all)) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    *of == Some(Strs::Many(*all)),
                    i <= all@.len(),
                    forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@.len() != 0,
                decreases all@.len() - i
            ))]
            while i < all.len() {
                if all[i].is_empty() {
                    proof! {
                        assert(match *of {
                            Some(Strs::Many(those)) => those@[i as int]@.len() == 0,
                            _ => false,
                        });
                    }
                    return true;
                }
                i += 1;
            }
            false
        }
        None => false,
    }
}

/// Whether the reader refuses an exception for an empty text.
#[verus_spec(r =>
    ensures
        r == meaning::reader_refuses(*of),
)]
fn reader_refuses(of: &Exception) -> bool {
    if has_empty_text(&of.fields) || has_empty_text(&of.comps) {
        return true;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.values@.len(),
            forall|k: int| 0 <= k < i ==> !meaning::holds_empty(#[trigger] of.values@[k]),
        decreases of.values@.len() - i
    ))]
    while i < of.values.len() {
        if holds_empty(&of.values[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// A comp without the blanks around it.
#[verus_spec(r =>
    ensures
        r@ == meaning::comp_normalized(comp@),
)]
fn normalized(comp: &str) -> String {
    let all = letters(comp);
    let mut from = 0;
    proof! { assert(all@.skip(0) =~= comp@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= all@.len(),
            meaning::comp_normalized(comp@) == meaning::comp_normalized(all@.skip(from as int)),
        ensures
            from < all@.len() ==> !meaning::is_comp_blank(all@[from as int]),
        decreases all@.len() - from
    ))]
    while from < all.len() {
        let c = all[from];
        if !(c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            break;
        }
        proof! { assert(all@.skip(from as int).skip(1) =~= all@.skip(from + 1)); }
        from += 1;
    }
    let mut to = all.len();
    proof! { assert(all@.subrange(from as int, to as int) =~= all@.skip(from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= all@.len(),
            from < all@.len() ==> !meaning::is_comp_blank(all@[from as int]),
            meaning::comp_normalized(comp@)
                == meaning::comp_normalized(all@.subrange(from as int, to as int)),
        ensures
            from < to ==> !meaning::is_comp_blank(all@[to - 1]),
        decreases to
    ))]
    while from < to {
        let c = all[to - 1];
        if !(c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            break;
        }
        proof! {
            assert(all@.subrange(from as int, to as int).drop_last()
                =~= all@.subrange(from as int, to - 1));
        }
        to -= 1;
    }
    piece(&all, from, to)
}

/// Whether an operator takes a list.
#[verus_spec(r =>
    ensures
        r == meaning::is_list_operator(op@),
)]
fn is_list_operator(op: &str) -> bool {
    op == "intersects" || op == "in" || op == "pmatch"
}

/// Whether an operator takes a modifier.
#[verus_spec(r =>
    ensures
        r == meaning::takes_modifier(op@),
)]
fn takes_modifier(op: &str) -> bool {
    op == "="
        || op == "=="
        || op == "!="
        || op == "contains"
        || op == "icontains"
        || op == "bcontains"
        || op == "startswith"
        || op == "bstartswith"
        || op == "endswith"
        || op == "glob"
        || op == "iglob"
        || op == "regex"
}

/// Whether libsinsp has an operator.
#[verus_spec(r =>
    ensures
        r == meaning::is_operator(op@),
)]
fn is_operator(op: &str) -> bool {
    op == "exists"
        || op == "<="
        || op == "<"
        || op == ">="
        || op == ">"
        || takes_modifier(op)
        || is_list_operator(op)
}

/// Whether a comp is an operator with a modifier.
#[verus_spec(r =>
    ensures
        r == meaning::is_modified(op@),
)]
fn is_modified(op: &str) -> bool {
    let all = letters(op);
    let at = blank(&all);
    if at == all.len() {
        return false;
    }
    let base = piece(&all, 0, at);
    let by = piece(&all, at + 1, all.len());
    proof! {
        assert(base@ =~= op@.take(at as int));
        assert(by@ =~= op@.skip(at + 1));
    }
    let by = by.as_str();
    takes_modifier(base.as_str()) && (by == "oneof" || by == "anyof" || by == "allof")
}

/// Some values as Falco writes them into a list.
#[verus_spec(r =>
    ensures
        r@ == meaning::listing(of@),
)]
fn listing(of: &[Item]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(out@ =~= meaning::listing(of@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ == meaning::listing(of@.take(i as int)),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        let next = match scalar(&of[i]) {
            Some(of) => quoted(of),
            None => String::new(),
        };
        proof! {
            assert(of@.take(i + 1).drop_last() =~= of@.take(i as int));
            assert(of@.take(i + 1).last() == of@[i as int]);
            assert(next@ =~= meaning::quoted_item(meaning::word_of(of@[i as int])));
        }
        if out.is_empty() {
            out = next;
        } else {
            out.push_str(", ");
            out.push_str(next.as_str());
        }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// What stands on the right in a row.
#[verus_spec(r =>
    ensures
        r@ == meaning::value_in_row(comp@, *item),
)]
fn value_in_row(comp: &str, item: &Item) -> String {
    proof! {
        reveal_strlit("(");
        reveal_strlit(")");
    }
    match item {
        Item::List(of) => {
            let mut out = String::new();
            out.push('(');
            let inside = listing(of);
            out.push_str(inside.as_str());
            out.push(')');
            proof! { assert(out@ =~= "("@ + meaning::listing(of@) + ")"@); }
            out
        }
        Item::Scalar(of) => {
            if is_list_operator(comp) || is_modified(comp) {
                let all = letters(of);
                if !all.is_empty() && all[0] == '(' {
                    of.clone()
                } else {
                    let mut out = String::new();
                    out.push('(');
                    out.push_str(of.as_str());
                    out.push(')');
                    proof! { assert(out@ =~= "("@ + of@ + ")"@); }
                    out
                }
            } else {
                quoted(of)
            }
        }
    }
}

/// The checks of a row, joined by `and`.
#[verus_spec(r =>
    requires
        comps@.len() == fields@.len(),
        row@.len() == fields@.len(),
    ensures
        r@ == meaning::row_checks(views(fields@), views(comps@), row@, fields@.len()),
)]
fn row_checks(fields: &[String], comps: &[String], row: &[Item]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof! {
        assert(out@ =~= meaning::row_checks(views(fields@), views(comps@), row@, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            comps@.len() == fields@.len(),
            row@.len() == fields@.len(),
            out@ == meaning::row_checks(views(fields@), views(comps@), row@, i as nat),
        decreases fields@.len() - i
    ))]
    while i < fields.len() {
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push_str(" and ");
        }
        out.push(' ');
        out.push_str(fields[i].as_str());
        out.push(' ');
        out.push_str(comps[i].as_str());
        out.push(' ');
        let value = value_in_row(comps[i].as_str(), &row[i]);
        out.push_str(value.as_str());
        proof! {
            reveal_strlit(" ");
            assert(" "@ =~= seq![' ']);
            let check = " "@ + views(fields@)[i as int] + " "@ + views(comps@)[i as int] + " "@
                + meaning::value_in_row(views(comps@)[i as int], row@[i as int]);
            if i == 0 {
                assert(out@ =~= check);
            } else {
                assert(out@ =~= before + " and "@ + check);
            }
        }
        i += 1;
    }
    out
}

/// The text for one field.
#[expect(clippy::ref_option, reason = "the contract names the field as it is")]
#[verus_spec(r =>
    ensures
        is_wrote(r, meaning::one_field_text(field@, *comps, values@)),
)]
fn one_field(field: &str, comps: &Option<Strs>, values: &[Item]) -> Result<Option<String>, Why> {
    let comp = match comps {
        Some(Strs::One(of)) => normalized(of),
        Some(Strs::Many(of)) if !of.is_empty() => return Err(Why::Closed),
        _ => "in".to_owned(),
    };
    if !(is_list_operator(comp.as_str()) || is_modified(comp.as_str())) {
        return Err(Why::Closed);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] values@[k]) is List),
        decreases values@.len() - i
    ))]
    while i < values.len() {
        if scalar(&values[i]).is_none() {
            proof! { assert(values@[i as int] is List); }
            return Err(Why::Closed);
        }
        i += 1;
    }
    if values.is_empty() {
        return Ok(None);
    }
    let mut out = String::new();
    out.push('(');
    out.push_str(field);
    out.push(' ');
    out.push_str(comp.as_str());
    out.push_str(" (");
    let inside = listing(values);
    out.push_str(inside.as_str());
    out.push_str("))");
    proof! {
        reveal_strlit("(");
        reveal_strlit(" ");
        assert("("@ =~= seq!['(']);
        assert(" "@ =~= seq![' ']);
        assert(out@ =~= "("@ + field@ + " "@ + comp@ + " ("@ + meaning::listing(values@) + "))"@);
    }
    Ok(Some(out))
}

/// The comps of some fields.
#[expect(clippy::ref_option, reason = "the contract names the field as it is")]
#[verus_spec(r =>
    ensures
        views(r@) == meaning::comps_of(*comps, fields as nat),
)]
fn comps_of(comps: &Option<Strs>, fields: usize) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    match comps {
        Some(Strs::One(_)) => {
            proof! { assert(views(all@) =~= meaning::comps_of(*comps, fields as nat)); }
        }
        Some(Strs::Many(of)) if !of.is_empty() => {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@
                        == meaning::comp_normalized(of@[k]@),
                decreases of@.len() - i
            ))]
            while i < of.len() {
                all.push(normalized(&of[i]));
                i += 1;
            }
            proof! { assert(views(all@) =~= meaning::comps_of(*comps, fields as nat)); }
        }
        _ => {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= fields,
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == "="@,
                decreases fields - i
            ))]
            while i < fields {
                all.push("=".to_owned());
                i += 1;
            }
            proof! { assert(views(all@) =~= meaning::comps_of(*comps, fields as nat)); }
        }
    }
    all
}

/// The text for a list of fields.
#[expect(clippy::ref_option, reason = "the contract names the field as it is")]
#[verus_spec(r =>
    ensures
        is_wrote(r, meaning::tuples_text(views(fields@), *comps, rows@)),
)]
fn tuples(fields: &[String], comps: &Option<Strs>, rows: &[Item]) -> Result<Option<String>, Why> {
    let each = comps_of(comps, fields.len());
    proof! {
        reveal_strlit("(");
        reveal_strlit(")");
        assert("("@ =~= seq!['(']);
        assert(")"@ =~= seq![')']);
    }
    proof_decl! { let ghost (names, ops) = (views(fields@), views(each@)); }
    if fields.is_empty() || each.len() != fields.len() {
        return Err(Why::Closed);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= each@.len(),
            names == views(fields@),
            ops == views(each@),
            ops == meaning::comps_of(*comps, names.len()),
            ops.len() == names.len() > 0,
            forall|k: int| 0 <= k < i ==> meaning::is_operator(#[trigger] ops[k])
                || meaning::is_modified(ops[k]),
        decreases each@.len() - i
    ))]
    while i < each.len() {
        let comp = each[i].as_str();
        if !(is_operator(comp) || is_modified(comp)) {
            proof! {
                assert(ops[i as int] == comp@);
                assert(!meaning::is_operator(ops[i as int]) && !meaning::is_modified(ops[i as int]));
            }
            return Err(Why::Closed);
        }
        i += 1;
    }
    let mut out = String::new();
    out.push('(');
    let mut i = 0;
    proof! {
        assert(rows@.take(0) =~= Seq::<Item>::empty());
        assert(out@ =~= "("@ + meaning::rows_text(names, ops, rows@.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            names == views(fields@),
            names.len() == fields@.len() > 0,
            ops == views(each@),
            each@.len() == fields@.len(),
            out@ == "("@ + meaning::rows_text(names, ops, rows@.take(i as int)),
            forall|k: int| 0 <= k < i ==> meaning::items_in(#[trigger] rows@[k]).len()
                == names.len(),
        decreases rows@.len() - i
    ))]
    while i < rows.len() {
        let Item::List(items) = &rows[i] else {
            proof! { assert(meaning::items_in(rows@[i as int]).len() != names.len()); }
            return Err(Why::Closed);
        };
        if items.len() != fields.len() {
            proof! { assert(meaning::items_in(rows@[i as int]).len() != names.len()); }
            return Err(Why::Closed);
        }
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push_str(" or ");
        }
        out.push('(');
        let checks = row_checks(fields, &each, items);
        out.push_str(checks.as_str());
        out.push(')');
        proof! {
            reveal_strlit("(");
            reveal_strlit(")");
            assert("("@ =~= seq!['(']);
            assert(")"@ =~= seq![')']);
            let next = rows@.take(i + 1);
            assert(next.drop_last() =~= rows@.take(i as int));
            assert(next.last() == rows@[i as int]);
            let row = "("@ + meaning::row_checks(names, ops, meaning::items_in(rows@[i as int]), names.len())
                + ")"@;
            if i == 0 {
                assert(meaning::rows_text(names, ops, next) == row);
                assert(out@ =~= "("@ + row);
            } else {
                assert(out@ =~= before + " or "@ + row);
            }
        }
        i += 1;
    }
    proof! { assert(rows@.take(rows@.len() as int) =~= rows@); }
    if rows.is_empty() {
        return Ok(None);
    }
    out.push(')');
    proof! { assert(out@ =~= "("@ + meaning::rows_text(names, ops, rows@) + ")"@); }
    Ok(Some(out))
}

/// The text Falco's `build_rule_exception_infos` makes of an exception, or that
/// it adds nothing to the condition.
///
/// # Errors
///
/// `Closed` where Falco refuses the rule for it, and `Unresolved` where it adds
/// values to an exception that nobody gave.
#[verus_spec(r =>
    ensures
        is_wrote(r, exception_text(*exception)),
)]
pub(super) fn written(exception: &Exception) -> Result<Option<String>, Why> {
    if reader_refuses(exception) {
        return Err(Why::Closed);
    }
    match &exception.fields {
        Some(Strs::One(field)) => one_field(field, &exception.comps, &exception.values),
        Some(Strs::Many(fields)) => tuples(fields, &exception.comps, &exception.values),
        None => {
            let gives_comps = match &exception.comps {
                Some(Strs::One(of)) => !of.is_empty(),
                Some(Strs::Many(of)) => !of.is_empty(),
                None => false,
            };
            if gives_comps {
                Err(Why::Closed)
            } else if exception.values.is_empty() {
                Ok(None)
            } else {
                Err(Why::Unresolved)
            }
        }
    }
}
