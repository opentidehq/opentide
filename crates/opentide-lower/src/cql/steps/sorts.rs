//! The arguments of `sort()`, `table()`, `head()` and `tail()`, read as the readings
//! in `stages::read::orders` read them.
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{args_of, items_of};
use super::super::names::chars_of;
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows;
use super::super::transform::By;
use super::written::{each_once, given, names_written, switched, text_written};

verus! {

/// The fields and directions that `by` says, as a reading has them.
pub(in crate::cql) open spec fn keys_said(by: Seq<By>) -> Seq<rows::By> {
    by.map_values(
        |one: By|
            rows::By {
                field: one.field@,
                ascending: !one.descending,
                read: if one.number {
                    rows::ReadAs::Number
                } else {
                    rows::ReadAs::Text
                },
            },
    )
}

} // verus!

/// Whether a text is this word, in any case of its letters.
#[expect(
    clippy::manual_range_contains,
    clippy::cast_possible_truncation,
    reason = "what Verus reads; a letter from A to Z stays within a byte"
)]
#[verus_spec(r =>
    ensures
        r == (fold(Case::Ascii, of@) == word@),
)]
fn is_word(of: &str, word: &str) -> bool {
    let (of_chars, word_chars) = (chars_of(of), chars_of(word));
    proof_decl! { let ghost folded = fold(Case::Ascii, of@); }
    if of_chars.len() != word_chars.len() {
        return false;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= of_chars@.len(),
            of_chars@ == of@,
            word_chars@ == word@,
            of@.len() == word@.len(),
            folded == fold(Case::Ascii, of@),
            forall|i: int| 0 <= i < at ==> #[trigger] folded[i] == word@[i],
        decreases of_chars@.len() - at,
    ))]
    while at < of_chars.len() {
        let c = of_chars[at];
        let small = if 'A' <= c && c <= 'Z' {
            (c as u32 + 32) as u8 as char
        } else {
            c
        };
        proof! { assert(folded[at as int] == ascii_lower(of@[at as int])); }
        if small != word_chars[at] {
            return false;
        }
        at += 1;
    }
    proof! { assert(folded =~= word@); }
    true
}

/// The items given to a parameter, an array as its items.
#[verus_spec(r =>
    ensures
        r@.map_values(|item: &Arg| *item) == items_given(args_of(*call), parameter@),
)]
fn items_written<'a>(call: &'a Call, parameter: &str) -> Vec<&'a Arg> {
    proof_decl! { let ghost args = args_of(*call); }
    let mut items = Vec::new();
    let mut next = 0;
    proof! {
        assert(args.take(0) =~= Seq::empty());
        assert(items@.map_values(|item: &Arg| *item) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= call.args@.len(),
            args == args_of(*call),
            items@.map_values(|item: &Arg| *item) == items_given(args.take(next as int), parameter@),
        decreases call.args@.len() - next,
    ))]
    while next < call.args.len() {
        proof_decl! { let ghost less = items@.map_values(|item: &Arg| *item); }
        proof! {
            assert(args.take(next + 1).drop_last() =~= args.take(next as int));
            assert(args.take(next + 1).last() == args[next as int]);
        }
        let (of, arg) = &call.args[next];
        if of.as_str() == parameter {
            let nested = match &arg.is {
                Given::Expr(x) => match &x.is {
                    Kind::Array(nested) => Some(nested),
                    _ => None,
                },
                _ => None,
            };
            if let Some(nested) = nested {
                let mut inner = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        inner <= nested@.len(),
                        items@.map_values(|item: &Arg| *item) == less + nested@.take(inner as int),
                    decreases nested@.len() - inner,
                ))]
                while inner < nested.len() {
                    proof_decl! { let ghost was = items@.map_values(|item: &Arg| *item); }
                    items.push(&nested[inner]);
                    proof! {
                        assert(items@.map_values(|item: &Arg| *item)
                            =~= was.push(nested@[inner as int]));
                        assert(nested@.take(inner + 1)
                            =~= nested@.take(inner as int).push(nested@[inner as int]));
                        assert(items@.map_values(|item: &Arg| *item)
                            =~= less + nested@.take(inner + 1));
                    }
                    inner += 1;
                }
                proof! {
                    assert(nested@.take(nested@.len() as int) =~= nested@);
                    assert(items_of(*arg) == nested@);
                }
            } else {
                items.push(arg);
                proof! {
                    assert(items_of(*arg) == seq![*arg]);
                    assert(items@.map_values(|item: &Arg| *item) =~= less + seq![*arg]);
                }
            }
        }
        next += 1;
    }
    proof! { assert(args.take(next as int) =~= args); }
    items
}

/// The number of rows that `limit` asks for.
#[expect(clippy::manual_range_contains, reason = "what Verus reads")]
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> limit_given(args_of(*call)) == Some(n as nat),
)]
pub(in crate::cql) fn limit_written(call: &Call) -> Option<u32> {
    const ROWS: u32 = 200;
    const MOST: u32 = 200_000;
    proof! { reveal_strlit("max"); }
    let Some(arg) = given(call, "limit") else {
        return Some(ROWS);
    };
    let text = text_written(arg)?;
    if text.as_str() == "max" {
        return Some(MOST);
    }
    let all = chars_of(text.as_str());
    if all.is_empty() {
        return None;
    }
    // The count so far, held at one above the most, which is past every limit.
    let mut n: u32 = 0;
    let mut at = 0;
    proof! { assert(text@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            all@ == text@,
            n <= MOST + 1,
            counted(text@.take(at as int)) matches Some(c) && n == if c <= MOST {
                c
            } else {
                (MOST + 1) as nat
            },
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        let c = all[at];
        proof! {
            assert(text@.take(at + 1).drop_last() =~= text@.take(at as int));
            assert(text@.take(at + 1).last() == c);
        }
        if !('0' <= c && c <= '9') {
            proof! { lemma_no_count(text@, at + 1); }
            return None;
        }
        let digit = c as u32 - '0' as u32;
        n = n * 10 + digit;
        if n > MOST {
            n = MOST + 1;
        }
        at += 1;
    }
    proof! { assert(text@.take(at as int) =~= text@); }
    if n > MOST { None } else { Some(n) }
}

verus! {

/// A text that begins with what is no number is none.
proof fn lemma_no_count(t: Seq<char>, at: int)
    requires
        0 < at <= t.len(),
        counted(t.take(at)) is None,
    ensures
        counted(t) is None,
    decreases t.len() - at,
{
    if at < t.len() {
        assert(t.take(at + 1).drop_last() =~= t.take(at));
        lemma_no_count(t, at + 1);
    } else {
        assert(t.take(at) =~= t);
    }
}

} // verus!

/// The direction a word of `order` asks for, `true` for ascending.
#[verus_spec(r =>
    ensures
        r matches Some(up) ==> spelled(*arg) is Some && order_word(spelled(*arg)->0) == Some(up),
)]
fn order_written(arg: &Arg) -> Option<bool> {
    proof! {
        reveal_strlit("asc");
        reveal_strlit("asce");
        reveal_strlit("ascending");
        reveal_strlit("desc");
        reveal_strlit("des");
        reveal_strlit("descending");
    }
    let word = text_written(arg)?.as_str();
    if is_word(word, "asc") || is_word(word, "asce") || is_word(word, "ascending") {
        Some(true)
    } else if is_word(word, "desc") || is_word(word, "des") || is_word(word, "descending") {
        Some(false)
    } else {
        None
    }
}

/// Whether a word of `type` asks for numbers, or else for texts. `hex` is neither.
#[verus_spec(r =>
    ensures
        r matches Some(number) ==> spelled(*arg) is Some && type_word(spelled(*arg)->0) == Some(
            if number { rows::ReadAs::Number } else { rows::ReadAs::Text },
        ),
)]
fn type_written(arg: &Arg) -> Option<bool> {
    proof! {
        reveal_strlit("number");
        reveal_strlit("string");
    }
    let word = text_written(arg)?.as_str();
    if is_word(word, "number") {
        Some(true)
    } else if is_word(word, "string") {
        Some(false)
    } else {
        None
    }
}

/// What `reverse` says, where it is given.
#[expect(
    clippy::option_option,
    reason = "none where it cannot be read, else whether it is given"
)]
#[verus_spec(r =>
    ensures
        r matches Some(said) ==> reverse_given(args_of(*call)) == Some(said),
)]
fn reverse_written(call: &Call) -> Option<Option<bool>> {
    if given(call, "reverse").is_none() {
        return Some(None);
    }
    Some(Some(switched(call, "reverse", false)?))
}

/// The fields a parameter names, `left_out` where it names none.
#[verus_spec(r =>
    ensures
        r matches Some(fields) ==> fields_given(args_of(*call), parameter@, left_out@) == Some(
            texts_of(fields@),
        ),
)]
pub(in crate::cql) fn fields_written(
    call: &Call,
    parameter: &str,
    left_out: &str,
) -> Option<Vec<String>> {
    let mut fields = names_written(call, parameter)?;
    proof_decl! { let ghost names = texts_of(fields@); }
    if fields.is_empty() {
        fields.push(left_out.to_owned());
        proof! { assert(texts_of(fields@) =~= seq![left_out@]); }
    }
    proof_decl! { let ghost all = texts_of(fields@); }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= fields@.len(),
            all == texts_of(fields@),
            forall|i: int| 0 <= i < at ==> (#[trigger] all[i]).len() > 0,
        decreases fields@.len() - at,
    ))]
    while at < fields.len() {
        if chars_of(fields[at].as_str()).is_empty() {
            proof! { assert(all[at as int].len() == 0); }
            return None;
        }
        proof! { assert(all[at as int] == fields@[at as int]@); }
        at += 1;
    }
    Some(fields)
}

/// The fields a call sorts by, those of `parameter`, each with its direction and the
/// way its values are read.
#[verus_spec(r =>
    ensures
        r matches Some(by) ==> keys_asked(args_of(*call), parameter@, left_out@, keys_said(by@)),
)]
pub(in crate::cql) fn keys_written(
    call: &Call,
    parameter: &str,
    left_out: &str,
) -> Option<Vec<By>> {
    proof_decl! { let ghost args = args_of(*call); }
    let fields = fields_written(call, parameter, left_out)?;
    let orders = items_written(call, "order");
    let reads = items_written(call, "type");
    let reverse = reverse_written(call)?;
    let n = fields.len();
    if (orders.len() > 1 && orders.len() != n) || (reads.len() > 1 && reads.len() != n) {
        return None;
    }
    proof_decl! {
        let ghost names = texts_of(fields@);
        let ghost order_items = items_given(args, "order"@);
        let ghost read_items = items_given(args, "type"@);
    }
    proof! {
        assert(orders@.len() == order_items.len()) by {
            assert(orders@.map_values(|item: &Arg| *item).len() == orders@.len());
        }
        assert(reads@.len() == read_items.len()) by {
            assert(reads@.map_values(|item: &Arg| *item).len() == reads@.len());
        }
    }
    let mut by = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= n == fields@.len(),
            args == args_of(*call),
            names == texts_of(fields@),
            order_items == items_given(args, "order"@),
            read_items == items_given(args, "type"@),
            orders@.map_values(|item: &Arg| *item) == order_items,
            reads@.map_values(|item: &Arg| *item) == read_items,
            orders@.len() == order_items.len(),
            reads@.len() == read_items.len(),
            order_items.len() <= 1 || order_items.len() == n,
            read_items.len() <= 1 || read_items.len() == n,
            reverse_given(args) == Some(reverse),
            by@.len() == at,
            forall|k: int| 0 <= k < at ==> key_asked(args, names[k], k, #[trigger] keys_said(by@)[k]),
        decreases n - at,
    ))]
    while at < n {
        let up = if orders.is_empty() {
            None
        } else {
            let one = if orders.len() == 1 { 0 } else { at };
            proof! { assert(of_field(order_items, at as int) == Some(*orders@[one as int])); }
            Some(order_written(orders[one])?)
        };
        let number = if reads.is_empty() {
            true
        } else {
            let one = if reads.len() == 1 { 0 } else { at };
            proof! { assert(of_field(read_items, at as int) == Some(*reads@[one as int])); }
            type_written(reads[one])?
        };
        // `order` where it is given, else the deprecated `reverse`: true is descending.
        let descending = match (up, reverse) {
            (Some(up), _) => !up,
            (None, Some(down)) => down,
            (None, None) => true,
        };
        proof_decl! { let ghost was = by@; }
        by.push(By {
            field: fields[at].clone(),
            descending,
            number,
        });
        proof! {
            assert(names[at as int] == fields@[at as int]@);
            assert forall|k: int| 0 <= k < at + 1 implies key_asked(
                args,
                names[k],
                k,
                #[trigger] keys_said(by@)[k],
            ) by {
                if k < at {
                    assert(keys_said(by@)[k] == keys_said(was)[k]);
                }
            }
        }
        at += 1;
    }
    proof! {
        assert(fields_given(args, parameter@, left_out@) == Some(names));
        assert(keys_said(by@).len() == n);
    }
    Some(by)
}

/// Whether a call gives no argument but of these parameters, each once.
#[verus_spec(r =>
    ensures
        r ==> no_others(*call, parameters@.map_values(|one: &str| one@)),
)]
pub(in crate::cql) fn only(call: &Call, parameters: &[&str]) -> bool {
    !call.stray && each_once(call, parameters)
}
