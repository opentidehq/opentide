//! What a `join` is asked: its options, the text of a row's key, and the first rows of its
//! subsearch.
//!
//! What is proved: the options are read as `joining` of the meaning reads them ([`asked`]); a key
//! is the field's one text, `""` where the row lacks it ([`key_text`]).
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::deduped::yes_or_no;
use super::expression::Val;
use super::expression::choose::or_else;
use super::expression::lines::as_one_text;
#[cfg(verus_keep_ghost)]
use super::expression::lines::one_line;
#[cfg(verus_keep_ghost)]
use super::expression::{as_splunk_holds, told_val};
use super::headed::count_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{Joining, flat, join_key, joining};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{option, options_in, tested_text, texts_held};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::text_of;
#[cfg(verus_keep_ghost)]
use super::meaning::values::Made as Meant;
use super::plain::Stage;
use super::table::Kind;
use crate::cast::as_a;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, worth};
use crate::words::Kind as Type;

/// What a `join` is asked.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Asked {
    /// Whether a row without a partner stays.
    pub left: bool,
    /// How many partners a row has at most; 0 is all.
    pub most: u32,
    /// Whether the search sets that number.
    pub stated: bool,
    /// Whether the subsearch's values replace those of the row.
    pub over: bool,
}

verus! {

impl Asked {
    /// The same, as the meaning has it.
    pub(in crate::spl) open spec fn says(self) -> Joining {
        Joining { left: self.left, most: self.most as nat, over: self.over }
    }
}

/// The options that a `join` has.
pub(in crate::spl) open spec fn join_options() -> Seq<Text> {
    seq!["type"@, "max"@, "overwrite"@]
}

} // verus!

/// A text with `A` to `Z` small.
#[verus_spec(r => ensures r@ == fold(Case::Ascii, of@))]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a small letter is one byte, which is proved"
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_uppercase` has no specification"
)]
fn in_small(of: &str) -> String {
    let mut r = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            r@ =~= of@.take(iter.index() as int).map_values(|c: char| ascii_lower(c)),
    ))]
    for c in of.chars() {
        proof! {
            let at = iter.index() as int;
            let lower = |c: char| ascii_lower(c);
            assert(of@.take(at + 1).map_values(lower) =~= of@.take(at).map_values(lower).push(ascii_lower(c)));
        }
        r.push(if matches!(c, 'A'..='Z') {
            (c as u32 + 32) as u8 as char
        } else {
            c
        });
    }
    proof! {
        assert(of@.take(of@.len() as int) =~= of@);
        assert(fold(Case::Ascii, of@) =~= of@.map_values(|c: char| ascii_lower(c)));
    }
    r
}

/// Whether each option of a stage is one that a `join` has, once.
#[verus_spec(r => ensures r == options_in(*of, join_options()))]
fn has_only_its_own(of: &Stage) -> bool {
    let all = of.options.as_slice();
    proof! {
        let names = join_options();
        assert(names[0] == "type"@ && names[1] == "max"@ && names[2] == "overwrite"@);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of.options@,
            join_options().len() == 3,
            join_options()[0] == "type"@ && join_options()[1] == "max"@ && join_options()[2] == "overwrite"@,
            forall|k: int| 0 <= k < i ==> !(#[trigger] of.options@[k]).joins && join_options().contains(of.options@[k].name@),
            forall|k: int, l: int| 0 <= k < l < i ==> (#[trigger] of.options@[k]).name@ != (#[trigger] of.options@[l]).name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let one = &all[i];
        proof! { assert(of.options@[i as int] == *one); }
        let name = one.name.as_str();
        if one.joins || !(name == "type" || name == "max" || name == "overwrite") {
            return false;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= i < all@.len(),
                all@ == of.options@,
                name@ == of.options@[i as int].name@,
                forall|j: int| 0 <= j < k ==> (#[trigger] of.options@[j]).name@ != name@,
            decreases i - k,
        ))]
        while k < i {
            proof! { assert(all@[k as int] == of.options@[k as int]); }
            if all[k].name.as_str() == name {
                proof! { assert(of.options@[k as int].name@ == of.options@[i as int].name@); }
                return false;
            }
            k += 1;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int, l: int| 0 <= k < of.options@.len() && 0 <= l < of.options@.len() && k != l implies
            (#[trigger] of.options@[k]).name@ != (#[trigger] of.options@[l]).name@ by {
            if l < k {
                assert(of.options@[l].name@ != of.options@[k].name@);
            }
        }
    }
    true
}

/// The value of an option, where a stage has it.
#[verus_spec(r =>
    requires
        options_in(*of, join_options()),
    ensures
        option(*of, name@) == match r { Some(t) => Some(t@), None => None },
)]
fn option_of<'a>(of: &'a Stage, name: &str) -> Option<&'a str> {
    let all = of.options.as_slice();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == of.options@,
            options_in(*of, join_options()),
            forall|k: int| 0 <= k < i ==> (#[trigger] of.options@[k]).name@ != name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(all@[i as int] == of.options@[i as int]); }
        if all[i].name.as_str() == name {
            proof! {
                let k = choose|k: int| 0 <= k < of.options@.len() && (#[trigger] of.options@[k]).name@ == name@;
                assert(of.options@[i as int].name@ == name@);
                assert(k == i);
            }
            return Some(all[i].value.as_str());
        }
        i += 1;
    }
    None
}

/// What a `join` is asked. None where it is one of which nothing is said, or takes more partners
/// than a `keep` can count.
#[verus_spec(r =>
    ensures
        match r {
            Some(a) => joining(*of) == Some(a.says()),
            None => joining(*of) matches Some(j) ==> j.most > u32::MAX,
        },
)]
pub(super) fn asked(of: &Stage) -> Option<Asked> {
    proof! { reveal_strlit("inner"); reveal_strlit("left"); reveal_strlit("outer"); }
    if !has_only_its_own(of) {
        return None;
    }
    let left = match option_of(of, "type") {
        None => false,
        Some(kind) => {
            let kind = in_small(kind);
            if kind.as_str() == "left" || kind.as_str() == "outer" {
                true
            } else if kind.as_str() == "inner" {
                false
            } else {
                return None;
            }
        }
    };
    let (most, stated) = match option_of(of, "max") {
        None => (1, false),
        Some(max) => (count_of(max)?, true),
    };
    let over = match option_of(of, "overwrite") {
        None => true,
        Some(over) => yes_or_no(over)?,
    };
    proof! {
        assert("inner"@.len() == 5 && "left"@.len() == 4 && "outer"@.len() == 5 && "inner"@[0] != "outer"@[0]);
    }
    Some(Asked {
        left,
        most,
        stated,
        over,
    })
}

verus! {

/// What `join` has of a field as one text is what `regex` tests of it.
pub(in crate::spl) proof fn lemma_flat_text(v: Value)
    requires
        as_splunk_holds(v),
        one(v) == v,
    ensures
        flat(v) == tested_text(v),
{
    reveal_strlit("\n");
    assert("\n"@ =~= seq!['\n']);
    let (items, texts) = (listed(v), texts_held(v));
    if v is List {
        assert(items == v->List_0);
        assert forall|i: int| 0 <= i < items.len() implies #[trigger] texts[i] == text_of(
            items[i],
        ) by {}
        assert(items.map_values(|x: Value| text_of(x)->0) =~= texts.map_values(
            |t: Option<Text>| t->0,
        ));
        if exists|i: int| 0 <= i < items.len() && text_of(#[trigger] items[i]) is None {
            let i = choose|i: int| 0 <= i < items.len() && text_of(#[trigger] items[i]) is None;
            assert(texts[i] is None);
        }
        if exists|i: int| 0 <= i < texts.len() && (#[trigger] texts[i]) is None {
            let i = choose|i: int| 0 <= i < texts.len() && (#[trigger] texts[i]) is None;
            assert(text_of(items[i]) is None);
        }
    } else if !(v is Missing) {
        assert(items =~= seq![v]);
        assert(texts =~= seq![text_of(v)]);
        assert(texts[0] == text_of(v));
        if text_of(v) is Some {
            let t = text_of(v)->0;
            assert(texts.map_values(|t: Option<Text>| t->0) =~= seq![t]);
            reveal_with_fuel(opentide_semantics::text::joined, 2);
            assert(opentide_semantics::text::joined(seq![t], seq!['\n']) =~= t);
        }
    }
}

} // verus!

/// The text that a field is to a `join`: its values with a line feed between them, and `""` where
/// it has none, for "a missing key is equal to a missing one and to `""`".
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(*of, w, at, a) && as_splunk_holds(a.v) && one(a.v) == a.v ==> worth(w, r, at, Value::Str(join_key(a.v))),
)]
pub(super) fn key_text(of: &Val) -> Term {
    let line = as_one_text(of);
    proof_decl! { let ghost bare = line; }
    let text = if of.list || matches!(of.kind, Kind::Str) {
        line
    } else {
        as_a(line, Type::Str, None)
    };
    proof_decl! { let ghost typed = text; }
    let none = Term::text("");
    proof_decl! { let ghost empty = none; }
    let r = or_else(text, none);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(*of, w, at, a) && as_splunk_holds(a.v) && one(a.v) == a.v implies worth(w, r, at, Value::Str(join_key(a.v))) by {
            reveal_strlit("");
            assert(""@ =~= Seq::empty());
            let u = one_line(*of, a.v);
            assert(worth(w, bare, at, u));
            lemma_flat_text(a.v);
            lemma_text_worth(w, empty, at, ""@);
            let t = match flat(a.v) { Some(t) => Value::Str(t), None => Value::Missing };
            assert(worth(w, typed, at, t)) by {
                lemma_typed(*of, w, at, a);
            }
        }
    }
    r
}

verus! {

/// The line of a text, or of a list, is a text or nothing.
proof fn lemma_typed(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        as_splunk_holds(a.v),
        opentide_semantics::json::as_text(one_line(of, a.v)) == tested_text(a.v),
    ensures
        ({
            let u = one_line(of, a.v);
            let t = match tested_text(a.v) {
                Some(t) => Value::Str(t),
                None => Value::Missing,
            };
            &&& of.list || of.kind is Str ==> u == t
            &&& crate::cast::as_kind(u, Type::Str, None) == t
        }),
{
    let u = one_line(of, a.v);
    assert(as_text_of_one(u));
    if of.kind is Str && !of.list {
        assert(super::meaning::can_hold(
            super::meaning::values::typing::column(of.kind, of.list),
            a.v,
        ));
        assert(u == a.v);
        if !(u is Missing) {
            assert(listed(u) =~= seq![u]);
            assert(super::meaning::is_of(of.kind, listed(u)[0]));
        }
    }
}

/// The text of a value is that of it as one value.
spec fn as_text_of_one(u: Value) -> bool {
    opentide_semantics::json::as_text(one(u)) == opentide_semantics::json::as_text(u)
}

} // verus!
