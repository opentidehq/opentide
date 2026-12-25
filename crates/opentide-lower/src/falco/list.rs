//! What stands on the right of a comparison: constants, with the items of the
//! lists that are named among them, or a field.
//!
//! What is proved: they are what [`meaning::right_of`](super::meaning) says, or
//! it takes more steps than [`MAX_ITEMS`] or nests deeper than [`MAX_LISTS`],
//! and then nothing is said of the comparison.
use opentide_falco::catalog::Catalog;
use opentide_falco::expr::{Expr, Span, unescape_str};
use vstd::prelude::*;

use super::field::Kind;
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::number::letters;
use super::{Definitions, Text};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;

/// How many items one comparison may take from its lists, those that are the
/// names of other lists among them.
#[verus_verify]
pub(super) const MAX_ITEMS: usize = 20_000;

/// How deep the lists of a rule may nest.
#[verus_verify]
pub(super) const MAX_LISTS: usize = 100;

/// What stands on the right.
#[verus_verify]
pub(super) enum Right<'e> {
    /// A list nobody gave.
    Unresolved(String),
    Texts(Vec<String>),
    /// A field, or a transformer of one.
    Of(&'e Expr),
}

/// The names of the lists that were looked up, and how many steps are left.
#[verus_verify]
pub(super) struct Reader<'d> {
    pub definitions: &'d Definitions,
    pub steps: usize,
    pub used: Vec<String>,
}

/// More than this lowering takes.
#[verus_verify]
pub(super) struct TooMuch;

verus! {

/// Whether what was read is this.
spec fn are(r: Option<Vec<String>>, of: Option<Seq<Seq<char>>>) -> bool {
    match of {
        Some(of) => r matches Some(it) && views(it@) == of,
        None => r is None,
    }
}

} // verus!

#[verus_verify]
impl Reader<'_> {
    /// The items of a list, those of the lists it names among them. `above` has
    /// the lists it is in, and `left` is how much deeper they may nest.
    #[verus_spec(r =>
        ensures
            final(self).definitions == old(self).definitions,
            final(above)@ == old(above)@,
            r matches Ok(of) ==> are(of, meaning::items_of(*old(self).definitions, name@, views(old(above)@), left as nat)),
        decreases left, 0nat
    )]
    fn items(
        &mut self,
        name: &str,
        above: &mut Vec<String>,
        left: usize,
    ) -> Result<Option<Vec<String>>, TooMuch> {
        let Some(items) = look_up(self.definitions, name) else {
            return Ok(None);
        };
        if left == 0 {
            return Err(TooMuch);
        }
        self.used.push(name.to_owned());
        proof_decl! { let ghost before = above@; }
        above.push(name.to_owned());
        proof! { assert(views(above@) =~= views(before).push(name@)); }
        let r = self.spelled(items, above, left - 1);
        above.pop();
        proof! { assert(above@ =~= before); }
        Ok(Some(r?))
    }

    /// Some items, each a text or the items of a list.
    #[verus_spec(r =>
        ensures
            final(self).definitions == old(self).definitions,
            final(above)@ == old(above)@,
            r matches Ok(of) ==> views(of@) == meaning::spelled(*old(self).definitions, views(items@), views(old(above)@), left as nat),
        decreases left, 2nat
    )]
    fn spelled(
        &mut self,
        items: &[String],
        above: &mut Vec<String>,
        left: usize,
    ) -> Result<Vec<String>, TooMuch> {
        let mut all: Vec<String> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost d = *self.definitions; let ghost (names, within) = (views(items@), views(above@)); }
        proof! {
            assert(names.take(0) =~= Seq::empty());
            assert(views(all@) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= items@.len(),
                *self.definitions == d,
                self.definitions == old(self).definitions,
                above@ == old(above)@,
                names == views(items@),
                within == views(above@),
                views(all@) == meaning::spelled(d, names.take(i as int), within, left as nat),
            decreases items@.len() - i
        ))]
        while i < items.len() {
            if self.steps == 0 {
                return Err(TooMuch);
            }
            self.steps -= 1;
            proof_decl! { let ghost before = all@; }
            let mut one = self.item(items[i].as_str(), above, left)?;
            proof_decl! { let ghost added = one@; }
            all.append(&mut one);
            proof! {
                assert(views(all@) =~= views(before) + views(added));
                assert(names.take(i + 1).drop_last() =~= names.take(i as int));
                assert(names.take(i + 1).last() == items@[i as int]@);
            }
            i += 1;
        }
        proof! { assert(names.take(items@.len() as int) =~= names); }
        Ok(all)
    }

    /// One item.
    #[verus_spec(r =>
        ensures
            final(self).definitions == old(self).definitions,
            final(above)@ == old(above)@,
            r matches Ok(of) ==> views(of@) == meaning::one_item(*old(self).definitions, item@, views(old(above)@), left as nat),
        decreases left, 1nat
    )]
    fn item(
        &mut self,
        item: &str,
        above: &mut Vec<String>,
        left: usize,
    ) -> Result<Vec<String>, TooMuch> {
        if is_quoted(item) {
            return Ok(alone(unquoted(item)));
        }
        if is_among(above, item) {
            return Ok(alone(item.to_owned()));
        }
        match self.items(item, above, left)? {
            Some(of) => Ok(of),
            None => Ok(alone(item.to_owned())),
        }
    }

    /// The items a constant stands for, where it is the name of a list: a name is
    /// bare, since Falco replaces its text, not a quoted one.
    #[verus_spec(r =>
        ensures
            final(self).definitions == old(self).definitions,
            r matches Ok(of) ==> are(of, if meaning::wording(super::page(text), at) == value@ {
                meaning::items_of(*old(self).definitions, value@, Seq::empty(), MAX_LISTS as nat)
            } else {
                None
            }),
    )]
    fn named(
        &mut self,
        value: &str,
        at: Span,
        text: Text<'_>,
    ) -> Result<Option<Vec<String>>, TooMuch> {
        if text.of(at) != value {
            return Ok(None);
        }
        let mut above: Vec<String> = Vec::new();
        proof! { assert(views(above@) =~= Seq::empty()); }
        self.items(value, &mut above, MAX_LISTS)
    }

    /// The constants of a value list.
    #[verus_spec(r =>
        ensures
            final(self).definitions == old(self).definitions,
            r matches Ok(of) ==> views(of@) == meaning::values_of(*old(self).definitions, super::page(text), items@, MAX_LISTS as nat),
    )]
    fn values(&mut self, items: &[(String, Span)], text: Text<'_>) -> Result<Vec<String>, TooMuch> {
        let mut all: Vec<String> = Vec::new();
        let mut i = 0;
        proof_decl! { let ghost d = *self.definitions; }
        proof! {
            assert(items@.take(0) =~= Seq::empty());
            assert(views(all@) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= items@.len(),
                *self.definitions == d,
                self.definitions == old(self).definitions,
                views(all@) == meaning::values_of(d, super::page(text), items@.take(i as int), MAX_LISTS as nat),
            decreases items@.len() - i
        ))]
        while i < items.len() {
            if self.steps == 0 {
                return Err(TooMuch);
            }
            self.steps -= 1;
            let value = items[i].0.as_str();
            proof_decl! { let ghost before = all@; }
            let mut one = match self.named(value, items[i].1, text)? {
                Some(of) => of,
                None => alone(value.to_owned()),
            };
            proof_decl! { let ghost added = one@; }
            all.append(&mut one);
            proof! {
                assert(views(all@) =~= views(before) + views(added));
                assert(items@.take(i + 1).drop_last() =~= items@.take(i as int));
                assert(items@.take(i + 1).last() == items@[i as int]);
            }
            i += 1;
        }
        proof! { assert(items@.take(items@.len() as int) =~= items@); }
        Ok(all)
    }

    /// The right side of a comparison. `listed` says whether its operator takes a
    /// list.
    #[verus_spec(r =>
        ensures
            final(self).definitions == old(self).definitions,
            ({
                let of = meaning::right_of(*old(self).definitions, super::page(text), *right, listed, MAX_LISTS as nat);
                match r {
                    Ok(Right::Unresolved(name)) => of == meaning::Right::Unresolved(name@),
                    Ok(Right::Texts(texts)) => of == meaning::Right::Texts(views(texts@)),
                    Ok(Right::Of(e)) => of == meaning::Right::Of(*e),
                    Err(Kind::Refused) => of is Refused,
                    Err(_) => r == Err::<Right, Kind>(Kind::TooDeep),
                }
            }),
    )]
    pub(super) fn right<'e>(
        &mut self,
        right: &'e Expr,
        text: Text<'_>,
        listed: bool,
    ) -> Result<Right<'e>, Kind> {
        match right {
            Expr::Value(value, at) => {
                let value = value.as_str();
                match self.named(value, *at, text) {
                    Err(TooMuch) => Err(Kind::TooDeep),
                    // Falco puts the items in the list's place, and no
                    // parentheses are around them.
                    Ok(Some(items)) if items.len() == 1 => Ok(Right::Texts(items)),
                    Ok(Some(_)) => Err(Kind::Refused),
                    Ok(None) => {
                        let given = self.definitions.complete;
                        if listed && !given && text.of(*at) == value {
                            return Ok(Right::Unresolved(value.to_owned()));
                        }
                        Ok(Right::Texts(alone(value.to_owned())))
                    }
                }
            }
            Expr::List(items, _) => match self.values(items.as_slice(), text) {
                Ok(texts) => Ok(Right::Texts(texts)),
                Err(TooMuch) => Err(Kind::TooDeep),
            },
            _ => Ok(Right::Of(right)),
        }
    }
}

/// A list of one text.
#[verus_spec(r =>
    ensures
        views(r@) == seq![of@],
)]
fn alone(of: String) -> Vec<String> {
    let r = vec![of];
    proof! { assert(views(r@) =~= seq![of@]); }
    r
}

#[verus_spec(r =>
    ensures
        r == views(all@).contains(name@),
)]
fn is_among(all: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> all@[k]@ != name@,
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if all[i].as_str() == name {
            proof! { assert(views(all@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether an item is in quotes.
#[verus_spec(r =>
    ensures
        r == meaning::is_quoted(item@),
)]
fn is_quoted(item: &str) -> bool {
    let all = letters(item);
    !all.is_empty() && (all[0] == '"' || all[0] == '\'')
}

/// The text that quotes hold, with its escapes read.
// unproved(library): `opentide-falco` proves how it reads an escape
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == meaning::item_text(item@),
)]
fn unquoted(item: &str) -> String {
    let bytes = unescape_str(item.as_bytes()).unwrap_or_else(|_| item.to_owned().into());
    String::from_utf8_lossy(&bytes).into_owned()
}

/// The items of a list: the rule's own, or those of Falco's default rules.
// unproved(vendor): the default rules are Falco's
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match meaning::list_items(*d, name@) {
            Some(of) => r matches Some(it) && views(it@) == of,
            None => r is None,
        },
)]
fn look_up<'d>(d: &'d Definitions, name: &str) -> Option<&'d [String]> {
    if let Some(items) = d.lists.get(name) {
        return Some(items);
    }
    let list = Catalog::cached().lists.get(name)?;
    d.default_rules.then_some(list.items.as_slice())
}
