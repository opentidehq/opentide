//! Carbon Black Cloud's process search: its fields, and what is stated of them.
//!
//! The vendor marks the fields it cuts into words, and does not say how in full: a
//! text there is a box. Of the other fields it does not say that a value is kept
//! whole, so what a text finds is open: the whole value, or a box.
//!
//! What is proved: a clause is true exactly when [`super::meaning::process`] holds.

use opentide_lucene::carbon_black;
use opentide_lucene::reading::{Bound, Query};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, end_of, value_of};
use super::{
    Ending, Field, Kept, Lower, anything, empty, from_low, pattern, plainly_read, to_high, unknown,
};
#[cfg(verus_keep_ghost)]
use super::{Holds, ends_as};
use crate::esql::value::{Ty, address, stored};
use crate::form::{Predicate, Term};
use crate::index::Order;
use crate::kuery::{has_char, odd_network, same};
#[cfg(verus_keep_ghost)]
use crate::told::{second, true_when, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use crate::words::Case;

/// The type the vendor gives a field.
#[verus_verify]
pub enum Typed {
    /// `integer`.
    Whole,
    /// `boolean`.
    Bool,
    /// `ipv4` or `ipv6`.
    Address,
    /// `string`.
    Text,
    /// Another one, one it marks as cut into parts, or a field it does not list.
    Other,
}

/// The same of a name.
// unproved(vendor): the list is Carbon Black's data
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::typed_by_vendor(name@),
)]
fn typed(name: &str) -> Typed {
    match carbon_black::field(name).filter(|f| !f.tokenized) {
        Some(field) => match field.kind.as_str() {
            "integer" => Typed::Whole,
            "boolean" => Typed::Bool,
            "ipv4" | "ipv6" => Typed::Address,
            "string" => Typed::Text,
            _ => Typed::Other,
        },
        None => Typed::Other,
    }
}

/// Whether a text is digits, with a `-` before them or not, and one of 64 bits.
// unproved(library): a number as std reads it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::whole_number(text@),
)]
fn whole_number(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    let plain = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit());
    plain && text.parse::<i64>().is_ok()
}

/// Whether a text is one address.
// unproved(library): an address as std reads it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::one_address(text@),
)]
fn one_address(text: &str) -> bool {
    address(text).is_some()
}

/// Whether a text has a character that separates the parts of a path: `\` and `/`
/// are one character to the search, whichever the value has.
#[verus_spec(r =>
    ensures
        r == meaning::parted(text@),
)]
fn parted(text: &str) -> bool {
    has_char(text, '/') || has_char(text, '\\')
}

/// Whether an end of a range is none, or a whole number.
#[verus_spec(r =>
    ensures
        r == meaning::whole_end(end_of(*bound)),
)]
fn whole_end(bound: &Bound) -> bool {
    match &bound.text {
        Some(text) => whole_number(text),
        None => true,
    }
}

/// An end of a range of numbers.
#[verus_spec(r =>
    ensures
        ends_as(r, meaning::numbered(order, end_of(*bound))),
)]
fn numbered(order: Order, bound: &Bound) -> Ending {
    let Some(text) = &bound.text else {
        return None;
    };
    Some((order, plainly_read(text, true, Ty::Long)))
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A clause of the process search.
    #[verus_spec(r =>
        requires
            self.dialect is CarbonBlack,
        ensures
            self.right(r, |q: Asked| meaning::process(q, name@, *query)),
    )]
    pub(super) fn process(&self, name: &str, query: &Query) -> Predicate {
        let column = stored(name);
        let of = Term::field(&column, None);
        proof! { self.lemma_reaches(of, column@, name@); }
        let field = &Field {
            of,
            name: name.to_owned(),
            kept: Kept::Whole(Ty::Unknown),
            or: None,
        };
        if anything(query) {
            return self.present(field);
        }
        match (typed(name), query) {
            (
                Typed::Whole,
                Query::Text {
                    text, near: None, ..
                },
            ) => {
                if whole_number(text) {
                    return self.exactly(field, Ty::Long, text);
                }
            }
            (Typed::Whole, Query::Range(low, high)) => {
                if whole_end(low) && whole_end(high) {
                    let from = numbered(from_low(low), low);
                    let to = numbered(to_high(high), high);
                    return self.between(field, Ty::Long, from, to);
                }
            }
            (
                Typed::Bool,
                Query::Text {
                    text, near: None, ..
                },
            ) => {
                if same(text, "true") || same(text, "false") {
                    return self.exactly(field, Ty::Bool, text);
                }
            }
            (
                Typed::Address,
                Query::Text {
                    text, near: None, ..
                },
            ) => {
                if one_address(text) || has_char(text, '/') && !odd_network(text) {
                    return self.exactly(field, Ty::Ip, text);
                }
            }
            (
                Typed::Text,
                Query::Text {
                    text, near: None, ..
                },
            ) => {
                if !empty(text) && !parted(text) {
                    let whole = self.folded(field, text);
                    proof_with! {Ghost(|q: Asked| meaning::folded(q, value_of(q, name@), text@))}
                    let r = self.perhaps(field, query, whole);
                    return r;
                }
            }
            (Typed::Text, Query::Like(bits)) if !parted(&pattern(bits)) => {
                let whole = self.is_like(field, bits, Case::Simple);
                proof_with! {Ghost(|q: Asked| meaning::is_like(value_of(q, name@), bits@, Case::Simple))}
                let r = self.perhaps(field, query, whole);
                return r;
            }
            _ => {}
        }
        self.searched(field, query)
    }

    /// The search is asked a clause whole.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::product_says(q, ":"@, meaning::with_query(seq![value_of(q, field.name@)], *query))),
    )]
    fn searched(&self, field: &Field, query: &Query) -> Predicate {
        let own = field.of.again();
        let before = vec![own];
        proof_decl! {
            let ghost given = before@;
            let ghost values = |q: Asked| seq![value_of(q, field.name@)];
        }
        let r = self.asked_whole(":", before, query);
        proof! {
            assert(self.shows(given, values)) by {
                assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies worth(w, own, at, value_of(q, field.name@)) by {
                    assert(worth(w, field.of, at, value_of(q, field.name@)));
                }
            }
            assert forall|q: Asked, w: World, at: Scope| #[trigger] self.fits(q, w, at) implies true_when(w, r, at, meaning::product_says(q, ":"@, meaning::with_query(seq![value_of(q, field.name@)], *query))) by {}
        }
        r
    }

    /// Whether a field has the value that a text is.
    #[verus_spec(r =>
        requires
            self.reaches(field.of, field.name@),
        ensures
            self.right(r, |q: Asked| meaning::is_read(q, value_of(q, field.name@), ty, meaning::plainly_read(text@, true, ty))),
    )]
    fn exactly(&self, field: &Field, ty: Ty, text: &str) -> Predicate {
        let read = plainly_read(text, true, ty);
        self.is_read(field, ty, read)
    }

    /// What a text finds where the field keeps its values whole, or a box.
    #[verus_spec(r =>
        with Ghost(is): Ghost<Holds>
        requires
            self.reaches(field.of, field.name@),
            self.right(whole, is),
        ensures
            self.right(r, |q: Asked| if second(q.env, meaning::undecided("words"@, field.name@)) { meaning::product_says(q, ":"@, meaning::with_query(seq![value_of(q, field.name@)], *query)) } else { is(q) }),
    )]
    fn perhaps(&self, field: &Field, query: &Query, whole: Predicate) -> Predicate {
        let why = unknown(self.dialect, "words", &field.name);
        let asked = self.searched(field, query);
        let r = Predicate::open(&why, whole, asked);
        proof! { self.lemma_open(r, why, whole, asked, is, |q: Asked| meaning::product_says(q, ":"@, meaning::with_query(seq![value_of(q, field.name@)], *query))); }
        r
    }
}

// The proof takes what these read as it is.
#[cfg(test)]
mod tests {
    use super::{Typed, one_address, typed, whole_number};

    #[test]
    fn the_vendor_types_a_field() {
        assert!(matches!(typed("netconn_count"), Typed::Whole));
        assert!(matches!(typed("process_terminated"), Typed::Bool));
        assert!(matches!(typed("netconn_ipv4"), Typed::Address));
        assert!(matches!(typed("process_hash"), Typed::Text));
        for other in ["process_name", "process_start_time", "no_such_field"] {
            assert!(matches!(typed(other), Typed::Other), "{other}");
        }
    }

    #[test]
    fn a_whole_number_is_digits_that_fit() {
        for of in ["0", "-12", "007", "9223372036854775807"] {
            assert!(whole_number(of), "{of}");
        }
        for not in ["", "-", "+1", "1.0", "9223372036854775808"] {
            assert!(!whole_number(not), "{not}");
        }
    }

    #[test]
    fn an_address_is_one_alone() {
        assert!(one_address("10.0.0.1") && one_address("::1"));
        assert!(!one_address("10.0.0.0/8") && !one_address("10.0.0") && !one_address(""));
    }
}
