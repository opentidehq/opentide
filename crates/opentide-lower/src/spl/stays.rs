//! The text that `mvexpand` and `fillnull` without fields give a row without a value, where the
//! results have the field as a column.
use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::Lowering;
use super::expression::choose::or_else;
use super::expression::is;
#[cfg(verus_keep_ghost)]
use super::meaning::open_name;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, stays_name};
#[cfg(verus_keep_ghost)]
use super::spread_told::lemma_counted_test;
use super::table::read_column;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_open_term_taken;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_text_worth, second, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use crate::worked::only_where;

/// The text of a row in whose column `count` stands how many rows have a value: the text where
/// one has, and where none has, what the run says of the stage that starts there.
#[verus_spec(r =>
    ensures
        me.speaks_spl() ==> forall|w: World, here: Scope| #![trigger worth(w, r, here, text_where(here.row, count@, second(w.env, stays_name(what@, starts, name@)), text@))]
            super::cells::is_plain_row(here.row) && (at(here.row, count@) matches Value::Int(k) && k >= 0)
            ==> worth(w, r, here, text_where(here.row, count@, second(w.env, stays_name(what@, starts, name@)), text@)),
)]
pub(super) fn text_of_a_column(
    me: &Lowering<'_>,
    what: &str,
    starts: u64,
    name: &str,
    count: &str,
    text: &str,
) -> Term {
    let (found, none, given) = (
        read_column(count),
        Term::constant(Constant::Int(0)),
        Term::text(text),
    );
    proof_decl! { let ghost (found_of, none_of, given_of) = (found, none, given); }
    let some = is(found, Op::Gt, none);
    proof_decl! { let ghost test = some; }
    let there = only_where(some, given);
    let mut why = me.session.unknown(what);
    why.id.push(':');
    why.id.push_str(&decimal_of(starts));
    why.id.push(':');
    why.id.push_str(name);
    let (nothing, filled) = (Term::constant(Constant::Missing), Term::text(text));
    proof_decl! { let ghost (id, nothing_of, filled_of) = (why.name(), nothing, filled); }
    let open = Term::open(&why, nothing, filled);
    proof_decl! { let ghost (there_of, open_of) = (there, open); }
    let r = or_else(there, open);
    proof! {
        if me.speaks_spl() {
            let named = stays_name(what@, starts, name@);
            reveal_strlit("spl");
            reveal_strlit("spl:");
            assert(id =~= named);
            assert forall|w: World, here: Scope| #![trigger worth(w, r, here, text_where(here.row, count@, second(w.env, named), text@))]
                super::cells::is_plain_row(here.row) && (at(here.row, count@) matches Value::Int(k) && k >= 0)
                implies worth(w, r, here, text_where(here.row, count@, second(w.env, named), text@)) by {
                let k = at(here.row, count@)->Int_0;
                let v = if second(w.env, named) { Value::Str(text@) } else { Value::Missing };
                lemma_constant_worth(w, Constant::Int(0), none_of, here);
                lemma_counted_test(w, here, test, found_of, none_of, k, count@);
                lemma_text_worth(w, given_of, here, text@);
                lemma_text_worth(w, filled_of, here, text@);
                lemma_constant_worth(w, Constant::Missing, nothing_of, here);
                assert(one_case(w, test, given_of, here, k > 0, Value::Str(text@)));
                assert(worth(w, open_of, here, v)) by {
                    assert forall|x: means::Term| #[trigger] says_term(open_of.formal(), x) implies gives(w, x, here, v) by {
                        if let means::Term::Open(open) = x {
                            lemma_open_term_taken(w, open, here, v);
                        }
                    }
                }
                let one = if k > 0 { Value::Str(text@) } else { Value::Missing };
                assert(worth(w, there_of, here, one));
            }
        }
    }
    r
}

verus! {

/// What such a row gets: the text where some row has a value or the field stays a column.
pub(in crate::spl) open spec fn text_where(
    row: Record,
    count: Text,
    stays: bool,
    text: Text,
) -> Value {
    if at(row, count)->Int_0 > 0 || stays {
        Value::Str(text)
    } else {
        Value::Missing
    }
}

} // verus!
