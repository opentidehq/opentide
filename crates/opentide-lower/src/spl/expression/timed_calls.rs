//! The calls of functions of times that are proved: `strftime`.
use super::called::is_there;
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_smaller};
use super::formats::format_of;
use super::listed::as_held;
#[cfg(verus_keep_ghost)]
use super::listed::shaped;
#[cfg(verus_keep_ghost)]
use super::listed_said::lemma_one_present;
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::timed_said::{
    all_single, date_made, date_of, dates, is_dated, is_single, lemma_all_single, lemma_dated_said,
    lemma_dates_flat, time_held, time_read,
};
#[cfg(verus_keep_ghost)]
use super::{Made, Meant, cut_free, lemma_cut_free_chain, made_said, told_val};
use super::{Types, Val};
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_mapped_worth, over_each};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::cast::{moment, number as to_number};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, put_in, says_term};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::compared::lemma_has_double;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::times::in_module;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::written_text;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{On, is_of, zone_of};
use crate::spl::plain::{Expr, Says};
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::spl::times::{lemma_format_none, lemma_format_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, there, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
use crate::worked::only_where;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{format_time, is_format};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
use vstd::prelude::*;

verus! {

/// Whether a number is there where a value reads as one.
proof fn lemma_number_is_there(kind: Kind, v: Value)
    requires
        is_single(kind, v),
    ensures
        there(as_kind(v, crate::words::Kind::Real, None)) == (!(v is Time) && number(v) is Some),
{
    assert(one(v) == v);
    if let Some(Value::Int(n)) = number(v) {
        lemma_has_double(n, 1);
    }
}

} // verus!

/// The time that one value is: a column of times has them, and of another only what reads as a
/// number is one, for a module would read a date too.
#[verus_spec(r =>
    ensures
        plainly(r.formal()) || plainly(of.formal()) == false,
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && is_single(kind, v)
            ==> worth(w, r, at, time_read(v)),
)]
pub(super) fn as_time(of: Term, kind: Kind) -> Term {
    if matches!(kind, Kind::Time) {
        return of;
    }
    let same = of.again();
    let read = moment(of);
    if matches!(kind, Kind::Num) {
        return read;
    }
    let whole = to_number(same);
    proof_decl! { let ghost seen = whole; }
    let asks = is_there(whole, true);
    proof_decl! { let ghost test = asks; }
    let r = only_where(asks, read);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && is_single(kind, v)
            implies worth(w, r, at, time_read(v)) by {
            assert(worth(w, same, at, v));
            let made = as_kind(v, crate::words::Kind::Real, None);
            assert(worth(w, seen, at, made));
            lemma_number_is_there(kind, v);
            assert(one_case(w, test, read, at, there(made), as_kind(v, crate::words::Kind::Time, Some(1_000_000_000int))));
        }
    }
    r
}

/// The time that a field's value is, as `strftime` reads one.
#[verus_spec(r =>
    ensures
        plainly(of.term.formal()) ==> plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of.term, at, v) && is_single(of.kind, v)
            ==> worth(w, r, at, time_read(v)),
)]
pub(in crate::spl) fn timed(of: Val) -> Term {
    as_time(of.term, of.kind)
}

/// The format of a call of `strftime` in the module's letters, where the module has one.
#[verus_spec(r =>
    ensures
        r matches Some(format) ==> name@ == "strftime"@ && args@.len() == 2 && is_format(format@)
            && (written_text(args@[1]) matches Some(raw) && format@ == in_module(raw)),
        r is None ==> !is_dated(name@, args@),
)]
pub(super) fn dated_of(name: &str, args: &[Expr]) -> Option<String> {
    if name != "strftime" || args.len() != 2 {
        return None;
    }
    match &args[1].says {
        Says::Text(format) => format_of(format),
        _ => None,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// The text of a time by a format, on the user's clocks.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|on: On, w: World, at: Scope, v: Value|
                #![trigger self.timely(on, w), worth(w, of, at, v)]
                self.timely(on, w) && worth(w, of, at, v) && (v is Time || v is Missing) ==> worth(
                    w, r, at, match v {
                        Value::Time(t) => Value::Str(format_time(format@, zone_of(on), t)),
                        _ => Value::Missing,
                    }),
    )]
    fn date_text(&self, of: Term, format: &str) -> Term {
        proof_decl! { let ghost given = of; }
        let args = vec![of];
        proof! { assert(args@ =~= seq![given]); }
        let call = Term::call("format_time", args);
        proof_decl! { let ghost c1 = call.formal(); }
        let first = call.with("format", format);
        proof_decl! { let ghost f1 = first.formal(); }
        let r = self.zoned(first);
        proof! {
            let zj = choose|j: formal::Json|
                #[trigger] self.writes_zone(j) && put_in(f1, "zone"@, j, r.formal());
            assert forall|on: On, w: World, at: Scope, v: Value|
                #![trigger self.timely(on, w), worth(w, given, at, v)]
                self.timely(on, w) && worth(w, given, at, v) && (v is Time || v is Missing) implies worth(
                    w, r, at, match v {
                        Value::Time(t) => Value::Str(format_time(format@, zone_of(on), t)),
                        _ => Value::Missing,
                    }) by {
                if let Value::Time(t) = v {
                    lemma_format_worth(*self, on, w, at, given, c1, f1, zj, r, format@, t);
                } else {
                    lemma_format_none(*self, on, w, at, given, c1, f1, zj, r, format@);
                }
            }
        }
        r
    }

    /// The text of the time that one value is.
    #[verus_spec(r =>
        ensures
            plainly(of.formal()) ==> plainly(r.formal()),
            forall|on: On, w: World, at: Scope, v: Value|
                #![trigger self.timely(on, w), worth(w, of, at, v)]
                self.timely(on, w) && worth(w, of, at, v) && is_single(kind, v) ==> worth(
                    w, r, at, date_of(zone_of(on), format@, v)),
    )]
    fn one_date(&self, of: Term, kind: Kind, format: &str) -> Term {
        proof_decl! { let ghost given = of; }
        let time = as_time(of, kind);
        proof_decl! { let ghost read = time; }
        let r = self.date_text(time, format);
        proof! {
            assert forall|on: On, w: World, at: Scope, v: Value|
                #![trigger self.timely(on, w), worth(w, given, at, v)]
                self.timely(on, w) && worth(w, given, at, v) && is_single(kind, v) implies worth(
                    w, r, at, date_of(zone_of(on), format@, v)) by {
                assert(worth(w, read, at, time_read(v)));
            }
        }
        r
    }

    /// The same of each value of a list, without those that are no time.
    #[verus_spec(r =>
        ensures
            plainly(of.formal()) ==> plainly(r.formal()),
            forall|on: On, w: World, at: Scope, v: Value|
                #![trigger self.timely(on, w), worth(w, of, at, v)]
                self.timely(on, w) && worth(w, of, at, v) && all_single(kind, v) ==> worth(
                    w, r, at, date_made(zone_of(on), format@, v)),
    )]
    fn each_date(&self, of: Term, kind: Kind, format: &str) -> Term {
        proof_decl! { let ghost given = of; }
        let element = Term::element("it");
        proof_decl! { let ghost each = element; }
        let text = self.one_date(element, kind, format);
        proof_decl! { let ghost make = text; }
        let all = mapped(of, "it", text);
        proof_decl! { let ghost whole = all; }
        let r = as_held(all);
        proof! {
            assert forall|on: On, w: World, at: Scope, v: Value|
                #![trigger self.timely(on, w), worth(w, given, at, v)]
                self.timely(on, w) && worth(w, given, at, v) && all_single(kind, v) implies worth(
                    w, r, at, date_made(zone_of(on), format@, v)) by {
                let f = dates(zone_of(on), format@);
                assert forall|i: int| 0 <= i < listed(v).len() implies worth(
                    w, make, at.element(0, "it"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                    let e = listed(v)[i];
                    let here = at.element(0, "it"@, e);
                    assert(here.elements["it"@] == e);
                    assert forall|t: means::Term| #[trigger] says_term(each.formal(), t) implies gives(w, t, here, e) by {
                        lemma_plain_gives(w, t, here, e);
                    }
                    assert(worth(w, each, here, e));
                    assert(is_single(kind, e)) by { reveal(all_single); }
                }
                lemma_mapped_worth(w, whole, given, "it"@, make, at, v, f);
                lemma_dates_flat(zone_of(on), format@, v);
                assert(worth(w, r, at, shaped(over_each(v, f))));
                if !(v is List) && !(v is Missing) {
                    assert(listed(v) == seq![v]) by { reveal(all_single); }
                    lemma_one_date(zone_of(on), format@, v);
                }
            }
        }
        r
    }

    /// `strftime` of a value, and of each of a list.
    #[verus_spec(r =>
        ensures
            plainly(x.term.formal()) ==> plainly(r.formal()),
            forall|on: On, w: World, at: Scope, a: Meant|
                #![trigger told_val(*x, w, at, a), self.timely(on, w)]
                told_val(*x, w, at, a) && time_held(a) && self.timely(on, w) ==> worth(
                    w, r, at, date_made(zone_of(on), format@, a.v)),
    )]
    fn date_term(&self, x: &Val, format: &str) -> Term {
        let own = x.term.again();
        proof_decl! { let ghost given = own; }
        let r = if x.list {
            self.each_date(own, x.kind, format)
        } else {
            self.one_date(own, x.kind, format)
        };
        proof! {
            assert forall|on: On, w: World, at: Scope, a: Meant|
                #![trigger told_val(*x, w, at, a), self.timely(on, w)]
                told_val(*x, w, at, a) && time_held(a) && self.timely(on, w) implies worth(
                    w, r, at, date_made(zone_of(on), format@, a.v)) by {
                lemma_all_single(*x, w, at, a);
                assert(worth(w, given, at, a.v));
                assert(!(a.v is List) ==> is_single(x.kind, a.v)) by { reveal(all_single); }
            }
        }
        r
    }

    /// `strftime(x, "…")`, by the format in the module's letters.
    #[verus_spec(r =>
        requires
            calls_it(*of, "strftime"@, args@),
            args@.len() == 2,
            written_text(args@[1]) matches Some(raw) && format@ == in_module(raw) && is_format(format@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn date_call(
        &mut self,
        of: &Expr,
        args: &[Expr],
        format: &str,
        table: &Table,
    ) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let value = self.value(&args[0], table);
        proof! {
            assert forall|on: On, w: World| #[trigger] start.timely(on, w) implies self.timely(on, w) by {
                self.lemma_aside_fits(start, *table, on, w, arbitrary());
            }
        }
        let r = Val {
            term: self.date_term(&value, format),
            kind: Kind::Str,
            list: value.list,
            types: Types::of(Kind::Str),
            check: Check::Str,
            whole: false,
            whole_of: None,
        };
        proof! {
            if cut_free(*self, start) {
                lemma_dated_said(start, *table, *of, args@, value, r, written_text(args@[1])->0);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}

verus! {

/// The list of the text of one value is that text.
proof fn lemma_one_date(zone: Seq<char>, format: Seq<char>, v: Value)
    requires
        !(v is List) && !(v is Missing),
        listed(v) == seq![v],
    ensures
        shaped(over_each(v, dates(zone, format))) == date_of(zone, format, v),
{
    let f = dates(zone, format);
    let made = listed(v).map_values(f);
    assert(made =~= seq![f(v)]);
    lemma_one_present(f(v));
    assert(opentide_semantics::function::present(made) =~= if f(v) is Missing {
        Seq::empty()
    } else {
        seq![f(v)]
    });
}

} // verus!
