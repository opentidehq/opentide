//! An entry of a map of a search, `Image|endswith: ['\a.exe', '\b.exe']`, as a predicate.
//!
//! What is proved: it comes to what `meaning` says of the entry for every event and every answer
//! to what Sigma leaves open, and is no predicate exactly where the entry says nothing that the
//! language defines.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Field, Scalar};
use vstd::prelude::*;

use super::absent::null;
use super::column::one_dash;
#[cfg(verus_keep_ghost)]
use super::column::{as_one, lemma_one_is_one};
use super::given::{Said, groups, joined, said};
#[cfg(verus_keep_ghost)]
use super::given::{is_group, is_said, lemma_one_group, lemma_one_reading, read_as, some_part};
use super::kinds::one_of_all;
#[cfg(verus_keep_ghost)]
use super::kinds::{fits, lemma_any_one, says_one};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Several, Sort, What, all_readable, answer, as_specified, asks_size, between, compared,
    entry, field_of, has, has_meaning, is_null, is_there, reading, some_values, turned_if,
    two_readings,
};
#[cfg(verus_keep_ghost)]
use super::modifier::modifiers;
use super::modifier::{Modifier, Reading, read};
#[cfg(verus_keep_ghost)]
use super::size::all_numbers;
use super::size::measured;
#[cfg(verus_keep_ghost)]
use super::sort::{all_sound, lemma_either};
use super::unknown;
#[cfg(verus_keep_ghost)]
use super::what::are;
use super::what::{Cannot, Made, again, unsupported};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, says, says_term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    as_known, comes_to, lemma_all_only, lemma_dressed_may, lemma_not_only, lemma_present_comes,
    may_be, only,
};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_plain_gives, worth};
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::said as as_said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one};

verus! {

/// What something says of what is asked.
#[cfg(verus_keep_ghost)]
pub(super) type Tells = spec_fn(Asked) -> Truth;

/// Whether a predicate comes to that, for every event and product.
#[verifier::opaque]
pub(super) open spec fn known(r: Predicate, dialect: Dialect, tells: Tells) -> bool {
    forall|q: Asked, w: World, at: Scope| #[trigger]
        fits(q, w, at, dialect) ==> may_be(w, r, at, only(tells(q)))
}

/// What some values of an entry say.
spec fn some_say(name: Text, f: Field, how: Reading, from: int, to: int) -> Tells {
    |q: Asked| some_values(q, field_of(q, name), f, how, from, to)
}

/// What the values of an entry say under a reading, without `neq`.
spec fn read_say(name: Text, f: Field, how: Reading) -> Tells {
    |q: Asked|
        if has(modifiers(f.modifiers@), Modifier::All) {
            all(
                Seq::new(
                    f.values@.len(),
                    |i: int| some_values(q, field_of(q, name), f, how, i, i + 1),
                ),
            )
        } else {
            some_values(q, field_of(q, name), f, how, 0, f.values@.len() as int)
        }
}

/// What an entry says.
pub(super) open spec fn entry_says(name: Text, f: Field) -> Tells {
    |q: Asked| entry(q, name, f)
}

/// Where a predicate stands changes nothing of what it comes to.
pub(super) proof fn lemma_known_put(r: Predicate, from: Predicate, dialect: Dialect, tells: Tells)
    requires
        dressed(r.formal(), from.formal()),
        known(from, dialect, tells),
    ensures
        known(r, dialect, tells),
{
    reveal(known);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        only(tells(q)),
    ) by {
        lemma_dressed_may(w, r, from, at, only(tells(q)));
    }
}

/// What says the same is known alike.
pub(super) proof fn lemma_known_as(r: Predicate, dialect: Dialect, a: Tells, b: Tells)
    requires
        known(r, dialect, a),
        forall|q: Asked| q.regex == dialect ==> #[trigger] a(q) == b(q),
    ensures
        known(r, dialect, b),
{
    reveal(known);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        only(b(q)),
    ) by {
        assert(a(q) == b(q));
    }
}

/// A field of the event is what the term that names it has.
pub(super) proof fn lemma_subject(
    q: Asked,
    w: World,
    at: Scope,
    dialect: Dialect,
    subject: Term,
    name: Text,
)
    requires
        fits(q, w, at, dialect),
        forall|x: means::Term| #[trigger]
            says_term(subject.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        worth(w, subject, at, field_of(q, name)),
        as_one(w, subject, at, field_of(q, name)),
{
    let v = field_of(q, name);
    assert(v == one(column(Value::Map(at.row), name)));
    assert forall|x: means::Term| #[trigger]
        says_term(subject.formal(), x) implies crate::told::gives(w, x, at, v) by {
        lemma_plain_gives(w, x, at, v);
    }
}

} // verus!

/// Puts a predicate where the rule writes it.
#[verus_spec(r =>
    ensures
        dressed(r.formal(), of.formal()),
)]
pub(super) fn put(s: &Session<'_>, of: Predicate, at: ByteSpan) -> Predicate {
    of.at(s.place(at), s.via())
}

/// Some values of an entry, one of which is enough.
#[verus_spec(r =>
    with
        Ghost(from): Ghost<int>,
        Ghost(to): Ghost<int>,
        Ghost(f): Ghost<Field>,
    requires
        is_said(*says, modifiers(f.modifiers@)),
        are(all@, between(f, how, from, to)),
        all@.len() > 0,
        asks_size(modifiers(f.modifiers@)) ==> all_numbers(all@),
    ensures
        known(r, dialect, some_say(name@, f, how, from, to)),
)]
fn some(name: &str, all: &[Made], says: &Said, how: Reading, dialect: Dialect) -> Predicate {
    let field = Term::field(name, None);
    proof_decl! { let ghost field_is = field; }
    let subject = if matches!(how, Reading::Alike) {
        one_dash(field)
    } else {
        field
    };
    proof_decl! { let ghost subject_is = subject; }
    let sized = says.size.is_some() || says.part.is_some();
    let r = if sized {
        measured(subject, all, says.size, says.part)
    } else {
        one_of_all(subject, all, says.cased, dialect)
    };
    proof! {
        reveal(known);
        let set = between(f, how, from, to);
        let tells = some_say(name@, f, how, from, to);
        assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(w, r, at, only(tells(q))) by {
            lemma_subject(q, w, at, dialect, field_is, name@);
            let v = field_of(q, name@);
            let read = if how is Alike {
                super::meaning::with_one_dash(v)
            } else {
                v
            };
            assert(as_one(w, subject_is, at, read));
            assert(are(all@, set));
            if sized {
                assert(tells(q) == super::meaning::measured(q, read, set, modifiers(f.modifiers@)));
            } else {
                assert(tells(q) == super::meaning::is_one_of(q, read, set, says.cased));
            }
        }
    }
    r
}

/// Every value of an entry, each a test of its own.
#[verus_spec(r =>
    requires
        is_said(*says, modifiers(f.modifiers@)),
        read_as(groups@, *f, how),
    ensures
        r@.len() == groups@.len(),
        forall|i: int| 0 <= i < r@.len() ==> known(#[trigger] r@[i], dialect, some_say(name@, *f, how, i, i + 1)),
)]
fn each(
    s: &Session<'_>,
    name: &str,
    f: &Field,
    groups: &[Vec<Made>],
    says: &Said,
    how: Reading,
    dialect: Dialect,
) -> Vec<Predicate> {
    let mut out = Vec::with_capacity(groups.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= groups@.len(),
            is_said(*says, modifiers(f.modifiers@)),
            read_as(groups@, *f, how),
            out@.len() == n,
            forall|i: int| 0 <= i < n ==> known(#[trigger] out@[i], dialect, some_say(name@, *f, how, i, i + 1)),
        decreases groups@.len() - n
    ))]
    while n < groups.len() {
        proof! {
            lemma_one_group(groups@, *f, how, n as int);
            assert(is_group(groups@[n as int], *f, how, n as int));
        }
        proof_with!(Ghost(n as int), Ghost(n + 1), Ghost(*f));
        let one = some(name, &groups[n], says, how, dialect);
        let placed = put(s, one, f.values[n].at);
        proof! { lemma_known_put(placed, one, dialect, some_say(name@, *f, how, n as int, n + 1)); }
        out.push(placed);
        n += 1;
    }
    out
}

/// The values of an entry under one reading of `windash`.
#[verus_spec(r =>
    requires
        is_said(*says, modifiers(f.modifiers@)),
        read_as(groups@, *f, how),
        f.values@.len() > 0,
    ensures
        known(r, dialect, read_say(name@, *f, how)),
)]
fn under(
    s: &Session<'_>,
    name: &str,
    f: &Field,
    groups: Vec<Vec<Made>>,
    says: &Said,
    how: Reading,
    dialect: Dialect,
) -> Predicate {
    if says.every && groups.len() > 1 {
        let parts = each(s, name, f, &groups, says, how, dialect);
        proof_decl! { let ghost parts_are = parts@; }
        let of = Predicate::all(parts);
        proof! { lemma_every(of, parts_are, name@, *f, how, dialect); }
        return of;
    }
    let all = joined(groups, f, how);
    proof_with!(Ghost(0), Ghost(f.values@.len() as int), Ghost(*f));
    let r = some(name, &all, says, how, dialect);
    proof! { lemma_alone(r, name@, *f, how, dialect); }
    r
}

verus! {

/// One truth value alone.
proof fn lemma_all_one(t: Truth)
    ensures
        all(seq![t]) == t,
{
    let of = seq![t];
    assert(of.contains(of[0]));
}

/// Where one test is enough, or there is one value, that is what the values say.
proof fn lemma_alone(r: Predicate, name: Text, f: Field, how: Reading, dialect: Dialect)
    requires
        has(modifiers(f.modifiers@), Modifier::All) ==> f.values@.len() == 1,
        known(r, dialect, some_say(name, f, how, 0, f.values@.len() as int)),
    ensures
        known(r, dialect, read_say(name, f, how)),
{
    hide(some_values);
    let (a, b) = (some_say(name, f, how, 0, f.values@.len() as int), read_say(name, f, how));
    assert forall|q: Asked| q.regex == dialect implies #[trigger] a(q) == b(q) by {
        if has(modifiers(f.modifiers@), Modifier::All) {
            let ts = Seq::new(
                f.values@.len(),
                |i: int| some_values(q, field_of(q, name), f, how, i, i + 1),
            );
            assert(ts =~= seq![a(q)]);
            lemma_all_one(a(q));
        }
    }
    lemma_known_as(r, dialect, a, b);
}

/// All of the tests come to what the meaning says of every value.
proof fn lemma_every(
    r: Predicate,
    parts: Seq<Predicate>,
    name: Text,
    f: Field,
    how: Reading,
    dialect: Dialect,
)
    requires
        has(modifiers(f.modifiers@), Modifier::All),
        parts.len() == f.values@.len(),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(parts, ps)),
        forall|i: int|
            0 <= i < parts.len() ==> known(
                #[trigger] parts[i],
                dialect,
                some_say(name, f, how, i, i + 1),
            ),
    ensures
        known(r, dialect, read_say(name, f, how)),
{
    hide(some_values);
    reveal(known);
    let tells = read_say(name, f, how);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        only(tells(q)),
    ) by {
        let ts = Seq::new(
            f.values@.len(),
            |i: int| some_values(q, field_of(q, name), f, how, i, i + 1),
        );
        assert(tells(q) == all(ts));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            only(tells(q)),
        ) by {
            let ps = p->All_0;
            assert forall|k: int| 0 <= k < ps.len() implies comes_to(
                w,
                #[trigger] ps[k],
                at,
                only(ts[k]),
            ) by {
                assert(says(parts[k].formal(), ps[k]));
                assert(known(parts[k], dialect, some_say(name, f, how, k, k + 1)));
                assert(some_say(name, f, how, k, k + 1)(q) == ts[k]);
                assert(may_be(w, parts[k], at, only(ts[k])));
            }
            lemma_all_only(w, ps, at, ts);
        }
    }
}

/// What an entry says is what it says without `neq`, turned.
spec fn plain_say(name: Text, f: Field) -> Tells {
    |q: Asked| read_say(name, f, reading(q, f))(q)
}

/// `not` turns what a predicate comes to.
pub(super) proof fn lemma_known_not(
    r: Predicate,
    of: Predicate,
    dialect: Dialect,
    a: Tells,
    b: Tells,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
        known(of, dialect, a),
        forall|q: Asked| #[trigger] b(q) == not(a(q)),
    ensures
        known(r, dialect, b),
{
    reveal(known);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        only(b(q)),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            only(b(q)),
        ) by {
            lemma_not_only(w, *p->Not_0, at, a(q));
        }
    }
}

/// Both readings of `windash`, where they part.
proof fn lemma_windash(
    r: Predicate,
    why: crate::form::Unknown,
    first: Predicate,
    other: Predicate,
    name: Text,
    f: Field,
    dialect: Dialect,
)
    requires
        why.name() == "sigma:"@ + "windash"@,
        two_readings(f),
        all_readable(f, Reading::Flags),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && crate::made::opens(
                of,
                why,
                first.formal(),
                other.formal(),
            )),
        known(first, dialect, read_say(name, f, Reading::Flags)),
        known(other, dialect, read_say(name, f, as_specified(modifiers(f.modifiers@)))),
    ensures
        known(r, dialect, plain_say(name, f)),
{
    hide(read_say);
    hide(two_readings);
    hide(all_readable);
    hide(as_specified);
    reveal(known);
    let second = as_specified(modifiers(f.modifiers@));
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        only(plain_say(name, f)(q)),
    ) by {
        let (a, b) = (read_say(name, f, Reading::Flags)(q), read_say(name, f, second)(q));
        lemma_either(q, w, r, why, "windash"@, first, other, at, a, b);
    }
}

/// Whether the field is there, or is not.
spec fn exists_say(name: Text, is: bool) -> Tells {
    |q: Asked| as_said(is_there(field_of(q, name)) == is)
}

/// `present`, or not, says that.
proof fn lemma_exists(
    r: Predicate,
    there: Predicate,
    field: Term,
    name: Text,
    is: bool,
    dialect: Dialect,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(name, None),
        forall|p: means::Predicate| #[trigger]
            says(there.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                field.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
        if is {
            r == there
        } else {
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                    there.formal(),
                    *q,
                ))
        },
    ensures
        known(r, dialect, exists_say(name, is)),
{
    assert(known(there, dialect, exists_say(name, true))) by {
        reveal(known);
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            fits(q, w, at, dialect) implies may_be(
            w,
            there,
            at,
            only(exists_say(name, true)(q)),
        ) by {
            lemma_subject(q, w, at, dialect, field, name);
            let v = field_of(q, name);
            assert forall|p: means::Predicate| #[trigger] says(there.formal(), p) implies comes_to(
                w,
                p,
                at,
                only(exists_say(name, true)(q)),
            ) by {
                lemma_present_comes(w, p->Present_0, at, v);
                assert(as_known(is_there(v)) == exists_say(name, true)(q));
            }
        }
    }
    if !(is) {
        assert forall|q: Asked| #[trigger]
            exists_say(name, false)(q) == not(exists_say(name, true)(q)) by {}
        lemma_known_not(r, there, dialect, exists_say(name, true), exists_say(name, false));
    }
}

} // verus!

/// What an entry with `exists` says.
#[verus_spec(r =>
    requires
        ms@ == modifiers(f.modifiers@),
        is_said(*says, ms@),
        says.exists,
    ensures
        match r {
            Ok(r) => has_meaning(*f) && known(r, dialect, entry_says(name@, *f)),
            Err(_) => !has_meaning(*f),
        },
)]
fn exists(
    name: &str,
    f: &Field,
    ms: &[Modifier],
    says: &Said,
    #[expect(unused_variables, reason = "the proof names it")] dialect: Dialect,
) -> Result<Predicate, Cannot> {
    if f.values.len() != 1 {
        return Err(unsupported("exists"));
    }
    let Scalar::Bool(is) = f.values[0].of else {
        return Err(unsupported("exists"));
    };
    // What the other modifiers make of `true` is not compared, but has to be something.
    groups(f, ms, says, Reading::Flags)?;
    let field = Term::field(name, None);
    proof_decl! { let ghost field_is = field; }
    let there = Predicate::present(field);
    proof_decl! { let ghost there_is = there; }
    let same = is != says.negated;
    let r = if same { there } else { Predicate::not(there) };
    proof! {
        lemma_exists(r, there_is, field_is, name@, same, dialect);
        let (a, b) = (exists_say(name@, same), entry_says(name@, *f));
        assert forall|q: Asked| q.regex == dialect implies #[trigger] a(q) == b(q) by {
            assert((f.values@[0].of == Scalar::Bool(true)) == is);
        }
        lemma_known_as(r, dialect, a, b);
    }
    Ok(r)
}

/// What an entry with an empty list says: pySigma reads it as `null`, after no modifier but
/// `neq`.
#[verus_spec(r =>
    requires
        ms@ == modifiers(f.modifiers@),
        is_said(*says, ms@),
        !says.exists,
        f.values@.len() == 0,
    ensures
        match r {
            Ok(r) => has_meaning(*f) && known(r, dialect, entry_says(name@, *f)),
            Err(_) => !has_meaning(*f),
        },
)]
fn listless(
    name: &str,
    #[expect(unused_variables, reason = "the proof names it")] f: &Field,
    ms: &[Modifier],
    says: &Said,
    #[expect(unused_variables, reason = "the proof names it")] dialect: Dialect,
) -> Result<Predicate, Cannot> {
    if says.other || again(ms).is_some() {
        return Err(unsupported("value"));
    }
    let field = Term::field(name, None);
    proof_decl! { let ghost field_is = field; }
    let there = null(field);
    proof_decl! { let ghost there_is = there; }
    let r = if says.negated {
        Predicate::not(there)
    } else {
        there
    };
    proof! { lemma_listless(r, there_is, field_is, name@, *f, dialect); }
    Ok(r)
}

verus! {

/// What `null` says of a field of the event.
spec fn null_say(name: Text) -> Tells {
    |q: Asked| is_null(q, field_of(q, name))
}

/// The test of `null`, turned with `neq`, says what an entry with an empty list does.
proof fn lemma_listless(
    r: Predicate,
    there: Predicate,
    field: Term,
    name: Text,
    f: Field,
    dialect: Dialect,
)
    requires
        f.values@.len() == 0,
        !(has(modifiers(f.modifiers@), Modifier::Exists)),
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field(name, None),
        forall|q: Asked, w: World, at: Scope, v: Value, set: Several, exact: bool|
            w.env == q.env && #[trigger] as_one(w, field, at, v) ==> may_be(
                w,
                there,
                at,
                only(#[trigger] compared(q, v, set, Sort::Null, exact)),
            ),
        if has(modifiers(f.modifiers@), Modifier::Neq) {
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                    there.formal(),
                    *q,
                ))
        } else {
            r == there
        },
    ensures
        known(r, dialect, entry_says(name, f)),
{
    let none = |w: What| false;
    assert(known(there, dialect, null_say(name))) by {
        reveal(known);
        assert forall|q: Asked, w: World, at: Scope| #[trigger]
            fits(q, w, at, dialect) implies may_be(w, there, at, only(null_say(name)(q))) by {
            lemma_subject(q, w, at, dialect, field, name);
            let v = field_of(q, name);
            assert(as_one(w, field, at, v));
            assert(compared(q, v, none, Sort::Null, false) == null_say(name)(q));
        }
    }
    let (a, b) = (null_say(name), entry_says(name, f));
    assert forall|q: Asked| #[trigger] b(q) == turned_if(
        has(modifiers(f.modifiers@), Modifier::Neq),
        a(q),
    ) by {}
    if has(modifiers(f.modifiers@), Modifier::Neq) {
        lemma_known_not(r, there, dialect, a, b);
    } else {
        lemma_known_as(r, dialect, a, b);
    }
}

} // verus!

/// What an entry says without `neq`: under each reading of `windash` where they part.
#[verus_spec(r =>
    requires
        ms@ == modifiers(f.modifiers@),
        is_said(*says, ms@),
        !says.exists,
        f.values@.len() > 0,
    ensures
        match r {
            Ok(r) => has_meaning(*f) && known(r, dialect, plain_say(name@, *f)),
            Err(_) => !has_meaning(*f),
        },
)]
fn readings(
    s: &Session<'_>,
    name: &str,
    f: &Field,
    ms: &[Modifier],
    says: &Said,
    dialect: Dialect,
) -> Result<Predicate, Cannot> {
    let second = if says.dashes {
        Reading::Alike
    } else {
        Reading::Every
    };
    let first = match groups(f, ms, says, Reading::Flags) {
        Ok((first, parted)) => {
            let first = under(s, name, f, first, says, Reading::Flags, dialect);
            if !parted {
                proof! {
                    let (a, b) = (read_say(name@, *f, Reading::Flags), plain_say(name@, *f));
                    assert(!two_readings(*f));
                    lemma_known_as(first, dialect, a, b);
                }
                return Ok(first);
            }
            Some(first)
        }
        Err(cannot) => {
            if !says.windash {
                proof! { lemma_one_reading(*f); }
                return Err(cannot);
            }
            None
        }
    };
    proof! { assert(two_readings(*f)); }
    let (all, _) = groups(f, ms, says, second)?;
    let other = under(s, name, f, all, says, second, dialect);
    let Some(first) = first else {
        // What pySigma refuses has only the specification's reading.
        proof! {
            let (a, b) = (read_say(name@, *f, second), plain_say(name@, *f));
            lemma_known_as(other, dialect, a, b);
        }
        return Ok(other);
    };
    let why = unknown("windash");
    proof_decl! { let ghost (first_is, other_is) = (first, other); }
    let r = Predicate::open(&why, first, other);
    proof! { lemma_windash(r, why, first_is, other_is, name@, *f, dialect); }
    Ok(r)
}

/// An entry of a map as a predicate.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => has_meaning(*f) && known(r, dialect, entry_says(name@, *f)),
            Err(_) => !has_meaning(*f),
        },
)]
pub(super) fn lowered(
    s: &Session<'_>,
    name: &str,
    f: &Field,
    dialect: Dialect,
) -> Result<Predicate, Cannot> {
    let ms = read(&f.modifiers);
    let says = said(&ms);
    if says.exists {
        return exists(name, f, &ms, &says, dialect);
    }
    if f.values.is_empty() {
        return listless(name, f, &ms, &says, dialect);
    }
    let of = readings(s, name, f, &ms, &says, dialect)?;
    proof_decl! { let ghost of_is = of; }
    let r = if says.negated { Predicate::not(of) } else { of };
    proof! {
        let (a, b) = (plain_say(name@, *f), entry_says(name@, *f));
        lemma_entry(name@, *f);
        if says.negated {
            lemma_known_not(r, of_is, dialect, a, b);
        } else {
            lemma_known_as(r, dialect, a, b);
        }
    }
    Ok(r)
}

verus! {

/// So an entry says what its values do, turned with `neq`.
proof fn lemma_entry(name: Text, f: Field)
    requires
        !(has(modifiers(f.modifiers@), Modifier::Exists)),
        f.values@.len() > 0,
    ensures
        forall|q: Asked| #[trigger]
            entry_says(name, f)(q) == turned_if(
                has(modifiers(f.modifiers@), Modifier::Neq),
                plain_say(name, f)(q),
            ),
        forall|q: Asked| #[trigger]
            plain_say(name, f)(q) == turned_if(
                has(modifiers(f.modifiers@), Modifier::Neq),
                entry_says(name, f)(q),
            ) || has(modifiers(f.modifiers@), Modifier::Neq),
{
    hide(some_values);
    assert forall|q: Asked| #[trigger]
        entry_says(name, f)(q) == turned_if(
            has(modifiers(f.modifiers@), Modifier::Neq),
            plain_say(name, f)(q),
        ) by {
        let how = reading(q, f);
        let (a, b) = (
            Seq::new(f.values@.len(), |i: int| some_values(q, field_of(q, name), f, how, i, i + 1)),
            Seq::new(f.values@.len(), |i: int| some_values(q, field_of(q, name), f, how, i, i + 1)),
        );
        assert(a =~= b);
    }
}

} // verus!
