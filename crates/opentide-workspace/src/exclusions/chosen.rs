//! Which exclusions apply to one tenant on one day, and in what order they
//! are written.
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`), for every list of
//! entries: [`status`] is the table [`status_of`]; [`chosen`] holds each entry
//! that applies once, with its place in the list, no other, in name order; and
//! [`twice`] is empty exactly when no two entries share a name.

use jiff::civil::Date;
use opentide_schema::objects::platform::Exclusion;
use opentide_schema::objects::platform::exclusion;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_core::suggest::lemma_lex;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::lex;
#[cfg(verus_keep_ghost)]
use std::cmp::Ordering;

/// What an entry does for a tenant on a date.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// Compiled into the rule.
    Applied,
    /// Past its `expires`.
    Expired,
    /// `enabled: false`.
    Disabled,
}

impl Status {
    /// As the plan writes it.
    // unproved(no-decision): each status's own name
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Applied => "applied",
            Self::Expired => "expired",
            Self::Disabled => "disabled",
        }
    }
}

/// An entry that applies, with its place in the list it is of.
pub(super) type Placed<'e> = (usize, &'e Exclusion);

/// What `entry` does for `tenant` on `date`: `None` when it does not reach the
/// tenant. With no tenant, an entry that names `tenants` reaches none. The
/// `expires` day is the last it applies; an `expires` that is no date (which
/// `validate` refuses) applies to nothing.
#[verus_spec(r => ensures r == status_of(*entry, text_of(tenant), date))]
pub fn status(entry: &Exclusion, tenant: Option<&str>, date: Date) -> Option<Status> {
    if let Some(tenants) = &entry.tenants {
        let named = match tenant {
            Some(tenant) => names(tenants, tenant),
            None => false,
        };
        if !named {
            return None;
        }
    }
    let current = match &entry.expires {
        Some(expires) => holds_on(expires, date),
        None => true,
    };
    Some(if !entry.enabled {
        Status::Disabled
    } else if current {
        Status::Applied
    } else {
        Status::Expired
    })
}

/// Whether `entry` applies to `tenant` on `date` ([`status`]).
#[verus_spec(r => ensures r == applies_to(*entry, tenant@, date))]
pub fn applies(entry: &Exclusion, tenant: &str, date: Date) -> bool {
    matches!(status(entry, Some(tenant), date), Some(Status::Applied))
}

/// Whether `tenant` is one of `tenants`.
#[verus_spec(r => ensures r == is_named(tenants@, tenant@))]
fn names(tenants: &[String], tenant: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= tenants@.len(),
            forall|i: int| 0 <= i < at ==> (#[trigger] tenants@[i])@ != tenant@,
        decreases tenants@.len() - at,
    ))]
    while at < tenants.len() {
        if tenants[at].as_str() == tenant {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether `date` is no later than the day `expires` names.
// unproved(library): jiff reads the day and compares the two dates; the tests of the last
// day hold it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == holds_until(expires@, date))]
fn holds_on(expires: &str, date: Date) -> bool {
    exclusion::date(expires).is_some_and(|expires| date <= expires)
}

/// The entries of `entries` that apply to `tenant` on `date`, by name.
#[verus_spec(r => ensures is_chosen(r@, entries@, tenant@, date))]
pub(super) fn chosen<'e>(entries: &'e [Exclusion], tenant: &str, date: Date) -> Vec<Placed<'e>> {
    let mut found: Vec<Placed<'e>> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= entries@.len(),
            all_of(found@, entries@, at as int, tenant@, date),
        decreases entries@.len() - at,
    ))]
    while at < entries.len() {
        let entry = &entries[at];
        proof_decl! { let ghost before = found@; }
        if applies(entry, tenant, date) {
            found.push((at, entry));
            proof! { assert(found@.drop_last() =~= before); }
        }
        proof! { lemma_one_more(before, found@, entries@, at as int, tenant@, date); }
        at += 1;
    }
    proof_decl! { let ghost before = found@; }
    proof! { lemma_by_name_total(found@); }
    found.as_mut_slice().sort_by(by_name);
    proof! {
        lemma_reordered(before, found@, entries@, tenant@, date);
        assert forall|i: int, j: int| 0 <= i < j < found@.len() implies lex(
            (#[trigger] found@[i]).1.name@,
            (#[trigger] found@[j]).1.name@,
        ) != Ordering::Greater by {
            let o = lex(found@[i].1.name@, found@[j].1.name@);
            assert(call_ensures(by_name, (&found@[i], &found@[j]), o));
        }
    }
    found
}

/// The order of two entries: their names'.
#[verus_spec(r => ensures r == lex(a.1.name@, b.1.name@))]
fn by_name(a: &Placed<'_>, b: &Placed<'_>) -> std::cmp::Ordering {
    a.1.name.as_str().cmp(b.1.name.as_str())
}

/// Each entry of `chosen` that has the name of one before it.
#[verus_spec(r =>
    ensures
        forall|k: int| 0 <= k < r@.len() ==> repeats(chosen@, #[trigger] r@[k] as int),
        forall|n: int| #[trigger] repeats(chosen@, n) ==> r@.contains(n as usize),
)]
pub(super) fn twice(chosen: &[Placed<'_>]) -> Vec<usize> {
    let mut found = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= chosen@.len(),
            forall|k: int| 0 <= k < found@.len() ==> repeats(chosen@, #[trigger] found@[k] as int),
            forall|n: int| n < at && #[trigger] repeats(chosen@, n) ==> found@.contains(n as usize),
        decreases chosen@.len() - at,
    ))]
    while at < chosen.len() {
        proof_decl! { let ghost before = found@; }
        if holds_name(chosen, at, chosen[at].1.name.as_str()) {
            found.push(at);
            proof! { assert(found@.last() == at); }
        }
        proof! {
            assert forall|n: int| n < at + 1 && #[trigger] repeats(chosen@, n) implies
                found@.contains(n as usize) by {
                if n < at {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == n as usize;
                    assert(found@[k] == n as usize);
                }
            }
        }
        at += 1;
    }
    found
}

/// Whether one of the first `count` of `chosen` has the name `name`.
#[verus_spec(r =>
    requires
        count <= chosen@.len(),
    ensures
        r == exists|i: int| 0 <= i < count && (#[trigger] chosen@[i]).1.name@ == name@,
)]
pub(super) fn holds_name(chosen: &[Placed<'_>], count: usize, name: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= count <= chosen@.len(),
            forall|i: int| 0 <= i < at ==> (#[trigger] chosen@[i]).1.name@ != name@,
        decreases count - at,
    ))]
    while at < count {
        if chosen[at].1.name.as_str() == name {
            return true;
        }
        at += 1;
    }
    false
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDate(Date);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCondition(exclusion::Condition);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExAny(opentide_schema::objects::any::Any);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExclusion(Exclusion);

/// What jiff says of `date` and the day `expires` names.
pub uninterp spec fn holds_until(expires: Seq<char>, date: Date) -> bool;

/// The text of an optional tenant.
pub open spec fn text_of(tenant: Option<&str>) -> Option<Seq<char>> {
    match tenant {
        Some(tenant) => Some(tenant@),
        None => None,
    }
}

/// `tenant` is one of `tenants`.
pub open spec fn is_named(tenants: Seq<String>, tenant: Seq<char>) -> bool {
    exists|i: int| 0 <= i < tenants.len() && (#[trigger] tenants[i])@ == tenant
}

/// What `entry` does (exclusions 1.0, "Applying at deploy"): nothing where it names tenants
/// and not this one; else it is off, past its last day, or applied.
pub open spec fn status_of(entry: Exclusion, tenant: Option<Seq<char>>, date: Date) -> Option<
    Status,
> {
    let reaches = entry.tenants matches Some(names) ==> tenant matches Some(tenant) && is_named(
        names@,
        tenant,
    );
    let current = entry.expires matches Some(expires) ==> holds_until(expires@, date);
    if !reaches {
        None
    } else if !entry.enabled {
        Some(Status::Disabled)
    } else if current {
        Some(Status::Applied)
    } else {
        Some(Status::Expired)
    }
}

/// `entry` applies to `tenant` on `date`.
pub open spec fn applies_to(entry: Exclusion, tenant: Seq<char>, date: Date) -> bool {
    status_of(entry, Some(tenant), date) == Some(Status::Applied)
}

/// `found` holds each entry of the first `upto` that applies, once, with its place, and
/// nothing else.
pub open spec fn all_of(
    found: Seq<Placed<'_>>,
    entries: Seq<Exclusion>,
    upto: int,
    tenant: Seq<char>,
    date: Date,
) -> bool {
    &&& forall|k: int|
        0 <= k < found.len() ==> (#[trigger] found[k]).0 < upto && *found[k].1
            == entries[found[k].0 as int] && applies_to(entries[found[k].0 as int], tenant, date)
    &&& forall|i: int|
        0 <= i < upto && applies_to(#[trigger] entries[i], tenant, date) ==> holds_place(found, i)
    &&& forall|j: int, k: int|
        0 <= j < k < found.len() ==> (#[trigger] found[j]).0 != (#[trigger] found[k]).0
}

/// The entry at place `i` of the list is in `found`.
pub open spec fn holds_place(found: Seq<Placed<'_>>, i: int) -> bool {
    exists|k: int| 0 <= k < found.len() && (#[trigger] found[k]).0 == i
}

/// What [`chosen`] gives: the entries that apply, each once, by name.
pub open spec fn is_chosen(
    found: Seq<Placed<'_>>,
    entries: Seq<Exclusion>,
    tenant: Seq<char>,
    date: Date,
) -> bool {
    &&& all_of(found, entries, entries.len() as int, tenant, date)
    &&& forall|i: int, j: int|
        0 <= i < j < found.len() ==> lex(
            (#[trigger] found[i]).1.name@,
            (#[trigger] found[j]).1.name@,
        ) != Ordering::Greater
}

/// Entry `n` has the name of one before it.
pub open spec fn repeats(chosen: Seq<Placed<'_>>, n: int) -> bool {
    0 <= n < chosen.len() && exists|i: int|
        0 <= i < n && (#[trigger] chosen[i]).1.name@ == chosen[n].1.name@
}

proof fn lemma_one_more(
    before: Seq<Placed<'_>>,
    after: Seq<Placed<'_>>,
    entries: Seq<Exclusion>,
    at: int,
    tenant: Seq<char>,
    date: Date,
)
    requires
        0 <= at < entries.len() <= usize::MAX,
        all_of(before, entries, at, tenant, date),
        if applies_to(entries[at], tenant, date) {
            after.len() == before.len() + 1 && after.drop_last() == before && after.last().0 == at
                && *after.last().1 == entries[at]
        } else {
            after == before
        },
    ensures
        all_of(after, entries, at + 1, tenant, date),
{
    assert forall|k: int| 0 <= k < after.len() implies (#[trigger] after[k]).0 < at + 1
        && *after[k].1 == entries[after[k].0 as int] && applies_to(
        entries[after[k].0 as int],
        tenant,
        date,
    ) by {
        if k < before.len() {
            assert(after[k] == before[k]);
        }
    }
    assert forall|i: int|
        0 <= i < at + 1 && applies_to(#[trigger] entries[i], tenant, date) implies holds_place(
        after,
        i,
    ) by {
        if i < at {
            let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k]).0 == i;
            assert(after[k] == before[k]);
        } else {
            assert(after[after.len() - 1].0 == i);
        }
    }
    assert forall|j: int, k: int| 0 <= j < k < after.len() implies (#[trigger] after[j]).0 != (
    #[trigger] after[k]).0 by {
        assert(after[j] == before[j]);
        if k < before.len() {
            assert(after[k] == before[k]);
        }
    }
}

/// Another order of the same entries holds the same ones, each once.
proof fn lemma_reordered(
    before: Seq<Placed<'_>>,
    after: Seq<Placed<'_>>,
    entries: Seq<Exclusion>,
    tenant: Seq<char>,
    date: Date,
)
    requires
        all_of(before, entries, entries.len() as int, tenant, date),
        before.to_multiset() == after.to_multiset(),
    ensures
        all_of(after, entries, entries.len() as int, tenant, date),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert forall|p: Placed<'_>| before.contains(p) == after.contains(p) by {
        assert(before.contains(p) <==> before.to_multiset().count(p) > 0);
        assert(after.contains(p) <==> after.to_multiset().count(p) > 0);
    }
    assert(before.no_duplicates());
    before.lemma_multiset_has_no_duplicates();
    after.lemma_multiset_has_no_duplicates_conv();
    assert forall|k: int| 0 <= k < after.len() implies (#[trigger] after[k]).0 < entries.len()
        && *after[k].1 == entries[after[k].0 as int] && applies_to(
        entries[after[k].0 as int],
        tenant,
        date,
    ) by {
        assert(before.contains(after[k]));
    }
    assert forall|i: int|
        0 <= i < entries.len() && applies_to(#[trigger] entries[i], tenant, date) implies
        holds_place(after, i) by {
        let k = choose|k: int| 0 <= k < before.len() && (#[trigger] before[k]).0 == i;
        assert(after.contains(before[k]));
        let m = choose|m: int| 0 <= m < after.len() && after[m] == before[k];
        assert(after[m].0 == i);
    }
    assert forall|j: int, k: int| 0 <= j < k < after.len() implies (#[trigger] after[j]).0 != (
    #[trigger] after[k]).0 by {
        assert(before.contains(after[j]) && before.contains(after[k]));
        if after[j].0 == after[k].0 {
            assert(*after[j].1 == *after[k].1);
            assert(after[j] == after[k]);
        }
    }
}

/// The order by name is total, which a sort needs.
proof fn lemma_by_name_total(s: Seq<Placed<'_>>)
    ensures
        vstd::std_specs::slice::cmp_fn_total_on(by_name, s),
{
    assert forall|a: Seq<char>, b: Seq<char>, c: Seq<char>|
        #![trigger lex(a, b), lex(b, c)]
        lex(a, b) == turned(lex(b, a)) && (lex(a, b) != Ordering::Greater && lex(b, c)
            != Ordering::Greater ==> lex(a, c) != Ordering::Greater && (lex(a, b) == Ordering::Less
            || lex(b, c) == Ordering::Less ==> lex(a, c) == Ordering::Less)) by {
        lemma_lex(a, b, c);
        lemma_lex(b, c, a);
        lemma_lex(b, a, c);
    }
    assert forall|a: Seq<char>, b: Seq<char>| #[trigger]
        lex(a, b) == turned(lex(b, a)) by {
        lemma_lex(a, b, a);
    }
}

/// The other way round.
pub open spec fn turned(o: Ordering) -> Ordering {
    match o {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

} // verus!
