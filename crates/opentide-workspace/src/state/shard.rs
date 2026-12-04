//! One rule's deployment state shard (UC-4.6, #979): the model a writer
//! changes and a reader checks, read through the [`FileSystem`].
//!
//! A shard is `.opentide/states/deployment/<uuid>.json`, each `(platform,
//! tenant)` bound to the id the platform gave the rule. The text is UTF-8
//! JSON with sorted keys, a two-space indent and one trailing newline
//! ([`Shard::render`]); root keys this version does not know are kept as
//! written.

use std::fmt;
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_schema::platforms::IdShape;
use vstd::prelude::*;

use super::{SCHEMA_ID, id_kind, stores_ids};
use crate::fs::FileSystem;

/// The root keys a shard's model reads; any other is kept as written.
const ROOT_KEYS: [&str; 3] = ["object_uuid", "platforms", "schema"];

// The shard's bindings as an association list over chars, and the proved
// operations on it (#2628): `Shard::get`, `set` and `remove` run through them.
verus! {

/// A tenant bound to the id its platform gave the rule, as chars.
pub struct Binding {
    /// The tenant, without surrounding white space.
    pub tenant: Vec<char>,
    /// The id as stored.
    pub id: Vec<char>,
}

/// A platform and its tenants, in the order the shard lists them.
pub struct PlatformBindings {
    /// The platform.
    pub platform: Vec<char>,
    /// Its tenants.
    pub tenants: Vec<Binding>,
}

impl Binding {
    /// The tenant and the id.
    pub open spec fn view(self) -> (Seq<char>, Seq<char>) {
        (self.tenant@, self.id@)
    }
}

impl PlatformBindings {
    /// The platform and its tenants' (tenant, id) pairs.
    pub open spec fn view(self) -> (Seq<char>, Seq<(Seq<char>, Seq<char>)>) {
        (self.platform@, self.tenants@.map_values(|b: Binding| b@))
    }
}

/// A platform's tenants and their ids.
pub type Tenants = Seq<(Seq<char>, Seq<char>)>;

/// A shard's bindings: each platform with its tenants and their ids.
pub type Model = Seq<(Seq<char>, Tenants)>;

/// The model of a list of platform bindings.
pub open spec fn model(list: Seq<PlatformBindings>) -> Model {
    list.map_values(|p: PlatformBindings| p@)
}

/// The id of `tenant` in `ts`.
pub open spec fn tenant_id(ts: Tenants, tenant: Seq<char>) -> Option<Seq<char>>
    decreases ts.len(),
{
    if ts.len() == 0 {
        None
    } else if ts[0].0 == tenant {
        Some(ts[0].1)
    } else {
        tenant_id(ts.skip(1), tenant)
    }
}

/// The id the shard stores for `tenant` of `platform` (`Shard::get`).
pub open spec fn stored(m: Model, platform: Seq<char>, tenant: Seq<char>) -> Option<Seq<char>>
    decreases m.len(),
{
    if m.len() == 0 {
        None
    } else if m[0].0 == platform {
        tenant_id(m[0].1, tenant)
    } else {
        stored(m.skip(1), platform, tenant)
    }
}

/// The shard lists `platform`.
pub open spec fn lists(m: Model, platform: Seq<char>) -> bool
    decreases m.len(),
{
    if m.len() == 0 {
        false
    } else {
        m[0].0 == platform || lists(m.skip(1), platform)
    }
}

/// The shard lists `platform` and `tenant` has no id in it.
pub open spec fn unique(m: Model) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < m.len() ==> (#[trigger] m[i]).0 != (#[trigger] m[j]).0
    &&& forall|i: int, a: int, b: int|
        0 <= i < m.len() && 0 <= a < b < (#[trigger] m[i]).1.len() ==> (#[trigger] m[i].1[a]).0
            != (#[trigger] m[i].1[b]).0
}

/// Every platform the shard lists has a tenant.
pub open spec fn none_empty(m: Model) -> bool {
    forall|i: int| 0 <= i < m.len() ==> (#[trigger] m[i]).1.len() > 0
}

// ---- Lemmas about the lookups. ----

/// A lookup skips the entries before the first with the key.
proof fn lemma_tenant_id_skip(ts: Tenants, tenant: Seq<char>, k: int)
    requires
        0 <= k <= ts.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] ts[j]).0 != tenant,
    ensures
        tenant_id(ts, tenant) == tenant_id(ts.skip(k), tenant),
    decreases k,
{
    if k > 0 {
        assert(ts[0].0 != tenant);
        let rest = ts.skip(1);
        assert(tenant_id(ts, tenant) == tenant_id(rest, tenant));
        assert forall|j: int| 0 <= j < k - 1 implies (#[trigger] rest[j]).0 != tenant by {
            assert(rest[j] == ts[j + 1]);
        }
        lemma_tenant_id_skip(rest, tenant, k - 1);
        assert(rest.skip(k - 1) =~= ts.skip(k));
    } else {
        assert(ts.skip(0) =~= ts);
    }
}

/// A lookup skips the platforms before the first with the key.
proof fn lemma_stored_skip(m: Model, platform: Seq<char>, tenant: Seq<char>, k: int)
    requires
        0 <= k <= m.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] m[j]).0 != platform,
    ensures
        stored(m, platform, tenant) == stored(m.skip(k), platform, tenant),
        lists(m, platform) == lists(m.skip(k), platform),
    decreases k,
{
    if k > 0 {
        assert(m[0].0 != platform);
        let rest = m.skip(1);
        assert(stored(m, platform, tenant) == stored(rest, platform, tenant));
        assert(lists(m, platform) == lists(rest, platform));
        assert forall|j: int| 0 <= j < k - 1 implies (#[trigger] rest[j]).0 != platform by {
            assert(rest[j] == m[j + 1]);
        }
        lemma_stored_skip(rest, platform, tenant, k - 1);
        assert(rest.skip(k - 1) =~= m.skip(k));
    } else {
        assert(m.skip(0) =~= m);
    }
}

/// Replacing the id of the first tenant called `tenant`, at `j`, changes
/// that lookup and no other.
proof fn lemma_tenant_id_update(ts: Tenants, tenant: Seq<char>, j: int, id: Seq<char>, other: Seq<char>)
    requires
        0 <= j < ts.len(),
        ts[j].0 == tenant,
        forall|k: int| 0 <= k < j ==> (#[trigger] ts[k]).0 != tenant,
    ensures
        tenant_id(ts.update(j, (tenant, id)), other) == if other == tenant {
            Some(id)
        } else {
            tenant_id(ts, other)
        },
    decreases j,
{
    let new = ts.update(j, (tenant, id));
    if j == 0 {
        assert(new[0] == (tenant, id));
        assert(new.skip(1) =~= ts.skip(1));
    } else {
        assert(new[0] == ts[0]);
        assert(ts[0].0 != tenant);
        let rest = ts.skip(1);
        assert(new.skip(1) =~= rest.update(j - 1, (tenant, id)));
        assert forall|k: int| 0 <= k < j - 1 implies (#[trigger] rest[k]).0 != tenant by {
            assert(rest[k] == ts[k + 1]);
        }
        assert(rest[j - 1] == ts[j]);
        lemma_tenant_id_update(rest, tenant, j - 1, id, other);
    }
}

/// A tenant no entry names, pushed, is found by its own name and changes no
/// other lookup.
proof fn lemma_tenant_id_push(ts: Tenants, tenant: Seq<char>, id: Seq<char>, other: Seq<char>)
    requires
        forall|k: int| 0 <= k < ts.len() ==> (#[trigger] ts[k]).0 != tenant,
    ensures
        tenant_id(ts.push((tenant, id)), other) == if other == tenant {
            Some(id)
        } else {
            tenant_id(ts, other)
        },
    decreases ts.len(),
{
    let new = ts.push((tenant, id));
    if ts.len() == 0 {
        assert(new[0] == (tenant, id));
        assert(new.skip(1) =~= Seq::<(Seq<char>, Seq<char>)>::empty());
        assert(tenant_id(new, other) == if new[0].0 == other {
            Some(new[0].1)
        } else {
            tenant_id(new.skip(1), other)
        });
        assert(tenant_id(Tenants::empty(), other) is None);
    } else {
        assert(new[0] == ts[0]);
        let rest = ts.skip(1);
        assert(tenant_id(new, other) == if new[0].0 == other {
            Some(new[0].1)
        } else {
            tenant_id(new.skip(1), other)
        });
        assert(tenant_id(ts, other) == if ts[0].0 == other {
            Some(ts[0].1)
        } else {
            tenant_id(rest, other)
        });
        assert(new.skip(1) =~= rest.push((tenant, id)));
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).0 != tenant by {
            assert(rest[k] == ts[k + 1]);
        }
        lemma_tenant_id_push(rest, tenant, id, other);
    }
}

/// Replacing the first platform called `platform`, at `i`, with `ts`.
proof fn lemma_stored_update(m: Model, platform: Seq<char>, i: int, ts: Tenants, p: Seq<char>, t: Seq<char>)
    requires
        0 <= i < m.len(),
        m[i].0 == platform,
        forall|k: int| 0 <= k < i ==> (#[trigger] m[k]).0 != platform,
    ensures
        stored(m.update(i, (platform, ts)), p, t) == if p == platform {
            tenant_id(ts, t)
        } else {
            stored(m, p, t)
        },
        lists(m.update(i, (platform, ts)), p) == lists(m, p),
    decreases i,
{
    let new = m.update(i, (platform, ts));
    if i == 0 {
        assert(new.skip(1) =~= m.skip(1));
    } else {
        assert(new[0] == m[0]);
        let rest = m.skip(1);
        assert(new.skip(1) =~= rest.update(i - 1, (platform, ts)));
        assert forall|k: int| 0 <= k < i - 1 implies (#[trigger] rest[k]).0 != platform by {
            assert(rest[k] == m[k + 1]);
        }
        assert(rest[i - 1] == m[i]);
        lemma_stored_update(rest, platform, i - 1, ts, p, t);
    }
}

/// A platform no entry names, pushed.
proof fn lemma_stored_push(m: Model, platform: Seq<char>, ts: Tenants, p: Seq<char>, t: Seq<char>)
    requires
        forall|k: int| 0 <= k < m.len() ==> (#[trigger] m[k]).0 != platform,
    ensures
        stored(m.push((platform, ts)), p, t) == if p == platform {
            tenant_id(ts, t)
        } else {
            stored(m, p, t)
        },
        lists(m.push((platform, ts)), p) == (lists(m, p) || p == platform),
    decreases m.len(),
{
    let new = m.push((platform, ts));
    if m.len() == 0 {
        assert(new[0] == (platform, ts));
        assert(new.skip(1) =~= Model::empty());
        assert(lists(new, p) == (new[0].0 == p || lists(new.skip(1), p)));
        assert(stored(new, p, t) == if new[0].0 == p {
            tenant_id(new[0].1, t)
        } else {
            stored(new.skip(1), p, t)
        });
        assert(stored(Model::empty(), p, t) is None);
    } else {
        assert(new[0] == m[0]);
        let rest = m.skip(1);
        assert(lists(new, p) == (new[0].0 == p || lists(new.skip(1), p)));
        assert(lists(m, p) == (m[0].0 == p || lists(rest, p)));
        assert(stored(new, p, t) == if new[0].0 == p {
            tenant_id(new[0].1, t)
        } else {
            stored(new.skip(1), p, t)
        });
        assert(stored(m, p, t) == if m[0].0 == p {
            tenant_id(m[0].1, t)
        } else {
            stored(rest, p, t)
        });
        assert(new.skip(1) =~= rest.push((platform, ts)));
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).0 != platform by {
            assert(rest[k] == m[k + 1]);
        }
        lemma_stored_push(rest, platform, ts, p, t);
    }
}

// ---- The kernel. ----

/// `a` and `b` are the same chars.
fn chars_eq(a: &[char], b: &[char]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// A copy of `s`.
fn copy_chars(s: &[char]) -> (r: Vec<char>)
    ensures
        r@ == s@,
{
    let mut out: Vec<char> = Vec::with_capacity(s.len());
    out.extend_from_slice(s);
    proof {
        assert(out@ =~= s@);
    }
    out
}

/// The tenants of a platform that has just the one.
#[expect(clippy::vec_init_then_push, reason = "Verus has no `vec!` of one element")]
fn only_binding(b: Binding) -> (r: Vec<Binding>)
    ensures
        r@ == seq![b],
{
    let mut tenants: Vec<Binding> = Vec::new();
    tenants.push(b);
    tenants
}

/// The first platform called `platform`.
fn find_platform(list: &[PlatformBindings], platform: &[char]) -> (r: Option<usize>)
    ensures
        r is Some ==> r->Some_0 < list.len() && list@[r->Some_0 as int].platform@ == platform@
            && forall|j: int| 0 <= j < r->Some_0 ==> (#[trigger] list@[j]).platform@ != platform@,
        r is None ==> forall|j: int| 0 <= j < list.len() ==> (#[trigger] list@[j]).platform@ != platform@,
{
    let mut i: usize = 0;
    while i < list.len()
        invariant
            i <= list.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] list@[j]).platform@ != platform@,
        decreases list.len() - i,
    {
        if chars_eq(&list[i].platform, platform) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first tenant called `tenant`.
fn find_tenant(ts: &[Binding], tenant: &[char]) -> (r: Option<usize>)
    ensures
        r is Some ==> r->Some_0 < ts.len() && ts@[r->Some_0 as int].tenant@ == tenant@
            && forall|j: int| 0 <= j < r->Some_0 ==> (#[trigger] ts@[j]).tenant@ != tenant@,
        r is None ==> forall|j: int| 0 <= j < ts.len() ==> (#[trigger] ts@[j]).tenant@ != tenant@,
{
    let mut i: usize = 0;
    while i < ts.len()
        invariant
            i <= ts.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ts@[j]).tenant@ != tenant@,
        decreases ts.len() - i,
    {
        if chars_eq(&ts[i].tenant, tenant) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Where the shard stores the id for `tenant` of `platform` (`Shard::get`):
/// the platform's position and the tenant's, `None` when there is none.
pub fn find_binding(list: &[PlatformBindings], platform: &[char], tenant: &[char]) -> (r: Option<
    (usize, usize),
>)
    ensures
        (r is Some) == (stored(model(list@), platform@, tenant@) is Some),
        r is Some ==> r->Some_0.0 < list.len() && r->Some_0.1 < list@[r->Some_0.0 as int].tenants@.len()
            && stored(model(list@), platform@, tenant@) == Some(
            list@[r->Some_0.0 as int].tenants@[r->Some_0.1 as int].id@,
        ),
{
    let found = find_platform(list, platform);
    match found {
        None => {
            proof {
                let m = model(list@);
                assert forall|j: int| 0 <= j < m.len() implies (#[trigger] m[j]).0 != platform@ by {
                    assert(m[j] == list@[j]@);
                }
                lemma_stored_skip(m, platform@, tenant@, m.len() as int);
                assert(m.skip(m.len() as int) =~= Model::empty());
            }
            None
        },
        Some(i) => {
            let entry = &list[i];
            proof {
                let m = model(list@);
                assert forall|j: int| 0 <= j < i as int implies (#[trigger] m[j]).0 != platform@ by {
                    assert(m[j] == list@[j]@);
                }
                lemma_stored_skip(m, platform@, tenant@, i as int);
                assert(m.skip(i as int)[0] == list@[i as int]@);
            }
            match find_tenant(entry.tenants.as_slice(), tenant) {
                None => {
                    proof {
                        let ts = model(list@)[i as int].1;
                        assert(ts =~= entry.tenants@.map_values(|b: Binding| b@));
                        assert forall|k: int| 0 <= k < ts.len() implies (#[trigger] ts[k]).0
                            != tenant@ by {
                            assert(ts[k] == entry.tenants@[k]@);
                        }
                        lemma_tenant_id_skip(ts, tenant@, ts.len() as int);
                        assert(ts.skip(ts.len() as int) =~= Tenants::empty());
                    }
                    None
                },
                Some(j) => {
                    proof {
                        let ts = model(list@)[i as int].1;
                        assert(ts =~= entry.tenants@.map_values(|b: Binding| b@));
                        assert forall|k: int| 0 <= k < j as int implies (#[trigger] ts[k]).0
                            != tenant@ by {
                            assert(ts[k] == entry.tenants@[k]@);
                        }
                        lemma_tenant_id_skip(ts, tenant@, j as int);
                        assert(ts.skip(j as int)[0] == entry.tenants@[j as int]@);
                    }
                    Some((i, j))
                },
            }
        },
    }
}

/// Binds `tenant` of `platform` to `id` (`Shard::set`): the lookup of that
/// pair finds `id`, no other lookup changes, and the platform is listed.
#[expect(clippy::too_many_lines, reason = "the proof is most of the body")]
pub fn set_binding(list: &mut Vec<PlatformBindings>, platform: &[char], tenant: &[char], id: &[char])
    ensures
        stored(model(final(list)@), platform@, tenant@) == Some(id@),
        forall|p: Seq<char>, t: Seq<char>|
            !(p == platform@ && t == tenant@) ==> stored(model(final(list)@), p, t) == stored(
                model(old(list)@),
                p,
                t,
            ),
        forall|p: Seq<char>|
            lists(model(final(list)@), p) == (lists(model(old(list)@), p) || p == platform@),
{
    let ghost before = model(list@);
    match find_platform(list.as_slice(), platform) {
        None => {
            let b = Binding { tenant: copy_chars(tenant), id: copy_chars(id) };
            let tenants = only_binding(b);
            let ghost ts: Tenants = seq![(tenant@, id@)];
            let entry = PlatformBindings { platform: copy_chars(platform), tenants };
            proof {
                assert(entry.tenants@ =~= seq![b]);
                assert(entry.tenants@.map_values(|x: Binding| x@) =~= ts);
                assert(entry@ == (platform@, ts));
            }
            list.push(entry);
            proof {
                assert(model(list@) =~= before.push((platform@, ts)));
                assert forall|k: int| 0 <= k < before.len() implies (#[trigger] before[k]).0
                    != platform@ by {
                    assert(before[k] == old(list)@[k]@);
                }
                assert(tenant_id(ts, tenant@) == Some(id@)) by {
                    assert(ts[0].0 == tenant@);
                }
                assert forall|t: Seq<char>| t != tenant@ implies tenant_id(ts, t) is None by {
                    assert(ts[0].0 != t);
                    assert(tenant_id(ts, t) == tenant_id(ts.skip(1), t));
                    assert(ts.skip(1) =~= Seq::<(Seq<char>, Seq<char>)>::empty());
                    assert(tenant_id(Tenants::empty(), t) is None);
                }
                assert forall|p: Seq<char>, t: Seq<char>| !(p == platform@ && t == tenant@)
                    implies stored(model(list@), p, t) == #[trigger] stored(before, p, t) by {
                    lemma_stored_push(before, platform@, ts, p, t);
                    if p == platform@ {
                        lemma_stored_skip(before, platform@, t, before.len() as int);
                        assert(before.skip(before.len() as int) =~= Model::empty());
                        assert(stored(Model::empty(), platform@, t) is None);
                    }
                }
                lemma_stored_push(before, platform@, ts, platform@, tenant@);
                assert forall|p: Seq<char>| lists(model(list@), p) == (#[trigger] lists(before, p) || p
                    == platform@) by {
                    lemma_stored_push(before, platform@, ts, p, tenant@);
                }
            };
        },
        Some(i) => {
            let ghost old_list = list@;
            proof {
                assert forall|j: int| 0 <= j < i as int implies (#[trigger] before[j]).0
                    != platform@ by {
                    assert(before[j] == old_list[j]@);
                }
            }
            let ghost old_ts = before[i as int].1;
            let entry = &mut list[i];
            let found = find_tenant(entry.tenants.as_slice(), tenant);
            match found {
                Some(j) => {
                    let ghost pre = entry.tenants@;
                    entry.tenants[j].id = copy_chars(id);
                    proof {
                        let new_ts = entry.tenants@.map_values(|b: Binding| b@);
                        assert(old_ts =~= pre.map_values(|b: Binding| b@));
                        assert(new_ts =~= old_ts.update(j as int, (tenant@, id@)));
                        assert forall|k: int| 0 <= k < j as int implies (#[trigger] old_ts[k]).0
                            != tenant@ by {
                            assert(old_ts[k] == pre[k]@);
                        }
                        assert(old_ts[j as int].0 == tenant@);
                    };
                },
                None => {
                    let ghost pre = entry.tenants@;
                    entry.tenants.push(Binding { tenant: copy_chars(tenant), id: copy_chars(id) });
                    proof {
                        assert(old_ts =~= pre.map_values(|b: Binding| b@));
                    };
                },
            }
            proof {
                let new_entry_ts = list@[i as int]@.1;
                assert(model(list@) =~= before.update(i as int, (platform@, new_entry_ts))) by {
                    assert forall|k: int| 0 <= k < list@.len() && k != i as int implies list@[k]
                        == #[trigger] old_list[k] by {}
                }
                assert(list@[i as int].platform@ == platform@);
                assert forall|t: Seq<char>| #[trigger] tenant_id(new_entry_ts, t) == if t == tenant@ {
                    Some(id@)
                } else {
                    tenant_id(old_ts, t)
                } by {
                    if found is Some {
                        let j = found->Some_0;
                        assert(new_entry_ts =~= old_ts.update(j as int, (tenant@, id@)));
                        lemma_tenant_id_update(old_ts, tenant@, j as int, id@, t);
                    } else {
                        assert(new_entry_ts =~= old_ts.push((tenant@, id@)));
                        assert forall|k: int| 0 <= k < old_ts.len() implies (#[trigger] old_ts[k]).0
                            != tenant@ by {
                            assert(old_ts[k] == entry.tenants@[k]@);
                        }
                        lemma_tenant_id_push(old_ts, tenant@, id@, t);
                    }
                }
                lemma_stored_update(before, platform@, i as int, new_entry_ts, platform@, tenant@);
                assert forall|p: Seq<char>, t: Seq<char>| !(p == platform@ && t == tenant@)
                    implies stored(model(list@), p, t) == #[trigger] stored(before, p, t) by {
                    lemma_stored_update(before, platform@, i as int, new_entry_ts, p, t);
                    if p == platform@ {
                        lemma_stored_skip(before, platform@, t, i as int);
                    }
                }
                assert forall|p: Seq<char>| lists(model(list@), p) == (#[trigger] lists(before, p) || p
                    == platform@) by {
                    lemma_stored_update(before, platform@, i as int, new_entry_ts, p, tenant@);
                    if p == platform@ {
                        lemma_stored_skip(before, platform@, tenant@, i as int);
                    }
                }
            };
        },
    }
}


/// A platform's tenants with `tenant` removed, at `j`, when it is the first
/// and the only one by that name.
proof fn lemma_tenant_id_remove(ts: Tenants, tenant: Seq<char>, j: int, other: Seq<char>)
    requires
        0 <= j < ts.len(),
        ts[j].0 == tenant,
        forall|k: int| 0 <= k < ts.len() && k != j ==> (#[trigger] ts[k]).0 != tenant,
    ensures
        tenant_id(ts.remove(j), other) == if other == tenant {
            None
        } else {
            tenant_id(ts, other)
        },
    decreases j,
{
    let new = ts.remove(j);
    if j == 0 {
        assert(new =~= ts.skip(1));
        assert(ts[0].0 == tenant);
        assert forall|k: int| 0 <= k < new.len() implies (#[trigger] new[k]).0 != tenant by {
            assert(new[k] == ts[k + 1]);
        }
        lemma_tenant_id_skip(new, tenant, new.len() as int);
    } else {
        assert(new[0] == ts[0]);
        let rest = ts.skip(1);
        assert(new.skip(1) =~= rest.remove(j - 1));
        assert forall|k: int| 0 <= k < rest.len() && k != j - 1 implies (#[trigger] rest[k]).0
            != tenant by {
            assert(rest[k] == ts[k + 1]);
        }
        assert(rest[j - 1] == ts[j]);
        lemma_tenant_id_remove(rest, tenant, j - 1, other);
    }
}

/// Removing the first platform called `platform`, at `i`, when no other
/// platform has the name.
proof fn lemma_stored_remove(m: Model, platform: Seq<char>, i: int, p: Seq<char>, t: Seq<char>)
    requires
        0 <= i < m.len(),
        m[i].0 == platform,
        forall|k: int| 0 <= k < m.len() && k != i ==> (#[trigger] m[k]).0 != platform,
    ensures
        stored(m.remove(i), p, t) == if p == platform {
            None
        } else {
            stored(m, p, t)
        },
        lists(m.remove(i), p) == (p != platform && lists(m, p)),
    decreases i,
{
    let new = m.remove(i);
    if i == 0 {
        assert(new =~= m.skip(1));
        assert forall|k: int| 0 <= k < new.len() implies (#[trigger] new[k]).0 != platform by {
            assert(new[k] == m[k + 1]);
        }
        lemma_stored_skip(new, platform, t, new.len() as int);
    } else {
        assert(new[0] == m[0]);
        let rest = m.skip(1);
        assert(new.skip(1) =~= rest.remove(i - 1));
        assert forall|k: int| 0 <= k < rest.len() && k != i - 1 implies (#[trigger] rest[k]).0
            != platform by {
            assert(rest[k] == m[k + 1]);
        }
        assert(rest[i - 1] == m[i]);
        lemma_stored_remove(rest, platform, i - 1, p, t);
    }
}

/// Some tenant of the first platform called `platform` is not `tenant`.
pub open spec fn has_other(m: Model, platform: Seq<char>, tenant: Seq<char>) -> bool
    decreases m.len(),
{
    if m.len() == 0 {
        false
    } else if m[0].0 == platform {
        exists|j: int| 0 <= j < m[0].1.len() && (#[trigger] m[0].1[j]).0 != tenant
    } else {
        has_other(m.skip(1), platform, tenant)
    }
}

/// `has_other` skips the platforms before the first with the name.
proof fn lemma_has_other_skip(m: Model, platform: Seq<char>, tenant: Seq<char>, k: int)
    requires
        0 <= k <= m.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] m[j]).0 != platform,
    ensures
        has_other(m, platform, tenant) == has_other(m.skip(k), platform, tenant),
    decreases k,
{
    if k > 0 {
        let rest = m.skip(1);
        assert(m[0].0 != platform);
        assert(has_other(m, platform, tenant) == has_other(rest, platform, tenant));
        assert forall|j: int| 0 <= j < k - 1 implies (#[trigger] rest[j]).0 != platform by {
            assert(rest[j] == m[j + 1]);
        }
        lemma_has_other_skip(rest, platform, tenant, k - 1);
        assert(rest.skip(k - 1) =~= m.skip(k));
    } else {
        assert(m.skip(0) =~= m);
    }
}

/// Drops `tenant` of `platform` (`Shard::remove`) and returns its id; the
/// platform goes with its last tenant.
#[expect(clippy::too_many_lines, reason = "the proof is most of the body")]
pub fn remove_binding(list: &mut Vec<PlatformBindings>, platform: &[char], tenant: &[char]) -> (r: Option<
    Vec<char>,
>)
    requires
        unique(model(old(list)@)),
    ensures
        (r is Some) == (stored(model(old(list)@), platform@, tenant@) is Some),
        r is Some ==> stored(model(old(list)@), platform@, tenant@) == Some(r->Some_0@),
        stored(model(final(list)@), platform@, tenant@) is None,
        forall|p: Seq<char>, t: Seq<char>|
            !(p == platform@ && t == tenant@) ==> stored(model(final(list)@), p, t) == stored(
                model(old(list)@),
                p,
                t,
            ),
        forall|p: Seq<char>| p != platform@ ==> lists(model(final(list)@), p) == lists(
            model(old(list)@),
            p,
        ),
        lists(model(final(list)@), platform@) == has_other(
            model(old(list)@),
            platform@,
            tenant@,
        ),
{
    let ghost old_m = model(list@);
    let ghost old_list = list@;
    proof {
        assert(old_m.len() == old_list.len());
    }
    match find_platform(list.as_slice(), platform) {
        None => {
            proof {
                assert forall|k: int| 0 <= k < old_m.len() implies (#[trigger] old_m[k]).0
                    != platform@ by {
                    assert(old_m[k] == old_list[k]@);
                }
                lemma_stored_skip(old_m, platform@, tenant@, old_m.len() as int);
                lemma_has_other_skip(old_m, platform@, tenant@, old_m.len() as int);
                assert(old_m.skip(old_m.len() as int) =~= Model::empty());
                assert(stored(Model::empty(), platform@, tenant@) is None);
                assert(lists(Model::empty(), platform@) == false);
                assert(has_other(Model::empty(), platform@, tenant@) == false);
            }
            None
        },
        Some(i) => {
            proof {
                assert forall|k: int| 0 <= k < i as int implies (#[trigger] old_m[k]).0
                    != platform@ by {
                    assert(old_m[k] == old_list[k]@);
                }
                assert(old_m[i as int].0 == platform@);
                // Platforms are listed once: no other has the name.
                assert forall|k: int| 0 <= k < old_m.len() && k != i as int implies (
                #[trigger] old_m[k]).0 != platform@ by {
                    if k < i as int {
                    } else {
                        assert(old_m[i as int].0 != old_m[k].0);
                    }
                }
            }
            let ghost old_ts = old_m[i as int].1;
            let entry = &mut list[i];
            let ghost pre = entry.tenants@;
            let found = find_tenant(entry.tenants.as_slice(), tenant);
            let removed: Option<Vec<char>> = match found {
                Some(j) => {
                    let gone = entry.tenants.remove(j);
                    proof {
                        assert(gone == pre[j as int]);
                    }
                    Some(gone.id)
                },
                None => None,
            };
            let emptied = entry.tenants.is_empty();
            let ghost new_ts = entry.tenants@.map_values(|b: Binding| b@);
            let ghost m1 = old_m.update(i as int, (platform@, new_ts));
            proof {
                assert(old_ts =~= pre.map_values(|b: Binding| b@));
                assert(model(list@) =~= m1) by {
                    assert forall|k: int| 0 <= k < list@.len() && k != i as int implies list@[k]
                        == #[trigger] old_list[k] by {}
                }
                if found is Some {
                    let j = found->Some_0 as int;
                    assert(new_ts =~= old_ts.remove(j));
                    assert forall|k: int| 0 <= k < j implies (#[trigger] old_ts[k]).0 != tenant@ by {
                        assert(old_ts[k] == pre[k]@);
                    }
                    assert(old_ts[j] == pre[j]@);
                    assert(removed->Some_0@ == old_ts[j].1);
                } else {
                    assert(new_ts =~= old_ts);
                    assert forall|k: int| 0 <= k < old_ts.len() implies (#[trigger] old_ts[k]).0
                        != tenant@ by {
                        assert(old_ts[k] == pre[k]@);
                    }
                }
                assert forall|a: int, b: int|
                    0 <= a < b < old_ts.len() implies (#[trigger] old_ts[a]).0
                    != (#[trigger] old_ts[b]).0 by {
                    assert(old_m[i as int].1[a] == old_ts[a]);
                }
                lemma_remove_tenant(old_ts, tenant@, found, new_ts);
                // What the platform had for each tenant, as the shard stores it.
                assert forall|t: Seq<char>| stored(old_m, platform@, t) == #[trigger] tenant_id(old_ts, t) by {
                    lemma_stored_skip(old_m, platform@, t, i as int);
                    assert(old_m.skip(i as int)[0] == old_m[i as int]);
                    assert(stored(old_m.skip(i as int), platform@, t) == tenant_id(old_ts, t));
                }
                lemma_stored_skip(old_m, platform@, tenant@, i as int);
                lemma_has_other_skip(old_m, platform@, tenant@, i as int);
                assert(old_m.skip(i as int)[0] == old_m[i as int]);
                assert(has_other(old_m.skip(i as int), platform@, tenant@) == (exists|k: int|
                    0 <= k < old_ts.len() && (#[trigger] old_ts[k]).0 != tenant@));
                assert(lists(old_m, platform@) == lists(old_m.skip(i as int), platform@));
                assert(lists(old_m.skip(i as int), platform@));
                assert forall|p: Seq<char>, t: Seq<char>| #[trigger] stored(m1, p, t) == if p == platform@ {
                    tenant_id(new_ts, t)
                } else {
                    stored(old_m, p, t)
                } by {
                    lemma_stored_update(old_m, platform@, i as int, new_ts, p, t);
                }
                assert forall|p: Seq<char>| lists(m1, p) == lists(old_m, p) by {
                    lemma_stored_update(old_m, platform@, i as int, new_ts, p, tenant@);
                }
                assert(emptied == (new_ts.len() == 0));
            }
            if emptied {
                list.remove(i);
                proof {
                    assert(m1[i as int].0 == platform@);
                    assert forall|k: int| 0 <= k < m1.len() && k != i as int implies (
                    #[trigger] m1[k]).0 != platform@ by {
                        assert(m1[k] == old_m[k]);
                    }
                    assert(model(list@) =~= m1.remove(i as int));
                    assert forall|p: Seq<char>, t: Seq<char>|
                        #[trigger] stored(model(list@), p, t) == if p == platform@ {
                        None
                    } else {
                        stored(m1, p, t)
                    } by {
                        lemma_stored_remove(m1, platform@, i as int, p, t);
                    }
                    assert forall|p: Seq<char>| #[trigger] lists(model(list@), p) == (p != platform@ && lists(
                        m1,
                        p,
                    )) by {
                        lemma_stored_remove(m1, platform@, i as int, p, tenant@);
                    }
                };
            }
            proof {
                let fin = model(list@);
                // The platform's tenants answer as they did, bar the one dropped.
                assert forall|p: Seq<char>, t: Seq<char>| !(p == platform@ && t == tenant@)
                    implies stored(fin, p, t) == stored(old_m, p, t) by {
                    if p == platform@ {
                        assert(stored(m1, p, t) == tenant_id(new_ts, t));
                        assert(tenant_id(new_ts, t) == tenant_id(old_ts, t));
                        assert(stored(old_m, platform@, t) == tenant_id(old_ts, t));
                    }
                }
                assert(stored(old_m, platform@, tenant@) == tenant_id(old_ts, tenant@));
                assert(stored(fin, platform@, tenant@) is None);
                assert forall|p: Seq<char>| p != platform@ implies lists(fin, p) == lists(
                    old_m,
                    p,
                ) by {}
                assert(lists(fin, platform@) == has_other(old_m, platform@, tenant@));
            }
            removed
        },
    }
}

/// What dropping `tenant` from a platform's tenants does: the first tenant by
/// that name goes (`found`, at `j`), and every other lookup answers as it did;
/// the platform keeps a tenant exactly when one was not `tenant`.
proof fn lemma_remove_tenant(ts: Tenants, tenant: Seq<char>, found: Option<usize>, new_ts: Tenants)
    requires
        forall|a: int, b: int| 0 <= a < b < ts.len() ==> (#[trigger] ts[a]).0 != (#[trigger] ts[b]).0,
        found is Some ==> found->Some_0 < ts.len() && ts[found->Some_0 as int].0 == tenant
            && (forall|k: int| 0 <= k < found->Some_0 ==> (#[trigger] ts[k]).0 != tenant)
            && new_ts == ts.remove(found->Some_0 as int),
        found is None ==> (forall|k: int| 0 <= k < ts.len() ==> (#[trigger] ts[k]).0 != tenant),
        found is None ==> new_ts == ts,
    ensures
        forall|t: Seq<char>| #[trigger] tenant_id(new_ts, t) == if t == tenant {
            None
        } else {
            tenant_id(ts, t)
        },
        (new_ts.len() > 0) == (exists|k: int| 0 <= k < ts.len() && (#[trigger] ts[k]).0 != tenant),
        found is Some ==> tenant_id(ts, tenant) == Some(ts[found->Some_0 as int].1),
        found is None ==> tenant_id(ts, tenant) is None,
{
    if found is Some {
        let j = found->Some_0 as int;
        lemma_tenant_id_skip(ts, tenant, j);
        assert(ts.skip(j)[0] == ts[j]);
        assert(tenant_id(ts.skip(j), tenant) == Some(ts[j].1));
        assert forall|k: int| 0 <= k < ts.len() && k != j implies (#[trigger] ts[k]).0
            != tenant by {
            if k < j {
            } else {
                assert(ts[j].0 != ts[k].0);
            }
        }
        assert forall|t: Seq<char>| #[trigger] tenant_id(new_ts, t) == if t == tenant {
            None
        } else {
            tenant_id(ts, t)
        } by {
            lemma_tenant_id_remove(ts, tenant, j, t);
        }
        assert(new_ts.len() == ts.len() - 1);
        if new_ts.len() > 0 {
            let k = if j == 0 { 1 } else { 0 };
            assert(0 <= k < ts.len() && k != j);
            assert(ts[k].0 != tenant);
        }
    } else {
        assert forall|t: Seq<char>| #[trigger] tenant_id(new_ts, t) == if t == tenant {
            None
        } else {
            tenant_id(ts, t)
        } by {
            if t == tenant {
                lemma_tenant_id_skip(ts, tenant, ts.len() as int);
                assert(ts.skip(ts.len() as int) =~= Tenants::empty());
                assert(tenant_id(Tenants::empty(), tenant) is None);
            }
        }
        if ts.len() > 0 {
            assert(ts[0].0 != tenant);
        }
    }
}

/// What `load` keeps of the platforms `render` wrote: `read_platforms` drops
/// a platform without a tenant and keeps the order of the others.
pub open spec fn read_back(m: Model) -> Model
    decreases m.len(),
{
    if m.len() == 0 {
        m
    } else {
        let rest = read_back(m.skip(1));
        if m[0].1.len() > 0 {
            seq![m[0]] + rest
        } else {
            rest
        }
    }
}

/// `load` after `render` gives back the bindings of a shard none of whose
/// platforms is empty (`set` never leaves one, `remove` drops it): the same
/// platforms, tenants and ids, in the same order. Over the model: the JSON
/// text between them is `serde_json`'s (docs/internal/proofs.md).
pub proof fn lemma_load_after_render(m: Model)
    requires
        none_empty(m),
    ensures
        read_back(m) == m,
    decreases m.len(),
{
    if m.len() > 0 {
        let rest = m.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).1.len() > 0 by {
            assert(rest[i] == m[i + 1]);
        }
        lemma_load_after_render(rest);
        assert(m[0].1.len() > 0);
        assert(seq![m[0]] + rest =~= m);
    }
}

/// `.json`.
pub open spec fn json_suffix() -> Seq<char> {
    seq!['.', 'j', 's', 'o', 'n']
}

/// A shard's file name: its rule's canonical UUID and `.json`
/// (`Shard::load`).
pub fn shard_file_name(canonical: &[char]) -> (r: Vec<char>)
    ensures
        r@ == canonical@ + json_suffix(),
{
    let mut name: Vec<char> = copy_chars(canonical);
    name.push('.');
    name.push('j');
    name.push('s');
    name.push('o');
    name.push('n');
    proof {
        assert(name@ =~= canonical@ + json_suffix());
    }
    name
}

/// The length of the stem of `name`, when it ends with `.json`
/// (`shard_stem`).
pub fn json_stem_len(name: &[char]) -> (r: Option<usize>)
    ensures
        (r is Some) == (name@.len() >= 5 && name@.skip(name@.len() - 5) == json_suffix()),
        r is Some ==> r->Some_0 + 5 == name.len(),
{
    if name.len() < 5 {
        return None;
    }
    let at = name.len() - 5;
    if name[at] == '.' && name[at + 1] == 'j' && name[at + 2] == 's' && name[at + 3] == 'o'
        && name[at + 4] == 'n'
    {
        proof {
            assert(name@.skip(at as int) =~= json_suffix());
        }
        Some(at)
    } else {
        proof {
            if name@.skip(at as int) == json_suffix() {
                assert(name@.skip(at as int)[0] == '.');
            }
        }
        None
    }
}

/// The file named after a canonical UUID is read as that UUID's: dropping
/// `.json` from the name gives the UUID back, whatever it is.
pub proof fn lemma_shard_file_name_round_trips(canonical: Seq<char>)
    ensures
        ({
            let name = canonical + json_suffix();
            &&& name.len() >= 5
            &&& name.skip(name.len() - 5) == json_suffix()
            &&& name.take(name.len() - 5) == canonical
        }),
{
    assert(json_suffix().len() == 5);
    lemma_concat_split(canonical, json_suffix());
}

/// What follows `a` in `a + b` is `b`, and what precedes `b` is `a`.
proof fn lemma_concat_split(a: Seq<char>, b: Seq<char>)
    ensures
        (a + b).skip(a.len() as int) =~= b,
        (a + b).take(a.len() as int) =~= a,
{
}

} // verus!

/// `text` as chars.
fn chars_of(text: &str) -> Vec<char> {
    text.chars().collect()
}

/// `chars` as text.
fn text_of(chars: &[char]) -> String {
    chars.iter().collect()
}

/// The platforms and tenants of a shard as bindings, in their order.
fn to_bindings(platforms: &IndexMap<String, IndexMap<String, String>>) -> Vec<PlatformBindings> {
    platforms
        .iter()
        .map(|(platform, tenants)| PlatformBindings {
            platform: chars_of(platform),
            tenants: tenants
                .iter()
                .map(|(tenant, id)| Binding {
                    tenant: chars_of(tenant),
                    id: chars_of(id),
                })
                .collect(),
        })
        .collect()
}

/// Bindings as the platforms and tenants of a shard, in their order.
fn from_bindings(list: &[PlatformBindings]) -> IndexMap<String, IndexMap<String, String>> {
    list.iter()
        .map(|entry| {
            (
                text_of(&entry.platform),
                entry
                    .tenants
                    .iter()
                    .map(|binding| (text_of(&binding.tenant), text_of(&binding.id)))
                    .collect(),
            )
        })
        .collect()
}

/// A shard, or the rule it belongs to, that cannot be used:
/// `code` names the failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateError {
    /// `deployment_state_shape`, `deployment_state_uuid_mismatch`, ...
    pub code: &'static str,
    /// What is wrong.
    pub message: String,
}

impl StateError {
    /// An error of *code* with *message*.
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    fn shape(path: &Path, detail: &str) -> Self {
        Self::new(
            "deployment_state_shape",
            format!("{} {detail}", path.display()),
        )
    }
}

impl fmt::Display for StateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// `.opentide/states/deployment/` of *workspace*.
pub fn state_dir(workspace: &Path) -> PathBuf {
    workspace
        .join(".opentide")
        .join("states")
        .join("deployment")
}

/// *value* with surrounding white space ignored, in lowercase canonical
/// form; `None` when it is not a UUID ([`opentide_core::ids::canonical`]).
pub fn canonical(value: &str) -> Option<String> {
    opentide_core::ids::canonical(value)
}

/// *value*'s canonical form, or `deployment_state_shape` (`canonical_uuid`).
///
/// # Errors
///
/// *value* is not a UUID.
pub fn canonical_uuid(value: &str) -> Result<String, StateError> {
    canonical(value).ok_or_else(|| {
        StateError::new(
            "deployment_state_shape",
            format!("{value:?} is not a UUID, so it cannot name a deployment state shard"),
        )
    })
}

/// The tenant `name`, without surrounding whitespace (`tenant_key`).
pub fn tenant_key(name: &str) -> &str {
    name.trim()
}

/// An id a platform gave a rule: Graph, SentinelOne and Sysdig answer
/// numbers, CrowdStrike strings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExternalId {
    /// A number.
    Int(i64),
    /// A string.
    Text(String),
}

impl ExternalId {
    /// The id as a message shows it: a number as is, a string quoted.
    pub fn shown(&self) -> String {
        match self {
            Self::Int(number) => number.to_string(),
            Self::Text(text) => format!("{text:?}"),
        }
    }
}

/// *value* as the shard stores it, or `external_id_shape`
/// (`normalise_external_id`).
///
/// # Errors
///
/// *value* is not in *platform*'s shape.
pub fn normalise_external_id(platform: &str, value: &ExternalId) -> Result<String, StateError> {
    let kind = id_kind(platform);
    match value {
        ExternalId::Int(number) => {
            if let Some(pattern) = kind.refuses_number() {
                return Err(StateError::new(
                    "external_id_shape",
                    format!(
                        "{platform} external id {number} is a number, not {}",
                        pattern.shape
                    ),
                ));
            }
            if *number < 0 {
                return Err(StateError::new(
                    "external_id_shape",
                    format!("{platform} external id {number} is negative"),
                ));
            }
            Ok(number.to_string())
        }
        ExternalId::Text(text) if text.trim().is_empty() => Err(StateError::new(
            "external_id_shape",
            format!("{platform} external id is empty"),
        )),
        ExternalId::Text(text) => match kind.shape_problem(text) {
            Some(IdShape::CanonicalDecimal) => Err(StateError::new(
                "external_id_shape",
                format!(
                    "{platform} external id {text:?} is not a canonical decimal integer (no sign, \
                     no leading zeroes)"
                ),
            )),
            Some(IdShape::Pattern(pattern)) => Err(StateError::new(
                "external_id_shape",
                format!("{platform} external id {text:?} is not {}", pattern.shape),
            )),
            None => Ok(text.clone()),
        },
    }
}

/// The UUID a shard file is named after, which must be a lowercase canonical
/// one, and `expected` when that is given.
fn shard_stem(path: &Path, expected: Option<&str>) -> Result<String, StateError> {
    let name = path
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default();
    let name_chars = chars_of(&name);
    let stem = json_stem_len(&name_chars).map(|len| text_of(&name_chars[..len]));
    let Some(stem) = stem.filter(|stem| canonical(stem).as_deref() == Some(stem.as_str())) else {
        return Err(StateError::new(
            "deployment_state_uuid_mismatch",
            format!(
                "{} is not named <uuid>.json with a lowercase canonical uuid",
                path.display()
            ),
        ));
    };
    if let Some(expected) = expected
        && stem != expected
    {
        return Err(StateError::new(
            "deployment_state_uuid_mismatch",
            format!("{} is not the shard of rule {expected}", path.display()),
        ));
    }
    Ok(stem)
}

/// The platforms of a shard's `platforms` object (`raw`, read from `text`),
/// in the order the file writes them.
fn read_platforms(
    path: &Path,
    text: &str,
    raw: &serde_json::Map<String, serde_json::Value>,
) -> Result<IndexMap<String, IndexMap<String, String>>, StateError> {
    // The file's order is kept.
    let ordered: IndexMap<String, IndexMap<String, serde_json::Value>> =
        ordered_platforms(text).unwrap_or_default();
    let mut platforms: IndexMap<String, IndexMap<String, String>> = IndexMap::new();
    for platform in ordered_keys(&ordered, raw) {
        let Some(tenants) = raw.get(&platform) else {
            continue;
        };
        if !stores_ids(&platform) {
            return Err(StateError::new(
                "deployment_state_platform",
                format!(
                    "{} names platform {platform:?}; only {} store external ids",
                    path.display(),
                    super::state_platforms().join(", ")
                ),
            ));
        }
        let serde_json::Value::Object(tenants) = tenants else {
            return Err(StateError::shape(
                path,
                &format!("platforms.{platform} is not an object"),
            ));
        };
        let entries = read_tenants(path, &platform, tenants, ordered.get(&platform))?;
        if !entries.is_empty() {
            platforms.insert(platform, entries);
        }
    }
    Ok(platforms)
}

/// One platform's tenants and their external ids, in the order the file
/// writes them (`order`, when the file's own order could be read).
fn read_tenants(
    path: &Path,
    platform: &str,
    tenants: &serde_json::Map<String, serde_json::Value>,
    order: Option<&IndexMap<String, serde_json::Value>>,
) -> Result<IndexMap<String, String>, StateError> {
    let order = order.map(|tenants| tenants.keys().cloned().collect::<Vec<String>>());
    let names: Vec<String> = order.unwrap_or_else(|| tenants.keys().cloned().collect());
    let mut entries: IndexMap<String, String> = IndexMap::new();
    for tenant in names {
        let Some(value) = tenants.get(&tenant) else {
            continue;
        };
        let serde_json::Value::String(external_id) = value else {
            return Err(StateError::shape(
                path,
                &format!(
                    "platforms.{platform}.{tenant} is {}, not a string",
                    json_kind(value)
                ),
            ));
        };
        if tenant.trim().is_empty() {
            return Err(StateError::shape(
                path,
                &format!("platforms.{platform} has an empty tenant name"),
            ));
        }
        if tenant != tenant.trim() {
            return Err(StateError::shape(
                path,
                &format!(
                    "platforms.{platform} tenant {tenant:?} has surrounding whitespace; \
                     the key must be the tenant name exactly ({:?})",
                    tenant.trim()
                ),
            ));
        }
        if let Err(error) = normalise_external_id(platform, &ExternalId::Text(external_id.clone()))
        {
            return Err(StateError::shape(
                path,
                &format!("platforms.{platform}.{tenant}: {}", error.message),
            ));
        }
        entries.insert(tenant, external_id.clone());
    }
    Ok(entries)
}

/// What a JSON value is, as a message names it: `null`, `a boolean`,
/// `a number`, `a string`, `an array`, `an object`.
fn json_kind(value: &serde_json::Value) -> &'static str {
    match value {
        serde_json::Value::Null => "null",
        serde_json::Value::Bool(_) => "a boolean",
        serde_json::Value::Number(_) => "a number",
        serde_json::Value::String(_) => "a string",
        serde_json::Value::Array(_) => "an array",
        serde_json::Value::Object(_) => "an object",
    }
}

/// One rule's shard. A rule with no stored id has no
/// platforms.
#[derive(Clone, Debug, PartialEq)]
pub struct Shard {
    /// The file.
    pub path: PathBuf,
    /// The rule's canonical UUID.
    pub object_uuid: String,
    /// Each platform's tenants and their ids.
    pub platforms: IndexMap<String, IndexMap<String, String>>,
    /// Root keys this version does not read, kept as written.
    pub extra: serde_json::Map<String, serde_json::Value>,
    /// Whether the file exists.
    pub exists: bool,
}

/// The file names directly in *dir* that look like shards (`*.json`, any
/// case).
fn shard_entries(fs: &dyn FileSystem, dir: &Path) -> Vec<String> {
    let Ok(entries) = fs.read_dir(dir) else {
        return Vec::new();
    };
    entries
        .into_iter()
        .filter_map(|entry| entry.file_name.into_string().ok())
        .filter(|name| name.to_lowercase().ends_with(".json"))
        .collect()
}

/// The objects whose shard records an id for *platform* and *tenant*, by
/// their canonical uuid. A shard that does not read is left out: the rules a
/// run deploys report it when they are planned.
pub fn recorded(
    fs: &dyn FileSystem,
    workspace: &Path,
    platform: &str,
    tenant: &str,
) -> Vec<String> {
    let dir = state_dir(workspace);
    shard_entries(fs, &dir)
        .into_iter()
        .filter_map(|name| {
            let uuid = canonical(json_stem(&name))?;
            let shard = Shard::from_file(fs, &dir.join(&name), None).ok()?;
            shard.get(platform, tenant).is_some().then_some(uuid)
        })
        .collect()
}

/// The canonical uuid of every shard in the workspace's deployment state,
/// sorted: the rules deploy has recorded an id for (#1713). A file whose
/// name is no UUID is left out.
pub fn recorded_uuids(fs: &dyn FileSystem, workspace: &Path) -> Vec<String> {
    let mut uuids: Vec<String> = shard_entries(fs, &state_dir(workspace))
        .iter()
        .filter_map(|name| canonical(json_stem(name)))
        .collect();
    uuids.sort();
    uuids.dedup();
    uuids
}

/// The stem of a `*.json` name, whatever the extension's case.
fn json_stem(name: &str) -> &str {
    let cut = name.len().saturating_sub(".json".len());
    name.get(..cut).unwrap_or(name)
}

impl Shard {
    /// Reads and checks the shard of *object_uuid*.
    /// A missing file is an empty state. Another file in the folder that
    /// names the same rule is `deployment_state_uuid_mismatch`.
    ///
    /// # Errors
    ///
    /// The shard cannot be used ([`StateError::code`] says why).
    pub fn load(
        fs: &dyn FileSystem,
        workspace: &Path,
        object_uuid: &str,
    ) -> Result<Self, StateError> {
        let canonical = canonical_uuid(object_uuid)?;
        let dir = state_dir(workspace);
        let name = text_of(&shard_file_name(&chars_of(&canonical)));
        let path = dir.join(&name);
        let entries = shard_entries(fs, &dir);
        let mut variants: Vec<&String> = entries
            .iter()
            .filter(|entry| {
                *entry != &name && self::canonical(json_stem(entry)).as_deref() == Some(&canonical)
            })
            .collect();
        if !variants.is_empty() {
            variants.sort();
            let listed: Vec<&str> = variants.iter().map(|name| name.as_str()).collect();
            return Err(StateError::new(
                "deployment_state_uuid_mismatch",
                format!(
                    "{} holds {} for rule {canonical}; the only valid name is {name}. Merge the \
                     bindings into that file and delete the others",
                    dir.display(),
                    listed.join(", ")
                ),
            ));
        }
        if !(entries.contains(&name) && fs.is_file(&path)) {
            return Ok(Self {
                path,
                object_uuid: canonical,
                platforms: IndexMap::new(),
                extra: serde_json::Map::new(),
                exists: false,
            });
        }
        Self::from_file(fs, &path, Some(&canonical))
    }

    /// Parses one shard file.
    ///
    /// # Errors
    ///
    /// The file cannot be used ([`StateError::code`] says why).
    pub fn from_file(
        fs: &dyn FileSystem,
        path: &Path,
        expected: Option<&str>,
    ) -> Result<Self, StateError> {
        let stem = shard_stem(path, expected)?;
        let text = fs
            .read(path)
            .map_err(|error| error.to_string())
            .and_then(|bytes| String::from_utf8(bytes).map_err(|error| error.to_string()))
            .map_err(|error| {
                StateError::shape(path, &format!("cannot be read as JSON: {error}"))
            })?;
        let payload: serde_json::Value = serde_json::from_str(&text).map_err(|error| {
            StateError::shape(path, &format!("cannot be read as JSON: {error}"))
        })?;
        let serde_json::Value::Object(payload) = payload else {
            return Err(StateError::shape(path, "is not a JSON object"));
        };
        let schema = payload.get("schema");
        if schema.and_then(serde_json::Value::as_str) != Some(SCHEMA_ID) {
            let shown = match schema {
                Some(value) => value.to_string(),
                None => "null".to_owned(),
            };
            return Err(StateError::shape(
                path,
                &format!("has schema {shown}, expected {SCHEMA_ID:?}"),
            ));
        }
        let Some(object_uuid) = payload.get("object_uuid").and_then(|value| value.as_str()) else {
            return Err(StateError::shape(path, "has no string object_uuid"));
        };
        if object_uuid != stem {
            return Err(StateError::new(
                "deployment_state_uuid_mismatch",
                format!(
                    "{} records object_uuid {object_uuid:?}, but its file name is {stem:?}",
                    path.display()
                ),
            ));
        }
        let Some(serde_json::Value::Object(raw)) = payload.get("platforms") else {
            return Err(StateError::shape(path, "has no platforms object"));
        };
        let platforms = read_platforms(path, &text, raw)?;
        let extra = payload
            .iter()
            .filter(|(key, _)| !ROOT_KEYS.contains(&key.as_str()))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        Ok(Self {
            path: path.to_path_buf(),
            object_uuid: object_uuid.to_owned(),
            platforms,
            extra,
            exists: true,
        })
    }

    /// The id stored for *platform* and *tenant*.
    pub fn get(&self, platform: &str, tenant: &str) -> Option<&str> {
        let list = to_bindings(&self.platforms);
        let (at, tenant_at) =
            find_binding(&list, &chars_of(platform), &chars_of(tenant_key(tenant)))?;
        let (_, tenants) = self.platforms.get_index(at)?;
        tenants.get_index(tenant_at).map(|(_, id)| id.as_str())
    }

    /// Binds one tenant; the id as stored (`set`).
    ///
    /// # Errors
    ///
    /// *platform* keeps no ids, *tenant* is empty, or *external_id* is not
    /// in the platform's shape.
    pub fn set(
        &mut self,
        platform: &str,
        tenant: &str,
        external_id: &ExternalId,
    ) -> Result<String, StateError> {
        if !stores_ids(platform) {
            return Err(StateError::new(
                "deployment_state_platform",
                format!("{platform} does not store external ids in deployment state"),
            ));
        }
        let tenant = tenant_key(tenant);
        if tenant.is_empty() {
            return Err(StateError::new(
                "external_id_shape",
                format!("{platform} tenant name is empty"),
            ));
        }
        let stored = normalise_external_id(platform, external_id)?;
        let mut list = to_bindings(&self.platforms);
        set_binding(
            &mut list,
            &chars_of(platform),
            &chars_of(tenant),
            &chars_of(&stored),
        );
        self.platforms = from_bindings(&list);
        Ok(stored)
    }

    /// Drops one tenant, then the platform when it has none left; the old id.
    pub fn remove(&mut self, platform: &str, tenant: &str) -> Option<String> {
        // Each platform and tenant of an `IndexMap` is listed once, as
        // `remove_binding` requires.
        let mut list = to_bindings(&self.platforms);
        let removed = remove_binding(
            &mut list,
            &chars_of(platform),
            &chars_of(tenant_key(tenant)),
        );
        self.platforms = from_bindings(&list);
        removed.map(|id| text_of(&id))
    }

    /// The file's text: sorted keys, a two-space indent, one trailing new
    /// line (`render`).
    ///
    /// # Errors
    ///
    /// When the payload does not serialise: never an empty file in its place.
    pub fn render(&self) -> std::io::Result<String> {
        let mut payload = self.extra.clone();
        payload.insert("schema".into(), SCHEMA_ID.into());
        payload.insert("object_uuid".into(), self.object_uuid.clone().into());
        let platforms: serde_json::Map<String, serde_json::Value> = self
            .platforms
            .iter()
            .map(|(platform, tenants)| {
                (
                    platform.clone(),
                    serde_json::Value::Object(
                        tenants
                            .iter()
                            .map(|(tenant, id)| (tenant.clone(), id.clone().into()))
                            .collect(),
                    ),
                )
            })
            .collect();
        payload.insert("platforms".into(), serde_json::Value::Object(platforms));
        let mut text = pretty_state(&serde_json::Value::Object(payload))?;
        text.push('\n');
        Ok(text)
    }
}

/// The shard's platforms and tenants in the file's order (serde_json's map
/// sorts its keys; a shard keeps them as written).
fn ordered_platforms(text: &str) -> Option<IndexMap<String, IndexMap<String, serde_json::Value>>> {
    #[derive(serde::Deserialize)]
    struct Ordered {
        platforms: IndexMap<String, IndexMap<String, serde_json::Value>>,
    }
    let ordered: Ordered = serde_json::from_str(text).ok()?;
    Some(ordered.platforms)
}

/// The platforms in the file's order, any the ordered read missed after.
fn ordered_keys(
    ordered: &IndexMap<String, IndexMap<String, serde_json::Value>>,
    raw: &serde_json::Map<String, serde_json::Value>,
) -> Vec<String> {
    let mut keys: Vec<String> = ordered.keys().cloned().collect();
    for key in raw.keys() {
        if !keys.contains(key) {
            keys.push(key.clone());
        }
    }
    keys
}

/// *value* pretty-printed: serde_json's map sorts its keys, and its pretty
/// printer indents by two spaces with `": "` and `","` between items. A failure is
/// an error, never an empty text that would replace the state.
fn pretty_state(value: &serde_json::Value) -> std::io::Result<String> {
    serde_json::to_string_pretty(value).map_err(std::io::Error::other)
}

#[cfg(test)]
mod tests {
    use super::super::test_platform::PATTERNED;
    use super::*;
    use crate::fs::{MemoryFs, OsFs};

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn shard_text(platforms: &str) -> String {
        format!(
            r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {platforms}}}"#
        )
    }

    #[test]
    fn a_patterned_platforms_id_is_text_of_its_shape() {
        // A number is refused outright, before its sign is looked at.
        for number in [12, -1] {
            let error = normalise_external_id(PATTERNED, &ExternalId::Int(number)).unwrap_err();
            assert_eq!(error.code, "external_id_shape");
            assert_eq!(
                error.message,
                format!(
                    "patterned_test external id {number} is a number, not 24 lower-case hex digits"
                )
            );
        }
        let error = normalise_external_id(PATTERNED, &ExternalId::Text("12".into())).unwrap_err();
        assert_eq!(
            error.message,
            "patterned_test external id \"12\" is not 24 lower-case hex digits"
        );
        let id = "0123456789abcdef01234567";
        assert_eq!(
            normalise_external_id(PATTERNED, &ExternalId::Text(id.into())).unwrap(),
            id
        );
        // Binding a number refuses it and leaves the shard as it was.
        let dir = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        let refused = shard
            .set(PATTERNED, "lab", &ExternalId::Int(12))
            .unwrap_err();
        assert!(
            refused.message.contains("is a number, not"),
            "{}",
            refused.message
        );
        assert!(shard.platforms.is_empty());
        // A shard holding the wrong shape is refused when it is read.
        std::fs::create_dir_all(state_dir(dir.path())).unwrap();
        std::fs::write(
            state_dir(dir.path()).join(format!("{UUID}.json")),
            shard_text(r#"{"patterned_test": {"lab": "12"}}"#),
        )
        .unwrap();
        let read = Shard::load(&OsFs, dir.path(), UUID).unwrap_err();
        assert!(
            read.message.ends_with(
                "platforms.patterned_test.lab: patterned_test external id \"12\" is not 24 \
                 lower-case hex digits"
            ),
            "{}",
            read.message
        );
        // Free text (CrowdStrike) still stores a number as its decimal text.
        assert_eq!(
            normalise_external_id("crowdstrike", &ExternalId::Int(12)).unwrap(),
            "12"
        );
    }

    #[test]
    fn a_uuid_reads_in_any_common_spelling() {
        assert_eq!(canonical(&UUID.to_uppercase()).as_deref(), Some(UUID));
        assert_eq!(
            canonical(&format!("{{urn:uuid:{}}}", UUID.replace('-', ""))).as_deref(),
            Some(UUID)
        );
        assert!(canonical("not-a-uuid").is_none());
        assert_eq!(
            canonical_uuid("nope").unwrap_err().message,
            "\"nope\" is not a UUID, so it cannot name a deployment state shard"
        );
    }

    #[test]
    fn ids_are_stored_in_their_canonical_form() {
        assert_eq!(
            normalise_external_id("sentinel_one", &ExternalId::Int(17)).unwrap(),
            "17"
        );
        assert_eq!(
            normalise_external_id("sentinel_one", &ExternalId::Text("017".into()))
                .unwrap_err()
                .message,
            "sentinel_one external id \"017\" is not a canonical decimal integer (no sign, no \
             leading zeroes)"
        );
        assert_eq!(
            normalise_external_id("crowdstrike", &ExternalId::Text("cs-1".into())).unwrap(),
            "cs-1"
        );
        assert!(normalise_external_id("crowdstrike", &ExternalId::Text(" ".into())).is_err());
        assert!(normalise_external_id("sysdig", &ExternalId::Int(-1)).is_err());
        // Google SecOps' row pins its ids to `ru_<uuid>` (#1064).
        let rule_id = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1";
        assert_eq!(
            normalise_external_id("google_secops", &ExternalId::Text(rule_id.into())).unwrap(),
            rule_id
        );
        let refused =
            normalise_external_id("google_secops", &ExternalId::Text("rule-1".into())).unwrap_err();
        assert_eq!(refused.code, "external_id_shape");
        assert_eq!(
            refused.message,
            "google_secops external id \"rule-1\" is not ru_ and a lower-case UUID \
             (ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1)"
        );
    }

    #[test]
    fn a_graylog_id_is_24_lower_case_hex_digits() {
        assert_eq!(
            normalise_external_id(
                "graylog",
                &ExternalId::Text("65f1c0ffee0123456789abcd".into())
            )
            .unwrap(),
            "65f1c0ffee0123456789abcd"
        );
        assert_eq!(
            normalise_external_id("graylog", &ExternalId::Text("65F1".into()))
                .unwrap_err()
                .message,
            "graylog external id \"65F1\" is not 24 lower-case hex digits"
        );
    }

    #[test]
    fn an_exabeam_id_is_a_lower_case_rule_uuid() {
        let id = "0f8fad5b-d9cb-469f-a165-70867728950e";
        assert_eq!(
            normalise_external_id("exabeam", &ExternalId::Text(id.into())).unwrap(),
            id
        );
        let shape = "a canonical lower-case UUID (8-4-4-4-12 hex digits)";
        for bad in [id.to_uppercase(), format!("{id}x"), "rule-1".to_owned()] {
            assert_eq!(
                normalise_external_id("exabeam", &ExternalId::Text(bad.clone()))
                    .unwrap_err()
                    .message,
                format!("exabeam external id {bad:?} is not {shape}"),
            );
        }
    }

    #[test]
    fn a_shard_that_cannot_be_used_is_refused_with_its_code() {
        let dir = tempfile::tempdir().unwrap();
        let folder = state_dir(dir.path());
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join(format!("{UUID}.json"));
        let refused = |text: &str| {
            std::fs::write(&path, text).unwrap();
            Shard::load(&OsFs, dir.path(), UUID).unwrap_err()
        };
        assert_eq!(refused("[]").code, "deployment_state_shape");
        assert!(refused("{").message.contains("cannot be read as JSON"));
        assert_eq!(
            refused(&shard_text(r#"{"elastic": {"t": "x"}}"#)).code,
            "deployment_state_platform"
        );
        assert!(
            refused(&shard_text(r#"{"crowdstrike": {"t": 5}}"#))
                .message
                .ends_with("platforms.crowdstrike.t is a number, not a string")
        );
        assert!(
            refused(&shard_text(r#"{"crowdstrike": {" t": "x"}}"#))
                .message
                .contains("has surrounding whitespace")
        );
        assert!(
            refused(&shard_text(r#"{"sysdig": {"t": "01"}}"#))
                .message
                .contains("platforms.sysdig.t: sysdig external id \"01\"")
        );
        assert!(
            refused(r#"{"schema": "other"}"#)
                .message
                .ends_with("has schema \"other\", expected \"deployment.state::1.0\"")
        );
        // The rule's shard under another spelling of its name. Alone in the
        // folder, so a filesystem that folds case (macOS, Windows), where the
        // two spellings are one file, holds the same folder as one that does
        // not.
        std::fs::remove_file(&path).unwrap();
        std::fs::write(folder.join(format!("{}.json", UUID.to_uppercase())), "{}").unwrap();
        let mismatch = Shard::load(&OsFs, dir.path(), UUID).unwrap_err();
        assert_eq!(mismatch.code, "deployment_state_uuid_mismatch");
        assert!(mismatch.message.contains("the only valid name is"));
    }

    #[test]
    fn a_missing_shard_is_an_empty_state() {
        let fs = MemoryFs::new();
        let shard = Shard::load(&fs, Path::new("/ws"), &UUID.to_uppercase()).unwrap();
        assert!(!shard.exists);
        assert!(shard.platforms.is_empty());
        assert_eq!(
            shard.path,
            state_dir(Path::new("/ws")).join(format!("{UUID}.json"))
        );
    }

    #[test]
    fn a_shard_keeps_the_files_order_and_unknown_keys_and_renders_them_sorted() {
        let fs = MemoryFs::new();
        let folder = state_dir(Path::new("/ws"));
        fs.write(
            folder.join(format!("{UUID}.json")),
            format!(
                r#"{{"zeta": [1, {{"b": 2, "a": "é"}}], "schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"crowdstrike": {{"b": "x", "a": "y"}}}}}}"#
            ),
        );
        let mut shard = Shard::load(&fs, Path::new("/ws"), UUID).unwrap();
        assert!(shard.exists);
        let tenants: Vec<&String> = shard.platforms["crowdstrike"].keys().collect();
        assert_eq!(tenants, ["b", "a"]);
        assert_eq!(shard.get("crowdstrike", " a "), Some("y"));
        shard
            .set("sentinel_one", " lab ", &ExternalId::Text("7".into()))
            .unwrap();
        let text = shard.render().unwrap();
        assert!(text.ends_with("}\n"));
        assert!(
            text.contains("\"crowdstrike\": {\n      \"a\": \"y\",\n      \"b\": \"x\"\n    }")
        );
        assert!(text.contains("\"sentinel_one\": {\n      \"lab\": \"7\"\n    }"));
        assert!(text.contains("\"zeta\": [\n    1,\n    {\n      \"a\": \"é\",\n      \"b\": 2\n"));
        assert_eq!(shard.remove("sentinel_one", "lab").as_deref(), Some("7"));
        assert!(!shard.platforms.contains_key("sentinel_one"));
    }

    #[test]
    fn the_recorded_rules_are_listed_by_uuid() {
        let fs = MemoryFs::new();
        let folder = state_dir(Path::new("/ws"));
        let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        fs.write(
            folder.join(format!("{UUID}.json")),
            shard_text(r#"{"sysdig": {"lab": "42"}}"#),
        );
        fs.write(folder.join(format!("{other}.JSON")), "{ not json");
        fs.write(folder.join("notes.json"), "{}");
        let mut uuids = vec![UUID.to_owned(), other.to_owned()];
        uuids.sort();
        assert_eq!(recorded_uuids(&fs, Path::new("/ws")), uuids);
        assert_eq!(
            recorded(&fs, Path::new("/ws"), "sysdig", " lab "),
            [UUID.to_owned()]
        );
        assert!(recorded(&fs, Path::new("/ws"), "sysdig", "other").is_empty());
        assert!(recorded_uuids(&fs, Path::new("/nowhere")).is_empty());
    }
}
