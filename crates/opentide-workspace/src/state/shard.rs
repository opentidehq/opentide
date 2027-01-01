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
use opentide_core::duration::decimal_of;
use opentide_schema::platforms::{ExternalId as IdKind, IdShape};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::{trim_end, trim_start, trimmed};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;

// opentide-core's proved UUID specs (#2681), ghost code a normal build erases.
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{decimal_text, is_digits, lemma_decimal_text};
#[cfg(verus_keep_ghost)]
use opentide_core::ids::{canonical_of, lemma_canonical_idempotent};

use super::{SCHEMA_ID, id_kind, stores_ids};
use crate::fs::{DirEntry, FileSystem};

/// The root keys a shard's model reads; any other is kept as written.
const ROOT_KEYS: [&str; 3] = ["object_uuid", "platforms", "schema"];

/// An id a platform gave a rule: Graph, SentinelOne and Sysdig answer
/// numbers, CrowdStrike strings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExternalId {
    /// A number.
    Int(i64),
    /// A string.
    Text(String),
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

// The shard and its proved operations (#2628): `Shard::get`, `set` and
// `remove` work on the `IndexMap`s the shard holds, through the adapters
// below, whose contracts are the map's model (`view_of`). Trusted:
// docs/internal/proofs.md.
// ---- The shard. ----

/// One rule's shard. A rule with no stored id has no
/// platforms.
#[verus_verify]
#[derive(Clone, Debug, PartialEq)]
pub struct Shard {
    /// The file.
    pub path: PathBuf,
    /// The rule's canonical UUID.
    pub object_uuid: String,
    /// Each platform's tenants and their ids.
    pub platforms: IndexMap<String, IndexMap<String, String>>,
    /// Each tenant's Sysdig binding in the object form, by tenant
    /// ([`super::sysdig`]): its id is also in `platforms`, and an object whose
    /// id is not the one there is stale, neither read nor written.
    pub sysdig: serde_json::Map<String, serde_json::Value>,
    /// Root keys this version does not read, kept as written.
    pub extra: serde_json::Map<String, serde_json::Value>,
    /// Whether the file exists.
    pub r#exists: bool,
}

// ---- Adapters: one call into another crate each, its contract stated on
// the model. Trusted: docs/internal/proofs.md. ----

/// Where `platform` is in `m` (`IndexMap::get_index_of`). An `IndexMap`'s
/// keys are unique, and so are those of each map it holds.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        unique(view_of(*m)),
        r is Some ==> r->Some_0 < view_of(*m).len() && view_of(*m)[r->Some_0 as int].0 == platform@,
        r is None ==> forall|i: int|
            0 <= i < view_of(*m).len() ==> (#[trigger] view_of(*m)[i]).0 != platform@,
)]
fn platform_at(m: &Platforms, platform: &str) -> Option<usize> {
    m.get_index_of(platform)
}

/// Where `tenant` is among the tenants of platform `i`
/// (`IndexMap::get_index_of`).
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        i < view_of(*m).len(),
    ensures
        r is Some ==> r->Some_0 < view_of(*m)[i as int].1.len() && view_of(*m)[i as int].1[r->Some_0 as int].0
            == tenant@,
        r is None ==> forall|j: int|
            0 <= j < view_of(*m)[i as int].1.len() ==> (#[trigger] view_of(*m)[i as int].1[j]).0
                != tenant@,
)]
fn tenant_at(m: &Platforms, i: usize, tenant: &str) -> Option<usize> {
    m.get_index(i)
        .and_then(|(_, tenants)| tenants.get_index_of(tenant))
}

/// The id of tenant `j` of platform `i` (`IndexMap::get_index`).
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        i < view_of(*m).len(),
        j < view_of(*m)[i as int].1.len(),
    ensures
        r@ == view_of(*m)[i as int].1[j as int].1,
)]
fn id_at(m: &Platforms, i: usize, j: usize) -> &str {
    m.get_index(i)
        .and_then(|(_, tenants)| tenants.get_index(j))
        .map_or("", |(_, id)| id.as_str())
}

/// How many tenants platform `i` has (`IndexMap::len`).
#[verus_verify(external_body)]
#[verus_spec(r => requires i < view_of(*m).len(), ensures r == view_of(*m)[i as int].1.len())]
fn tenant_count(m: &Platforms, i: usize) -> usize {
    m.get_index(i).map_or(0, |(_, tenants)| tenants.len())
}

/// Tenant `j` of platform `i` bound to `id` instead, in its place
/// (`IndexMap::insert` of a key it holds).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        i < view_of(*old(m)).len(),
        j < view_of(*old(m))[i as int].1.len(),
    ensures
        view_of(*final(m)) == view_of(*old(m)).update(
            i as int,
            (
                view_of(*old(m))[i as int].0,
                view_of(*old(m))[i as int].1.update(j as int, (view_of(*old(m))[i as int].1[j as int].0, id@)),
            ),
        ),
)]
fn set_id_at(m: &mut Platforms, i: usize, j: usize, id: String) {
    if let Some((_, tenants)) = m.get_index_mut(i)
        && let Some((_, stored)) = tenants.get_index_mut(j)
    {
        *stored = id;
    }
}

/// `tenant`, which platform `i` does not list, bound to `id` after its
/// tenants (`IndexMap::insert` of a new key).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        i < view_of(*old(m)).len(),
        forall|j: int|
            0 <= j < view_of(*old(m))[i as int].1.len() ==> (#[trigger] view_of(*old(m))[i as int].1[j]).0
                != tenant@,
    ensures
        view_of(*final(m)) == view_of(*old(m)).update(
            i as int,
            (view_of(*old(m))[i as int].0, view_of(*old(m))[i as int].1.push((tenant@, id@))),
        ),
)]
fn push_tenant(m: &mut Platforms, i: usize, tenant: String, id: String) {
    if let Some((_, tenants)) = m.get_index_mut(i) {
        tenants.insert(tenant, id);
    }
}

/// `platform`, which `m` does not list, with its one tenant, after the
/// other platforms (`IndexMap::insert` of a new key).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        forall|k: int| 0 <= k < view_of(*old(m)).len() ==> (#[trigger] view_of(*old(m))[k]).0 != platform@,
    ensures
        view_of(*final(m)) == view_of(*old(m)).push((platform@, seq![(tenant@, id@)])),
)]
fn push_platform(m: &mut Platforms, platform: String, tenant: String, id: String) {
    m.entry(platform).or_default().insert(tenant, id);
}

/// Tenant `j` of platform `i` dropped, the others kept in order
/// (`IndexMap::shift_remove_index`); its id.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        i < view_of(*old(m)).len(),
        j < view_of(*old(m))[i as int].1.len(),
    ensures
        r@ == view_of(*old(m))[i as int].1[j as int].1,
        view_of(*final(m)) == view_of(*old(m)).update(
            i as int,
            (view_of(*old(m))[i as int].0, view_of(*old(m))[i as int].1.remove(j as int)),
        ),
)]
fn remove_tenant_at(m: &mut Platforms, i: usize, j: usize) -> String {
    m.get_index_mut(i)
        .and_then(|(_, tenants)| tenants.shift_remove_index(j))
        .map_or_else(String::new, |(_, id)| id)
}

/// Platform `i` dropped, the others kept in order
/// (`IndexMap::shift_remove_index`).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        i < view_of(*old(m)).len(),
    ensures
        view_of(*final(m)) == view_of(*old(m)).remove(i as int),
)]
fn remove_platform_at(m: &mut Platforms, i: usize) {
    m.shift_remove_index(i);
}

/// Whether a shard may bind `platform`'s rules to ids (`stores_ids`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == stores_spec(platform@))]
fn stores(platform: &str) -> bool {
    stores_ids(platform)
}

/// The kind of ids `platform` takes (`id_kind`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == kind_spec(platform@))]
fn kind_of(platform: &str) -> IdKind {
    id_kind(platform)
}

/// Whether `kind` stores a number as its decimal text
/// (`IdKind::refuses_number` is `None`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == takes_numbers(kind))]
fn numbers_taken(kind: IdKind) -> bool {
    kind.refuses_number().is_none()
}

/// The shape `text` lacks for `kind`, if any (`IdKind::shape_problem`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures (r is None) == shaped(kind, text@))]
fn shape_problem(kind: IdKind, text: &str) -> Option<IdShape> {
    kind.shape_problem(text)
}

/// The decimal text of `number`, which has the shape of a kind that takes
/// numbers ([`axiom_decimal_shaped`]).
#[expect(clippy::cast_sign_loss, reason = "the number is not negative")]
#[verus_spec(r =>
    requires
        takes_numbers(kind),
        number >= 0,
    ensures
        r@ == decimal_text(number as nat),
        trimmed(r@).len() > 0,
        shaped(kind, r@),
)]
fn decimal(kind: IdKind, number: i64) -> String {
    // `kind` is the contract's: the text is the same for every kind.
    let _ = kind;
    let text = decimal_of(number as u64);
    proof! {
        lemma_decimal_text(number as nat);
        lemma_digits_trimmed(text@);
        axiom_decimal_shaped(kind, number as nat);
    }
    text
}

// The errors' messages (`format!`): no contract says anything of them.

#[verus_verify(external_body)]
fn number_refused(platform: &str, number: i64, kind: IdKind) -> StateError {
    let shape = kind.refuses_number().map_or("", |pattern| pattern.shape);
    StateError::new(
        "external_id_shape",
        format!("{platform} external id {number} is a number, not {shape}"),
    )
}

#[verus_verify(external_body)]
fn number_negative(platform: &str, number: i64) -> StateError {
    StateError::new(
        "external_id_shape",
        format!("{platform} external id {number} is negative"),
    )
}

#[verus_verify(external_body)]
fn id_empty(platform: &str) -> StateError {
    StateError::new(
        "external_id_shape",
        format!("{platform} external id is empty"),
    )
}

#[verus_verify(external_body)]
fn id_misshaped(platform: &str, text: &str, shape: IdShape) -> StateError {
    match shape {
        IdShape::CanonicalDecimal => StateError::new(
            "external_id_shape",
            format!(
                "{platform} external id {text:?} is not a canonical decimal integer (no sign, \
                 no leading zeroes)"
            ),
        ),
        IdShape::Pattern(pattern) => StateError::new(
            "external_id_shape",
            format!("{platform} external id {text:?} is not {}", pattern.shape),
        ),
    }
}

#[verus_verify(external_body)]
fn platform_refused(platform: &str) -> StateError {
    StateError::new(
        "deployment_state_platform",
        format!("{platform} does not store external ids in deployment state"),
    )
}

#[verus_verify(external_body)]
fn tenant_empty(platform: &str) -> StateError {
    StateError::new(
        "external_id_shape",
        format!("{platform} tenant name is empty"),
    )
}

// ---- The kernels. ----

/// The tenant `name`, without surrounding whitespace (`tenant_key`).
#[verus_spec(r => ensures r@ == trimmed(name@))]
pub fn tenant_key(name: &str) -> &str {
    name.trim()
}

/// *value* as the shard stores it, or `external_id_shape`
/// (`normalise_external_id`): text that is not blank and has the
/// platform's shape, as it is; a number the platform takes as a number, not
/// negative, as its decimal text. The id kept is the id given (`id_text`).
///
/// # Errors
///
/// *value* is not in *platform*'s shape.
#[verus_spec(r =>
    ensures
        (r is Ok) == normalises(platform@, *value),
        r is Ok ==> id_ok(platform@, r->Ok_0@),
        r is Ok ==> r->Ok_0@ == id_text(*value),
)]
pub fn normalise_external_id(platform: &str, value: &ExternalId) -> Result<String, StateError> {
    let kind = kind_of(platform);
    match value {
        ExternalId::Int(number) => {
            if !numbers_taken(kind) {
                return Err(number_refused(platform, *number, kind));
            }
            if *number < 0 {
                return Err(number_negative(platform, *number));
            }
            Ok(decimal(kind, *number))
        }
        ExternalId::Text(text) => {
            if text.as_str().trim().is_empty() {
                return Err(id_empty(platform));
            }
            match shape_problem(kind, text.as_str()) {
                Some(shape) => Err(id_misshaped(platform, text.as_str(), shape)),
                None => Ok(text.clone()),
            }
        }
    }
}

/// Why `read_tenants` refuses a tenant and its id.
#[verus_verify]
pub(crate) enum TenantProblem {
    /// The tenant's name is blank.
    Empty,
    /// The tenant's name has white space around it.
    Spaced,
    /// The id is not of the platform's shape (`normalise_external_id`).
    Id(StateError),
}

/// What `read_tenants` holds against `tenant` and its `id` of `platform`:
/// nothing exactly when the tenant is trimmed and not empty and the id is of
/// the platform's shape (`tenant_ok`, `id_ok`).
#[verus_spec(r => ensures (r is None) == (tenant_ok(tenant@) && id_ok(platform@, id@)))]
pub(crate) fn tenant_problem(platform: &str, tenant: &str, id: &str) -> Option<TenantProblem> {
    let bare = tenant.trim();
    if bare.is_empty() {
        return Some(TenantProblem::Empty);
    }
    if tenant != bare {
        return Some(TenantProblem::Spaced);
    }
    match normalise_external_id(platform, &ExternalId::Text(id.to_owned())) {
        Err(error) => Some(TenantProblem::Id(error)),
        Ok(_) => None,
    }
}

// ---- Binding and unbinding. ----

/// Binds `tenant` of `platform` to `id` (`Shard::set`): the lookup of that
/// pair finds `id`, no other lookup changes, the platform is listed, and a
/// loadable shard stays loadable when the new binding is.
#[expect(clippy::too_many_lines, reason = "the proof is most of the body")]
#[verus_spec(
    ensures
        stored(view_of(*final(m)), platform@, tenant@) == Some(id@),
        forall|p: Seq<char>, t: Seq<char>|
            !(p == platform@ && t == tenant@) ==> stored(view_of(*final(m)), p, t) == stored(
                view_of(*old(m)),
                p,
                t,
            ),
        forall|p: Seq<char>|
            lists(view_of(*final(m)), p) == (lists(view_of(*old(m)), p) || p == platform@),
        loadable(view_of(*old(m))) && stores_spec(platform@) && tenant_ok(tenant@) && id_ok(
            platform@,
            id@,
        ) ==> loadable(view_of(*final(m))),
)]
fn bind(m: &mut Platforms, platform: &str, tenant: &str, id: String) {
    proof_decl! { let ghost before = view_of(*m); }
    proof_decl! { let ghost idv = id@; }
    match platform_at(m, platform) {
        None => {
            push_platform(m, platform.to_owned(), tenant.to_owned(), id);
            proof! {
                let ts: Tenants = seq![(tenant@, idv)];
                let after = view_of(*m);
                assert(after == before.push((platform@, ts)));
                assert(tenant_id(ts, tenant@) == Some(idv)) by {
                    assert(ts[0].0 == tenant@);
                }
                assert forall|t: Seq<char>| t != tenant@ implies tenant_id(ts, t) is None by {
                    assert(ts[0].0 != t);
                    assert(tenant_id(ts, t) == tenant_id(ts.skip(1), t));
                    assert(ts.skip(1) =~= Tenants::empty());
                }
                assert forall|p: Seq<char>, t: Seq<char>| !(p == platform@ && t == tenant@)
                    implies stored(after, p, t) == #[trigger] stored(before, p, t) by {
                    lemma_stored_push(before, platform@, ts, p, t);
                    if p == platform@ {
                        lemma_stored_absent(before, platform@, t);
                    }
                }
                lemma_stored_push(before, platform@, ts, platform@, tenant@);
                assert forall|p: Seq<char>| lists(after, p) == (#[trigger] lists(before, p) || p
                    == platform@) by {
                    lemma_stored_push(before, platform@, ts, p, tenant@);
                }
                if loadable(before) && stores_spec(platform@) && tenant_ok(tenant@) && id_ok(
                    platform@,
                    idv,
                ) {
                    assert forall|i: int, j: int| 0 <= i < j < after.len() implies (
                    #[trigger] after[i]).0 != (#[trigger] after[j]).0 by {
                        if j < before.len() {
                            assert(after[i] == before[i] && after[j] == before[j]);
                        } else {
                            assert(after[i] == before[i]);
                        }
                    }
                    assert forall|i: int, a: int, b: int|
                        0 <= i < after.len() && 0 <= a < b < (#[trigger] after[i]).1.len() implies (
                    #[trigger] after[i].1[a]).0 != (#[trigger] after[i].1[b]).0 by {
                        if i < before.len() {
                            assert(after[i] == before[i]);
                        }
                    }
                    assert forall|i: int| 0 <= i < after.len() implies (#[trigger] after[i]).1.len()
                        > 0 by {
                        if i < before.len() {
                            assert(after[i] == before[i]);
                        }
                    }
                    assert forall|i: int| 0 <= i < after.len() implies stores_spec(
                        #[trigger] after[i].0,
                    ) by {
                        if i < before.len() {
                            assert(after[i] == before[i]);
                        }
                    }
                    assert forall|i: int, j: int|
                        0 <= i < after.len() && 0 <= j < (#[trigger] after[i]).1.len() implies tenant_ok(
                        (#[trigger] after[i].1[j]).0,
                    ) && id_ok(after[i].0, after[i].1[j].1) by {
                        if i < before.len() {
                            assert(after[i] == before[i]);
                        } else {
                            assert(after[i].1[j] == (tenant@, idv));
                        }
                    }
                }
            };
        }
        Some(i) => {
            let found = tenant_at(m, i, tenant);
            match found {
                Some(j) => set_id_at(m, i, j, id),
                None => push_tenant(m, i, tenant.to_owned(), id),
            }
            proof! {
                let after = view_of(*m);
                let old_ts = before[i as int].1;
                let new_ts = after[i as int].1;
                assert(after == before.update(i as int, (platform@, new_ts)));
                assert forall|j: int| 0 <= j < i as int implies (#[trigger] before[j]).0
                    != platform@ by {
                    assert(before[j].0 != before[i as int].0);
                }
                assert forall|t: Seq<char>| #[trigger] tenant_id(new_ts, t) == if t == tenant@ {
                    Some(idv)
                } else {
                    tenant_id(old_ts, t)
                } by {
                    if found is Some {
                        let j = found->Some_0;
                        assert(new_ts == old_ts.update(j as int, (tenant@, idv)));
                        assert forall|k: int| 0 <= k < j as int implies (#[trigger] old_ts[k]).0
                            != tenant@ by {
                            assert(old_ts[k].0 != old_ts[j as int].0);
                        }
                        lemma_tenant_id_update(old_ts, tenant@, j as int, idv, t);
                    } else {
                        assert(new_ts == old_ts.push((tenant@, idv)));
                        lemma_tenant_id_push(old_ts, tenant@, idv, t);
                    }
                }
                lemma_stored_update(before, platform@, i as int, new_ts, platform@, tenant@);
                assert forall|p: Seq<char>, t: Seq<char>| !(p == platform@ && t == tenant@)
                    implies stored(after, p, t) == #[trigger] stored(before, p, t) by {
                    lemma_stored_update(before, platform@, i as int, new_ts, p, t);
                    if p == platform@ {
                        lemma_stored_at(before, i as int, platform@, t);
                    }
                }
                assert forall|p: Seq<char>| lists(after, p) == (#[trigger] lists(before, p) || p
                    == platform@) by {
                    lemma_stored_update(before, platform@, i as int, new_ts, p, tenant@);
                    lemma_stored_at(before, i as int, platform@, tenant@);
                }
                if loadable(before) && stores_spec(platform@) && tenant_ok(tenant@) && id_ok(
                    platform@,
                    idv,
                ) {
                    // The new tenants: the old ones with one id replaced, or
                    // one more that no other has the name of.
                    assert(new_ts.len() > 0);
                    assert forall|a: int, b: int| 0 <= a < b < new_ts.len() implies (
                    #[trigger] new_ts[a]).0 != (#[trigger] new_ts[b]).0 by {
                        assert(before[i as int].1 == old_ts);
                        if found is Some {
                            assert(new_ts[a].0 == old_ts[a].0 && new_ts[b].0 == old_ts[b].0);
                        } else if b < old_ts.len() {
                            assert(new_ts[a] == old_ts[a] && new_ts[b] == old_ts[b]);
                        } else {
                            assert(new_ts[a] == old_ts[a]);
                        }
                    }
                    assert forall|j: int| 0 <= j < new_ts.len() implies tenant_ok(
                        (#[trigger] new_ts[j]).0,
                    ) && id_ok(platform@, new_ts[j].1) by {
                        assert(before[i as int].1 == old_ts);
                        if found is Some && j == found->Some_0 as int {
                        } else if j < old_ts.len() {
                            assert(new_ts[j] == old_ts[j]);
                        }
                    }
                    assert forall|k: int, l: int| 0 <= k < l < after.len() implies (
                    #[trigger] after[k]).0 != (#[trigger] after[l]).0 by {
                        assert(after[k].0 == before[k].0 && after[l].0 == before[l].0);
                    }
                    assert forall|k: int, a: int, b: int|
                        0 <= k < after.len() && 0 <= a < b < (#[trigger] after[k]).1.len() implies (
                    #[trigger] after[k].1[a]).0 != (#[trigger] after[k].1[b]).0 by {
                        if k != i as int {
                            assert(after[k] == before[k]);
                        } else {
                            assert(after[k].1 == new_ts);
                            assert(new_ts[a].0 != new_ts[b].0);
                        }
                    }
                    assert forall|k: int| 0 <= k < after.len() implies (#[trigger] after[k]).1.len()
                        > 0 by {
                        if k != i as int {
                            assert(after[k] == before[k]);
                        }
                    }
                    assert forall|k: int| 0 <= k < after.len() implies stores_spec(
                        #[trigger] after[k].0,
                    ) by {
                        assert(after[k].0 == before[k].0);
                    }
                    assert forall|k: int, j: int|
                        0 <= k < after.len() && 0 <= j < (#[trigger] after[k]).1.len() implies tenant_ok(
                        (#[trigger] after[k].1[j]).0,
                    ) && id_ok(after[k].0, after[k].1[j].1) by {
                        if k != i as int {
                            assert(after[k] == before[k]);
                        } else {
                            assert(after[k].1[j] == new_ts[j]);
                        }
                    }
                }
            };
        }
    }
}

/// Drops `tenant` of `platform` (`Shard::remove`) and returns its id; the
/// platform goes with its last tenant. A loadable shard stays loadable.
#[expect(
    clippy::too_many_lines,
    clippy::manual_map,
    reason = "the proof is most of the body; Verus takes no closure over `&mut`"
)]
#[verus_spec(r =>
    ensures
        (r is Some) == (stored(view_of(*old(m)), platform@, tenant@) is Some),
        r is Some ==> stored(view_of(*old(m)), platform@, tenant@) == Some(r->Some_0@),
        stored(view_of(*final(m)), platform@, tenant@) is None,
        forall|p: Seq<char>, t: Seq<char>|
            !(p == platform@ && t == tenant@) ==> stored(view_of(*final(m)), p, t) == stored(
                view_of(*old(m)),
                p,
                t,
            ),
        forall|p: Seq<char>|
            p != platform@ ==> lists(view_of(*final(m)), p) == lists(view_of(*old(m)), p),
        lists(view_of(*final(m)), platform@) == has_other(view_of(*old(m)), platform@, tenant@),
        loadable(view_of(*old(m))) ==> loadable(view_of(*final(m))),
)]
fn unbind(m: &mut Platforms, platform: &str, tenant: &str) -> Option<String> {
    proof_decl! { let ghost old_m = view_of(*m); }
    match platform_at(m, platform) {
        None => {
            proof! {
                lemma_stored_absent(old_m, platform@, tenant@);
                lemma_has_other_skip(old_m, platform@, tenant@, old_m.len() as int);
                assert(old_m.skip(old_m.len() as int) =~= Model::empty());
            }
            None
        }
        Some(i) => {
            proof! {
                assert forall|k: int| 0 <= k < old_m.len() && k != i as int implies (
                #[trigger] old_m[k]).0 != platform@ by {
                    assert(old_m[k].0 != old_m[i as int].0);
                }
            }
            proof_decl! { let ghost old_ts = old_m[i as int].1; }
            let found = tenant_at(m, i, tenant);
            let removed: Option<String> = if let Some(j) = found {
                Some(remove_tenant_at(m, i, j))
            } else {
                None
            };
            let emptied = tenant_count(m, i) == 0;
            proof_decl! { let ghost new_ts = view_of(*m)[i as int].1; }
            proof_decl! { let ghost m1 = old_m.update(i as int, (platform@, new_ts)); }
            proof! {
                assert(view_of(*m) == m1);
                if found is Some {
                    let j = found->Some_0 as int;
                    assert(new_ts == old_ts.remove(j));
                    assert forall|k: int| 0 <= k < j implies (#[trigger] old_ts[k]).0 != tenant@ by {
                        assert(old_ts[k].0 != old_ts[j].0);
                    }
                } else {
                    assert(new_ts == old_ts);
                }
                lemma_remove_tenant(old_ts, tenant@, found, new_ts);
                assert forall|t: Seq<char>| stored(old_m, platform@, t) == #[trigger] tenant_id(
                    old_ts,
                    t,
                ) by {
                    lemma_stored_at(old_m, i as int, platform@, t);
                }
                assert forall|k: int| 0 <= k < i as int implies (#[trigger] old_m[k]).0
                    != platform@ by {}
                lemma_has_other_skip(old_m, platform@, tenant@, i as int);
                assert(old_m.skip(i as int)[0] == old_m[i as int]);
                assert forall|p: Seq<char>, t: Seq<char>| #[trigger] stored(m1, p, t) == if p
                    == platform@ {
                    tenant_id(new_ts, t)
                } else {
                    stored(old_m, p, t)
                } by {
                    lemma_stored_update(old_m, platform@, i as int, new_ts, p, t);
                }
                assert forall|p: Seq<char>| #[trigger] lists(m1, p) == lists(old_m, p) by {
                    lemma_stored_update(old_m, platform@, i as int, new_ts, p, tenant@);
                }
                lemma_stored_at(old_m, i as int, platform@, tenant@);
                if loadable(old_m) {
                    if found is Some {
                        let j = found->Some_0 as int;
                        assert forall|a: int, b: int| 0 <= a < b < new_ts.len() implies (
                        #[trigger] new_ts[a]).0 != (#[trigger] new_ts[b]).0 by {
                            let a0 = if a < j { a } else { a + 1 };
                            let b0 = if b < j { b } else { b + 1 };
                            assert(new_ts[a] == old_ts[a0] && new_ts[b] == old_ts[b0]);
                            assert(old_m[i as int].1[a0].0 != old_m[i as int].1[b0].0);
                        }
                        assert forall|k: int| 0 <= k < new_ts.len() implies tenant_ok(
                            (#[trigger] new_ts[k]).0,
                        ) && id_ok(platform@, new_ts[k].1) by {
                            let k0 = if k < j { k } else { k + 1 };
                            assert(new_ts[k] == old_ts[k0]);
                            assert(old_m[i as int].1[k0] == old_ts[k0]);
                        }
                    }
                }
            }
            if emptied {
                remove_platform_at(m, i);
                proof! {
                    assert forall|k: int| 0 <= k < m1.len() && k != i as int implies (
                    #[trigger] m1[k]).0 != platform@ by {
                        assert(m1[k] == old_m[k]);
                    }
                    assert(view_of(*m) == m1.remove(i as int));
                    assert forall|p: Seq<char>, t: Seq<char>| #[trigger] stored(view_of(*m), p, t)
                        == if p == platform@ {
                        None
                    } else {
                        stored(m1, p, t)
                    } by {
                        lemma_stored_remove(m1, platform@, i as int, p, t);
                    }
                    assert forall|p: Seq<char>| #[trigger] lists(view_of(*m), p) == (p != platform@
                        && lists(m1, p)) by {
                        lemma_stored_remove(m1, platform@, i as int, p, tenant@);
                    }
                    if loadable(old_m) {
                        assert(m1.remove(i as int) =~= old_m.remove(i as int));
                        lemma_loadable_rows(old_m, m1.remove(i as int), i as int, true);
                    }
                };
            } else {
                proof! {
                    if loadable(old_m) {
                        assert(m1 == old_m.update(i as int, (platform@, new_ts)));
                        lemma_loadable_rows(old_m, m1, i as int, false);
                    }
                };
            }
            proof! {
                let fin = view_of(*m);
                assert forall|p: Seq<char>, t: Seq<char>| !(p == platform@ && t == tenant@)
                    implies stored(fin, p, t) == stored(old_m, p, t) by {
                    if p == platform@ {
                        assert(stored(m1, p, t) == tenant_id(new_ts, t));
                    }
                }
                assert(stored(fin, platform@, tenant@) is None);
                assert(lists(fin, platform@) == has_other(old_m, platform@, tenant@));
            }
            removed
        }
    }
}

#[verus_verify]
impl Shard {
    /// The id stored for *platform* and *tenant*: two hash lookups.
    #[verus_spec(r =>
        ensures
            (r is Some) == (stored(view_of(self.platforms), platform@, trimmed(tenant@)) is Some),
            r is Some ==> stored(view_of(self.platforms), platform@, trimmed(tenant@)) == Some(
                r->Some_0@,
            ),
    )]
    pub fn get(&self, platform: &str, tenant: &str) -> Option<&str> {
        let tenant = tenant_key(tenant);
        proof_decl! { let ghost m = view_of(self.platforms); }
        match platform_at(&self.platforms, platform) {
            None => {
                proof! {
                    lemma_stored_absent(m, platform@, tenant@);
                }
                None
            }
            Some(i) => {
                proof! {
                    lemma_stored_at(m, i as int, platform@, tenant@);
                }
                match tenant_at(&self.platforms, i, tenant) {
                    None => {
                        proof! {
                            lemma_tenant_absent(m[i as int].1, tenant@);
                        }
                        None
                    }
                    Some(j) => {
                        proof! {
                            assert forall|a: int, b: int|
                                0 <= a < b < m[i as int].1.len() implies (#[trigger] m[i as int].1[a]).0
                                != (#[trigger] m[i as int].1[b]).0 by {}
                            lemma_tenant_at(m[i as int].1, j as int, tenant@);
                        }
                        Some(id_at(&self.platforms, i, j))
                    }
                }
            }
        }
    }

    /// Binds one tenant; the id as stored (`set`): `get` of the pair then
    /// returns it, and nothing else of the shard changes: no other
    /// platform's or tenant's id, no root key this version does not know, not
    /// the file, its rule or whether it exists.
    ///
    /// # Errors
    ///
    /// *platform* keeps no ids, *tenant* is empty, or *external_id* is not
    /// in the platform's shape.
    #[verus_spec(r =>
        ensures
            (r is Ok) == (stores_spec(platform@) && trimmed(tenant@).len() > 0 && normalises(
                platform@,
                *external_id,
            )),
            r is Err ==> *final(self) == *old(self),
            r is Ok ==> id_ok(platform@, r->Ok_0@),
            r is Ok ==> r->Ok_0@ == id_text(*external_id),
            r is Ok ==> stored(view_of(final(self).platforms), platform@, trimmed(tenant@)) == Some(
                r->Ok_0@,
            ),
            r is Ok ==> forall|p: Seq<char>, t: Seq<char>|
                !(p == platform@ && t == trimmed(tenant@)) ==> stored(
                    view_of(final(self).platforms),
                    p,
                    t,
                ) == stored(view_of(old(self).platforms), p, t),
            r is Ok ==> forall|p: Seq<char>|
                lists(view_of(final(self).platforms), p) == (lists(view_of(old(self).platforms), p)
                    || p == platform@),
            loadable(view_of(old(self).platforms)) ==> loadable(view_of(final(self).platforms)),
            final(self).extra == old(self).extra,
            final(self).path == old(self).path,
            final(self).object_uuid == old(self).object_uuid,
            final(self).r#exists == old(self).r#exists,
    )]
    pub fn set(
        &mut self,
        platform: &str,
        tenant: &str,
        external_id: &ExternalId,
    ) -> Result<String, StateError> {
        if !stores(platform) {
            return Err(platform_refused(platform));
        }
        proof_decl! { let ghost raw = tenant@; }
        let tenant = tenant_key(tenant);
        if tenant.is_empty() {
            return Err(tenant_empty(platform));
        }
        let stored = normalise_external_id(platform, external_id)?;
        proof! {
            lemma_trim_idempotent(raw);
        }
        bind(&mut self.platforms, platform, tenant, stored.clone());
        Ok(stored)
    }

    /// Drops one tenant, then the platform when it has none left; the old
    /// id. Nothing else of the shard changes.
    #[verus_spec(r =>
        ensures
            (r is Some) == (stored(view_of(old(self).platforms), platform@, trimmed(tenant@)) is Some),
            r is Some ==> stored(view_of(old(self).platforms), platform@, trimmed(tenant@)) == Some(
                r->Some_0@,
            ),
            stored(view_of(final(self).platforms), platform@, trimmed(tenant@)) is None,
            forall|p: Seq<char>, t: Seq<char>|
                !(p == platform@ && t == trimmed(tenant@)) ==> stored(
                    view_of(final(self).platforms),
                    p,
                    t,
                ) == stored(view_of(old(self).platforms), p, t),
            forall|p: Seq<char>|
                p != platform@ ==> lists(view_of(final(self).platforms), p) == lists(
                    view_of(old(self).platforms),
                    p,
                ),
            lists(view_of(final(self).platforms), platform@) == has_other(
                view_of(old(self).platforms),
                platform@,
                trimmed(tenant@),
            ),
            loadable(view_of(old(self).platforms)) ==> loadable(view_of(final(self).platforms)),
            final(self).extra == old(self).extra,
            final(self).path == old(self).path,
            final(self).object_uuid == old(self).object_uuid,
            final(self).r#exists == old(self).r#exists,
    )]
    pub fn remove(&mut self, platform: &str, tenant: &str) -> Option<String> {
        let tenant = tenant_key(tenant);
        unbind(&mut self.platforms, platform, tenant)
    }
}

/// A shard's file name: its rule's canonical UUID and `.json`
/// (`Shard::load`).
#[verus_spec(r => ensures r@ == canonical@ + json_suffix())]
pub(crate) fn shard_file_name(canonical: &str) -> String {
    let mut name = canonical.to_owned();
    name.push('.');
    name.push('j');
    name.push('s');
    name.push('o');
    name.push('n');
    proof! {
        assert(name@ =~= canonical@ + json_suffix());
    }
    name
}

/// The canonical UUID `object_uuid` spells and the name of its shard's file
/// (`Shard::load`), `None` when it spells no UUID: the name is the canonical
/// form, which is its own canonical form, and `.json` (over opentide-core's
/// proved `ids::canonical`, #2681).
#[verus_spec(r =>
    ensures
        (r is Some) == (canonical_of(object_uuid@) is Some),
        r is Some ==> r->Some_0.0@ == canonical_of(object_uuid@)->Some_0,
        r is Some ==> canonical_of(r->Some_0.0@) == Some(r->Some_0.0@),
        r is Some ==> r->Some_0.1@ == r->Some_0.0@ + json_suffix(),
)]
pub(crate) fn shard_name(object_uuid: &str) -> Option<(String, String)> {
    match opentide_core::ids::canonical(object_uuid) {
        Some(uuid) => {
            proof! {
                lemma_canonical_idempotent(object_uuid@);
            }
            let name = shard_file_name(&uuid);
            Some((uuid, name))
        }
        None => None,
    }
}

/// The length of the stem of `name`, when it ends with `.json`
/// (`shard_stem`).
#[verus_spec(r =>
    ensures
        (r is Some) == (name@.len() >= 5 && name@.skip(name@.len() - 5) == json_suffix()),
        r is Some ==> r->Some_0 + 5 == name.len(),
)]
pub(crate) fn json_stem_len(name: &[char]) -> Option<usize> {
    if name.len() < 5 {
        return None;
    }
    let at = name.len() - 5;
    if name[at] == '.'
        && name[at + 1] == 'j'
        && name[at + 2] == 's'
        && name[at + 3] == 'o'
        && name[at + 4] == 'n'
    {
        proof! {
            assert(name@.skip(at as int) =~= json_suffix());
        }
        Some(at)
    } else {
        proof! {
            if name@.skip(at as int) == json_suffix() {
                assert(name@.skip(at as int)[0] == '.');
            }
        }
        None
    }
}

/// `text` as chars (`str::chars`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == text@)]
fn chars_of(text: &str) -> Vec<char> {
    text.chars().collect()
}

/// `chars` as text.
#[verus_spec(r => ensures r@ == chars@)]
fn text_of(chars: &[char]) -> String {
    let mut text = String::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= chars.len(),
            text@ == chars@.take(i as int),
        decreases chars.len() - i,
    ))]
    while i < chars.len() {
        proof! {
            assert(chars@.take(i as int + 1) =~= chars@.take(i as int).push(chars@[i as int]));
        }
        text.push(chars[i]);
        i += 1;
    }
    proof! {
        assert(chars@.take(chars.len() as int) =~= chars@);
    }
    text
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// ---- Types Verus does not see into, opaque: a proof knows them only
// through the adapters' contracts. `ExternalId` is read as declared. ----
/// `ExternalId`, read as declared.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExExternalId(ExternalId);

/// `StateError`: no contract reads it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStateError(StateError);

/// `serde_json::Map`, opaque.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(V)]
pub struct ExJsonMap<K, V>(serde_json::Map<K, V>);

/// `serde_json::Value`, opaque.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExJsonValue(serde_json::Value);

// `PathBuf` is opaque to the proofs: its specification is `index.rs`'s
// (Verus takes one per crate).
// The kind of ids a platform takes (`IdKind`) and the shape an id lacks
// (`IdShape`) are Verus types of opentide-schema's own proofs.
// ---- The model. ----
/// A platform's tenants and their ids, as a shard holds them.
pub type Platforms = IndexMap<String, IndexMap<String, String>>;

/// A platform's tenants and their ids.
pub type Tenants = Seq<(Seq<char>, Seq<char>)>;

/// A shard's bindings: each platform with its tenants and their ids, in the
/// shard's order.
pub type Model = Seq<(Seq<char>, Tenants)>;

/// What an `IndexMap` of platforms holds, in its order: each platform's text
/// with its tenants' (tenant, id) texts. Only the adapters below say
/// anything about it.
pub uninterp spec fn view_of(m: Platforms) -> Model;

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

/// No platform is listed twice, and no platform lists a tenant twice.
pub open spec fn unique(m: Model) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < m.len() ==> (#[trigger] m[i]).0 != (#[trigger] m[j]).0
    &&& forall|i: int, a: int, b: int|
        0 <= i < m.len() && 0 <= a < b < (#[trigger] m[i]).1.len() ==> (#[trigger] m[i].1[a]).0 != (
        #[trigger] m[i].1[b]).0
}

/// Every platform the shard lists has a tenant.
pub open spec fn none_empty(m: Model) -> bool {
    forall|i: int| 0 <= i < m.len() ==> (#[trigger] m[i]).1.len() > 0
}

// ---- Text: trimming, as `str::trim` does, and the ids' shape. ----
/// A tenant as a shard keys it: not empty, and without surrounding white
/// space (what `read_tenants` accepts).
pub open spec fn tenant_ok(t: Seq<char>) -> bool {
    t.len() > 0 && trimmed(t) == t
}

/// What kind of ids `platform` takes (`id_kind`).
pub uninterp spec fn kind_spec(platform: Seq<char>) -> IdKind;

/// An id of this kind has its shape: a canonical decimal, a pattern's
/// match, anything (`IdKind::shape_problem` is `None`).
pub uninterp spec fn shaped(kind: IdKind, id: Seq<char>) -> bool;

/// The kind stores a number given as an id as its decimal text
/// (`IdKind::refuses_number` is `None`).
pub uninterp spec fn takes_numbers(kind: IdKind) -> bool;

/// A shard may bind `platform`'s rules to ids (`stores_ids`).
pub uninterp spec fn stores_spec(platform: Seq<char>) -> bool;

/// An id a shard of `platform` may hold: not blank, and of the platform's
/// shape (what `normalise_external_id` accepts as text).
pub open spec fn id_ok(platform: Seq<char>, id: Seq<char>) -> bool {
    trimmed(id).len() > 0 && shaped(kind_spec(platform), id)
}

/// What `load` accepts of a shard's bindings, and what `Shard::set` and
/// `Shard::remove` keep: each platform and tenant listed once, every
/// platform with a tenant and one that stores ids, every tenant trimmed and
/// not empty, every id of its platform's shape.
pub open spec fn loadable(m: Model) -> bool {
    &&& unique(m)
    &&& none_empty(m)
    &&& forall|i: int| 0 <= i < m.len() ==> stores_spec(#[trigger] m[i].0)
    &&& forall|i: int, j: int|
        0 <= i < m.len() && 0 <= j < (#[trigger] m[i]).1.len() ==> tenant_ok(
            (#[trigger] m[i].1[j]).0,
        ) && id_ok(m[i].0, m[i].1[j].1)
}

/// The text of an id given: a number's decimal text (one that is negative is
/// refused, so what this says of it is never read), a text as it is.
pub open spec fn id_text(value: ExternalId) -> Seq<char> {
    match value {
        ExternalId::Int(n) => decimal_text(n as nat),
        ExternalId::Text(text) => text@,
    }
}

/// Whether `normalise_external_id` takes `value` for `platform`.
pub open spec fn normalises(platform: Seq<char>, value: ExternalId) -> bool {
    match value {
        ExternalId::Int(n) => takes_numbers(kind_spec(platform)) && n >= 0,
        ExternalId::Text(text) => id_ok(platform, text@),
    }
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
proof fn lemma_tenant_id_update(
    ts: Tenants,
    tenant: Seq<char>,
    j: int,
    id: Seq<char>,
    other: Seq<char>,
)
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
proof fn lemma_stored_update(
    m: Model,
    platform: Seq<char>,
    i: int,
    ts: Tenants,
    p: Seq<char>,
    t: Seq<char>,
)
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

/// What dropping `tenant` from a platform's tenants does: the first tenant by
/// that name goes (`found`, at `j`), and every other lookup answers as it did;
/// the platform keeps a tenant exactly when one was not `tenant`.
proof fn lemma_remove_tenant(ts: Tenants, tenant: Seq<char>, found: Option<usize>, new_ts: Tenants)
    requires
        forall|a: int, b: int|
            0 <= a < b < ts.len() ==> (#[trigger] ts[a]).0 != (#[trigger] ts[b]).0,
        found is Some ==> found->Some_0 < ts.len() && ts[found->Some_0 as int].0 == tenant && (
        forall|k: int| 0 <= k < found->Some_0 ==> (#[trigger] ts[k]).0 != tenant) && new_ts
            == ts.remove(found->Some_0 as int),
        found is None ==> (forall|k: int| 0 <= k < ts.len() ==> (#[trigger] ts[k]).0 != tenant),
        found is None ==> new_ts == ts,
    ensures
        forall|t: Seq<char>| #[trigger]
            tenant_id(new_ts, t) == if t == tenant {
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
        assert forall|t: Seq<char>| #[trigger]
            tenant_id(new_ts, t) == if t == tenant {
                None
            } else {
                tenant_id(ts, t)
            } by {
            lemma_tenant_id_remove(ts, tenant, j, t);
        }
        assert(new_ts.len() == ts.len() - 1);
        if new_ts.len() > 0 {
            let k = if j == 0 {
                1
            } else {
                0
            };
            assert(0 <= k < ts.len() && k != j);
            assert(ts[k].0 != tenant);
        }
    } else {
        assert forall|t: Seq<char>| #[trigger]
            tenant_id(new_ts, t) == if t == tenant {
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

// ---- Lemmas about text. ----
/// Trimming the start leaves a suffix that does not start with white space.
proof fn lemma_trim_start_shape(s: Seq<char>)
    ensures
        trim_start(s).len() <= s.len(),
        trim_start(s).len() == 0 || !is_white_space(trim_start(s)[0]),
        trim_start(s) == s.skip(s.len() - trim_start(s).len()),
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        lemma_trim_start_shape(s.skip(1));
        assert(s.skip(1).skip(s.skip(1).len() - trim_start(s.skip(1)).len()) =~= s.skip(
            s.len() - trim_start(s).len(),
        ));
    } else {
        assert(s.skip(0) =~= s);
    }
}

/// Trimming the end leaves a prefix that does not end with white space.
proof fn lemma_trim_end_shape(s: Seq<char>)
    ensures
        trim_end(s).len() <= s.len(),
        trim_end(s).len() == 0 || !is_white_space(trim_end(s).last()),
        trim_end(s) == s.take(trim_end(s).len() as int),
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s.last()) {
        lemma_trim_end_shape(s.drop_last());
        assert(s.drop_last().take(trim_end(s.drop_last()).len() as int) =~= s.take(
            trim_end(s).len() as int,
        ));
    } else {
        assert(s.take(s.len() as int) =~= s);
    }
}

/// Text that neither starts nor ends with white space is its own trim.
proof fn lemma_trim_plain(s: Seq<char>)
    requires
        s.len() == 0 || (!is_white_space(s[0]) && !is_white_space(s.last())),
    ensures
        trimmed(s) == s,
{
    assert(trim_start(s) == s);
    assert(trim_end(s) == s);
}

/// Trimming twice is trimming once.
proof fn lemma_trim_idempotent(s: Seq<char>)
    ensures
        trimmed(trimmed(s)) == trimmed(s),
{
    let a = trim_start(s);
    let b = trim_end(a);
    lemma_trim_start_shape(s);
    lemma_trim_end_shape(a);
    if b.len() > 0 {
        assert(b[0] == a[0]);
    }
    lemma_trim_plain(b);
}

/// A number's decimal text has the shape of a kind that takes numbers. Such a
/// kind is `Int`, whose shape is a canonical decimal, or text without a
/// pattern, which takes any text. Trusted: docs/internal/proofs.md.
#[verifier::external_body]
proof fn axiom_decimal_shaped(kind: IdKind, number: nat)
    requires
        takes_numbers(kind),
        number <= i64::MAX,
    ensures
        shaped(kind, decimal_text(number)),
{
}

/// Digits are their own trim, and not blank.
proof fn lemma_digits_trimmed(s: Seq<char>)
    requires
        is_digits(s),
    ensures
        trimmed(s) == s,
{
    assert(48 <= (s[0] as u32) <= 57);
    assert(48 <= (s[s.len() - 1] as u32) <= 57);
    assert(!is_white_space(s[0]));
    assert(!is_white_space(s.last()));
    lemma_trim_plain(s);
}

// ---- Lookups under `unique`. ----
/// With each platform and tenant listed once, the shard stores for a pair
/// what the platform's entry binds the tenant to.
proof fn lemma_stored_at(m: Model, i: int, p: Seq<char>, t: Seq<char>)
    requires
        unique(m),
        0 <= i < m.len(),
        m[i].0 == p,
    ensures
        stored(m, p, t) == tenant_id(m[i].1, t),
        lists(m, p),
{
    assert forall|k: int| 0 <= k < i implies (#[trigger] m[k]).0 != p by {
        assert(m[k].0 != m[i].0);
    }
    lemma_stored_skip(m, p, t, i);
    assert(m.skip(i)[0] == m[i]);
}

/// A platform no entry names stores nothing and is not listed.
proof fn lemma_stored_absent(m: Model, p: Seq<char>, t: Seq<char>)
    requires
        forall|k: int| 0 <= k < m.len() ==> (#[trigger] m[k]).0 != p,
    ensures
        stored(m, p, t) is None,
        !lists(m, p),
{
    lemma_stored_skip(m, p, t, m.len() as int);
    assert(m.skip(m.len() as int) =~= Model::empty());
}

/// With each tenant listed once, a tenant's id is the one its entry binds.
proof fn lemma_tenant_at(ts: Tenants, j: int, t: Seq<char>)
    requires
        forall|a: int, b: int|
            0 <= a < b < ts.len() ==> (#[trigger] ts[a]).0 != (#[trigger] ts[b]).0,
        0 <= j < ts.len(),
        ts[j].0 == t,
    ensures
        tenant_id(ts, t) == Some(ts[j].1),
{
    assert forall|k: int| 0 <= k < j implies (#[trigger] ts[k]).0 != t by {
        assert(ts[k].0 != ts[j].0);
    }
    lemma_tenant_id_skip(ts, t, j);
    assert(ts.skip(j)[0] == ts[j]);
}

/// A tenant no entry names has no id.
proof fn lemma_tenant_absent(ts: Tenants, t: Seq<char>)
    requires
        forall|k: int| 0 <= k < ts.len() ==> (#[trigger] ts[k]).0 != t,
    ensures
        tenant_id(ts, t) is None,
{
    lemma_tenant_id_skip(ts, t, ts.len() as int);
    assert(ts.skip(ts.len() as int) =~= Tenants::empty());
}

/// `lists` is "some entry names the platform".
proof fn lemma_lists_exists(m: Model, p: Seq<char>)
    ensures
        lists(m, p) == (exists|i: int| 0 <= i < m.len() && (#[trigger] m[i]).0 == p),
    decreases m.len(),
{
    if m.len() > 0 {
        let rest = m.skip(1);
        lemma_lists_exists(rest, p);
        if lists(m, p) {
            if m[0].0 != p {
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == p;
                assert(m[i + 1] == rest[i]);
            }
        }
        if exists|i: int| 0 <= i < m.len() && (#[trigger] m[i]).0 == p {
            let i = choose|i: int| 0 <= i < m.len() && (#[trigger] m[i]).0 == p;
            if i > 0 {
                assert(rest[i - 1] == m[i]);
            }
        }
    }
}

/// With each platform and tenant listed once: the shard stores `id` for a
/// pair exactly when an entry binds it.
proof fn lemma_stored_entries(m: Model, p: Seq<char>, t: Seq<char>)
    requires
        unique(m),
    ensures
        forall|i: int, j: int|
            0 <= i < m.len() && 0 <= j < m[i].1.len() && (#[trigger] m[i].1[j]).0 == t && m[i].0
                == p ==> stored(m, p, t) == Some(m[i].1[j].1),
        stored(m, p, t) is Some ==> exists|i: int, j: int|
            0 <= i < m.len() && 0 <= j < m[i].1.len() && (#[trigger] m[i].1[j]) == (
                t,
                stored(m, p, t)->Some_0,
            ) && m[i].0 == p,
{
    assert forall|i: int, j: int|
        0 <= i < m.len() && 0 <= j < m[i].1.len() && (#[trigger] m[i].1[j]).0 == t && m[i].0
            == p implies stored(m, p, t) == Some(m[i].1[j].1) by {
        lemma_stored_at(m, i, p, t);
        lemma_tenant_at(m[i].1, j, t);
    }
    if exists|i: int| 0 <= i < m.len() && (#[trigger] m[i]).0 == p {
        let i = choose|i: int| 0 <= i < m.len() && (#[trigger] m[i]).0 == p;
        lemma_stored_at(m, i, p, t);
        let ts = m[i].1;
        if exists|j: int| 0 <= j < ts.len() && (#[trigger] ts[j]).0 == t {
            let j = choose|j: int| 0 <= j < ts.len() && (#[trigger] ts[j]).0 == t;
            lemma_tenant_at(ts, j, t);
            assert(m[i].1[j] == (t, stored(m, p, t)->Some_0));
        } else {
            lemma_tenant_absent(ts, t);
        }
    } else {
        lemma_stored_absent(m, p, t);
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

/// `after` is `before` with row `i` dropped (`dropped`), or with its tenants
/// replaced by ones that are listed once, not empty, and loadable for the
/// platform: either keeps a loadable shard loadable.
proof fn lemma_loadable_rows(before: Model, after: Model, i: int, dropped: bool)
    requires
        loadable(before),
        0 <= i < before.len(),
        dropped ==> after == before.remove(i),
        !dropped ==> after.len() == before.len() && after[i].0 == before[i].0 && after[i].1.len()
            > 0 && (forall|k: int| 0 <= k < after.len() && k != i ==> after[k] == before[k]) && (
        forall|a: int, b: int|
            0 <= a < b < after[i].1.len() ==> (#[trigger] after[i].1[a]).0 != (
            #[trigger] after[i].1[b]).0) && (forall|j: int|
            0 <= j < after[i].1.len() ==> tenant_ok((#[trigger] after[i].1[j]).0) && id_ok(
                after[i].0,
                after[i].1[j].1,
            )),
    ensures
        loadable(after),
{
    // Each row of `after` is a row of `before`, but for `i`'s tenants.
    let src = |k: int|
        if dropped && k >= i {
            k + 1
        } else {
            k
        };
    assert forall|k: int| 0 <= k < after.len() implies (#[trigger] after[k]).0 == before[src(k)].0
        && (k != i || dropped ==> after[k] == before[src(k)]) by {}
    assert forall|k: int, l: int| 0 <= k < l < after.len() implies (#[trigger] after[k]).0 != (
    #[trigger] after[l]).0 by {
        assert(before[src(k)].0 != before[src(l)].0);
    }
    assert forall|k: int, a: int, b: int|
        0 <= k < after.len() && 0 <= a < b < (#[trigger] after[k]).1.len() implies (
    #[trigger] after[k].1[a]).0 != (#[trigger] after[k].1[b]).0 by {
        if k != i || dropped {
            assert(before[src(k)].1[a].0 != before[src(k)].1[b].0);
        }
    }
    assert forall|k: int| 0 <= k < after.len() implies (#[trigger] after[k]).1.len() > 0 by {
        if k != i || dropped {
            assert(before[src(k)].1.len() > 0);
        }
    }
    assert forall|k: int| 0 <= k < after.len() implies stores_spec(#[trigger] after[k].0) by {
        assert(stores_spec(before[src(k)].0));
    }
    assert forall|k: int, j: int|
        0 <= k < after.len() && 0 <= j < (#[trigger] after[k]).1.len() implies tenant_ok(
        (#[trigger] after[k].1[j]).0,
    ) && id_ok(after[k].0, after[k].1[j].1) by {
        if k != i || dropped {
            assert(after[k].1[j] == before[src(k)].1[j]);
        }
    }
}

// ---- `load` after `render`, over the model. ----
/// `a` before `b`, by code point and then by length: the order of
/// serde_json's map (a `BTreeMap<String, _>`), in which `render` writes the
/// keys.
pub open spec fn key_lt(a: Seq<char>, b: Seq<char>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        b.len() > 0
    } else if b.len() == 0 {
        false
    } else if a[0] != b[0] {
        (a[0] as u32) < (b[0] as u32)
    } else {
        key_lt(a.skip(1), b.skip(1))
    }
}

/// No key is before itself.
proof fn lemma_key_lt_irreflexive(a: Seq<char>)
    ensures
        !key_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_key_lt_irreflexive(a.skip(1));
    }
}

/// Each key before every later one.
pub open spec fn sorted_keys<V>(s: Seq<(Seq<char>, V)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> key_lt(#[trigger] s[i].0, #[trigger] s[j].0)
}

/// `ts` binds `e.0` to `e.1`.
pub open spec fn holds(ts: Tenants, e: (Seq<char>, Seq<char>)) -> bool {
    exists|l: int| 0 <= l < ts.len() && #[trigger] ts[l] == e
}

/// `a` and `b` bind the same tenants to the same ids, in any order.
pub open spec fn same_entries(a: Tenants, b: Tenants) -> bool {
    &&& forall|j: int| 0 <= j < a.len() ==> holds(b, #[trigger] a[j])
    &&& forall|l: int| 0 <= l < b.len() ==> holds(a, #[trigger] b[l])
}

/// `s` has a platform called `e.0` with the tenants of `e.1`.
pub open spec fn has_match(s: Model, e: (Seq<char>, Tenants)) -> bool {
    exists|k: int| 0 <= k < s.len() && (#[trigger] s[k]).0 == e.0 && same_entries(e.1, s[k].1)
}

/// `r` is the platforms `render` writes for `m` as `load` reads them from
/// the text, in the text's order: the same platforms, each with the same
/// tenants and ids, every map sorted by key.
pub open spec fn rendered(m: Model, r: Model) -> bool {
    &&& sorted_keys(r)
    &&& forall|k: int| 0 <= k < r.len() ==> sorted_keys(#[trigger] r[k].1)
    &&& forall|i: int| 0 <= i < m.len() ==> has_match(r, #[trigger] m[i])
    &&& forall|k: int| 0 <= k < r.len() ==> has_match(m, #[trigger] r[k])
}

/// The platforms that have a tenant, in order (`read_platforms` keeps no
/// other).
pub open spec fn kept(r: Model) -> Model
    decreases r.len(),
{
    if r.len() == 0 {
        r
    } else if r.last().1.len() > 0 {
        kept(r.drop_last()).push(r.last())
    } else {
        kept(r.drop_last())
    }
}

/// What `load` makes of the platforms it reads, in the text's order
/// (`read_platforms`, `read_tenants`, `tenant_problem`): nothing, an error,
/// when a platform stores no ids or a tenant or id is refused; else the
/// platforms that have a tenant.
pub open spec fn read_back(r: Model) -> Option<Model> {
    if (forall|k: int| 0 <= k < r.len() ==> stores_spec(#[trigger] r[k].0)) && (forall|
        k: int,
        j: int,
    |
        0 <= k < r.len() && 0 <= j < (#[trigger] r[k]).1.len() ==> tenant_ok(
            (#[trigger] r[k].1[j]).0,
        ) && id_ok(r[k].0, r[k].1[j].1)) {
        Some(kept(r))
    } else {
        None
    }
}

/// With no platform empty, `kept` keeps them all.
proof fn lemma_kept_all(r: Model)
    requires
        none_empty(r),
    ensures
        kept(r) == r,
    decreases r.len(),
{
    if r.len() > 0 {
        let init = r.drop_last();
        assert forall|i: int| 0 <= i < init.len() implies (#[trigger] init[i]).1.len() > 0 by {
            assert(init[i] == r[i]);
        }
        lemma_kept_all(init);
        assert(r.last() == r[r.len() - 1]);
        assert(init.push(r.last()) =~= r);
    }
}

/// Every platform of `r` is one of `m`'s with the same entries: it stores
/// ids, has a tenant, and each tenant and id of it is one `m` accepts.
///
/// It requires only the conjuncts of `loadable(m)` and `rendered(m, r)` its
/// proof uses: given both whole, the solver instantiated their ordering and
/// uniqueness quantifiers for 96 s of the crate's 127 s (#2718). The same
/// holds for `lemma_rendered_lists`.
proof fn lemma_rendered_rows(m: Model, r: Model, k: int)
    requires
        none_empty(m),
        forall|i: int| 0 <= i < m.len() ==> stores_spec(#[trigger] m[i].0),
        forall|i: int, j: int|
            0 <= i < m.len() && 0 <= j < (#[trigger] m[i]).1.len() ==> tenant_ok(
                (#[trigger] m[i].1[j]).0,
            ) && id_ok(m[i].0, m[i].1[j].1),
        0 <= k < r.len(),
        has_match(m, r[k]),
    ensures
        stores_spec(r[k].0),
        r[k].1.len() > 0,
        forall|j: int|
            0 <= j < r[k].1.len() ==> tenant_ok((#[trigger] r[k].1[j]).0) && id_ok(
                r[k].0,
                r[k].1[j].1,
            ),
{
    assert(has_match(m, r[k]));
    let i = choose|i: int|
        0 <= i < m.len() && (#[trigger] m[i]).0 == r[k].0 && same_entries(r[k].1, m[i].1);
    assert(m[i].1.len() > 0);
    assert(holds(r[k].1, m[i].1[0]));
    assert forall|j: int| 0 <= j < r[k].1.len() implies tenant_ok((#[trigger] r[k].1[j]).0)
        && id_ok(r[k].0, r[k].1[j].1) by {
        assert(holds(m[i].1, r[k].1[j]));
        let l = choose|l: int| 0 <= l < m[i].1.len() && #[trigger] m[i].1[l] == r[k].1[j];
        assert(tenant_ok(m[i].1[l].0) && id_ok(m[i].0, m[i].1[l].1));
    }
}

/// What `render` writes is loadable: sorted keys are distinct.
proof fn lemma_rendered_loadable(m: Model, r: Model)
    requires
        loadable(m),
        rendered(m, r),
    ensures
        loadable(r),
{
    assert forall|k: int| 0 <= k < r.len() implies stores_spec(#[trigger] r[k].0) && r[k].1.len()
        > 0 by {
        lemma_rendered_rows(m, r, k);
    }
    assert forall|k: int, j: int|
        0 <= k < r.len() && 0 <= j < (#[trigger] r[k]).1.len() implies tenant_ok(
        (#[trigger] r[k].1[j]).0,
    ) && id_ok(r[k].0, r[k].1[j].1) by {
        lemma_rendered_rows(m, r, k);
    }
    assert forall|k: int, l: int| 0 <= k < l < r.len() implies (#[trigger] r[k]).0 != (
    #[trigger] r[l]).0 by {
        assert(key_lt(r[k].0, r[l].0));
        lemma_key_lt_irreflexive(r[k].0);
    }
    assert forall|k: int, a: int, b: int|
        0 <= k < r.len() && 0 <= a < b < (#[trigger] r[k]).1.len() implies (#[trigger] r[k].1[a]).0
        != (#[trigger] r[k].1[b]).0 by {
        assert(sorted_keys(r[k].1));
        assert(key_lt(r[k].1[a].0, r[k].1[b].0));
        lemma_key_lt_irreflexive(r[k].1[a].0);
    }
}

/// `s` has a platform called `p` that binds `e.0` to `e.1`.
pub open spec fn binds(s: Model, p: Seq<char>, e: (Seq<char>, Seq<char>)) -> bool {
    exists|k: int, l: int|
        0 <= k < s.len() && 0 <= l < s[k].1.len() && (#[trigger] s[k].1[l]) == e && s[k].0 == p
}

/// An entry of a platform `b` has a match for is in `b`.
proof fn lemma_entry_carried(a: Model, b: Model, i: int, j: int)
    requires
        0 <= i < a.len(),
        0 <= j < a[i].1.len(),
        has_match(b, a[i]),
    ensures
        binds(b, a[i].0, a[i].1[j]),
{
    let k = choose|k: int|
        0 <= k < b.len() && (#[trigger] b[k]).0 == a[i].0 && same_entries(a[i].1, b[k].1);
    assert(holds(b[k].1, a[i].1[j]));
    let l = choose|l: int| 0 <= l < b[k].1.len() && #[trigger] b[k].1[l] == a[i].1[j];
    assert(b[k].1[l] == a[i].1[j]);
}

/// A pair `a` stores is bound in `b`, when every platform of `a` has a
/// match there; so `b` stores it too.
proof fn lemma_stored_carried(a: Model, b: Model, p: Seq<char>, t: Seq<char>)
    requires
        unique(a),
        unique(b),
        forall|i: int| 0 <= i < a.len() ==> has_match(b, #[trigger] a[i]),
        stored(a, p, t) is Some,
    ensures
        stored(b, p, t) == stored(a, p, t),
{
    lemma_stored_entries(a, p, t);
    lemma_stored_entries(b, p, t);
    let id = stored(a, p, t)->Some_0;
    let (i, j) = choose|i: int, j: int|
        0 <= i < a.len() && 0 <= j < a[i].1.len() && (#[trigger] a[i].1[j]) == (t, id) && a[i].0
            == p;
    lemma_entry_carried(a, b, i, j);
    let (k, l) = choose|k: int, l: int|
        0 <= k < b.len() && 0 <= l < b[k].1.len() && (#[trigger] b[k].1[l]) == a[i].1[j] && b[k].0
            == a[i].0;
    assert(b[k].1[l].0 == t && b[k].0 == p);
}

/// What `render` writes binds each pair as the shard does.
proof fn lemma_rendered_stored(m: Model, r: Model, p: Seq<char>, t: Seq<char>)
    requires
        unique(m),
        unique(r),
        rendered(m, r),
    ensures
        stored(r, p, t) == stored(m, p, t),
{
    if stored(m, p, t) is Some {
        lemma_stored_carried(m, r, p, t);
    } else if stored(r, p, t) is Some {
        lemma_stored_carried(r, m, p, t);
    }
}

/// What `render` writes lists the shard's platforms.
proof fn lemma_rendered_lists(m: Model, r: Model, p: Seq<char>)
    requires
        forall|i: int| 0 <= i < m.len() ==> has_match(r, #[trigger] m[i]),
        forall|k: int| 0 <= k < r.len() ==> has_match(m, #[trigger] r[k]),
    ensures
        lists(r, p) == lists(m, p),
{
    lemma_lists_exists(r, p);
    lemma_lists_exists(m, p);
    if exists|i: int| 0 <= i < m.len() && (#[trigger] m[i]).0 == p {
        let i = choose|i: int| 0 <= i < m.len() && (#[trigger] m[i]).0 == p;
        assert(has_match(r, m[i]));
        let k = choose|k: int|
            0 <= k < r.len() && (#[trigger] r[k]).0 == m[i].0 && same_entries(m[i].1, r[k].1);
        assert(r[k].0 == p);
    }
    if exists|k: int| 0 <= k < r.len() && (#[trigger] r[k]).0 == p {
        let k = choose|k: int| 0 <= k < r.len() && (#[trigger] r[k]).0 == p;
        assert(has_match(m, r[k]));
        let i = choose|i: int|
            0 <= i < m.len() && (#[trigger] m[i]).0 == r[k].0 && same_entries(r[k].1, m[i].1);
        assert(m[i].0 == p);
    }
}

/// `load` after `render` gives back the shard's bindings: whatever order
/// `render` writes them in, the platforms `load` reads from the text bind
/// every platform and tenant to the id the shard does, list the same
/// platforms, and are loadable again, given a loadable shard (each platform
/// and tenant listed once, every platform with a tenant and one that stores
/// ids, every tenant trimmed and not empty, every id of its platform's
/// shape: what `Shard::set` and `Shard::remove` keep). Over the model: the
/// JSON text between them is serde_json's (docs/internal/proofs.md).
pub proof fn lemma_load_after_render(m: Model, r: Model)
    requires
        loadable(m),
        rendered(m, r),
    ensures
        read_back(r) == Some(r),
        loadable(r),
        forall|p: Seq<char>, t: Seq<char>| #[trigger] stored(r, p, t) == stored(m, p, t),
        forall|p: Seq<char>| #[trigger] lists(r, p) == lists(m, p),
{
    lemma_rendered_loadable(m, r);
    lemma_kept_all(r);
    assert forall|p: Seq<char>, t: Seq<char>| #[trigger] stored(r, p, t) == stored(m, p, t) by {
        lemma_rendered_stored(m, r, p, t);
    }
    assert forall|p: Seq<char>| #[trigger] lists(r, p) == lists(m, p) by {
        lemma_rendered_lists(m, r, p);
    }
}

/// `.json`.
pub open spec fn json_suffix() -> Seq<char> {
    seq!['.', 'j', 's', 'o', 'n']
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

impl StateError {
    /// An error of *code* with *message*.
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    pub(crate) fn shape(path: &Path, detail: &str) -> Self {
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
    canonical(value).ok_or_else(|| not_a_uuid(value))
}

/// `deployment_state_shape`: *value* names no shard.
pub(crate) fn not_a_uuid(value: &str) -> StateError {
    StateError::new(
        "deployment_state_shape",
        format!("{value:?} is not a UUID, so it cannot name a deployment state shard"),
    )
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

/// The UUID a shard file is named after, which must be a lowercase canonical
/// one, and `expected` when that is given.
pub(crate) fn shard_stem(path: &Path, expected: Option<&str>) -> Result<String, StateError> {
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
    objects: &mut serde_json::Map<String, serde_json::Value>,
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
        let entries = read_tenants(path, &platform, tenants, ordered.get(&platform), objects)?;
        if !entries.is_empty() {
            platforms.insert(platform, entries);
        }
    }
    Ok(platforms)
}

/// One platform's tenants and their external ids, in the order the file
/// writes them (`order`, when the file's own order could be read). A Sysdig
/// binding in the object form goes to *objects* too, by tenant.
pub(crate) fn read_tenants(
    path: &Path,
    platform: &str,
    tenants: &serde_json::Map<String, serde_json::Value>,
    order: Option<&IndexMap<String, serde_json::Value>>,
    objects: &mut serde_json::Map<String, serde_json::Value>,
) -> Result<IndexMap<String, String>, StateError> {
    let order = order.map(|tenants| tenants.keys().cloned().collect::<Vec<String>>());
    let names: Vec<String> = order.unwrap_or_else(|| tenants.keys().cloned().collect());
    let mut entries: IndexMap<String, String> = IndexMap::new();
    for tenant in names {
        let Some(value) = tenants.get(&tenant) else {
            continue;
        };
        let (external_id, object) = if platform == super::sysdig::PLATFORM {
            let (id, recorded) = super::sysdig::read(value).map_err(|problem| {
                StateError::shape(path, &format!("platforms.{platform}.{tenant} {problem}"))
            })?;
            let object = super::sysdig::object(&id, &recorded);
            (id, Some(object))
        } else {
            let serde_json::Value::String(external_id) = value else {
                return Err(StateError::shape(
                    path,
                    &format!(
                        "platforms.{platform}.{tenant} is {}, not a string",
                        json_kind(value)
                    ),
                ));
            };
            (external_id.clone(), None)
        };
        let external_id = &external_id;
        // The checks are `tenant_problem`'s, proved to accept exactly a
        // trimmed, non-empty tenant and an id of the platform's shape.
        match tenant_problem(platform, &tenant, external_id) {
            None => {}
            Some(TenantProblem::Empty) => {
                return Err(StateError::shape(
                    path,
                    &format!("platforms.{platform} has an empty tenant name"),
                ));
            }
            Some(TenantProblem::Spaced) => {
                return Err(StateError::shape(
                    path,
                    &format!(
                        "platforms.{platform} tenant {tenant:?} has surrounding whitespace; \
                         the key must be the tenant name exactly ({:?})",
                        tenant.trim()
                    ),
                ));
            }
            Some(TenantProblem::Id(error)) => {
                return Err(StateError::shape(
                    path,
                    &format!("platforms.{platform}.{tenant}: {}", error.message),
                ));
            }
        }
        if let Some(object) = object {
            objects.insert(tenant.clone(), object);
        }
        entries.insert(tenant, external_id.clone());
    }
    Ok(entries)
}

/// What a JSON value is, as a message names it: `null`, `a boolean`,
/// `a number`, `a string`, `an array`, `an object`.
pub(crate) fn json_kind(value: &serde_json::Value) -> &'static str {
    match value {
        serde_json::Value::Null => "null",
        serde_json::Value::Bool(_) => "a boolean",
        serde_json::Value::Number(_) => "a number",
        serde_json::Value::String(_) => "a string",
        serde_json::Value::Array(_) => "an array",
        serde_json::Value::Object(_) => "an object",
    }
}

/// The file names directly in *dir* that look like shards (`*.json`, any
/// case).
pub(crate) fn shard_entries(fs: &dyn FileSystem, dir: &Path) -> Vec<String> {
    fs.read_dir(dir).map(shard_names).unwrap_or_default()
}

/// The names of *entries* that look like shards (`*.json`, any case).
// unproved(pending #5279): the names that end in `.json` in any case, each once, in order
pub(crate) fn shard_names(entries: Vec<DirEntry>) -> Vec<String> {
    entries
        .into_iter()
        .filter_map(|entry| entry.file_name.into_string().ok())
        .filter(|name| name.to_lowercase().ends_with(".json"))
        .collect()
}

/// Whether nothing is at `path` any more: a file that did not read because
/// another tenant of the run removed it since it was listed (#6018).
// unproved(pending #5279): true only where nothing is there, never where it cannot be told
pub(crate) fn gone(fs: &dyn FileSystem, path: &Path) -> bool {
    matches!(fs.kind_if_present(path), Ok(None))
}

/// Refuses when `path`, which `dir`'s listing does not hold, may be there all
/// the same: it cannot be read, or `dir` is there and cannot be listed.
// unproved(pending #5279): `Ok` only where the folder lists or is not there
pub(crate) fn surely_absent(
    fs: &dyn FileSystem,
    dir: &Path,
    path: &Path,
) -> Result<(), StateError> {
    let refused = |at: &Path, error: &std::io::Error| {
        StateError::shape(at, &format!("cannot be read: {error}"))
    };
    fs.kind_if_present(path)
        .map_err(|error| refused(path, &error))?;
    fs.read_dir_if_present(dir)
        .map(|_| ())
        .map_err(|error| refused(dir, &error))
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
pub(crate) fn json_stem(name: &str) -> &str {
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
    // unproved(pending #5279): an empty shard only where the rule's file is not there
    pub fn load(
        fs: &dyn FileSystem,
        workspace: &Path,
        object_uuid: &str,
    ) -> Result<Self, StateError> {
        let (canonical, name) = shard_name(object_uuid).ok_or_else(|| not_a_uuid(object_uuid))?;
        let dir = state_dir(workspace);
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
        if entries.contains(&name) && fs.is_file(&path) {
            let read = Self::from_file(fs, &path, Some(&canonical));
            if read.is_ok() || !gone(fs, &path) {
                return read;
            }
        }
        // Absent only when nothing is there: a shard that cannot be read
        // is never "not deployed".
        surely_absent(fs, &dir, &path)?;
        Ok(Self {
            path,
            object_uuid: canonical,
            platforms: IndexMap::new(),
            sysdig: serde_json::Map::new(),
            extra: serde_json::Map::new(),
            exists: false,
        })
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
        let mut sysdig = serde_json::Map::new();
        let platforms = read_platforms(path, &text, raw, &mut sysdig)?;
        let extra = payload
            .iter()
            .filter(|(key, _)| !ROOT_KEYS.contains(&key.as_str()))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        Ok(Self {
            path: path.to_path_buf(),
            object_uuid: object_uuid.to_owned(),
            platforms,
            sysdig,
            extra,
            exists: true,
        })
    }

    /// The file's text: sorted keys, a two-space indent, one trailing new
    /// line (`render`).
    ///
    /// # Errors
    ///
    /// When the payload does not serialise, or a Sysdig id has no binding
    /// object to write (it was set without [`Shard::set_sysdig`]): never an
    /// empty file, or one the next read refuses, in its place.
    pub fn render(&self) -> std::io::Result<String> {
        let mut payload = self.extra.clone();
        payload.insert("schema".into(), SCHEMA_ID.into());
        payload.insert("object_uuid".into(), self.object_uuid.clone().into());
        let mut platforms = serde_json::Map::new();
        for (platform, tenants) in &self.platforms {
            let mut bindings = serde_json::Map::new();
            for (tenant, id) in tenants {
                bindings.insert(tenant.clone(), self.binding_json(platform, tenant, id)?);
            }
            platforms.insert(platform.clone(), serde_json::Value::Object(bindings));
        }
        payload.insert("platforms".into(), serde_json::Value::Object(platforms));
        let mut text = pretty_state(&serde_json::Value::Object(payload))?;
        text.push('\n');
        Ok(text)
    }
}

/// The shard's platforms and tenants in the file's order (serde_json's map
/// sorts its keys; a shard keeps them as written).
pub(crate) fn ordered_platforms(
    text: &str,
) -> Option<IndexMap<String, IndexMap<String, serde_json::Value>>> {
    #[derive(serde::Deserialize)]
    struct Ordered {
        platforms: IndexMap<String, IndexMap<String, serde_json::Value>>,
    }
    let ordered: Ordered = serde_json::from_str(text).ok()?;
    Some(ordered.platforms)
}

/// The platforms in the file's order, any the ordered read missed after.
pub(crate) fn ordered_keys(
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
pub(crate) fn pretty_state(value: &serde_json::Value) -> std::io::Result<String> {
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

    /// Removing one of a platform's tenants keeps the platform and its other tenants; removing
    /// the last drops the platform.
    #[test]
    fn a_platform_stays_while_it_has_a_tenant() {
        let dir = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        for tenant in ["lab", "prod"] {
            shard
                .set(
                    "crowdstrike",
                    tenant,
                    &ExternalId::Text(format!("{tenant}-id")),
                )
                .unwrap();
        }
        assert_eq!(
            shard.remove("crowdstrike", "lab").as_deref(),
            Some("lab-id")
        );
        let tenants: Vec<(&str, &str)> = shard.platforms["crowdstrike"]
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        assert_eq!(tenants, [("prod", "prod-id")]);
        assert_eq!(
            shard.remove("crowdstrike", "prod").as_deref(),
            Some("prod-id")
        );
        assert!(shard.platforms.is_empty());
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
            refused(&shard_text(r#"{"sentinel_one": {"t": "01"}}"#))
                .message
                .contains("platforms.sentinel_one.t: sentinel_one external id \"01\"")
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

    /// The trusted `axiom_decimal_shaped`: a number a platform takes as a
    /// number is stored as text it takes as an id (#2628).
    #[test]
    fn a_number_a_platform_takes_is_stored_as_an_id_it_reads_back() {
        let mut platforms = crate::state::state_platforms();
        platforms.extend(["acme_plugin", PATTERNED]);
        for platform in platforms {
            for number in [0, 1, 7, 42, 1_000_000, i64::MAX, -1] {
                if let Ok(stored) = normalise_external_id(platform, &ExternalId::Int(number)) {
                    assert_eq!(stored, number.to_string());
                    assert_eq!(
                        normalise_external_id(platform, &ExternalId::Text(stored.clone())),
                        Ok(stored),
                        "{platform}"
                    );
                }
            }
        }
    }

    proptest::proptest! {
        /// `load` after `render` gives back what `set` and `remove` left
        /// (the cross-check of `lemma_load_after_render`'s model of the
        /// JSON text between them).
        #[test]
        fn load_after_render_gives_back_the_bindings(
            ops in proptest::collection::vec(
                (
                    proptest::bool::ANY,
                    proptest::sample::select(vec!["sentinel_one", "carbon_black_cloud", "crowdstrike", "acme"]),
                    proptest::sample::select(vec!["a", " b ", "\u{e9}", "lab", "Z"]),
                    0i64..40,
                ),
                0..24,
            ),
        ) {
            let fs = MemoryFs::new();
            let mut shard = Shard::load(&fs, Path::new("/ws"), UUID).unwrap();
            for (set, platform, tenant, number) in &ops {
                if *set {
                    let id = if number % 2 == 0 {
                        ExternalId::Int(*number)
                    } else {
                        ExternalId::Text(format!("id{number}"))
                    };
                    let _ = shard.set(platform, tenant, &id);
                } else {
                    let _ = shard.remove(platform, tenant);
                }
            }
            let path = state_dir(Path::new("/ws")).join(format!("{UUID}.json"));
            fs.write(&path, shard.render().unwrap());
            let read = Shard::from_file(&fs, &path, Some(UUID)).unwrap();
            for (_, platform, tenant, _) in &ops {
                proptest::prop_assert_eq!(read.get(platform, tenant), shard.get(platform, tenant));
            }
            let mut listed: Vec<&String> = shard.platforms.keys().collect();
            listed.sort();
            let reread: Vec<&String> = read.platforms.keys().collect();
            proptest::prop_assert_eq!(reread, listed);
        }
    }

    #[test]
    fn the_recorded_rules_are_listed_by_uuid() {
        let fs = MemoryFs::new();
        let folder = state_dir(Path::new("/ws"));
        let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        fs.write(
            folder.join(format!("{UUID}.json")),
            shard_text(r#"{"sentinel_one": {"lab": "42"}}"#),
        );
        fs.write(folder.join(format!("{other}.JSON")), "{ not json");
        fs.write(folder.join("notes.json"), "{}");
        let mut uuids = vec![UUID.to_owned(), other.to_owned()];
        uuids.sort();
        assert_eq!(recorded_uuids(&fs, Path::new("/ws")), uuids);
        assert_eq!(
            recorded(&fs, Path::new("/ws"), "sentinel_one", " lab "),
            [UUID.to_owned()]
        );
        assert!(recorded(&fs, Path::new("/ws"), "sentinel_one", "other").is_empty());
        assert!(recorded_uuids(&fs, Path::new("/nowhere")).is_empty());
    }

    #[test]
    fn a_name_shorter_than_its_suffix_has_no_stem() {
        assert_eq!(json_stem_len(&['a', '.', 'j', 's']), None);
        assert_eq!(json_stem_len(&['.', 'j', 's', 'o', 'n']), Some(0));
    }

    #[test]
    fn a_shard_read_as_another_rules_is_refused() {
        let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        let path = Path::new("/ws").join(format!("{UUID}.json"));
        assert_eq!(shard_stem(&path, Some(UUID)).unwrap(), UUID);
        let error = shard_stem(&path, Some(other)).unwrap_err();
        assert_eq!(error.code, "deployment_state_uuid_mismatch");
        assert_eq!(
            error.message,
            format!("{} is not the shard of rule {other}", path.display())
        );
    }
}
