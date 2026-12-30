//! Microsoft Sentinel: a rule as the `Microsoft.SecurityInsights/alertRules`
//! PUT body for one tenant: `kind` and camelCase `properties`, unset fields
//! left out, keys in the order this module builds them, which the compile
//! corpus holds byte for byte (`tests/golden/payloads/`, this crate's
//! `tests/payload_corpus.rs`).

#[cfg(verus_keep_ghost)]
use crate::unique::distinct;
use crate::unique::push_unique;
#[cfg(verus_keep_ghost)]
use crate::unique::{
    first_seen, lemma_contains_push, lemma_first_seen_distinct, lemma_first_seen_members,
    lemma_first_seen_push, texts,
};
use opentide_schema::objects::platform::SentinelConfig;
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::sentinel::SentinelTechnique;
use opentide_schema::objects::platform::sentinel::{
    SentinelAlert, SentinelAlertGrouping, SentinelCustomDetails, SentinelDynamicProperties,
    SentinelEntityMapping, SentinelGrouping, SentinelMappingEntry, SentinelScheduling,
    SentinelTemplate, SentinelTrigger, Suppression,
};
use opentide_schema::platforms::PlatformId;
use opentide_schema::vocab::sentinel::SentinelAttack;
#[cfg(verus_keep_ghost)]
use opentide_schema::vocab::technique::{has_dot, parent_spec};
use opentide_schema::vocab::technique::{is_sub_technique, parent};
use vstd::prelude::*;

use crate::Context;
use crate::deploy;
use crate::duration;
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::microsoft_defender::strings_are;
use crate::microsoft_defender::texts_of;
#[cfg(verus_keep_ghost)]
use crate::request::{
    filled_or, members_at, only, same_but, text_at, text_set, value_of, whole_at,
};
use crate::request::{put, put_members, put_text, put_whole};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::{self, set};

/// The platform's display name, in messages.
pub const DISPLAY: &str = "Sentinel";

/// The ARM `AttackTactic` values.
const TACTICS: [&str; 17] = [
    "Reconnaissance",
    "ResourceDevelopment",
    "InitialAccess",
    "Execution",
    "Persistence",
    "PrivilegeEscalation",
    "DefenseEvasion",
    "CredentialAccess",
    "Discovery",
    "LateralMovement",
    "Collection",
    "Exfiltration",
    "CommandAndControl",
    "Impact",
    "PreAttack",
    "ImpairProcessControl",
    "InhibitResponseFunction",
];

/// Title case: the first letter of each run of letters upper case, the rest
/// lower case.
fn title(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut in_word = false;
    for c in text.chars() {
        if c.is_alphabetic() {
            if in_word {
                out.extend(c.to_lowercase());
            } else {
                out.extend(c.to_uppercase());
            }
            in_word = true;
        } else {
            out.push(c);
            in_word = false;
        }
    }
    out
}

/// The Sentinel tactic of an `att&ck` stage: ATT&CK v19's
/// Stealth and Defense Impairment, and ICS's Evasion, are `DefenseEvasion`.
pub fn tactic(stage: &str) -> Option<&'static str> {
    let name = title(stage).replace(' ', "");
    let name = name.trim();
    let name = match name {
        "Stealth" | "DefenseImpairment" | "Evasion" => "DefenseEvasion",
        other => other,
    };
    TACTICS.iter().find(|tactic| **tactic == name).copied()
}

/// ATT&CK ids split into the ARM `techniques` (each id's parent) and
/// `subTechniques` lists, both de-duplicated in order (`split_techniques`).
/// The techniques are the parents of the ids, each once in the order first
/// seen; the sub-techniques are the ids that hold a `.`, each once in the
/// same way; so every sub-technique's parent is among the techniques.
#[verus_spec(r =>
    ensures
        texts(r.0@) == first_seen(parents_source(texts(ids@))),
        texts(r.1@) == first_seen(subs_source(texts(ids@))),
        distinct(texts(r.0@)),
        distinct(texts(r.1@)),
        forall|k: int|
            0 <= k < ids@.len() ==> texts(r.0@).contains(parent_spec((#[trigger] ids@[k])@)),
        forall|i: int|
            0 <= i < r.1@.len() ==> texts(r.0@).contains(parent_spec((#[trigger] r.1@[i])@)),
        forall|i: int|
            0 <= i < r.1@.len() ==> has_dot((#[trigger] r.1@[i])@) && texts(ids@).contains(
                r.1@[i]@,
            ),
)]
pub fn split_techniques(ids: &[String]) -> (Vec<String>, Vec<String>) {
    let mut techniques: Vec<String> = Vec::new();
    let mut subs: Vec<String> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= ids@.len(),
            texts(techniques@) == first_seen(parents_source(texts(ids@.take(k as int)))),
            texts(subs@) == first_seen(subs_source(texts(ids@.take(k as int)))),
        decreases ids.len() - k,
    ))]
    while k < ids.len() {
        let id = &ids[k];
        proof_decl! { let ghost before = texts(ids@.take(k as int)); }
        proof! {
            assert(texts(ids@.take(k as int + 1)) =~= before.push(id@));
            assert(before.push(id@).drop_last() =~= before);
            assert(before.push(id@).last() == id@);
            lemma_first_seen_push(parents_source(before), parent_spec(id@));
            if has_dot(id@) {
                lemma_first_seen_push(subs_source(before), id@);
            }
        }
        let head = parent(id);
        push_unique(&mut techniques, head);
        if is_sub_technique(id) {
            push_unique(&mut subs, id.clone());
        }
        k += 1;
    }
    proof! {
        let all = texts(ids@);
        assert(ids@.take(ids@.len() as int) =~= ids@);
        lemma_first_seen_distinct(parents_source(all));
        lemma_first_seen_distinct(subs_source(all));
        assert forall|k: int| 0 <= k < ids@.len() implies texts(techniques@).contains(
            parent_spec((#[trigger] ids@[k])@),
        ) by {
            lemma_parents_source_has(all, k);
            lemma_first_seen_members(parents_source(all), parent_spec(ids@[k]@));
        }
        assert forall|i: int| 0 <= i < subs@.len() implies texts(techniques@).contains(
            parent_spec((#[trigger] subs@[i])@),
        ) by {
            assert(texts(subs@)[i] == subs@[i]@);
            lemma_first_seen_members(subs_source(all), subs@[i]@);
            let j = choose|j: int| 0 <= j < subs_source(all).len() && subs_source(all)[j] == subs@[i]@;
            lemma_subs_parent_listed(all, j);
            lemma_first_seen_members(parents_source(all), parent_spec(subs@[i]@));
        }
        assert forall|i: int| 0 <= i < subs@.len() implies has_dot((#[trigger] subs@[i])@)
            && texts(ids@).contains(subs@[i]@) by {
            assert(texts(subs@)[i] == subs@[i]@);
            lemma_first_seen_members(subs_source(all), subs@[i]@);
            let j = choose|j: int| 0 <= j < subs_source(all).len() && subs_source(all)[j] == subs@[i]@;
            lemma_subs_source_members(all, j);
        }
    }
    (techniques, subs)
}

// unproved(library): `format!` names the field
#[verus_verify(external_body)]
fn missing(field: &str, requirement: &str) -> CompileError {
    let mut path = vec!["configurations", "sentinel"];
    path.extend(field.split('.'));
    CompileError::new(
        CompileCode::MissingField,
        format!("configurations.sentinel.{field} is missing"),
        Some(requirement),
    )
    .at(&path)
}

/// A duration as the API takes it; a duration it cannot read refuses the rule
/// ([`CompileError::invalid_rule`]), quoting the duration and what is accepted.
// unproved(no-decision): `duration::sentinel` converts, on `opentide-core`'s proved writer
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match iso_of(value@) {
            Some(sent) => r matches Ok(is) && is@ == sent,
            None => r is Err,
        },
)]
fn iso(value: &str) -> Result<String, CompileError> {
    duration::sentinel(value).map_err(|error| CompileError::invalid_rule(error.to_string()))
}

/// The code of the warning a technique newer than ATT&CK v18 earns.
pub const TECHNIQUE_NEWER_CODE: &str = "technique_newer_than_sentinel_attack";

/// A deploy's body and the `(code, message)` warnings it earned.
pub type Compiled = (Json, Vec<(&'static str, String)>);

/// The alert-rule body `rule` deploys to `tenant`.
pub fn compile(cx: &Context<'_>, rule: &Rule, tenant: &str) -> Result<Json, CompileError> {
    compile_with_warnings(cx, rule, tenant).map(|(body, _)| body)
}

/// Whether Sentinel takes `id`: the vocabulary's membership test, the one
/// trusted step of this proof (`docs/internal/proofs.md`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == is_v18_key(*attack, id@))]
fn knows(attack: &SentinelAttack, id: &str) -> bool {
    attack.techniques.contains_key(id)
}

/// What v18 holds in place of `id` and why ([`SentinelAttack::v18_replacement`]):
/// every id it gives is a v18 id (its `known` filter and the parent it looks
/// up in the list; checked against the bundled list by a test), the other
/// trusted step.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        texts(r.0@) == v18_instead(*attack, id@),
        forall|i: int| 0 <= i < r.0@.len() ==> is_v18_key(*attack, (#[trigger] r.0@[i])@),
)]
fn replacement(attack: &SentinelAttack, id: &str) -> (Vec<String>, String) {
    let (instead, why) = attack.v18_replacement(id);
    (instead.into_iter().cloned().collect(), why)
}

/// An id v18 does not have: where it was, what Sentinel is sent in its
/// place, and why (`warnings` name them).
#[verus_verify]
pub struct Change {
    /// The index of the id among the ones resolved.
    pub index: usize,
    /// The v18 ids sent in its place; none when it is left out.
    pub instead: Vec<String>,
    /// Why v18 lacks it.
    pub why: String,
}

/// The ids Sentinel takes for the `resolved` ATT&CK ids, and each id v18 does
/// not have with what is sent in its place (`v18_techniques`' kernel). Every
/// id sent is one v18 has, each once, in the order first seen; an id v18 has is
/// kept; every other id is replaced or left out, and has a change that says
/// so, in order.
#[expect(
    clippy::too_many_lines,
    reason = "the proof blocks are most of it, and verus expands a proof block ending a branch to a statement without its semicolon"
)]
#[verus_spec(r =>
    ensures
        texts(r.0@) == first_seen(contributions(*attack, texts(resolved@))),
        distinct(texts(r.0@)),
        forall|i: int| 0 <= i < r.0@.len() ==> is_v18_key(*attack, (#[trigger] r.0@[i])@),
        forall|k: int|
            0 <= k < resolved@.len() && is_v18_key(*attack, (#[trigger] resolved@[k])@)
                ==> texts(r.0@).contains(resolved@[k]@),
        forall|k: int|
            0 <= k < resolved@.len() && !is_v18_key(*attack, (#[trigger] resolved@[k])@)
                ==> has_change(r.1@, k),
        forall|w: int|
            0 <= w < r.1@.len() ==> {
                &&& (#[trigger] r.1@[w]).index < resolved@.len()
                &&& !is_v18_key(*attack, resolved@[r.1@[w].index as int]@)
                &&& texts(r.1@[w].instead@) == v18_instead(*attack, resolved@[r.1@[w].index as int]@)
            },
        forall|w: int, e: int|
            0 <= w < r.1@.len() && 0 <= e < r.1@[w].instead@.len() ==> texts(r.0@).contains(
                (#[trigger] r.1@[w].instead@[e])@,
            ),
        forall|w: int, x: int| 0 <= w < x < r.1@.len() ==> (#[trigger] r.1@[w]).index < (#[trigger] r.1@[x]).index,
)]
pub fn v18_ids(attack: &SentinelAttack, resolved: &[String]) -> (Vec<String>, Vec<Change>) {
    let mut out: Vec<String> = Vec::new();
    let mut changes: Vec<Change> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= resolved@.len(),
            texts(out@) == first_seen(contributions(*attack, texts(resolved@.take(k as int)))),
            forall|i: int| 0 <= i < out@.len() ==> is_v18_key(*attack, (#[trigger] out@[i])@),
            forall|m: int, f: int|
                0 <= m < k && 0 <= f < contribution(*attack, resolved@[m]@).len()
                    ==> texts(out@).contains(#[trigger] contribution(*attack, resolved@[m]@)[f]),
            forall|m: int|
                0 <= m < k && !is_v18_key(*attack, (#[trigger] resolved@[m])@) ==> has_change(
                    changes@,
                    m,
                ),
            forall|w: int|
                0 <= w < changes@.len() ==> {
                    &&& (#[trigger] changes@[w]).index < k
                    &&& !is_v18_key(*attack, resolved@[changes@[w].index as int]@)
                    &&& texts(changes@[w].instead@) == v18_instead(
                        *attack,
                        resolved@[changes@[w].index as int]@,
                    )
                },
            forall|w: int, e: int|
                0 <= w < changes@.len() && 0 <= e < changes@[w].instead@.len() ==> texts(
                    out@,
                ).contains((#[trigger] changes@[w].instead@[e])@),
            forall|w: int, x: int|
                0 <= w < x < changes@.len() ==> (#[trigger] changes@[w]).index
                    < (#[trigger] changes@[x]).index,
        decreases resolved.len() - k,
    ))]
    while k < resolved.len() {
        let id = &resolved[k];
        proof_decl! { let ghost before_out = out@; }
        proof_decl! { let ghost src = contributions(*attack, texts(resolved@.take(k as int))); }
        proof! {
            lemma_contributions_step(*attack, texts(resolved@), k as int);
            assert(texts(resolved@.take(k as int)) =~= texts(resolved@).take(k as int));
            assert(texts(resolved@.take(k as int + 1)) =~= texts(resolved@).take(k as int + 1));
        }
        let key = knows(attack, id);
        proof! {
            assert(id@ == resolved@[k as int]@);
        }
        if key {
            push_unique(&mut out, id.clone());
            proof! {
                lemma_first_seen_push(src, id@);
                assert(contribution(*attack, id@) == seq![id@]);
                assert(src + seq![id@] =~= src.push(id@));
                assert(contributions(*attack, texts(resolved@.take(k as int + 1))) == src.push(id@));
                assert forall|i: int| 0 <= i < out@.len() implies is_v18_key(
                    *attack,
                    (#[trigger] out@[i])@,
                ) by {
                    if i < before_out.len() {
                        assert(out@[i] == before_out[i]);
                    } else {
                        assert(out@.last() == *id || out@.len() == before_out.len());
                    }
                }
                assert forall|m: int, f: int|
                    0 <= m < k + 1 && 0 <= f < contribution(*attack, resolved@[m]@).len()
                        implies texts(out@).contains(#[trigger] contribution(*attack, resolved@[m]@)[f]) by {
                    if m < k {
                        lemma_contains_push(
                            texts(before_out),
                            id@,
                            contribution(*attack, resolved@[m]@)[f],
                        );
                    } else {
                        assert(contribution(*attack, resolved@[k as int]@) == seq![id@]);
                        lemma_contains_push(texts(before_out), id@, id@);
                    }
                }
                assert forall|w: int, e: int|
                    0 <= w < changes@.len() && 0 <= e < changes@[w].instead@.len() implies texts(
                    out@,
                ).contains((#[trigger] changes@[w].instead@[e])@) by {
                    lemma_contains_push(texts(before_out), id@, changes@[w].instead@[e]@);
                }
            }
        } else {
            let (instead, why) = replacement(attack, id);
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= j <= instead@.len(),
                    texts(instead@) == v18_instead(*attack, id@),
                    forall|i: int|
                        0 <= i < instead@.len() ==> is_v18_key(*attack, (#[trigger] instead@[i])@),
                    texts(out@) == first_seen(src + texts(instead@.take(j as int))),
                    forall|i: int|
                        0 <= i < out@.len() ==> is_v18_key(*attack, (#[trigger] out@[i])@),
                    forall|e: int|
                        0 <= e < j ==> texts(out@).contains((#[trigger] instead@[e])@),
                    forall|m: int, f: int|
                        0 <= m < k && 0 <= f < contribution(*attack, resolved@[m]@).len()
                            ==> texts(out@).contains(#[trigger] contribution(*attack, resolved@[m]@)[f]),
                    forall|w: int, e: int|
                        0 <= w < changes@.len() && 0 <= e < changes@[w].instead@.len() ==> texts(
                            out@,
                        ).contains((#[trigger] changes@[w].instead@[e])@),
                decreases instead.len() - j,
            ))]
            while j < instead.len() {
                proof_decl! { let ghost loop_before = out@; }
                let item = instead[j].clone();
                push_unique(&mut out, item);
                proof! {
                    let sofar = src + texts(instead@.take(j as int));
                    assert(src + texts(instead@.take(j as int + 1)) =~= sofar.push(instead@[j as int]@));
                    lemma_first_seen_push(sofar, instead@[j as int]@);
                    let x = instead@[j as int]@;
                    assert forall|i: int| 0 <= i < out@.len() implies is_v18_key(
                        *attack,
                        (#[trigger] out@[i])@,
                    ) by {
                        if i < loop_before.len() {
                            assert(out@[i] == loop_before[i]);
                        } else {
                            assert(out@.last()@ == x);
                        }
                    }
                    assert forall|e: int| 0 <= e < j + 1 implies texts(out@).contains(
                        (#[trigger] instead@[e])@,
                    ) by {
                        lemma_contains_push(texts(loop_before), x, instead@[e]@);
                    }
                    assert forall|m: int, f: int|
                        0 <= m < k && 0 <= f < contribution(*attack, resolved@[m]@).len()
                            implies texts(out@).contains(#[trigger] contribution(*attack, resolved@[m]@)[f]) by {
                        lemma_contains_push(
                            texts(loop_before),
                            x,
                            contribution(*attack, resolved@[m]@)[f],
                        );
                    }
                    assert forall|w: int, e: int|
                        0 <= w < changes@.len() && 0 <= e < changes@[w].instead@.len() implies texts(
                        out@,
                    ).contains((#[trigger] changes@[w].instead@[e])@) by {
                        lemma_contains_push(texts(loop_before), x, changes@[w].instead@[e]@);
                    }
                }
                j += 1;
            }
            proof! {
                assert(instead@.take(instead@.len() as int) =~= instead@);
                assert(contribution(*attack, id@) == v18_instead(*attack, id@));
                assert(contributions(*attack, texts(resolved@.take(k as int + 1))) == src + texts(
                    instead@,
                ));
            }
            proof_decl! { let ghost old_changes = changes@; }
            changes.push(Change {
                index: k,
                instead,
                why,
            });
            proof! {
                let added = changes@.last();
                assert(changes@ == old_changes.push(added));
                assert forall|m: int|
                    0 <= m < k + 1 && !is_v18_key(*attack, (#[trigger] resolved@[m])@) implies has_change(
                    changes@,
                    m,
                ) by {
                    if m < k {
                        let w = choose|w: int| 0 <= w < old_changes.len() && (#[trigger] old_changes[w]).index == m;
                        assert(changes@[w] == old_changes[w]);
                    } else {
                        assert(changes@[old_changes.len() as int].index == k);
                    }
                }
                assert forall|w: int| 0 <= w < changes@.len() implies {
                    &&& (#[trigger] changes@[w]).index < k + 1
                    &&& !is_v18_key(*attack, resolved@[changes@[w].index as int]@)
                    &&& texts(changes@[w].instead@) == v18_instead(
                        *attack,
                        resolved@[changes@[w].index as int]@,
                    )
                } by {
                    if w < old_changes.len() {
                        assert(changes@[w] == old_changes[w]);
                    }
                }
                assert forall|w: int, e: int|
                    0 <= w < changes@.len() && 0 <= e < changes@[w].instead@.len() implies texts(
                    out@,
                ).contains((#[trigger] changes@[w].instead@[e])@) by {
                    if w < old_changes.len() {
                        assert(changes@[w] == old_changes[w]);
                    }
                }
                assert forall|w: int, x: int| 0 <= w < x < changes@.len() implies (
                #[trigger] changes@[w]).index < (#[trigger] changes@[x]).index by {
                    if x < old_changes.len() {
                        assert(changes@[w] == old_changes[w] && changes@[x] == old_changes[x]);
                    } else {
                        assert(changes@[w] == old_changes[w]);
                    }
                }
                assert forall|m: int, f: int|
                    0 <= m < k + 1 && 0 <= f < contribution(*attack, resolved@[m]@).len()
                        implies texts(out@).contains(#[trigger] contribution(*attack, resolved@[m]@)[f]) by {
                    if m == k {
                        assert(contribution(*attack, resolved@[k as int]@) == v18_instead(
                            *attack,
                            resolved@[k as int]@,
                        ));
                        assert(texts(added.instead@)[f] == added.instead@[f]@);
                    }
                }
            }
        }
        k += 1;
    }
    proof! {
        assert(k == resolved@.len());
        assert(resolved@.take(resolved@.len() as int) =~= resolved@);
        lemma_first_seen_distinct(contributions(*attack, texts(resolved@)));
        assert forall|k: int|
            0 <= k < resolved@.len() && is_v18_key(*attack, (#[trigger] resolved@[k])@)
                implies texts(out@).contains(resolved@[k]@) by {
            assert(contribution(*attack, resolved@[k]@) == seq![resolved@[k]@]);
            assert(seq![resolved@[k]@][0] == resolved@[k]@);
            assert(texts(out@).contains(contribution(*attack, resolved@[k]@)[0]));
        }
    }
    (out, changes)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The parent of each id of `ids`, in order.
pub open spec fn parents_source(ids: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        parents_source(ids.drop_last()).push(parent_spec(ids.last()))
    }
}

/// The ids of `ids` that name a sub-technique (hold a `.`), in order.
pub open spec fn subs_source(ids: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else if has_dot(ids.last()) {
        subs_source(ids.drop_last()).push(ids.last())
    } else {
        subs_source(ids.drop_last())
    }
}

/// Every id's parent is among the parents source.
proof fn lemma_parents_source_has(ids: Seq<Seq<char>>, k: int)
    requires
        0 <= k < ids.len(),
    ensures
        parents_source(ids).contains(parent_spec(ids[k])),
    decreases ids.len(),
{
    let init = ids.drop_last();
    if k < init.len() {
        lemma_parents_source_has(init, k);
        assert(init[k] == ids[k]);
        let i = choose|i: int|
            0 <= i < parents_source(init).len() && parents_source(init)[i] == parent_spec(ids[k]);
        assert(parents_source(ids)[i] == parents_source(init)[i]);
    } else {
        assert(parents_source(ids)[parents_source(init).len() as int] == parent_spec(ids[k]));
    }
}

/// Each id of the subs source is one of the ids and holds a `.`.
proof fn lemma_subs_source_members(ids: Seq<Seq<char>>, i: int)
    requires
        0 <= i < subs_source(ids).len(),
    ensures
        ids.contains(subs_source(ids)[i]),
        has_dot(subs_source(ids)[i]),
    decreases ids.len(),
{
    let init = ids.drop_last();
    if has_dot(ids.last()) {
        if i < subs_source(init).len() {
            lemma_subs_source_members(init, i);
            assert(subs_source(ids)[i] == subs_source(init)[i]);
            let j = choose|j: int| 0 <= j < init.len() && init[j] == subs_source(init)[i];
            assert(ids[j] == init[j]);
        } else {
            assert(subs_source(ids)[i] == ids.last());
            assert(ids[ids.len() - 1] == ids.last());
        }
    } else {
        lemma_subs_source_members(init, i);
        let j = choose|j: int| 0 <= j < init.len() && init[j] == subs_source(init)[i];
        assert(ids[j] == init[j]);
    }
}

/// Every id that holds a `.` is among the subs source.
proof fn lemma_subs_source_has(ids: Seq<Seq<char>>, k: int)
    requires
        0 <= k < ids.len(),
        has_dot(ids[k]),
    ensures
        subs_source(ids).contains(ids[k]),
    decreases ids.len(),
{
    let init = ids.drop_last();
    if k < init.len() {
        lemma_subs_source_has(init, k);
        assert(init[k] == ids[k]);
        let i = choose|i: int| 0 <= i < subs_source(init).len() && subs_source(init)[i] == ids[k];
        if has_dot(ids.last()) {
            assert(subs_source(ids)[i] == subs_source(init)[i]);
        }
    } else {
        assert(ids[k] == ids.last());
        assert(subs_source(ids)[subs_source(init).len() as int] == ids.last());
    }
}

/// The parent of a sub-technique's id is the parent of that id, so a sub's
/// parent is among the parents of the ids it came from.
proof fn lemma_subs_parent_listed(ids: Seq<Seq<char>>, i: int)
    requires
        0 <= i < subs_source(ids).len(),
    ensures
        parents_source(ids).contains(parent_spec(subs_source(ids)[i])),
{
    lemma_subs_source_members(ids, i);
    let k = choose|k: int| 0 <= k < ids.len() && ids[k] == subs_source(ids)[i];
    lemma_parents_source_has(ids, k);
}

// The vocabulary is read through the two adapters below, never through its
// fields. Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
/// The vocabulary, opaque to the proof.
pub struct ExSentinelAttack(SentinelAttack);

/// Whether `id` is one of the ATT&CK v18 ids Sentinel takes: the
/// vocabulary as an abstract set (`SentinelAttack::techniques`'s keys).
pub uninterp spec fn is_v18_key(attack: SentinelAttack, id: Seq<char>) -> bool;

/// The ids [`SentinelAttack::v18_replacement`] gives for `id`, an id v18 does
/// not have: the v18 ids that replace it, none when it has no equivalent.
pub uninterp spec fn v18_instead(attack: SentinelAttack, id: Seq<char>) -> Seq<Seq<char>>;

/// What `id` adds to the ids Sentinel takes: itself when v18 has it, else
/// the ids that replace it (none for an id with no equivalent).
pub open spec fn contribution(attack: SentinelAttack, id: Seq<char>) -> Seq<Seq<char>> {
    if is_v18_key(attack, id) {
        seq![id]
    } else {
        v18_instead(attack, id)
    }
}

/// What the ids add, in order.
pub open spec fn contributions(attack: SentinelAttack, ids: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases ids.len(),
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        contributions(attack, ids.drop_last()) + contribution(attack, ids.last())
    }
}

/// Whether `changes` holds the change of the id at index `q`.
pub open spec fn has_change(changes: Seq<Change>, q: int) -> bool {
    exists|w: int| 0 <= w < changes.len() && (#[trigger] changes[w]).index == q
}

/// One id more: what the ids so far add, and what it adds.
proof fn lemma_contributions_step(attack: SentinelAttack, ids: Seq<Seq<char>>, k: int)
    requires
        0 <= k < ids.len(),
    ensures
        contributions(attack, ids.take(k + 1)) == contributions(attack, ids.take(k)) + contribution(
            attack,
            ids[k],
        ),
{
    assert(ids.take(k + 1).drop_last() =~= ids.take(k));
    assert(ids.take(k + 1).last() == ids[k]);
}

} // verus!

/// The ids Sentinel takes for the `resolved` ATT&CK ids (the block's, else the
/// objective's), each change with a warning naming the rule, the id and what
/// is sent instead (see [`SentinelAttack::v18_replacement`]); an id v18 has
/// is kept. The choice of ids is [`v18_ids`], proved; the messages are
/// written here.
fn v18_techniques(
    label: &str,
    resolved: &[String],
    warnings: &mut Vec<(&'static str, String)>,
) -> Vec<String> {
    let attack = SentinelAttack::bundled();
    let version = opentide_schema::vocab::sentinel::VERSION;
    let (out, changes) = v18_ids(attack, resolved);
    for change in changes {
        let id = &resolved[change.index];
        let why = &change.why;
        let mut message = if change.instead.is_empty() {
            format!("{label}: leaving out {id}, which is {why} and has no v{version} equivalent")
        } else {
            let names: Vec<&str> = change.instead.iter().map(String::as_str).collect();
            format!(
                "{label}: sending {} in place of {id}, which is {why}",
                names.join(" and ")
            )
        };
        if let Some(hint) = attack.sub_technique_map(id) {
            message.push_str(". ");
            message.push_str(&hint);
        }
        warnings.push((TECHNIQUE_NEWER_CODE, message));
    }
    out
}

/// The rule's Sentinel block, read by the model `opentide validate` checks it
/// with (`SentinelConfig`, #1951; [`typed::read_block`]): a block the model
/// refuses fails with the field path the rule wrote and the model's reason
/// (`configurations.sentinel.alert: missing required field`).
///
/// A block whose only faults are values a field's or the block's own check
/// refuses (a duration it cannot read, a technique newer than ATT&CK v18, a
/// schedule outside Sentinel's bounds: `sentinel_frequency`,
/// `sentinel_lookback`) is compiled as before (`compile_invalid_rule` for an
/// unreadable duration, the v18 mapping and its warning for the technique,
/// the schedule sent as written); `validate` reports them.
fn block_of(rule: &Rule) -> Result<SentinelConfig, CompileError> {
    let Some(block) = rule.block("sentinel").filter(|block| block.is_filled()) else {
        return Err(CompileError::invalid_rule(format!(
            "Rule {} ({}): configurations.sentinel is missing",
            rule.uuid, rule.name
        )));
    };
    typed::read_block(block, "sentinel", DISPLAY)
}

/// [`compile`], with the warnings the body earned.
// unproved(library): serde and the model read the block, `alert_rule` builds the request
pub fn compile_with_warnings(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &str,
) -> Result<Compiled, CompileError> {
    let mut warnings: Vec<(&'static str, String)> = Vec::new();
    let block = block_of(rule)?;
    let query =
        crate::exclusions::compile_block(cx, rule, &block.query, PlatformId::Sentinel, tenant)
            .map_err(|findings| crate::exclusions::refused(DISPLAY, "sentinel", &findings));
    let strategy = cx
        .statuses
        .strategy(&block.status)
        .map_err(|error| CompileError::failed(DISPLAY, &error.to_string()));
    let own = block
        .alert
        .techniques
        .iter()
        .flatten()
        .map(|technique| technique.0.clone())
        .collect();
    let sendable = deploy::platform_techniques(cx, DISPLAY, rule, own).map(|resolved| {
        v18_techniques(
            &format!("Rule {} ({})", rule.uuid, rule.name),
            &resolved,
            &mut warnings,
        )
    });
    let stages = sendable
        .as_ref()
        .map(|sendable| stage_tactics(cx, sendable))
        .unwrap_or_default();
    let facts = Facts {
        name: &rule.name,
        description: rule.description(),
        has_response: rule.response().is_some(),
        severity: rule.alert_severity(),
        stages,
    };
    let body = alert_rule(&block, &facts, query, strategy, sendable)?;
    Ok((Json::Object(body), warnings))
}

/// The Sentinel tactics of each technique's `att&ck` stages, in order.
// unproved(vendor): the `att&ck` vocabulary names the stages, Sentinel the tactics (`tactic`)
fn stage_tactics(cx: &Context<'_>, techniques: &[String]) -> Vec<Vec<String>> {
    techniques
        .iter()
        .map(|technique| {
            cx.attack
                .stages(technique)
                .iter()
                .filter_map(|stage| tactic(stage))
                .map(str::to_owned)
                .collect()
        })
        .collect()
}

/// What the request says that the block does not.
#[verus_verify]
struct Facts<'a> {
    name: &'a str,
    description: &'a str,
    /// Whether the rule has a `response`.
    has_response: bool,
    /// The rule's `response.alert_severity`, or its default.
    severity: &'a str,
    /// The tactics of each technique sent ([`stage_tactics`]).
    stages: Vec<Vec<String>>,
}

/// The alert rule of `block`: each field the block sets is under the property
/// ARM reads (`requests`), or the rule is refused.
///
/// The block is taken apart field by field, so a field the model gains does
/// not compile until this says what becomes of it. The query with its
/// exclusions, the strategy of the status and the ids Sentinel takes come as
/// found, a refusal included, so the first fault reported is the same whatever
/// else is wrong.
#[expect(
    clippy::too_many_lines,
    reason = "one put per field of the block, read as the list of them"
)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(body) => takes(*block, *facts, query, strategy, sendable) && requests(
                body@,
                *block,
                *facts,
                query->Ok_0@,
                strategy->Ok_0,
                texts(sendable->Ok_0@),
            ),
            Err(_) => !takes(*block, *facts, query, strategy, sendable),
        },
)]
fn alert_rule(
    block: &SentinelConfig,
    facts: &Facts<'_>,
    query: Result<String, CompileError>,
    strategy: Result<StatusStrategy, CompileError>,
    sendable: Result<Vec<String>, CompileError>,
) -> Result<Object, CompileError> {
    let SentinelConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // Sentinel is sent the rule's name (`displayName`), not the block's.
        name: _,
        // Sentinel's alert rule has no property for them.
        contributors: _,
        // Read into `query` and `strategy`.
        query: _,
        exclusions: _,
        status: _,
        scheduling,
        alert,
        template,
        trigger,
        grouping,
        entities,
    } = block;
    let SentinelAlert {
        title,
        description,
        severity: own_severity,
        suppression: suppressed,
        create_incident,
        tactics,
        // In `sendable`.
        techniques: _,
        custom_details,
        dynamic_properties,
    } = alert;
    let Some(grouping) = grouping else {
        return Err(missing(
            "grouping",
            "Sentinel deploy requires grouping.event and grouping.alert",
        ));
    };
    let SentinelGrouping {
        event,
        alert: alert_grouping,
    } = grouping;
    let Some(alert_grouping) = alert_grouping else {
        return Err(missing(
            "grouping.alert",
            "Sentinel deploy requires incident grouping (grouping.alert.enabled)",
        ));
    };
    proof! {
        reveal_strlit("enabled");
        reveal_strlit("query");
        reveal_strlit("alertDetailsOverride");
        reveal_strlit("customDetails");
        reveal_strlit("eventGroupingSettings");
        reveal_strlit("aggregationKind");
        reveal_strlit("incidentConfiguration");
        reveal_strlit("createIncident");
        reveal_strlit("groupingConfiguration");
        reveal_strlit("entityMappings");
        reveal_strlit("severity");
        reveal_strlit("displayName");
        reveal_strlit("description");
        reveal_strlit("kind");
        reveal_strlit("properties");
    }
    let query = query?;
    let strategy = strategy?;
    let mut properties = Object::new();
    proof! { lemma_nothing(properties@); }
    put_head(&mut properties, &query, strategy, template);
    let suppression = suppression(suppressed)?;
    let timing = schedule(scheduling)?;
    let kind = if timing.is_none() { "NRT" } else { "Scheduled" };
    put_timing(&mut properties, &suppression, &timing, trigger);
    put_members(
        &mut properties,
        "alertDetailsOverride",
        details_override(title, description, dynamic_properties),
    );
    match custom_details {
        Some(details) if !details.is_empty() => {
            put_members(&mut properties, "customDetails", custom(details));
        }
        _ => {}
    }
    let mut events = Object::new();
    put_text(&mut events, "aggregationKind", event);
    put_members(&mut properties, "eventGroupingSettings", events);
    let mut incident = Object::new();
    put(
        &mut incident,
        "createIncident",
        Json::Bool(*create_incident),
    );
    put_members(
        &mut incident,
        "groupingConfiguration",
        grouping_configuration(alert_grouping)?,
    );
    put_members(&mut properties, "incidentConfiguration", incident);
    match entities {
        Some(entities) if !entities.is_empty() => {
            put(&mut properties, "entityMappings", entity_mappings(entities));
        }
        _ => {}
    }
    let severity = match set(own_severity.as_ref()) {
        Some(severity) => severity,
        None => {
            if !facts.has_response {
                return Err(no_response());
            }
            facts.severity
        }
    };
    let severity = if severity == "Critical" {
        "High"
    } else {
        severity
    };
    put_text(&mut properties, "severity", severity);
    put_text(&mut properties, "displayName", facts.name);
    put_text(&mut properties, "description", facts.description);
    let sendable = sendable?;
    put_attacks(&mut properties, tactics, &facts.stages, &sendable);
    let mut body = Object::new();
    put_text(&mut body, "kind", kind);
    put_members(&mut body, "properties", properties);
    Ok(body)
}

/// `enabled`, `query` and the template the rule follows.
#[verus_spec(
    requires
        no_member(old(properties)@),
    ensures
        heads(final(properties)@, query@, strategy, *template),
        holds_only(final(properties)@, head_keys()),
)]
fn put_head(
    properties: &mut Object,
    query: &str,
    strategy: StatusStrategy,
    template: &Option<SentinelTemplate>,
) {
    proof! {
        reveal_strlit("enabled");
        reveal_strlit("query");
        reveal_strlit("alertRuleTemplateName");
        reveal_strlit("templateVersion");
    }
    put(
        properties,
        "enabled",
        Json::Bool(!matches!(strategy, StatusStrategy::Disablement)),
    );
    put_text(properties, "query", query);
    if let Some(template) = template {
        let SentinelTemplate { uuid, version } = template;
        put_text(properties, "alertRuleTemplateName", uuid);
        put_text(properties, "templateVersion", version);
    }
}

/// The suppression, and a scheduled rule's frequency, lookback and trigger.
#[verus_spec(
    requires
        holds_only(old(properties)@, head_keys()),
    ensures
        suppressed_as(final(properties)@, suppression.0, suppression.1@),
        timed_as(
            final(properties)@,
            match timing {
                Some(timing) => Some((timing.0@, timing.1@)),
                None => None,
            },
            *trigger,
        ),
        same_outside(old(properties)@, final(properties)@, timing_keys()),
)]
fn put_timing(
    properties: &mut Object,
    suppression: &(bool, String),
    timing: &Option<(String, String)>,
    trigger: &Option<SentinelTrigger>,
) {
    proof! {
        reveal_strlit("enabled");
        reveal_strlit("query");
        reveal_strlit("alertRuleTemplateName");
        reveal_strlit("templateVersion");
        reveal_strlit("suppressionEnabled");
        reveal_strlit("suppressionDuration");
        reveal_strlit("queryFrequency");
        reveal_strlit("queryPeriod");
        reveal_strlit("triggerThreshold");
        reveal_strlit("triggerOperator");
    }
    put(properties, "suppressionEnabled", Json::Bool(suppression.0));
    put_text(properties, "suppressionDuration", &suppression.1);
    if let Some(timing) = timing {
        put_text(properties, "queryFrequency", &timing.0);
        put_text(properties, "queryPeriod", &timing.1);
        if let Some(trigger) = trigger {
            let SentinelTrigger {
                operator,
                threshold,
            } = trigger;
            put_whole(properties, "triggerThreshold", *threshold);
            put_text(properties, "triggerOperator", operator);
        }
    }
}

/// `tactics`, `techniques` and `subTechniques`: the block's `alert.tactics`
/// are sent when set; otherwise the tactics are those of the techniques that
/// are sent.
#[verus_spec(
    requires
        value_of(old(properties)@, "tactics"@) is None,
        value_of(old(properties)@, "techniques"@) is None,
        value_of(old(properties)@, "subTechniques"@) is None,
    ensures
        attacks(
            final(properties)@,
            match *tactics {
                Some(tactics) if tactics@.len() > 0 => Some(texts(tactics@)),
                _ => None,
            },
            stages@,
            texts(sendable@),
        ),
        same_outside(old(properties)@, final(properties)@, attack_keys()),
)]
fn put_attacks(
    properties: &mut Object,
    tactics: &Option<Vec<String>>,
    stages: &[Vec<String>],
    sendable: &[String],
) {
    proof! {
        reveal_strlit("tactics");
        reveal_strlit("techniques");
        reveal_strlit("subTechniques");
    }
    let own_tactics = match tactics {
        Some(tactics) if !tactics.is_empty() => Some(tactics),
        _ => None,
    };
    if let Some(tactics) = own_tactics {
        put(properties, "tactics", Json::Array(texts_of(tactics)));
    } else if !sendable.is_empty() {
        put(
            properties,
            "tactics",
            Json::Array(texts_of(&first_of(stages))),
        );
    }
    if !sendable.is_empty() {
        let (techniques, subs) = split_techniques(sendable);
        put(properties, "techniques", Json::Array(texts_of(&techniques)));
        if !subs.is_empty() {
            put(properties, "subTechniques", Json::Array(texts_of(&subs)));
        }
    }
    proof! {
        assert(texts(sendable@).len() == sendable@.len());
        assert(sendable@.len() == 0 ==> first_seen(subs_source(texts(sendable@))) =~= Seq::<
            Seq<char>,
        >::empty()) by {
            if sendable@.len() == 0 {
                assert(texts(sendable@) =~= Seq::<Seq<char>>::empty());
            }
        }
    }
}

/// Every tactic of the lists, each once, in the order first seen.
#[verus_spec(r => ensures texts(r@) == first_seen(all_of(stages@)))]
fn first_of(stages: &[Vec<String>]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut k = 0;
    proof! {
        assert(texts(out@) =~= first_seen(all_of(stages@.take(0))));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= stages@.len(),
            texts(out@) == first_seen(all_of(stages@.take(k as int))),
        decreases stages@.len() - k,
    ))]
    while k < stages.len() {
        let list = &stages[k];
        proof_decl! { let ghost before = all_of(stages@.take(k as int)); }
        let mut j = 0;
        proof! { assert(before + texts(list@.take(0)) =~= before); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= list@.len(),
                texts(out@) == first_seen(before + texts(list@.take(j as int))),
            decreases list@.len() - j,
        ))]
        while j < list.len() {
            proof! {
                let sofar = before + texts(list@.take(j as int));
                assert(before + texts(list@.take(j + 1)) =~= sofar.push(list@[j as int]@));
                lemma_first_seen_push(sofar, list@[j as int]@);
            }
            push_unique(&mut out, list[j].clone());
            j += 1;
        }
        proof! {
            assert(list@.take(j as int) =~= list@);
            assert(stages@.take(k + 1).drop_last() =~= stages@.take(k as int));
            assert(stages@.take(k + 1).last() == stages@[k as int]);
        }
        k += 1;
    }
    proof! { assert(stages@.take(k as int) =~= stages@); }
    out
}

/// `compile_failed` for a rule with no severity to read.
// unproved(no-decision): words a refusal
#[verus_verify(external_body)]
fn no_response() -> CompileError {
    CompileError::new(
        CompileCode::EmptyBlock,
        "`response` is empty, so Sentinel cannot read `alert_severity`",
        Some("set response.alert_severity, or configurations.sentinel.alert.severity"),
    )
    .at(&["response"])
}

/// The refusal of `alert.suppression: true`.
// unproved(no-decision): words a refusal
#[verus_verify(external_body)]
fn suppression_true() -> CompileError {
    CompileError::new(
        CompileCode::InvalidValue,
        "configurations.sentinel.alert.suppression is true",
        Some("set it to false or a duration such as PT1H"),
    )
    .at(&["configurations", "sentinel", "alert", "suppression"])
}

/// `suppressionEnabled` and `suppressionDuration` from `alert.suppression`.
#[verus_spec(r =>
    ensures
        match suppression_of(*written) {
            Some(sent) => r matches Ok(is) && is.0 == sent.0 && is.1@ == sent.1,
            None => r is Err,
        },
)]
fn suppression(written: &Suppression) -> Result<(bool, String), CompileError> {
    match written {
        Suppression::Duration(duration) => Ok((true, iso(duration)?)),
        Suppression::Flag(flag) => {
            if *flag {
                Err(suppression_true())
            } else {
                Ok((false, iso("1h")?))
            }
        }
    }
}

/// A scheduled rule's frequency and lookback; `None` for an NRT rule.
#[verus_spec(r =>
    ensures
        match r {
            Ok(sent) => scheduled(*scheduling) && sent is None == (scheduling.nrt == Some(true))
                && (sent matches Some(sent) ==> iso_set(scheduling.frequency) == Some(sent.0@)
                && iso_set(scheduling.lookback) == Some(sent.1@)),
            Err(_) => !scheduled(*scheduling),
        },
)]
fn schedule(scheduling: &SentinelScheduling) -> Result<Option<(String, String)>, CompileError> {
    let SentinelScheduling {
        nrt,
        frequency,
        lookback,
    } = scheduling;
    if matches!(nrt, Some(true)) {
        return Ok(None);
    }
    let Some(frequency) = set(frequency.as_ref()) else {
        return Err(missing(
            "scheduling.frequency",
            "required unless scheduling.nrt is true",
        ));
    };
    let Some(lookback) = set(lookback.as_ref()) else {
        return Err(missing(
            "scheduling.lookback",
            "required unless scheduling.nrt is true",
        ));
    };
    Ok(Some((iso(frequency)?, iso(lookback)?)))
}

/// `alertDetailsOverride`: the alert's title and description formats, and
/// its dynamic properties (Tactics and Severity by their own column keys).
#[verus_spec(r => ensures overrides_of(r@, *title, *description, dynamic_of(*dynamic)))]
fn details_override(
    title: &Option<String>,
    description: &Option<String>,
    dynamic: &Option<Vec<SentinelDynamicProperties>>,
) -> Object {
    proof! {
        reveal_strlit("alertDisplayNameFormat");
        reveal_strlit("alertDescriptionFormat");
        reveal_strlit("alertTacticsColumnName");
        reveal_strlit("alertSeverityColumnName");
        reveal_strlit("alertDynamicProperties");
        reveal_strlit("Tactics");
        reveal_strlit("Severity");
        reveal_strlit("alertProperty");
        reveal_strlit("value");
    }
    let mut overrides = Object::new();
    if let Some(title) = set(title.as_ref()) {
        put_text(&mut overrides, "alertDisplayNameFormat", title);
    }
    if let Some(description) = set(description.as_ref()) {
        put_text(&mut overrides, "alertDescriptionFormat", description);
    }
    if let Some(dynamic) = dynamic {
        let mut list: Vec<Json> = Vec::new();
        let mut at = 0;
        proof! { assert(dynamic@.take(0) =~= Seq::<SentinelDynamicProperties>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= dynamic@.len(),
                overrides_first(overrides@, *title, *description, dynamic@.take(at as int)),
                listed_as(list@, others(dynamic@.take(at as int))),
            decreases dynamic@.len() - at,
        ))]
        while at < dynamic.len() {
            let SentinelDynamicProperties { property, column } = &dynamic[at];
            proof! {
                assert(dynamic@.take(at + 1).drop_last() =~= dynamic@.take(at as int));
                assert(dynamic@.take(at + 1).last() == dynamic@[at as int]);
                reveal_strlit("alertDisplayNameFormat");
                reveal_strlit("alertDescriptionFormat");
                reveal_strlit("alertTacticsColumnName");
                reveal_strlit("alertSeverityColumnName");
                reveal_strlit("Tactics");
                reveal_strlit("Severity");
                reveal_strlit("alertProperty");
                reveal_strlit("value");
            }
            let name = property.as_str();
            if name == "Tactics" {
                put_text(&mut overrides, "alertTacticsColumnName", column);
            } else if name == "Severity" {
                put_text(&mut overrides, "alertSeverityColumnName", column);
            } else {
                let mut entry = Object::new();
                put_text(&mut entry, "alertProperty", name);
                put_text(&mut entry, "value", column);
                list.push(Json::Object(entry));
            }
            at += 1;
        }
        proof! { assert(dynamic@.take(at as int) =~= dynamic@); }
        if !list.is_empty() {
            put(&mut overrides, "alertDynamicProperties", Json::Array(list));
        }
    }
    overrides
}

/// `customDetails`: each detail's column under its key. A key written twice
/// has its last column (Sentinel's `customDetails` is a map).
#[verus_spec(r => ensures details_sent(r@, details@))]
fn custom(details: &[SentinelCustomDetails]) -> Object {
    let mut custom = Object::new();
    let mut at = 0;
    proof! { assert(details@.take(0) =~= Seq::<SentinelCustomDetails>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= details@.len(),
            details_sent(custom@, details@.take(at as int)),
        decreases details@.len() - at,
    ))]
    while at < details.len() {
        let SentinelCustomDetails { key, column } = &details[at];
        proof! {
            assert(details@.take(at + 1).drop_last() =~= details@.take(at as int));
            assert(details@.take(at + 1).last() == details@[at as int]);
        }
        proof_decl! { let ghost before = custom@; }
        put_text(&mut custom, key, column);
        proof! { lemma_detail_put(before, custom@, details@.take(at + 1)); }
        at += 1;
    }
    proof! { assert(details@.take(at as int) =~= details@); }
    custom
}

/// `incidentConfiguration.groupingConfiguration` from `grouping.alert`.
#[verus_spec(r =>
    ensures
        match r {
            Ok(sent) => groups(*grouping) && grouping_sent(sent@, *grouping),
            Err(_) => !groups(*grouping),
        },
)]
fn grouping_configuration(grouping: &SentinelAlertGrouping) -> Result<Object, CompileError> {
    let SentinelAlertGrouping {
        enabled,
        reopen_closed_incidents,
        grouping_lookback,
        matching,
        group_by_entities,
        group_by_alert_details,
        group_by_custom_details,
    } = grouping;
    let lookback = set(grouping_lookback.as_ref());
    if *enabled && lookback.is_none() {
        return Err(missing(
            "grouping.alert.grouping_lookback",
            "required when grouping.alert.enabled is true",
        ));
    }
    proof! {
        reveal_strlit("enabled");
        reveal_strlit("lookbackDuration");
        reveal_strlit("reopenClosedIncident");
        reveal_strlit("matchingMethod");
        reveal_strlit("groupByEntities");
        reveal_strlit("groupByAlertDetails");
        reveal_strlit("groupByCustomDetails");
    }
    let mut configuration = Object::new();
    put(&mut configuration, "enabled", Json::Bool(*enabled));
    let lookback = iso(lookback.unwrap_or("1h"))?;
    put_text(&mut configuration, "lookbackDuration", &lookback);
    let reopen = match reopen_closed_incidents {
        Some(reopen) => *reopen,
        None => false,
    };
    put(
        &mut configuration,
        "reopenClosedIncident",
        Json::Bool(reopen),
    );
    put_text(
        &mut configuration,
        "matchingMethod",
        set(matching.as_ref()).unwrap_or("AllEntities"),
    );
    if let Some(values) = group_by_entities {
        put(
            &mut configuration,
            "groupByEntities",
            Json::Array(texts_of(values)),
        );
    }
    if let Some(values) = group_by_alert_details {
        put(
            &mut configuration,
            "groupByAlertDetails",
            Json::Array(texts_of(values)),
        );
    }
    if let Some(values) = group_by_custom_details {
        put(
            &mut configuration,
            "groupByCustomDetails",
            Json::Array(texts_of(values)),
        );
    }
    Ok(configuration)
}

/// One `fieldMappings` entry per column binding, in order.
#[verus_spec(r => ensures fields_sent(r@, fields@))]
fn field_mappings(fields: &[SentinelMappingEntry]) -> Vec<Json> {
    proof! {
        reveal_strlit("identifier");
        reveal_strlit("columnName");
    }
    let mut list: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= fields@.len(),
            list@.len() == at,
            forall|i: int| 0 <= i < at ==> field_sent(#[trigger] list@[i], fields@[i]),
        decreases fields@.len() - at,
    ))]
    while at < fields.len() {
        let SentinelMappingEntry { identifier, column } = &fields[at];
        proof! {
            reveal_strlit("identifier");
            reveal_strlit("columnName");
        }
        let mut mapping = Object::new();
        put_text(&mut mapping, "identifier", identifier);
        put_text(&mut mapping, "columnName", column);
        list.push(Json::Object(mapping));
        at += 1;
    }
    list
}

/// `entityMappings`: each entity's type and its column mappings.
#[verus_spec(r => ensures r matches Json::Array(sent) && entities_sent(sent@, entities@))]
fn entity_mappings(entities: &[SentinelEntityMapping]) -> Json {
    let mut list: Vec<Json> = Vec::new();
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= entities@.len(),
            list@.len() == at,
            forall|i: int| 0 <= i < at ==> entity_sent(#[trigger] list@[i], entities@[i]),
        decreases entities@.len() - at,
    ))]
    while at < entities.len() {
        let SentinelEntityMapping { entity, mappings } = &entities[at];
        proof! {
            reveal_strlit("entityType");
            reveal_strlit("fieldMappings");
        }
        let mut mapping = Object::new();
        put_text(&mut mapping, "entityType", entity);
        put(
            &mut mapping,
            "fieldMappings",
            Json::Array(field_mappings(mappings)),
        );
        list.push(Json::Object(mapping));
        at += 1;
    }
    Json::Array(list)
}

// The contract of the request: ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelConfig(SentinelConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelScheduling(SentinelScheduling);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelAlert(SentinelAlert);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSuppression(Suppression);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelTechnique(SentinelTechnique);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelCustomDetails(SentinelCustomDetails);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelDynamicProperties(SentinelDynamicProperties);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelTemplate(SentinelTemplate);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelTrigger(SentinelTrigger);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelGrouping(SentinelGrouping);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelAlertGrouping(SentinelAlertGrouping);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelEntityMapping(SentinelEntityMapping);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSentinelMappingEntry(SentinelMappingEntry);

/// The Sentinel duration `value` is sent as; `None` for one it cannot read.
pub uninterp spec fn iso_of(value: Seq<char>) -> Option<Seq<char>>;

/// The duration a key sets, as sent; `None` also for one it leaves unset.
pub open spec fn iso_set(value: Option<String>) -> Option<Seq<char>> {
    match text_set(value) {
        Some(text) => iso_of(text),
        None => None,
    }
}

/// `suppressionEnabled` and `suppressionDuration`; `None` when refused.
pub open spec fn suppression_of(suppression: Suppression) -> Option<(bool, Seq<char>)> {
    match suppression {
        Suppression::Duration(duration) => match iso_of(duration@) {
            Some(sent) => Some((true, sent)),
            None => None,
        },
        Suppression::Flag(flag) => if flag {
            None
        } else {
            match iso_of("1h"@) {
                Some(sent) => Some((false, sent)),
                None => None,
            }
        },
    }
}

/// Sentinel takes the schedule: NRT, or a frequency and a lookback it reads.
pub open spec fn scheduled(scheduling: SentinelScheduling) -> bool {
    scheduling.nrt == Some(true) || (iso_set(scheduling.frequency) is Some && iso_set(
        scheduling.lookback,
    ) is Some)
}

/// The lookback of the incident grouping, `1h` when unset.
pub open spec fn grouping_lookback_of(grouping: SentinelAlertGrouping) -> Seq<char> {
    filled_or(grouping.grouping_lookback, "1h"@)
}

/// Sentinel takes the incident grouping.
pub open spec fn groups(grouping: SentinelAlertGrouping) -> bool {
    &&& grouping.enabled ==> text_set(grouping.grouping_lookback) is Some
    &&& iso_of(grouping_lookback_of(grouping)) is Some
}

/// A list the block sets is sent as its texts, in order; one it leaves out is
/// not sent.
pub open spec fn list_sent(sent: Seq<(String, Json)>, key: Seq<char>, list: Option<Vec<String>>) -> bool {
    &&& value_of(sent, key) is Some == list is Some
    &&& list matches Some(list) ==> (value_of(sent, key) matches Some(Json::Array(items))
        && strings_are(items@, texts(list@)))
}

/// `sent` is the `groupingConfiguration` of the block.
pub open spec fn grouping_sent(sent: Seq<(String, Json)>, grouping: SentinelAlertGrouping) -> bool {
    &&& value_of(sent, "enabled"@) == Some(Json::Bool(grouping.enabled))
    &&& text_at(sent, "lookbackDuration"@) == iso_of(grouping_lookback_of(grouping))
    &&& value_of(sent, "reopenClosedIncident"@) == Some(
        Json::Bool(grouping.reopen_closed_incidents == Some(true)),
    )
    &&& text_at(sent, "matchingMethod"@) == Some(filled_or(grouping.matching, "AllEntities"@))
    &&& list_sent(sent, "groupByEntities"@, grouping.group_by_entities)
    &&& list_sent(sent, "groupByAlertDetails"@, grouping.group_by_alert_details)
    &&& list_sent(sent, "groupByCustomDetails"@, grouping.group_by_custom_details)
    &&& only(
        sent,
        set![
            "enabled"@,
            "lookbackDuration"@,
            "reopenClosedIncident"@,
            "matchingMethod"@,
            "groupByEntities"@,
            "groupByAlertDetails"@,
            "groupByCustomDetails"@,
        ],
    )
}

/// The column the last detail of `details` with `key` names.
pub open spec fn column_of(details: Seq<SentinelCustomDetails>, key: Seq<char>) -> Option<Seq<char>>
    decreases details.len(),
{
    if details.len() == 0 {
        None
    } else if details.last().key@ == key {
        Some(details.last().column@)
    } else {
        column_of(details.drop_last(), key)
    }
}

/// `sent` holds, under each key the details write, its column, and nothing else.
pub open spec fn details_sent(
    sent: Seq<(String, Json)>,
    details: Seq<SentinelCustomDetails>,
) -> bool {
    &&& forall|key: Seq<char>| #[trigger] text_at(sent, key) == column_of(details, key)
    &&& forall|key: Seq<char>|
        #[trigger] value_of(sent, key) is Some == column_of(details, key) is Some
}

/// The dynamic properties the block writes.
pub open spec fn dynamic_of(dynamic: Option<Vec<SentinelDynamicProperties>>) -> Seq<
    SentinelDynamicProperties,
> {
    match dynamic {
        Some(dynamic) => dynamic@,
        None => Seq::empty(),
    }
}

/// The column of the last dynamic property called `name`.
pub open spec fn override_of(dynamic: Seq<SentinelDynamicProperties>, name: Seq<char>) -> Option<
    Seq<char>,
>
    decreases dynamic.len(),
{
    if dynamic.len() == 0 {
        None
    } else if dynamic.last().property@ == name {
        Some(dynamic.last().column@)
    } else {
        override_of(dynamic.drop_last(), name)
    }
}

/// The dynamic properties that have no column key of their own, in order.
pub open spec fn others(dynamic: Seq<SentinelDynamicProperties>) -> Seq<SentinelDynamicProperties>
    decreases dynamic.len(),
{
    if dynamic.len() == 0 {
        Seq::empty()
    } else if dynamic.last().property@ == "Tactics"@ || dynamic.last().property@ == "Severity"@ {
        others(dynamic.drop_last())
    } else {
        others(dynamic.drop_last()).push(dynamic.last())
    }
}

/// `sent` is one `alertDynamicProperties` entry per property of `held`.
pub open spec fn listed_as(sent: Seq<Json>, held: Seq<SentinelDynamicProperties>) -> bool {
    &&& sent.len() == held.len()
    &&& forall|i: int|
        0 <= i < sent.len() ==> (#[trigger] sent[i] matches Json::Object(entry) && text_at(
            entry@,
            "alertProperty"@,
        ) == Some(held[i].property@) && text_at(entry@, "value"@) == Some(held[i].column@) && only(
            entry@,
            set!["alertProperty"@, "value"@],
        ))
}

/// The formats and the two column overrides of the block, and no other member
/// but `extra`.
pub open spec fn overrides_first(
    sent: Seq<(String, Json)>,
    title: Option<String>,
    description: Option<String>,
    dynamic: Seq<SentinelDynamicProperties>,
) -> bool {
    &&& text_at(sent, "alertDisplayNameFormat"@) == text_set(title)
    &&& value_of(sent, "alertDisplayNameFormat"@) is Some == text_set(title) is Some
    &&& text_at(sent, "alertDescriptionFormat"@) == text_set(description)
    &&& value_of(sent, "alertDescriptionFormat"@) is Some == text_set(description) is Some
    &&& text_at(sent, "alertTacticsColumnName"@) == override_of(dynamic, "Tactics"@)
    &&& value_of(sent, "alertTacticsColumnName"@) is Some == override_of(dynamic, "Tactics"@) is Some
    &&& text_at(sent, "alertSeverityColumnName"@) == override_of(dynamic, "Severity"@)
    &&& value_of(sent, "alertSeverityColumnName"@) is Some == override_of(
        dynamic,
        "Severity"@,
    ) is Some
    &&& only(
        sent,
        set![
            "alertDisplayNameFormat"@,
            "alertDescriptionFormat"@,
            "alertTacticsColumnName"@,
            "alertSeverityColumnName"@,
        ],
    )
}

/// `sent` is the `alertDetailsOverride` of the block.
pub open spec fn overrides_of(
    sent: Seq<(String, Json)>,
    title: Option<String>,
    description: Option<String>,
    dynamic: Seq<SentinelDynamicProperties>,
) -> bool {
    &&& text_at(sent, "alertDisplayNameFormat"@) == text_set(title)
    &&& value_of(sent, "alertDisplayNameFormat"@) is Some == text_set(title) is Some
    &&& text_at(sent, "alertDescriptionFormat"@) == text_set(description)
    &&& value_of(sent, "alertDescriptionFormat"@) is Some == text_set(description) is Some
    &&& text_at(sent, "alertTacticsColumnName"@) == override_of(dynamic, "Tactics"@)
    &&& value_of(sent, "alertTacticsColumnName"@) is Some == override_of(dynamic, "Tactics"@) is Some
    &&& text_at(sent, "alertSeverityColumnName"@) == override_of(dynamic, "Severity"@)
    &&& value_of(sent, "alertSeverityColumnName"@) is Some == override_of(
        dynamic,
        "Severity"@,
    ) is Some
    &&& value_of(sent, "alertDynamicProperties"@) is Some == (others(dynamic).len() > 0)
    &&& others(dynamic).len() > 0 ==> (value_of(sent, "alertDynamicProperties"@) matches Some(
        Json::Array(list),
    ) && listed_as(list@, others(dynamic)))
    &&& only(
        sent,
        set![
            "alertDisplayNameFormat"@,
            "alertDescriptionFormat"@,
            "alertTacticsColumnName"@,
            "alertSeverityColumnName"@,
            "alertDynamicProperties"@,
        ],
    )
}

/// `sent` is one `fieldMappings` entry.
pub open spec fn field_sent(sent: Json, field: SentinelMappingEntry) -> bool {
    sent matches Json::Object(mapping) && text_at(mapping@, "identifier"@) == Some(field.identifier@)
        && text_at(mapping@, "columnName"@) == Some(field.column@) && only(
        mapping@,
        set!["identifier"@, "columnName"@],
    )
}

/// `sent` is the `fieldMappings` of `fields`.
pub open spec fn fields_sent(sent: Seq<Json>, fields: Seq<SentinelMappingEntry>) -> bool {
    &&& sent.len() == fields.len()
    &&& forall|i: int| 0 <= i < sent.len() ==> field_sent(#[trigger] sent[i], fields[i])
}

/// `sent` is one entry of `entityMappings`.
pub open spec fn entity_sent(sent: Json, entity: SentinelEntityMapping) -> bool {
    sent matches Json::Object(mapping) && {
        &&& text_at(mapping@, "entityType"@) == Some(entity.entity@)
        &&& value_of(mapping@, "fieldMappings"@) matches Some(Json::Array(fields)) && fields_sent(
            fields@,
            entity.mappings@,
        )
        &&& only(mapping@, set!["entityType"@, "fieldMappings"@])
    }
}

/// `sent` is the `entityMappings` of `entities`.
pub open spec fn entities_sent(sent: Seq<Json>, entities: Seq<SentinelEntityMapping>) -> bool {
    &&& sent.len() == entities.len()
    &&& forall|i: int| 0 <= i < sent.len() ==> entity_sent(#[trigger] sent[i], entities[i])
}

/// The texts of every list, in order.
pub open spec fn all_of(lists: Seq<Vec<String>>) -> Seq<Seq<char>>
    decreases lists.len(),
{
    if lists.len() == 0 {
        Seq::empty()
    } else {
        all_of(lists.drop_last()) + texts(lists.last()@)
    }
}

/// The alert's own tactics, when it names any.
pub open spec fn own_tactics_of(alert: SentinelAlert) -> Option<Seq<Seq<char>>> {
    match alert.tactics {
        Some(tactics) if tactics@.len() > 0 => Some(texts(tactics@)),
        _ => None,
    }
}

/// `entityMappings` of the block is sent: it names one.
pub open spec fn mapped_entities(block: SentinelConfig) -> bool {
    block.entities matches Some(entities) && entities@.len() > 0
}

/// `customDetails` of the block is sent: it writes one.
pub open spec fn detailed(block: SentinelConfig) -> bool {
    block.alert.custom_details matches Some(details) && details@.len() > 0
}

/// Sentinel takes the block.
spec fn takes(
    block: SentinelConfig,
    facts: Facts<'_>,
    query: Result<String, CompileError>,
    strategy: Result<StatusStrategy, CompileError>,
    sendable: Result<Vec<String>, CompileError>,
) -> bool {
    &&& block.grouping matches Some(grouping) && grouping.alert matches Some(incident) && groups(
        incident,
    )
    &&& query is Ok
    &&& strategy is Ok
    &&& suppression_of(block.alert.suppression) is Some
    &&& scheduled(block.scheduling)
    &&& text_set(block.alert.severity) is Some || facts.has_response
    &&& sendable is Ok
}

/// The `severity` sent: the alert's, else the rule's; `Critical` as `High`.
pub open spec fn severity_sent(own: Option<String>, rule: Seq<char>) -> Seq<char> {
    let named = filled_or(own, rule);
    if named == "Critical"@ {
        "High"@
    } else {
        named
    }
}

/// No member at all.
pub open spec fn no_member(members: Seq<(String, Json)>) -> bool {
    forall|key: Seq<char>| #[trigger] value_of(members, key) is None
}

/// Nothing but `keys` is a member.
pub open spec fn holds_only(members: Seq<(String, Json)>, keys: Set<Seq<char>>) -> bool {
    only(members, keys)
}

/// Every member outside `keys` is as it was.
pub open spec fn same_outside(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    keys: Set<Seq<char>>,
) -> bool {
    forall|key: Seq<char>|
        !keys.contains(key) ==> #[trigger] value_of(after, key) == value_of(before, key)
}

/// An object with no member holds nothing.
proof fn lemma_nothing(members: Seq<(String, Json)>)
    requires
        members.len() == 0,
    ensures
        no_member(members),
{
}

/// The keys [`put_head`] writes.
pub open spec fn head_keys() -> Set<Seq<char>> {
    set!["enabled"@, "query"@, "alertRuleTemplateName"@, "templateVersion"@]
}

/// The keys [`put_timing`] writes.
pub open spec fn timing_keys() -> Set<Seq<char>> {
    set![
        "suppressionEnabled"@,
        "suppressionDuration"@,
        "queryFrequency"@,
        "queryPeriod"@,
        "triggerThreshold"@,
        "triggerOperator"@,
    ]
}

/// The keys [`put_attacks`] writes.
pub open spec fn attack_keys() -> Set<Seq<char>> {
    set!["tactics"@, "techniques"@, "subTechniques"@]
}

/// `sent` says whether the rule is on, what it runs and what it follows.
pub open spec fn heads(
    sent: Seq<(String, Json)>,
    query: Seq<char>,
    strategy: StatusStrategy,
    template: Option<SentinelTemplate>,
) -> bool {
    &&& value_of(sent, "enabled"@) == Some(Json::Bool(!(strategy is Disablement)))
    &&& text_at(sent, "query"@) == Some(query)
    &&& value_of(sent, "alertRuleTemplateName"@) is Some == template is Some
    &&& value_of(sent, "templateVersion"@) is Some == template is Some
    &&& template matches Some(template) ==> text_at(sent, "alertRuleTemplateName"@) == Some(
        template.uuid@,
    ) && text_at(sent, "templateVersion"@) == Some(template.version@)
}

/// `sent` holds the suppression.
pub open spec fn suppressed_as(
    sent: Seq<(String, Json)>,
    enabled: bool,
    duration: Seq<char>,
) -> bool {
    &&& value_of(sent, "suppressionEnabled"@) == Some(Json::Bool(enabled))
    &&& text_at(sent, "suppressionDuration"@) == Some(duration)
}

/// `sent` holds a scheduled rule's frequency, lookback and trigger; nothing of
/// them for an NRT rule.
pub open spec fn timed_as(
    sent: Seq<(String, Json)>,
    timing: Option<(Seq<char>, Seq<char>)>,
    trigger: Option<SentinelTrigger>,
) -> bool {
    &&& value_of(sent, "queryFrequency"@) is Some == timing is Some
    &&& value_of(sent, "queryPeriod"@) is Some == timing is Some
    &&& timing matches Some(timing) ==> text_at(sent, "queryFrequency"@) == Some(timing.0)
        && text_at(sent, "queryPeriod"@) == Some(timing.1)
    &&& value_of(sent, "triggerThreshold"@) is Some == (timing is Some && trigger is Some)
    &&& value_of(sent, "triggerOperator"@) is Some == (timing is Some && trigger is Some)
    &&& timing is Some ==> (trigger matches Some(trigger) ==> whole_at(sent, "triggerThreshold"@)
        == Some(trigger.threshold as int) && text_at(sent, "triggerOperator"@) == Some(
        trigger.operator@,
    ))
}

/// The frequency and lookback of a scheduled rule, as sent.
pub open spec fn timing_of(scheduling: SentinelScheduling) -> Option<(Seq<char>, Seq<char>)> {
    if scheduling.nrt == Some(true) {
        None
    } else {
        Some((iso_set(scheduling.frequency)->Some_0, iso_set(scheduling.lookback)->Some_0))
    }
}

/// `sent` holds the tactics, techniques and sub-techniques.
pub open spec fn attacks(
    sent: Seq<(String, Json)>,
    own: Option<Seq<Seq<char>>>,
    stages: Seq<Vec<String>>,
    sendable: Seq<Seq<char>>,
) -> bool {
    &&& value_of(sent, "tactics"@) is Some == (own is Some || sendable.len() > 0)
    &&& value_of(sent, "tactics"@) is Some ==> (value_of(sent, "tactics"@) matches Some(
        Json::Array(items),
    ) && strings_are(
        items@,
        match own {
            Some(own) => own,
            None => first_seen(all_of(stages)),
        },
    ))
    &&& value_of(sent, "techniques"@) is Some == (sendable.len() > 0)
    &&& sendable.len() > 0 ==> (value_of(sent, "techniques"@) matches Some(Json::Array(items))
        && strings_are(items@, first_seen(parents_source(sendable))))
    &&& value_of(sent, "subTechniques"@) is Some == (first_seen(subs_source(sendable)).len() > 0)
    &&& value_of(sent, "subTechniques"@) is Some ==> (value_of(sent, "subTechniques"@) matches Some(
        Json::Array(items),
    ) && strings_are(items@, first_seen(subs_source(sendable))))
}

/// One more detail: its key has its column, every other key what it had.
proof fn lemma_detail_put(
    before: Seq<(String, Json)>,
    after: Seq<(String, Json)>,
    details: Seq<SentinelCustomDetails>,
)
    requires
        details.len() > 0,
        details_sent(before, details.drop_last()),
        text_at(after, details.last().key@) == Some(details.last().column@),
        same_but(before, after, details.last().key@),
    ensures
        details_sent(after, details),
{
    assert forall|key: Seq<char>| #[trigger] text_at(after, key) == column_of(details, key) by {
        if key != details.last().key@ {
            assert(value_of(after, key) == value_of(before, key));
            assert(text_at(before, key) == column_of(details.drop_last(), key));
        }
    }
    assert forall|key: Seq<char>|
        #[trigger] value_of(after, key) is Some == column_of(details, key) is Some by {
        if key != details.last().key@ {
            assert(value_of(after, key) == value_of(before, key));
            assert(value_of(before, key) is Some == column_of(details.drop_last(), key) is Some);
        }
    }
}

/// `sent` is the `properties` of the block.
spec fn properties_of(
    sent: Seq<(String, Json)>,
    block: SentinelConfig,
    facts: Facts<'_>,
    query: Seq<char>,
    strategy: StatusStrategy,
    sendable: Seq<Seq<char>>,
) -> bool {
    &&& heads(sent, query, strategy, block.template)
    &&& suppression_of(block.alert.suppression) matches Some(suppressed) && suppressed_as(
        sent,
        suppressed.0,
        suppressed.1,
    )
    &&& timed_as(sent, timing_of(block.scheduling), block.trigger)
    &&& members_at(sent, "alertDetailsOverride"@) matches Some(overrides) && overrides_of(
        overrides,
        block.alert.title,
        block.alert.description,
        dynamic_of(block.alert.dynamic_properties),
    )
    &&& value_of(sent, "customDetails"@) is Some == detailed(block)
    &&& detailed(block) ==> (members_at(sent, "customDetails"@) matches Some(custom)
        && details_sent(custom, block.alert.custom_details->Some_0@))
    &&& block.grouping matches Some(grouping) && {
        &&& members_at(sent, "eventGroupingSettings"@) matches Some(events) && text_at(
            events,
            "aggregationKind"@,
        ) == Some(grouping.event@) && only(events, set!["aggregationKind"@])
        &&& members_at(sent, "incidentConfiguration"@) matches Some(incident) && value_of(
            incident,
            "createIncident"@,
        ) == Some(Json::Bool(block.alert.create_incident)) && (grouping.alert matches Some(of_alert)
            && (members_at(incident, "groupingConfiguration"@) matches Some(configuration)
            && grouping_sent(configuration, of_alert))) && only(
            incident,
            set!["createIncident"@, "groupingConfiguration"@],
        )
    }
    &&& value_of(sent, "entityMappings"@) is Some == mapped_entities(block)
    &&& mapped_entities(block) ==> (value_of(sent, "entityMappings"@) matches Some(
        Json::Array(items),
    ) && entities_sent(items@, block.entities->Some_0@))
    &&& text_at(sent, "severity"@) == Some(severity_sent(block.alert.severity, facts.severity@))
    &&& text_at(sent, "displayName"@) == Some(facts.name@)
    &&& text_at(sent, "description"@) == Some(facts.description@)
    &&& attacks(sent, own_tactics_of(block.alert), facts.stages@, sendable)
    &&& only(
        sent,
        set![
            "enabled"@,
            "query"@,
            "alertRuleTemplateName"@,
            "templateVersion"@,
            "suppressionEnabled"@,
            "suppressionDuration"@,
            "queryFrequency"@,
            "queryPeriod"@,
            "triggerThreshold"@,
            "triggerOperator"@,
            "alertDetailsOverride"@,
            "customDetails"@,
            "eventGroupingSettings"@,
            "incidentConfiguration"@,
            "entityMappings"@,
            "severity"@,
            "displayName"@,
            "description"@,
            "tactics"@,
            "techniques"@,
            "subTechniques"@,
        ],
    )
}

/// `body` is the request of `block`: its kind and its properties.
spec fn requests(
    body: Seq<(String, Json)>,
    block: SentinelConfig,
    facts: Facts<'_>,
    query: Seq<char>,
    strategy: StatusStrategy,
    sendable: Seq<Seq<char>>,
) -> bool {
    &&& text_at(body, "kind"@) == Some(
        if block.scheduling.nrt == Some(true) {
            "NRT"@
        } else {
            "Scheduled"@
        },
    )
    &&& members_at(body, "properties"@) matches Some(properties) && properties_of(
        properties,
        block,
        facts,
        query,
        strategy,
        sendable,
    )
    &&& only(body, set!["kind"@, "properties"@])
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// A rule of the Sentinel `block` (YAML, indented under `sentinel:`).
    fn rule_of(block: &str) -> Rule {
        let text = format!(
            "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8099-000000000001\n\
             response:\n  alert_severity: High\nconfigurations:\n  sentinel:\n{block}"
        );
        let document = opentide_schema::node::load(&text).unwrap();
        Rule::new(document.root_node().unwrap(), None)
    }

    const VALID: &str = "    status: STAGING\n    query: SecurityEvent\n    scheduling:\n      \
                         frequency: PT1H\n      lookback: PT1H\n    alert:\n      suppression: \
                         false\n";

    /// The block is read by `SentinelConfig` (#1951); an exclusion's `let`
    /// bindings keep their written order and their non-ASCII text.
    #[test]
    fn the_block_is_read_by_its_model_in_its_order() {
        let block = format!(
            "{VALID}    exclusions:\n      - raw: '| where A != zeta'\n        name: a\n        owner: o\n        reason: é\n        \
             let:\n          zeta: \"é😀\"\n          alpha: 1\n"
        );
        let rule = rule_of(&block);
        let config = block_of(&rule).unwrap();
        assert_eq!(
            compiled(&rule, &config.query),
            "let zeta = \"é😀\";\nlet alpha = 1;\nSecurityEvent\n| where A != zeta"
        );
    }

    /// The rule's query with its exclusions, for tenant `t`.
    fn compiled(rule: &Rule, base: &str) -> String {
        crate::exclusions::compile_written(
            base,
            rule.block("sentinel")
                .and_then(|block| block.get("exclusions")),
            &crate::exclusions::target(rule, PlatformId::Sentinel),
            "t",
            jiff::civil::date(2026, 1, 1),
        )
        .unwrap()
    }

    /// The refusal of a block the model refuses: its code, field and reason.
    fn refusal(block: &str) -> CompileError {
        let error = block_of(&rule_of(block)).unwrap_err();
        assert_eq!(error.code, CompileCode::Failed, "{error}");
        assert_eq!(error.hint.as_deref(), Some(typed::REFUSED_HINT));
        // Nothing of an intermediate text or of serde's enum handling.
        assert!(!error.reason.contains("line 1"), "{error}");
        assert!(!error.reason.contains("untagged"), "{error}");
        error
    }

    /// A block the model refuses fails the compile, before any deploy check,
    /// at the field path the rule wrote and with the reason `validate`'s
    /// `schema` check gives (#1951); the old compile read past these.
    #[test]
    fn a_missing_alert_is_refused_at_its_path() {
        let error = refusal(&VALID.replace("    alert:\n      suppression: false\n", ""));
        assert_eq!(
            error.reason,
            "Sentinel cannot compile this rule: configurations.sentinel.alert: missing required field"
        );
        assert_eq!(error.field, ["configurations", "sentinel", "alert"]);
    }

    #[test]
    fn an_unknown_key_is_refused_at_its_path() {
        let error = refusal(&format!(
            "{VALID}    grouping:\n      event: SingleAlert\n      alert:\n        enabled: false\n        \
             sevérity: 1\n"
        ));
        assert_eq!(
            error.reason,
            "Sentinel cannot compile this rule: configurations.sentinel.grouping.alert.sevérity: \
             unknown field"
        );
        assert_eq!(
            error.field,
            [
                "configurations",
                "sentinel",
                "grouping",
                "alert",
                "sevérity"
            ]
        );
    }

    #[test]
    fn a_bad_suppression_is_refused_at_its_path() {
        let error = refusal(&VALID.replace("suppression: false", "suppression: 5"));
        assert!(
            error.reason.starts_with(
                "Sentinel cannot compile this rule: configurations.sentinel.alert.suppression: "
            ),
            "{error}"
        );
        assert_eq!(
            error.field,
            ["configurations", "sentinel", "alert", "suppression"]
        );
    }

    /// A value only a field's own check refuses is left to the compile,
    /// which refuses a duration it cannot read with its own code and words,
    /// as before.
    #[test]
    fn a_bad_duration_is_left_to_the_compile() {
        let config = block_of(&rule_of(
            &VALID.replace("frequency: PT1H", "frequency: bientôt"),
        ))
        .unwrap();
        let error = iso(&config.scheduling.frequency.unwrap()).unwrap_err();
        assert_eq!(error.code, CompileCode::InvalidRule, "{error}");
        assert!(
            error.reason.starts_with("Duration \"bientôt\" is not"),
            "{error}"
        );
    }

    /// Every error the block earns is named, in the model's order.
    #[test]
    fn every_refusal_is_named() {
        let block = VALID.replace("    alert:\n      suppression: false\n", "") + "    bogus: 1\n";
        let error = refusal(&block);
        assert_eq!(
            error.reason,
            "Sentinel cannot compile this rule: configurations.sentinel.alert: missing required field; \
             configurations.sentinel.bogus: unknown field"
        );
        assert_eq!(error.field, ["configurations", "sentinel", "alert"]);
    }

    /// No block at all keeps its own error.
    #[test]
    fn no_block_keeps_its_own_error() {
        assert_eq!(
            block_of(&rule_of("    {}\n")).unwrap_err().code,
            CompileCode::InvalidRule
        );
    }

    /// A non-finite `let` value keeps its `let` statement, as `real(...)`,
    /// as it did before the typed conversion, and so do a `-0.0` and a
    /// timestamp (a string in YAML 1.2). An integer past `i64` never gets
    /// here: the YAML loader refuses it.
    #[test]
    fn non_finite_let_values_are_kept() {
        let block = format!(
            "{VALID}    exclusions:\n      - raw: '| where A != a'\n        name: a\n        owner: o\n        reason: r\n        \
             let:\n          a: .inf\n          b: -.inf\n          c: .nan\n          d: -0.0\n          \
             f: 2024-01-01T00:00:00Z\n"
        );
        let rule = rule_of(&block);
        let config = block_of(&rule).unwrap();
        let old = compiled(&rule, &config.query);
        assert!(
            old.starts_with(
                "let a = real(+inf);\nlet b = real(-inf);\nlet c = real(nan);\nlet d = -0.0;\n"
            ),
            "{old}"
        );
        assert!(old.contains("let f = \"2024-01-01T00:00:00Z\";"), "{old}");
        assert_eq!(old.matches("let ").count(), 5, "{old}");
    }

    #[test]
    fn stages_become_sentinel_tactics() {
        assert_eq!(tactic("Command and Control"), Some("CommandAndControl"));
        assert_eq!(tactic("stealth"), Some("DefenseEvasion"));
        assert_eq!(tactic("Defense Impairment"), Some("DefenseEvasion"));
        assert_eq!(tactic("Evasion"), Some("DefenseEvasion"));
        assert_eq!(tactic("Privilege Escalation"), Some("PrivilegeEscalation"));
        assert_eq!(tactic("Network Effects"), None);
    }

    #[test]
    fn sub_techniques_are_split_from_their_parents() {
        let ids: Vec<String> = ["T1556.009", "T1556", "T1059.001", "T1059.001"]
            .iter()
            .map(|id| (*id).to_owned())
            .collect();
        let (techniques, subs) = split_techniques(&ids);
        assert_eq!(techniques, ["T1556", "T1059"]);
        assert_eq!(subs, ["T1556.009", "T1059.001"]);
    }

    #[test]
    fn techniques_newer_than_v18_map_to_their_v18_ids() {
        let ids: Vec<String> = ["T1562.008", "T1562.001", "T1685.002", "T1070.002"]
            .iter()
            .map(|id| (*id).to_owned())
            .collect();
        let mut warnings = Vec::new();
        let sendable = v18_techniques("Rule r (n)", &ids, &mut warnings);
        assert_eq!(sendable, ["T1562.008", "T1562.001", "T1070.002"]);
        let (parents, subs) = split_techniques(&sendable);
        assert_eq!(parents, ["T1562", "T1070"]);
        assert_eq!(subs, ["T1562.008", "T1562.001", "T1070.002"]);
        assert_eq!(warnings.len(), 1);
        assert_eq!(warnings[0].0, TECHNIQUE_NEWER_CODE);
        assert!(warnings[0].1.contains("Rule r (n)"), "{}", warnings[0].1);
        assert!(warnings[0].1.contains("T1562.008 in place of T1685.002"));
    }

    #[test]
    fn a_newer_sub_technique_without_a_replacement_sends_its_v18_parent() {
        let mut warnings = Vec::new();
        let sendable = v18_techniques("Rule r (n)", &["T1027.018".into()], &mut warnings);
        assert_eq!(sendable, ["T1027"]);
        assert_eq!(warnings.len(), 1);
        assert!(
            warnings[0]
                .1
                .contains("sending T1027 in place of T1027.018"),
            "{}",
            warnings[0].1
        );
    }

    #[test]
    fn a_newer_sub_technique_of_a_newer_parent_sends_the_parents_v18_parents() {
        let mut warnings = Vec::new();
        let sendable = v18_techniques(
            "Rule r (n)",
            &["T1685.007".into(), "T1686.003".into()],
            &mut warnings,
        );
        // T1685 replaced T1562 (and two of its sub-techniques); T1686 replaced
        // only a sub-technique, so nothing is dot-free.
        assert_eq!(sendable, ["T1562"]);
        assert!(
            warnings[0]
                .1
                .contains("sending T1562 in place of T1685.007"),
            "{}",
            warnings[0].1
        );
        assert!(
            warnings[1].1.contains("leaving out T1686.003"),
            "{}",
            warnings[1].1
        );
    }

    #[test]
    fn a_newer_parent_without_a_v18_equivalent_is_left_out_with_a_warning() {
        let mut warnings = Vec::new();
        let sendable = v18_techniques(
            "Rule r (n)",
            &["T1691".into(), "T1059".into()],
            &mut warnings,
        );
        assert_eq!(sendable, ["T1059"]);
        assert!(
            warnings[0].1.contains("leaving out T1691"),
            "{}",
            warnings[0].1
        );
    }

    #[test]
    fn unknown_and_retired_ids_are_named_as_such() {
        let mut warnings = Vec::new();
        let sendable = v18_techniques(
            "Rule r (n)",
            &["T9999".into(), "T1002".into(), "T1476".into()],
            &mut warnings,
        );
        assert_eq!(sendable, ["T1560"]);
        assert!(
            warnings[0]
                .1
                .contains("not an ATT&CK v18 id Sentinel knows"),
            "{}",
            warnings[0].1
        );
        assert!(warnings[1].1.contains("sending T1560 in place of T1002"));
        assert!(
            warnings[2].1.contains("leaving out T1476"),
            "{}",
            warnings[2].1
        );
    }

    #[test]
    fn title_capitalises_each_word() {
        assert_eq!(title("command and control"), "Command And Control");
        assert_eq!(title("PRE-attack"), "Pre-Attack");
    }
}
