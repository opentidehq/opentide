//! The Bitdefender GravityZone JSON-RPC params (bitdefender-1.0, Deploy):
//! what a block deploys,
//! derived from the rule (the GravityZone name, description, severity and
//! tags) and the tenant (targets, tags, the partner company), as the
//! `params` of `createCustomRule`, `updateCustomRule` and `deleteCustomRule`.
//!
//! Every update carries the whole payload, because GravityZone keeps the
//! stored value of any optional parameter it is not sent: no `alert` sends
//! `filters: []`, no targets sends `targets: {}`. Every call carries
//! `type: 1`, a detection rule: exclusion rules (`type: 2`) are never sent.

use opentide_schema::objects::platform::bitdefender::checks::targets_shape_ok_json;
use opentide_schema::objects::platform::bitdefender::{
    BitdefenderActions, BitdefenderConfig, BitdefenderCriterion, BitdefenderDetection,
    BitdefenderProcessScope, BitdefenderTargets, BitdefenderYara, CriterionValue, Kind,
    ProcessAction, ScanType, Severity, cut, gravityzone_name, normalise,
};

use crate::Context;
use crate::compiler::{self, Compiler};
use crate::config::Tenant;
use crate::deploy::{Action, setup, texts};
use crate::json::{Json, Object};
use crate::request::{put, put_members, put_text, put_whole};
#[cfg(verus_keep_ghost)]
use crate::request::{
    as_set, lemma_empty, members_at, only, same_but, text_at, value_of, whole_at,
};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed;
#[cfg(verus_keep_ghost)]
use opentide_core::json::{index_of, keys_of, lemma_index_of, unique_keys};
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::bitdefender::{
    chosen_name, cut_spec, normalise_spec, refused, replaced, replacement, text_of, trimmed_start,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;
#[cfg(verus_keep_ghost)]
use vstd::string::StrSliceExecFns;

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Bitdefender.as_str();

/// The platform's display name, in a failure's message.
pub const DISPLAY: &str = "Bitdefender GravityZone";

/// Every call's `type`: a detection rule.
#[verus_verify]
pub const RULE_TYPE: i64 = 1;

/// `createCustomRule`.
pub const CREATE: &str = "createCustomRule";
/// `updateCustomRule`.
pub const UPDATE: &str = "updateCustomRule";
/// `deleteCustomRule`.
pub const DELETE: &str = "deleteCustomRule";

/// The severity of a rule whose block and response name none: Medium.
#[verus_verify]
pub const DEFAULT_SEVERITY: i64 = 2;

/// `bitdefender_targets_shape`: targets that hold no alias.
pub const TARGETS_SHAPE: &str = CompileCode::BitdefenderTargetsShape.as_str();

/// `response.alert_severity` → `settings.severity` (bitdefender-1.0, Severity).
#[verus_spec(r =>
    ensures
        match r {
            Some(level) => level_of(severity@) == Some(level as int),
            None => level_of(severity@) is None,
        },
)]
fn alert_severity(severity: &str) -> Option<i64> {
    proof! {
        reveal_strlit("critical");
        reveal_strlit("high");
        reveal_strlit("medium");
        reveal_strlit("low");
        reveal_strlit("informational");
    }
    if severity == "critical" || severity == "high" {
        Some(3)
    } else if severity == "medium" {
        Some(2)
    } else if severity == "low" || severity == "informational" {
        Some(1)
    } else {
        None
    }
}

/// What a block deploys on one tenant, after derivation (`GravityZoneRule`).
#[derive(Debug, Clone, PartialEq)]
pub struct GravityZoneRule {
    /// The rule's UUID.
    pub uuid: String,
    /// A Basic or a YARA rule.
    pub kind: Kind,
    /// The GravityZone name.
    pub name: String,
    /// The rule's description, whitespace collapsed and cut at 1024 characters
    /// ([`derive_description`]).
    pub description: String,
    /// The block's, ATT&CK, `opentide` and tenant tags, normalised and unique
    /// ([`derive_tags`]).
    pub tags: Vec<String>,
    /// The request's `settings`: status, severity, then the YARA query or the
    /// detection criteria ([`derive_settings`]).
    pub settings: Object,
    /// `targets`, resolved against the tenant; `None` for the whole company.
    pub targets: Option<Json>,
    /// The partner company that owns created rules.
    pub company_id: Option<String>,
}

/// A `targets` the tenant cannot resolve: an
/// unknown alias, or no alias at all. A deploy reports it, and a dry run's
/// compile diagnostic reads it, under the same code.
pub fn target_error(code: CompileCode, reason: &str, tenant: Option<&str>) -> CompileError {
    let reason = match tenant {
        Some(tenant) => format!("tenant {tenant:?}: {reason}"),
        None => reason.to_owned(),
    };
    let hint = if code == CompileCode::BitdefenderTargetUnknown {
        "add the alias to the tenant's endpoint_tags or companies table, or change the block's \
         targets"
    } else {
        "set exactly one of endpoint_tags and companies, or leave targets out"
    };
    CompileError::new(code, reason, Some(hint))
}

fn block_json(rule: &Rule) -> Result<&Json, CompileError> {
    rule.block(PLATFORM).ok_or_else(|| {
        CompileError::failed(
            DISPLAY,
            &format!(
                "Rule {} ({}) has no bitdefender block",
                rule.uuid, rule.name
            ),
        )
    })
}

/// GravityZone's maximum of YARA rules per company (bitdefender-1.0).
pub const YARA_RULE_LIMIT: usize = 50;
/// A deploy that would leave a tenant more YARA rules than
/// [`YARA_RULE_LIMIT`]: its YARA creates are refused before anything is sent.
pub const YARA_RULE_LIMIT_CODE: &str = "bitdefender_yara_rule_limit";

/// Whether the rule's Bitdefender block deploys a YARA rule; `false` for a
/// block its model does not read (compiling it reports why).
pub fn is_yara(rule: &Rule) -> bool {
    block_of(rule).is_ok_and(|block| block.kind() == Kind::Yara)
}

/// Why a deploy to `tenant` is refused its YARA creates, or `None` within the
/// limit: `recorded` YARA rules have an id there in deployment state and the
/// run creates `created` more. A deletion in the same run makes no room: the
/// rules are sent in plan order, so a create may reach GravityZone first.
pub fn yara_rule_limit(tenant: &str, recorded: usize, created: usize) -> Option<String> {
    let after = recorded + created;
    (after > YARA_RULE_LIMIT).then(|| {
        format!(
            "the deploy would leave {after} YARA rules on tenant {:?} ({recorded} recorded in \
             deployment state, {created} to create), and GravityZone allows at most \
             {YARA_RULE_LIMIT} per company. No YARA rule is created on this tenant: retire some \
             first (a deletion in the same run is sent in plan order, so it makes no room), or \
             deploy fewer",
            tenant.trim()
        )
    })
}

/// The rule's Bitdefender block, read by its model (`BitdefenderConfig`,
/// #1951; `typed::read_block`), or the error naming the field it refuses.
pub fn block_of(rule: &Rule) -> Result<BitdefenderConfig, CompileError> {
    typed::read_block(block_json(rule)?, PLATFORM, DISPLAY)
}

/// The strategy the block's status maps to.
pub fn strategy(cx: &Context<'_>, rule: &Rule) -> Result<StatusStrategy, CompileError> {
    let status = block_of(rule)?.status;
    crate::deploy::strategy(cx, DISPLAY, &status)
}

/// The longest description; a longer one is cut with a trailing `…`.
#[verus_verify]
pub const DESCRIPTION_LIMIT: usize = 1024;
/// The longest tag.
#[verus_verify]
pub const TAG_LIMIT: usize = 128;
/// The shortest tag.
#[verus_verify]
pub const TAG_MINIMUM: usize = 2;

/// `collapsed` normalised, cut at 1024 characters with a trailing `…`
/// (`derive_description`'s kernel): `description_spec`, and whatever the text,
/// a description GravityZone takes.
#[verus_spec(r => ensures r@ == description_spec(collapsed@), description_ok(r@))]
pub fn describe(collapsed: &str) -> String {
    let text = normalise(collapsed);
    if text.as_str().unicode_len() <= DESCRIPTION_LIMIT {
        return text;
    }
    let mut out = cut(&text, DESCRIPTION_LIMIT - 1);
    out.push('\u{2026}');
    proof! {
        assert(out@ == normalise_spec(collapsed@).take(DESCRIPTION_LIMIT - 1).push('\u{2026}'));
        assert(out@[0] == text@[0]);
        assert forall|i: int| 0 <= i < out@.len() implies !refused(#[trigger] out@[i]) by {
            if i < out@.len() - 1 {
                assert(out@[i] == text@[i]);
            }
        }
    }
    out
}

/// `text` with each run of whitespace as one space, and none at the ends.
// unproved(library): `str::split_whitespace` and `join`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == collapsed_of(text@))]
fn collapsed(text: &str) -> String {
    text.split_whitespace().collect::<Vec<&str>>().join(" ")
}

/// Whitespace collapsed, normalised, cut at 1024 characters with a trailing
/// `…` (`derive_description`): [`collapsed`], then [`describe`].
#[verus_spec(r =>
    ensures
        r@ == description_spec(collapsed_of(description@)),
        description_ok(r@),
)]
pub fn derive_description(description: &str) -> String {
    let collapsed = collapsed(description);
    describe(collapsed.as_str())
}

/// The block's `severity`, else `response.alert_severity`'s (`answered`: its
/// text, trimmed and lower case), else Medium (`derive_severity`).
#[verus_spec(r => ensures r == severity_sent(severity, answered))]
fn derive_severity(severity: Option<Severity>, answered: Option<&String>) -> i64 {
    match severity {
        Some(Severity::Low) => 1,
        Some(Severity::Medium) => 2,
        Some(Severity::High) => 3,
        None => match answered {
            Some(answered) => match alert_severity(answered.as_str()) {
                Some(level) => level,
                None => DEFAULT_SEVERITY,
            },
            None => DEFAULT_SEVERITY,
        },
    }
}

/// Whether `tags` holds `tag`.
#[verus_spec(r => ensures r == holds_tag(tags@, tag@))]
fn contains_tag(tags: &[String], tag: &String) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= tags@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] tags@[j])@ != tag@,
        decreases tags.len() - i,
    ))]
    while i < tags.len() {
        if tags[i] == *tag {
            return true;
        }
        i += 1;
    }
    false
}

/// The tags of `candidates` (`derive_tags`'s kernel): each candidate
/// normalised and cut, kept when it has [`TAG_MINIMUM`] characters or more and
/// is not already there. Every tag is one GravityZone takes, none is twice in
/// the list, every candidate that makes a tag is among them, and every tag
/// comes from a candidate.
#[expect(
    clippy::too_many_lines,
    reason = "the proof blocks are most of it, and Verus expands one to a statement"
)]
#[verus_spec(tags =>
    ensures
        forall|i: int| 0 <= i < tags@.len() ==> tag_valid(#[trigger] tags@[i]@),
        forall|i: int, j: int|
            0 <= i < j < tags@.len() ==> (#[trigger] tags@[i])@ != (#[trigger] tags@[j])@,
        forall|k: int|
            0 <= k < candidates@.len() && tagged((#[trigger] candidates@[k])@).len()
                >= TAG_MINIMUM ==> holds_tag(tags@, tagged(candidates@[k]@)),
        forall|i: int|
            0 <= i < tags@.len() ==> made_by(candidates@, (#[trigger] tags@[i])@),
)]
pub fn tags_of(candidates: &[String]) -> Vec<String> {
    let mut tags: Vec<String> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= candidates@.len(),
            forall|i: int| 0 <= i < tags@.len() ==> tag_valid(#[trigger] tags@[i]@),
            forall|i: int, j: int|
                0 <= i < j < tags@.len() ==> (#[trigger] tags@[i])@ != (#[trigger] tags@[j])@,
            forall|m: int|
                0 <= m < k && tagged((#[trigger] candidates@[m])@).len() >= TAG_MINIMUM
                    ==> holds_tag(tags@, tagged(candidates@[m]@)),
            forall|i: int|
                0 <= i < tags@.len() ==> made_by(candidates@.take(k as int), (#[trigger] tags@[i])@),
        decreases candidates.len() - k,
    ))]
    while k < candidates.len() {
        let normalised = normalise(&candidates[k]);
        let tag = cut(&normalised, TAG_LIMIT);
        let wide_enough = tag.as_str().unicode_len() >= TAG_MINIMUM;
        let listed = contains_tag(&tags, &tag);
        proof! {
            assert(tag@ == tagged(candidates@[k as int]@));
            if tag@.len() > 0 {
                assert(tag@[0] == normalised@[0]);
            }
            assert forall|j: int| 0 <= j < tag@.len() implies !refused(#[trigger] tag@[j]) by {
                if normalised@.len() > TAG_LIMIT {
                    assert(tag@ == normalised@.take(TAG_LIMIT as int));
                }
                assert(tag@[j] == normalised@[j]);
            }
            assert(candidates@.take(k as int + 1)[k as int] == candidates@[k as int]);
            assert forall|i: int| 0 <= i < tags@.len() implies made_by(
                candidates@.take(k as int + 1),
                (#[trigger] tags@[i])@,
            ) by {
                assert(candidates@.take(k as int + 1).take(k as int) =~= candidates@.take(k as int));
                lemma_made_by_prefix(candidates@.take(k as int + 1), k as int, tags@[i]@);
            }
        }
        if wide_enough && !listed {
            proof_decl! { let ghost before = tags@; }
            tags.push(tag);
            proof! {
                let after = tags@;
                assert(after == before.push(tag));
                assert forall|i: int| 0 <= i < after.len() implies tag_valid(
                    #[trigger] after[i]@,
                ) by {
                    if i < before.len() {
                        assert(after[i] == before[i]);
                    }
                }
                assert forall|i: int, j: int| 0 <= i < j < after.len() implies (
                #[trigger] after[i])@ != (#[trigger] after[j])@ by {
                    if j < before.len() {
                        assert(after[i] == before[i] && after[j] == before[j]);
                    } else {
                        assert(after[i] == before[i]);
                        if after[i]@ == tag@ {
                            assert(holds_tag(before, tag@));
                        }
                    }
                }
                assert forall|m: int|
                    0 <= m < k + 1 && tagged((#[trigger] candidates@[m])@).len()
                        >= TAG_MINIMUM implies holds_tag(after, tagged(candidates@[m]@)) by {
                    if m < k {
                        let i = choose|i: int|
                            0 <= i < before.len() && (#[trigger] before[i])@ == tagged(candidates@[m]@);
                        assert(after[i] == before[i]);
                    } else {
                        assert(after[before.len() as int] == tag);
                    }
                }
                assert forall|i: int| 0 <= i < after.len() implies made_by(
                    candidates@.take(k as int + 1),
                    (#[trigger] after[i])@,
                ) by {
                    if i < before.len() {
                        assert(after[i] == before[i]);
                    } else {
                        assert(after[i] == tag);
                        lemma_made_by_longer(candidates@.take(k as int + 1), k as int, tag@);
                    }
                }
            }
        } else {
            proof! {
                assert forall|m: int|
                    0 <= m < k + 1 && tagged((#[trigger] candidates@[m])@).len()
                        >= TAG_MINIMUM implies holds_tag(tags@, tagged(candidates@[m]@)) by {
                    if m == k {
                        assert(wide_enough && listed);
                    }
                }
            }
        }
        k += 1;
    }
    proof! {
        assert(candidates@.take(candidates@.len() as int) =~= candidates@);
    }
    tags
}

/// The candidates `derive_tags` reads, in its order: `head` (the block's tags
/// and the ATT&CK ids), `opentide`, `opentide:<uuid>`, then the tenant's tags,
/// through [`tags_of`]. Besides what [`tags_of`] proves, `opentide` and
/// `opentide:<uuid>` (as normalised and cut) are always among the tags. None
/// of the others is lost either: each of `identity_candidates` that makes a
/// tag is among them, and every tag comes from one.
#[verus_spec(tags =>
    ensures
        forall|k: int|
            0 <= k < identity_candidates(head@, uuid@, tenant_tags@).len() && tagged(
                #[trigger] identity_candidates(head@, uuid@, tenant_tags@)[k],
            ).len() >= TAG_MINIMUM ==> holds_tag(
                tags@,
                tagged(identity_candidates(head@, uuid@, tenant_tags@)[k]),
            ),
        forall|i: int|
            0 <= i < tags@.len() ==> exists|k: int|
                0 <= k < identity_candidates(head@, uuid@, tenant_tags@).len() && (
                #[trigger] tags@[i])@ == tagged(
                    #[trigger] identity_candidates(head@, uuid@, tenant_tags@)[k],
                ),
        forall|i: int| 0 <= i < tags@.len() ==> tag_valid(#[trigger] tags@[i]@),
        forall|i: int, j: int|
            0 <= i < j < tags@.len() ==> (#[trigger] tags@[i])@ != (#[trigger] tags@[j])@,
        holds_tag(tags@, tagged("opentide"@)),
        holds_tag(tags@, tagged("opentide:"@ + uuid@)),
)]
pub fn identity_tags_of(head: Vec<String>, uuid: &str, tenant_tags: &[String]) -> Vec<String> {
    proof_decl! { let ghost first = head@; }
    let mut candidates = head;
    proof_decl! { let ghost at: int = candidates@.len() as int; }
    candidates.push("opentide".to_owned());
    let mut own = "opentide:".to_owned();
    own.push_str(uuid);
    candidates.push(own);
    proof! {
        reveal_strlit("opentide");
        reveal_strlit("opentide:");
        assert(candidates@[at]@ == "opentide"@);
        assert(candidates@[at + 1]@ == "opentide:"@ + uuid@);
        assert(tag_texts(candidates@) =~= identity_candidates(first, uuid@, tenant_tags@.take(0)));
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= tenant_tags@.len(),
            candidates@.len() >= at + 2,
            candidates@[at]@ == "opentide"@,
            candidates@[at + 1]@ == "opentide:"@ + uuid@,
            tag_texts(candidates@) == identity_candidates(first, uuid@, tenant_tags@.take(i as int)),
        decreases tenant_tags.len() - i,
    ))]
    while i < tenant_tags.len() {
        proof_decl! { let ghost before = candidates@; }
        candidates.push(tenant_tags[i].clone());
        proof! {
            let tag = tenant_tags@[i as int]@;
            assert(candidates@.last()@ == tag);
            assert(tag_texts(candidates@) =~= tag_texts(before).push(tag));
            assert(tag_texts(tenant_tags@.take(i as int + 1)) =~= tag_texts(
                tenant_tags@.take(i as int),
            ).push(tag));
            assert(identity_candidates(first, uuid@, tenant_tags@.take(i as int + 1))
                =~= identity_candidates(first, uuid@, tenant_tags@.take(i as int)).push(tag));
        }
        i += 1;
    }
    proof! {
        reveal_strlit("opentide");
        reveal_strlit("opentide:");
        lemma_tagged_wide("opentide"@);
        lemma_tagged_wide("opentide:"@ + uuid@);
    }
    let tags = tags_of(&candidates);
    proof! {
        let all = identity_candidates(first, uuid@, tenant_tags@);
        assert(tenant_tags@.take(i as int) =~= tenant_tags@);
        assert(all.len() == candidates@.len());
        assert forall|k: int| 0 <= k < all.len() && tagged(#[trigger] all[k]).len()
            >= TAG_MINIMUM implies holds_tag(tags@, tagged(all[k])) by {
            assert(all[k] == candidates@[k]@);
        }
        assert forall|t: int| 0 <= t < tags@.len() implies exists|k: int|
            0 <= k < all.len() && (#[trigger] tags@[t])@ == tagged(#[trigger] all[k]) by {
            assert(made_by(candidates@, tags@[t]@));
            let k = choose|k: int|
                0 <= k < candidates@.len() && tags@[t]@ == tagged((#[trigger] candidates@[k])@);
            assert(all[k] == candidates@[k]@);
        }
        assert(tagged(candidates@[at]@).len() >= TAG_MINIMUM);
        assert(tagged(candidates@[at + 1]@).len() >= TAG_MINIMUM);
    }
    tags
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What [`describe`] writes for a text whose whitespace is already
/// collapsed: normalised, and when longer than [`DESCRIPTION_LIMIT`]
/// characters cut short of it with a trailing `…`.
pub open spec fn description_spec(collapsed: Seq<char>) -> Seq<char> {
    let text = normalise_spec(collapsed);
    if text.len() <= DESCRIPTION_LIMIT {
        text
    } else {
        cut_spec(text, DESCRIPTION_LIMIT - 1).push('\u{2026}')
    }
}

/// A description GravityZone takes: none of `< > ' "`, no whitespace first,
/// at most [`DESCRIPTION_LIMIT`] characters.
pub open spec fn description_ok(text: Seq<char>) -> bool {
    &&& text.len() <= DESCRIPTION_LIMIT
    &&& forall|i: int| 0 <= i < text.len() ==> !refused(#[trigger] text[i])
    &&& text.len() == 0 || !is_white_space(text[0])
}

/// The tag `candidate` is written as: normalised, cut at [`TAG_LIMIT`]
/// characters.
pub open spec fn tagged(candidate: Seq<char>) -> Seq<char> {
    cut_spec(normalise_spec(candidate), TAG_LIMIT as int)
}

/// A tag GravityZone takes: none of `< > ' "`, no whitespace first, between
/// [`TAG_MINIMUM`] and [`TAG_LIMIT`] characters.
pub open spec fn tag_valid(tag: Seq<char>) -> bool {
    &&& TAG_MINIMUM <= tag.len() <= TAG_LIMIT
    &&& forall|i: int| 0 <= i < tag.len() ==> !refused(#[trigger] tag[i])
    &&& !is_white_space(tag[0])
}

/// The texts of `tags`, in order.
pub open spec fn tag_texts(tags: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(tags.len(), |i: int| tags[i]@)
}

/// Every text a rule's tags are made of, in order: `head` (the block's tags
/// and the ATT&CK ids), `opentide`, `opentide:<uuid>`, the tenant's tags.
pub open spec fn identity_candidates(
    head: Seq<String>,
    uuid: Seq<char>,
    tenant: Seq<String>,
) -> Seq<Seq<char>> {
    tag_texts(head) + seq!["opentide"@, "opentide:"@ + uuid] + tag_texts(tenant)
}

/// Whether `tags` holds a tag whose text is `text`.
pub open spec fn holds_tag(tags: Seq<String>, text: Seq<char>) -> bool {
    exists|i: int| 0 <= i < tags.len() && (#[trigger] tags[i])@ == text
}

/// Whether a candidate of `candidates` makes the tag `tag`.
pub open spec fn made_by(candidates: Seq<String>, tag: Seq<char>) -> bool {
    exists|k: int| 0 <= k < candidates.len() && tag == tagged((#[trigger] candidates[k])@)
}

/// A candidate makes a tag, and so does the list that holds it.
proof fn lemma_made_by_longer(candidates: Seq<String>, k: int, tag: Seq<char>)
    requires
        0 <= k < candidates.len(),
        tag == tagged(candidates[k]@),
    ensures
        made_by(candidates, tag),
{
}

/// A tag made from a prefix of the candidates is made from all of them.
proof fn lemma_made_by_prefix(candidates: Seq<String>, k: int, tag: Seq<char>)
    requires
        0 <= k <= candidates.len(),
        made_by(candidates.take(k), tag),
    ensures
        made_by(candidates, tag),
{
    let m = choose|m: int|
        0 <= m < candidates.take(k).len() && tag == tagged((#[trigger] candidates.take(k)[m])@);
    assert(candidates.take(k)[m] == candidates[m]);
}

/// A text of two characters or more, neither refused nor whitespace first,
/// makes a tag.
proof fn lemma_tagged_wide(text: Seq<char>)
    requires
        text.len() >= TAG_MINIMUM,
        !refused(text[0]),
        !is_white_space(text[0]),
    ensures
        tagged(text).len() >= TAG_MINIMUM,
{
    let all = replaced(text);
    assert(all[0] == replacement(text[0]));
    assert(trimmed_start(all) == all);
}

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExBitdefenderConfig(BitdefenderConfig);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExBitdefenderDetection(BitdefenderDetection);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExBitdefenderCriterion(BitdefenderCriterion);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExCriterionValue(CriterionValue);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExBitdefenderYara(BitdefenderYara);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExBitdefenderTargets(BitdefenderTargets);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExBitdefenderActions(BitdefenderActions);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExProcessAction(ProcessAction);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExBitdefenderProcessScope(BitdefenderProcessScope);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExScanType(ScanType);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSeverity(Severity);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExKind(Kind);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExGravityZoneRule(GravityZoneRule);

/// What `split_whitespace` and `join(" ")` make of `text`.
pub uninterp spec fn collapsed_of(text: Seq<char>) -> Seq<char>;

/// `text` with `\n` line endings.
pub uninterp spec fn newlined(text: Seq<char>) -> Seq<char>;

/// Whether `targets` sets exactly one list of aliases, none blank.
pub uninterp spec fn shaped(targets: Json) -> bool;

/// A value that is not text, as compact JSON.
pub uninterp spec fn compact_of(value: Json) -> Seq<char>;

/// Whether a value holds something.
pub uninterp spec fn filled_json(value: Json) -> bool;

/// GravityZone's severity of a `response.alert_severity`.
pub open spec fn level_of(severity: Seq<char>) -> Option<int> {
    if severity == "critical"@ || severity == "high"@ {
        Some(3)
    } else if severity == "medium"@ {
        Some(2)
    } else if severity == "low"@ || severity == "informational"@ {
        Some(1)
    } else {
        None
    }
}

/// `settings.severity`: Low 1, Medium 2, High 3; the block's before the
/// response's, else Medium.
pub open spec fn severity_sent(severity: Option<Severity>, answered: Option<&String>) -> int {
    match severity {
        Some(Severity::Low) => 1,
        Some(Severity::Medium) => 2,
        Some(Severity::High) => 3,
        None => match answered {
            Some(answered) => match level_of(answered@) {
                Some(level) => level,
                None => DEFAULT_SEVERITY as int,
            },
            None => DEFAULT_SEVERITY as int,
        },
    }
}

/// `value` is the array of `texts`, in order.
pub open spec fn strings_sent(value: Json, texts: Seq<String>) -> bool {
    value matches Json::Array(items) && items@.len() == texts.len() && forall|i: int|
        0 <= i < texts.len() ==> (#[trigger] items@[i] matches Json::Str(text) && text@
            == texts[i]@)
}

/// The block's `tags`, none when unset.
pub open spec fn written_tags(tags: &Option<Vec<String>>) -> Seq<Seq<char>> {
    match tags {
        Some(tags) => tag_texts(tags@),
        None => Seq::empty(),
    }
}

/// Every text a rule's tags are made of, in order.
pub open spec fn tag_candidates(
    block_tags: Seq<Seq<char>>,
    techniques: Seq<String>,
    uuid: Seq<char>,
    tenant: Seq<String>,
) -> Seq<Seq<char>> {
    block_tags + tag_texts(techniques) + seq!["opentide"@, "opentide:"@ + uuid] + tag_texts(tenant)
}

/// The same, with the tenant's tags as texts.
pub open spec fn candidates_of(
    block_tags: Seq<Seq<char>>,
    techniques: Seq<String>,
    uuid: Seq<char>,
    tenant: Seq<Seq<char>>,
) -> Seq<Seq<char>> {
    block_tags + tag_texts(techniques) + seq!["opentide"@, "opentide:"@ + uuid] + tenant
}

/// `tags` holds what each of `all` makes, when it makes a tag, and nothing
/// else.
pub open spec fn carries(tags: Seq<String>, all: Seq<Seq<char>>) -> bool {
    &&& forall|k: int|
        0 <= k < all.len() && tagged(#[trigger] all[k]).len() >= TAG_MINIMUM ==> holds_tag(
            tags,
            tagged(all[k]),
        )
    &&& forall|i: int|
        0 <= i < tags.len() ==> exists|k: int|
            0 <= k < all.len() && (#[trigger] tags[i])@ == tagged(#[trigger] all[k])
}

pub open spec fn tags_carried(
    tags: Seq<String>,
    block_tags: Seq<Seq<char>>,
    techniques: Seq<String>,
    uuid: Seq<char>,
    tenant: Seq<String>,
) -> bool {
    carries(tags, tag_candidates(block_tags, techniques, uuid, tenant))
}

proof fn lemma_same_candidates(
    block_tags: Seq<Seq<char>>,
    techniques: Seq<String>,
    uuid: Seq<char>,
    tenant: Seq<String>,
    texts: Seq<Seq<char>>,
)
    requires
        tag_texts(tenant) == texts,
    ensures
        tag_candidates(block_tags, techniques, uuid, tenant) == candidates_of(
            block_tags,
            techniques,
            uuid,
            texts,
        ),
{
}

/// The block sets the action.
spec fn asked_switch(action: Option<bool>) -> Asked {
    if action is Some {
        Asked::On
    } else {
        Asked::Off
    }
}

spec fn asked_process(action: Option<ProcessAction>) -> Asked {
    match action {
        Some(ProcessAction::On(_)) => Asked::Scoped(false, false),
        Some(ProcessAction::Scoped(scope)) => Asked::Scoped(
            scope.include_parent,
            scope.include_children,
        ),
        None => Asked::Off,
    }
}

spec fn asked_scan(action: Option<ScanType>) -> Asked {
    match action {
        Some(ScanType::Quick) => Asked::Scan(1),
        Some(ScanType::Full) => Asked::Scan(2),
        None => Asked::Off,
    }
}

/// GravityZone's action types and what the block asks of each, in type order.
spec fn every_action(actions: Option<&BitdefenderActions>) -> Seq<(int, Asked)> {
    match actions {
        Some(a) => seq![
            (1int, asked_switch(a.isolate)),
            (2int, asked_switch(a.collect_investigation_package)),
            (3int, asked_switch(a.sandbox)),
            (4int, asked_process(a.kill_process)),
            (5int, asked_scan(a.antimalware_scan)),
            (6int, asked_process(a.quarantine)),
            (7int, asked_switch(a.risk_scan)),
        ],
        None => seq![
            (1int, Asked::Off),
            (2int, Asked::Off),
            (3int, Asked::Off),
            (4int, Asked::Off),
            (5int, Asked::Off),
            (6int, Asked::Off),
            (7int, Asked::Off),
        ],
    }
}

/// A YARA rule takes no `kill_process`, type 4.
spec fn actions_wanted(yara: bool, actions: Option<&BitdefenderActions>) -> Seq<
    (int, Asked),
> {
    if yara {
        every_action(actions).remove(3)
    } else {
        every_action(actions)
    }
}

spec fn entry_sent(entry: Json, code: int, asked: Asked) -> bool {
    entry matches Json::Object(members) && only(members@, set!["type"@, "enabled"@, "settings"@])
        && whole_at(members@, "type"@) == Some(code) && value_of(members@, "enabled"@) == Some(
        Json::Bool(!(asked is Off)),
    ) && match asked {
        Asked::Scoped(parent, children) => members_at(members@, "settings"@) matches Some(settings)
            && only(settings, set!["includeParent"@, "includeChildren"@]) && value_of(
            settings,
            "includeParent"@,
        ) == Some(Json::Bool(parent)) && value_of(settings, "includeChildren"@) == Some(
            Json::Bool(children),
        ),
        Asked::Scan(kind) => members_at(members@, "settings"@) matches Some(settings) && only(
            settings,
            set!["type"@],
        ) && whole_at(settings, "type"@) == Some(kind as int),
        Asked::Off | Asked::On => value_of(members@, "settings"@) is None,
    }
}

/// `automaticActions`.
spec fn actions_sent(
    entries: Seq<Json>,
    yara: bool,
    actions: Option<&BitdefenderActions>,
) -> bool {
    let wanted = actions_wanted(yara, actions);
    entries.len() == wanted.len() && forall|i: int|
        0 <= i < entries.len() ==> entry_sent(#[trigger] entries[i], wanted[i].0, wanted[i].1)
}

/// The signature with `\n` line endings and a newline at its end.
pub open spec fn query_of(signature: Seq<char>) -> Seq<char> {
    let text = newlined(signature);
    if text.len() > 0 && text.last() == '\n' {
        text
    } else {
        text.push('\n')
    }
}

pub open spec fn value_sent(sent: Json, value: CriterionValue) -> bool {
    match value {
        CriterionValue::Text(text) => sent matches Json::Str(written) && written@ == text@,
        CriterionValue::Int(number) => sent == Json::Int(number),
    }
}

pub open spec fn values_sent(sent: Json, values: Seq<CriterionValue>) -> bool {
    sent matches Json::Array(items) && items@.len() == values.len() && forall|i: int|
        0 <= i < values.len() ==> value_sent(#[trigger] items@[i], values[i])
}

pub open spec fn related(criterion: BitdefenderCriterion) -> bool {
    criterion.is_ is Some || criterion.contains is Some || criterion.any_ is Some
}

pub open spec fn all_related(criteria: Seq<BitdefenderCriterion>) -> bool {
    forall|i: int| 0 <= i < criteria.len() ==> related(#[trigger] criteria[i])
}

pub open spec fn criterion_sent(entry: Json, criterion: BitdefenderCriterion) -> bool {
    entry matches Json::Object(members) && only(members@, set!["field"@, "relation"@, "value"@])
        && text_at(members@, "field"@) == Some(criterion.field@) && match (
        criterion.is_,
        criterion.contains,
        criterion.any_,
    ) {
        (Some(value), _, _) => text_at(members@, "relation"@) == Some("is"@) && (value_of(
            members@,
            "value"@,
        ) matches Some(sent) && value_sent(sent, value)),
        (None, Some(text), _) => text_at(members@, "relation"@) == Some("contains"@) && text_at(
            members@,
            "value"@,
        ) == Some(text@),
        (None, None, Some(values)) => text_at(members@, "relation"@) == Some("any"@) && (value_of(
            members@,
            "value"@,
        ) matches Some(sent) && values_sent(sent, values@)),
        (None, None, None) => false,
    }
}

pub open spec fn criteria_sent(entries: Seq<Json>, criteria: Seq<BitdefenderCriterion>) -> bool {
    entries.len() == criteria.len() && forall|i: int|
        0 <= i < criteria.len() ==> criterion_sent(#[trigger] entries[i], criteria[i])
}

/// `filters`: absent, or the one alert filter.
pub open spec fn filtered(settings: Seq<(String, Json)>, alert: Option<String>) -> bool {
    match alert {
        Some(alert) if alert@.len() > 0 => value_of(settings, "filters"@) matches Some(
            Json::Array(filters),
        ) && filters@.len() == 1 && (filters@[0] matches Json::Object(filter) && only(
            filter@,
            set!["field"@, "value"@],
        ) && text_at(filter@, "field"@) == Some("detection"@) && text_at(filter@, "value"@)
            == Some(alert@)),
        _ => value_of(settings, "filters"@) is None,
    }
}

/// What a YARA rule's settings hold, the actions apart.
pub open spec fn yara_sent(
    settings: Seq<(String, Json)>,
    yara: BitdefenderYara,
    disabled: bool,
    severity: i64,
) -> bool {
    &&& whole_at(settings, "status"@) == Some(
        if !disabled && yara.on_access {
            1int
        } else {
            0int
        },
    )
    &&& whole_at(settings, "severity"@) == Some(severity as int)
    &&& text_at(settings, "yaraQuery"@) == Some(query_of(yara.signature@))
}

/// What a Basic rule's settings hold, the actions apart.
pub open spec fn detection_sent(
    settings: Seq<(String, Json)>,
    detection: BitdefenderDetection,
    disabled: bool,
    severity: i64,
) -> bool {
    &&& whole_at(settings, "status"@) == Some(if disabled { 0int } else { 1int })
    &&& whole_at(settings, "severity"@) == Some(severity as int)
    &&& text_at(settings, "target"@) == Some(detection.target@)
    &&& value_of(settings, "criteriaList"@) matches Some(Json::Array(entries)) && criteria_sent(
        entries@,
        detection.criteria@,
    )
    &&& filtered(settings, detection.alert)
}

pub open spec fn settings_take(
    detection: Option<BitdefenderDetection>,
    yara: Option<BitdefenderYara>,
) -> bool {
    yara is Some || (detection matches Some(detection) && all_related(detection.criteria@))
}

/// The keys of each kind's settings.
pub open spec fn settings_keys(yara: bool) -> Set<Seq<char>> {
    if yara {
        set!["status"@, "severity"@, "yaraQuery"@, "automaticActions"@]
    } else {
        set!["status"@, "severity"@, "target"@, "criteriaList"@, "filters"@, "automaticActions"@]
    }
}

/// `settings`, whole.
spec fn settings_sent(
    settings: Seq<(String, Json)>,
    block: BitdefenderConfig,
    disabled: bool,
    severity: i64,
    automatic: bool,
) -> bool {
    &&& only(settings, settings_keys(block.yara is Some))
    &&& match block.yara {
        Some(yara) => yara_sent(settings, yara, disabled, severity),
        None => block.detection matches Some(detection) && detection_sent(
            settings,
            detection,
            disabled,
            severity,
        ),
    }
    &&& if automatic {
        value_of(settings, "automaticActions"@) matches Some(Json::Array(entries)) && actions_sent(
            entries@,
            block.yara is Some,
            match block.actions {
                Some(actions) => Some(&actions),
                None => None,
            },
        )
    } else {
        value_of(settings, "automaticActions"@) is None
    }
}

pub open spec fn option_of(value: Option<&Json>) -> Option<Json> {
    match value {
        Some(value) => Some(*value),
        None => None,
    }
}

/// The value of `key` in `value`, if it is an object that has it.
pub open spec fn got(value: Json, key: Seq<char>) -> Option<Json> {
    match value {
        Json::Object(members) => value_of(members@, key),
        _ => None,
    }
}

/// An alias as text.
pub open spec fn written(value: Json) -> Seq<char> {
    match value {
        Json::Str(text) => text@,
        _ => compact_of(value),
    }
}

/// The aliases a list holds.
pub open spec fn listed(value: Option<Json>) -> Seq<Seq<char>> {
    match value {
        Some(Json::Array(items)) => Seq::new(items@.len(), |i: int| written(items@[i])),
        _ => Seq::empty(),
    }
}

pub open spec fn looked_up(table: Option<Json>, alias: Seq<char>) -> Option<Json> {
    match table {
        Some(table) => got(table, alias),
        None => None,
    }
}

pub open spec fn all_known(aliases: Seq<Seq<char>>, table: Option<Json>) -> bool {
    forall|i: int| 0 <= i < aliases.len() ==> looked_up(table, #[trigger] aliases[i]) is Some
}

pub open spec fn part_of(entry: Json, key: Seq<char>) -> Json {
    match got(entry, key) {
        Some(value) => value,
        None => Json::Null,
    }
}

/// `{tagId, companyId}` of a tenant's `endpoint_tags` entry.
pub open spec fn tag_resolved(sent: Json, entry: Json) -> bool {
    sent matches Json::Object(members) && only(members@, set!["tagId"@, "companyId"@])
        && value_of(members@, "tagId"@) == Some(part_of(entry, "tag_id"@)) && value_of(
        members@,
        "companyId"@,
    ) == Some(part_of(entry, "company_id"@))
}

pub open spec fn tags_resolved(
    entries: Seq<Json>,
    aliases: Seq<Seq<char>>,
    table: Option<Json>,
) -> bool {
    entries.len() == aliases.len() && forall|i: int|
        0 <= i < aliases.len() ==> tag_resolved(
            #[trigger] entries[i],
            looked_up(table, aliases[i])->0,
        )
}

pub open spec fn companies_resolved(
    ids: Seq<Json>,
    aliases: Seq<Seq<char>>,
    table: Option<Json>,
) -> bool {
    ids.len() == aliases.len() && forall|i: int|
        0 <= i < aliases.len() ==> looked_up(table, aliases[i]) == Some(#[trigger] ids[i])
}

/// The request's `targets` of two alias lists: `endpointTags` when there are
/// endpoint tags, else `companiesIds`, else none.
pub open spec fn resolved(
    out: Option<Json>,
    tags: Seq<Seq<char>>,
    names: Seq<Seq<char>>,
    endpoint_tags: Option<Json>,
    companies: Option<Json>,
) -> bool {
    if tags.len() > 0 {
        all_known(tags, endpoint_tags) && (out matches Some(Json::Object(members)) && only(
            members@,
            set!["endpointTags"@],
        ) && (value_of(members@, "endpointTags"@) matches Some(Json::Array(entries))
            && tags_resolved(entries@, tags, endpoint_tags)))
    } else if names.len() > 0 {
        all_known(names, companies) && (out matches Some(Json::Object(members)) && only(
            members@,
            set!["companiesIds"@],
        ) && (value_of(members@, "companiesIds"@) matches Some(Json::Array(ids))
            && companies_resolved(ids@, names, companies)))
    } else {
        out is None
    }
}

/// Whether `targets` resolves against the tenant.
pub open spec fn resolves(
    targets: Json,
    endpoint_tags: Option<Json>,
    companies: Option<Json>,
) -> bool {
    let tags = listed(got(targets, "endpoint_tags"@));
    let names = listed(got(targets, "companies"@));
    shaped(targets) && (tags.len() > 0 ==> all_known(tags, endpoint_tags)) && (tags.len() == 0
        && names.len() > 0 ==> all_known(names, companies))
}

/// The block sets a list of its own.
pub open spec fn sets_targets(targets: Option<BitdefenderTargets>) -> bool {
    targets matches Some(targets) && (targets.endpoint_tags is Some || targets.companies is Some)
}

/// `value` holds the list, or neither.
pub open spec fn writes_list(value: Option<Json>, list: Option<Vec<String>>) -> bool {
    match list {
        Some(list) => value matches Some(value) && strings_sent(value, list@),
        None => value is None,
    }
}

/// `written` is the block's `targets`, without its unset lists.
pub open spec fn writes_targets(written: Json, targets: BitdefenderTargets) -> bool {
    written matches Json::Object(members) && only(members@, set!["endpoint_tags"@, "companies"@])
        && writes_list(value_of(members@, "endpoint_tags"@), targets.endpoint_tags) && writes_list(
        value_of(members@, "companies"@),
        targets.companies,
    )
}

/// What the deploy resolves: the block's lists when it sets one, else the
/// tenant's default.
spec fn is_chosen(
    chosen: Json,
    targets: Option<BitdefenderTargets>,
    tenant: TenantFacts<'_>,
) -> bool {
    if sets_targets(targets) {
        writes_targets(chosen, targets->0)
    } else {
        option_of(tenant.targets) == Some(chosen)
    }
}

/// The request's `targets` on a tenant.
spec fn targets_sent(
    out: Option<Json>,
    targets: Option<BitdefenderTargets>,
    tenant: TenantFacts<'_>,
) -> bool {
    let endpoint_tags = option_of(tenant.endpoint_tags);
    let companies = option_of(tenant.companies);
    if sets_targets(targets) {
        resolved(
            out,
            written_tags(&targets->0.endpoint_tags),
            written_tags(&targets->0.companies),
            endpoint_tags,
            companies,
        )
    } else {
        match tenant.targets {
            Some(default) => resolved(
                out,
                listed(got(*default, "endpoint_tags"@)),
                listed(got(*default, "companies"@)),
                endpoint_tags,
                companies,
            ),
            None => out is None,
        }
    }
}

proof fn lemma_written_list(value: Option<Json>, list: Option<Vec<String>>)
    requires
        writes_list(value, list),
    ensures
        listed(value) =~= written_tags(&list),
{
    if let Some(list) = list {
        match value {
            Some(Json::Array(items)) => {
                assert forall|i: int| 0 <= i < list@.len() implies listed(value)[i]
                    == written_tags(&Some(list))[i] by {
                    assert(items@[i] matches Json::Str(text) && text@ == list@[i]@);
                }
            },
            _ => {},
        }
    }
}

proof fn lemma_written_targets(written: Json, targets: BitdefenderTargets)
    requires
        writes_targets(written, targets),
    ensures
        listed(got(written, "endpoint_tags"@)) == written_tags(&targets.endpoint_tags),
        listed(got(written, "companies"@)) == written_tags(&targets.companies),
{
    lemma_written_list(got(written, "endpoint_tags"@), targets.endpoint_tags);
    lemma_written_list(got(written, "companies"@), targets.companies);
}

/// The tenant's tags, none without a tenant.
spec fn tenant_texts(tenant: Option<TenantFacts<'_>>) -> Seq<Seq<char>> {
    match tenant {
        Some(tenant) => tag_texts(tenant.tags@),
        None => Seq::empty(),
    }
}

/// The compiled rule: every value of the block, and what the deploy derives.
spec fn compiles(
    rule: GravityZoneRule,
    block: BitdefenderConfig,
    facts: Facts<'_>,
) -> bool {
    let severity = severity_sent(
        block.severity,
        match facts.answered {
            Some(answered) => Some(&answered),
            None => None,
        },
    ) as i64;
    &&& rule.uuid@ == facts.uuid@
    &&& rule.kind == if block.yara is Some {
        Kind::Yara
    } else {
        Kind::Detection
    }
    &&& rule.name@ == cut_spec(
        normalise_spec(chosen_name(facts.name@, Some(block.name@))),
        opentide_schema::objects::platform::bitdefender::NAME_LIMIT as int,
    )
    &&& rule.description@ == description_spec(collapsed_of(facts.description@))
    &&& carries(
        rule.tags@,
        candidates_of(
            written_tags(&block.tags),
            facts.techniques@,
            facts.uuid@,
            tenant_texts(facts.tenant),
        ),
    )
    &&& settings_sent(
        rule.settings@,
        block,
        facts.strategy is Disablement,
        severity,
        facts.automatic,
    )
    &&& match facts.tenant {
        Some(tenant) => targets_sent(rule.targets, block.targets, tenant) && as_set(rule.company_id)
            == as_set(tenant.company_id),
        None => rule.targets is None && rule.company_id is None,
    }
}

/// `targets`, sent when it holds something.
pub open spec fn targets_held(targets: Option<Json>) -> bool {
    targets matches Some(targets) && filled_json(targets)
}

/// `createCustomRule`'s params.
pub open spec fn creates(params: Seq<(String, Json)>, rule: GravityZoneRule) -> bool {
    &&& only(
        params,
        set![
            "type"@,
            "subtype"@,
            "name"@,
            "description"@,
            "tags"@,
            "settings"@,
            "targets"@,
            "companyId"@,
            "returnRuleId"@,
        ],
    )
    &&& whole_at(params, "type"@) == Some(RULE_TYPE as int)
    &&& whole_at(params, "subtype"@) == Some(
        if rule.kind is Yara {
            1int
        } else {
            0int
        },
    )
    &&& text_at(params, "name"@) == Some(rule.name@)
    &&& text_at(params, "description"@) == Some(rule.description@)
    &&& value_of(params, "tags"@) matches Some(tags) && strings_sent(tags, rule.tags@)
    &&& members_at(params, "settings"@) == Some(rule.settings@)
    &&& value_of(params, "targets"@) == if targets_held(rule.targets) {
        rule.targets
    } else {
        None
    }
    &&& match rule.company_id {
        Some(company) if company@.len() > 0 => text_at(params, "companyId"@) == Some(company@),
        _ => value_of(params, "companyId"@) is None,
    }
    &&& value_of(params, "returnRuleId"@) == Some(Json::Bool(true))
}

/// An update's `settings`: the create's, with `filters: []` on a Basic rule
/// that has none.
pub open spec fn updated(
    after: Seq<(String, Json)>,
    kind: Kind,
    before: Seq<(String, Json)>,
) -> bool {
    if kind is Yara || value_of(before, "filters"@) is Some {
        after == before
    } else {
        &&& value_of(after, "filters"@) matches Some(Json::Array(filters)) && filters@.len() == 0
        &&& forall|other: Seq<char>|
            other != "filters"@ ==> #[trigger] value_of(after, other) == value_of(before, other)
    }
}

/// `updateCustomRule`'s params: the whole payload.
pub open spec fn updates(
    params: Seq<(String, Json)>,
    rule: GravityZoneRule,
    rule_id: Seq<char>,
) -> bool {
    &&& only(
        params,
        set!["ruleId"@, "type"@, "name"@, "description"@, "tags"@, "settings"@, "targets"@],
    )
    &&& text_at(params, "ruleId"@) == Some(rule_id)
    &&& whole_at(params, "type"@) == Some(RULE_TYPE as int)
    &&& text_at(params, "name"@) == Some(rule.name@)
    &&& text_at(params, "description"@) == Some(rule.description@)
    &&& value_of(params, "tags"@) matches Some(tags) && strings_sent(tags, rule.tags@)
    &&& members_at(params, "settings"@) matches Some(settings) && updated(
        settings,
        rule.kind,
        rule.settings@,
    )
    &&& if targets_held(rule.targets) {
        value_of(params, "targets"@) == rule.targets
    } else {
        members_at(params, "targets"@) matches Some(none) && none.len() == 0
    }
}

/// Taking a key out leaves every other member's value.
proof fn lemma_taken(members: Seq<(String, Json)>, key: Seq<char>)
    requires
        unique_keys(members),
    ensures
        match index_of(members, key) {
            Some(i) => unique_keys(members.remove(i)) ==> value_of(members.remove(i), key) is None
                && forall|other: Seq<char>|
                other != key ==> #[trigger] value_of(members.remove(i), other) == value_of(
                    members,
                    other,
                ),
            None => true,
        },
{
    lemma_index_of(members, key);
    if let Some(i) = index_of(members, key) {
        let rest = members.remove(i);
        if unique_keys(rest) {
            lemma_index_of(rest, key);
            assert(!keys_of(rest).contains(key)) by {
                if keys_of(rest).contains(key) {
                    let j = choose|j: int| 0 <= j < keys_of(rest).len() && keys_of(rest)[j] == key;
                    let at = if j < i {
                        j
                    } else {
                        j + 1
                    };
                    assert(rest[j] == members[at]);
                    assert(members[at].0@ == key);
                }
            }
            assert forall|other: Seq<char>| other != key implies #[trigger] value_of(rest, other)
                == value_of(members, other) by {
                lemma_index_of(members, other);
                lemma_index_of(rest, other);
                match index_of(members, other) {
                    Some(j) => {
                        let at = if j < i {
                            j
                        } else {
                            j - 1
                        };
                        assert(rest[at] == members[j]);
                        assert(keys_of(rest)[at] == other);
                        assert(keys_of(rest).contains(other));
                    }
                    None => {
                        if keys_of(rest).contains(other) {
                            let k = choose|k: int|
                                0 <= k < keys_of(rest).len() && keys_of(rest)[k] == other;
                            let from = if k < i {
                                k
                            } else {
                                k + 1
                            };
                            assert(rest[k] == members[from]);
                            assert(keys_of(members)[from] == other);
                        }
                    }
                }
            }
        }
    }
}

} // verus!

/// The block's tags, the rule's ATT&CK ids, `opentide`, `opentide:<uuid>` and
/// the tenant's tags; normalised, cut at 128 characters, at least two long,
/// unique (`derive_tags`): [`identity_tags_of`] and [`tags_of`], over the
/// candidates in that order. One shorter than two characters once normalised
/// is dropped (bitdefender-1.0, Tags).
#[verus_spec(tags =>
    ensures
        tags_carried(tags@, written_tags(block_tags), techniques@, uuid@, tenant_tags@),
)]
fn derive_tags(
    block_tags: &Option<Vec<String>>,
    techniques: &[String],
    uuid: &str,
    tenant_tags: &[String],
) -> Vec<String> {
    let mut head: Vec<String> = Vec::new();
    if let Some(block_tags) = block_tags {
        push_all(&mut head, block_tags.as_slice());
    }
    push_all(&mut head, techniques);
    proof! {
        assert(tag_texts(head@) =~= written_tags(block_tags) + tag_texts(techniques@));
    }
    proof_decl! { let ghost first = head@; }
    let tags = identity_tags_of(head, uuid, tenant_tags);
    proof! {
        assert(identity_candidates(first, uuid@, tenant_tags@) =~= tag_candidates(
            written_tags(block_tags),
            techniques@,
            uuid@,
            tenant_tags@,
        ));
    }
    tags
}

/// `more`, after what `head` holds.
#[verus_spec(
    ensures
        tag_texts(final(head)@) =~= tag_texts(old(head)@) + tag_texts(more@),
)]
fn push_all(head: &mut Vec<String>, more: &[String]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= more@.len(),
            tag_texts(head@) =~= tag_texts(old(head)@) + tag_texts(more@.take(i as int)),
        decreases more.len() - i,
    ))]
    while i < more.len() {
        proof_decl! { let ghost before = head@; }
        head.push(more[i].clone());
        proof! {
            let text = more@[i as int]@;
            assert(head@.last()@ == text);
            assert(tag_texts(head@) =~= tag_texts(before).push(text));
            assert(tag_texts(more@.take(i as int + 1)) =~= tag_texts(more@.take(i as int)).push(
                text,
            ));
        }
        i += 1;
    }
    proof! {
        assert(more@.take(i as int) =~= more@);
    }
}

/// `texts` as an array of text.
#[verus_spec(r => ensures strings_sent(r, texts@))]
fn string_list(texts: &[String]) -> Json {
    let mut items: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= texts@.len(),
            items@.len() == i,
            forall|j: int|
                0 <= j < i ==> (#[trigger] items@[j] matches Json::Str(text) && text@
                    == texts@[j]@),
        decreases texts.len() - i,
    ))]
    while i < texts.len() {
        items.push(Json::Str(texts[i].clone()));
        i += 1;
    }
    Json::Array(items)
}

/// What an action type is asked to do.
#[verus_verify]
#[derive(Debug, Clone, Copy)]
enum Asked {
    /// Sent disabled: the block does not set it.
    Off,
    /// Enabled, with no settings.
    On,
    /// Enabled, with the parent and child processes too.
    Scoped(bool, bool),
    /// Enabled, with the scan's type.
    Scan(i64),
}

/// An `On` action when the block sets it (its model refuses `false`).
#[verus_spec(r => ensures r == asked_switch(action))]
fn switch(action: Option<bool>) -> Asked {
    match action {
        Some(_) => Asked::On,
        None => Asked::Off,
    }
}

/// A process action: `true`, or the processes it reaches.
#[verus_spec(r => ensures r == asked_process(*action))]
fn process(action: &Option<ProcessAction>) -> Asked {
    match action {
        Some(ProcessAction::On(_)) => Asked::Scoped(false, false),
        Some(ProcessAction::Scoped(scope)) => {
            let BitdefenderProcessScope {
                include_parent,
                include_children,
            } = scope;
            Asked::Scoped(*include_parent, *include_children)
        }
        None => Asked::Off,
    }
}

/// The anti-malware scan: quick is type 1, full is type 2.
#[verus_spec(r => ensures r == asked_scan(action))]
fn scan(action: Option<ScanType>) -> Asked {
    match action {
        Some(ScanType::Quick) => Asked::Scan(1),
        Some(ScanType::Full) => Asked::Scan(2),
        None => Asked::Off,
    }
}

/// One entry of `automaticActions`: its type, whether it is enabled, and its
/// settings when it has some.
#[verus_spec(
    ensures
        final(entries)@.len() == old(entries)@.len() + 1,
        final(entries)@.take(old(entries)@.len() as int) =~= old(entries)@,
        entry_sent(final(entries)@.last(), code as int, asked),
)]
fn action_entry(entries: &mut Vec<Json>, code: i64, asked: Asked) {
    proof! {
        reveal_strlit("type");
        reveal_strlit("enabled");
        reveal_strlit("settings");
        reveal_strlit("includeParent");
        reveal_strlit("includeChildren");
    }
    let mut entry = Object::new();
    proof! { lemma_empty(entry@); }
    put_whole(&mut entry, "type", code);
    put(&mut entry, "enabled", Json::Bool(!matches!(asked, Asked::Off)));
    match asked {
        Asked::Scoped(parent, children) => {
            let mut settings = Object::new();
            proof! { lemma_empty(settings@); }
            put(&mut settings, "includeParent", Json::Bool(parent));
            put(&mut settings, "includeChildren", Json::Bool(children));
            put_members(&mut entry, "settings", settings);
        }
        Asked::Scan(kind) => {
            let mut settings = Object::new();
            proof! { lemma_empty(settings@); }
            put_whole(&mut settings, "type", kind);
            put_members(&mut entry, "settings", settings);
        }
        Asked::Off | Asked::On => {}
    }
    entries.push(Json::Object(entry));
}

/// Every action type the kind allows, in type order, each enabled `true` or
/// `false` (`automatic_actions`). A YARA rule takes no `kill_process`.
#[verus_spec(r => ensures actions_sent(r@, yara, actions))]
fn automatic_actions(yara: bool, actions: Option<&BitdefenderActions>) -> Vec<Json> {
    let mut isolate = Asked::Off;
    let mut package = Asked::Off;
    let mut sandbox = Asked::Off;
    let mut kill = Asked::Off;
    let mut antimalware = Asked::Off;
    let mut quarantine_asked = Asked::Off;
    let mut risk = Asked::Off;
    if let Some(actions) = actions {
        let BitdefenderActions {
            isolate: isolated,
            collect_investigation_package,
            sandbox: sandboxed,
            kill_process,
            antimalware_scan,
            quarantine,
            risk_scan,
        } = actions;
        isolate = switch(*isolated);
        package = switch(*collect_investigation_package);
        sandbox = switch(*sandboxed);
        kill = process(kill_process);
        antimalware = scan(*antimalware_scan);
        quarantine_asked = process(quarantine);
        risk = switch(*risk_scan);
    }
    let mut entries: Vec<Json> = Vec::new();
    action_entry(&mut entries, 1, isolate);
    action_entry(&mut entries, 2, package);
    action_entry(&mut entries, 3, sandbox);
    proof_decl! { let ghost first = entries@; }
    if !yara {
        action_entry(&mut entries, 4, kill);
    }
    proof_decl! { let ghost second = entries@; }
    action_entry(&mut entries, 5, antimalware);
    proof_decl! { let ghost third = entries@; }
    action_entry(&mut entries, 6, quarantine_asked);
    proof_decl! { let ghost fourth = entries@; }
    action_entry(&mut entries, 7, risk);
    proof! {
        let wanted = actions_wanted(yara, actions);
        assert(first.len() == 3);
        assert(entry_sent(first[0], 1, wanted[0].1));
        assert(entry_sent(first[1], 2, wanted[1].1));
        assert(entry_sent(first[2], 3, wanted[2].1));
        assert forall|i: int| 0 <= i < entries@.len() implies entry_sent(
            #[trigger] entries@[i],
            wanted[i].0,
            wanted[i].1,
        ) by {
            assert(entries@.take(fourth.len() as int) =~= fourth);
            assert(fourth.take(third.len() as int) =~= third);
            assert(third.take(second.len() as int) =~= second);
            if !yara {
                assert(second.take(first.len() as int) =~= first);
            }
            if i < fourth.len() {
                assert(entries@[i] == fourth[i]);
                if i < third.len() {
                    assert(fourth[i] == third[i]);
                    if i < second.len() {
                        assert(third[i] == second[i]);
                        if i < first.len() {
                            assert(second[i] == first[i]);
                        }
                    }
                }
            }
        }
    }
    entries
}

/// The signature with `\n` line endings.
// unproved(library): `opentide_core::text::universal_newlines` returns a `Cow`
// with no contract on it.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == newlined(signature@))]
fn universal(signature: &str) -> String {
    opentide_core::text::universal_newlines(signature).into_owned()
}

/// The signature with `\n` line endings and one trailing newline
/// (`yara_query`).
#[verus_spec(r => ensures r@ == query_of(signature@))]
fn yara_query(signature: &str) -> String {
    let mut text = universal(signature);
    let length = text.as_str().unicode_len();
    if length == 0 || text.as_str().get_char(length - 1) != '\n' {
        text.push('\n');
    }
    text
}

/// A criterion's value: text or a whole number, as written.
#[verus_spec(r => ensures value_sent(r, *value))]
fn value_json(value: &CriterionValue) -> Json {
    match value {
        CriterionValue::Text(text) => Json::Str(text.clone()),
        CriterionValue::Int(number) => Json::Int(*number),
    }
}

/// `any`'s values, in order.
#[verus_spec(r => ensures values_sent(r, values@))]
fn values_json(values: &[CriterionValue]) -> Json {
    let mut items: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= values@.len(),
            items@.len() == i,
            forall|j: int| 0 <= j < i ==> value_sent(#[trigger] items@[j], values@[j]),
        decreases values.len() - i,
    ))]
    while i < values.len() {
        items.push(value_json(&values[i]));
        i += 1;
    }
    Json::Array(items)
}

/// One entry of `criteriaList`: the field, the relation and its value. The
/// first relation of `is`, `contains` and `any` the criterion sets (the
/// block's model refuses a second); `None` when it sets none.
#[verus_spec(r =>
    ensures
        match r {
            Some(entry) => related(*criterion) && criterion_sent(entry, *criterion),
            None => !related(*criterion),
        },
)]
fn criterion_entry(criterion: &BitdefenderCriterion) -> Option<Json> {
    let BitdefenderCriterion {
        field,
        is_,
        contains,
        any_,
    } = criterion;
    proof! {
        reveal_strlit("field");
        reveal_strlit("relation");
        reveal_strlit("value");
        reveal_strlit("is");
        reveal_strlit("contains");
        reveal_strlit("any");
    }
    let (relation, value) = if let Some(value) = is_ {
        ("is", value_json(value))
    } else if let Some(text) = contains {
        ("contains", Json::Str(text.clone()))
    } else if let Some(values) = any_ {
        ("any", values_json(values.as_slice()))
    } else {
        return None;
    };
    let mut entry = Object::new();
    proof! { lemma_empty(entry@); }
    put_text(&mut entry, "field", field.as_str());
    put_text(&mut entry, "relation", relation);
    put(&mut entry, "value", value);
    Some(Json::Object(entry))
}

/// The error of a block that sets neither `detection` nor `yara`.
// unproved(no-promise): the words of a refusal.
#[verus_verify(external_body)]
fn neither_kind(uuid: &str) -> CompileError {
    CompileError::failed(
        DISPLAY,
        &format!("Rule {uuid} has neither detection nor yara"),
    )
}

/// The error of a criterion that sets no relation.
// unproved(no-promise): the words of a refusal.
#[verus_verify(external_body)]
fn no_relation(field: &str) -> CompileError {
    CompileError::failed(DISPLAY, &format!("criterion on {field} has no relation"))
}

/// `criteriaList`: one entry per criterion, in order.
#[verus_spec(r =>
    ensures
        match r {
            Ok(entries) => all_related(criteria@) && criteria_sent(entries@, criteria@),
            Err(_) => !all_related(criteria@),
        },
)]
fn criteria_list(criteria: &[BitdefenderCriterion]) -> Result<Vec<Json>, CompileError> {
    let mut entries: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= criteria@.len(),
            entries@.len() == i,
            forall|j: int| 0 <= j < i ==> related(#[trigger] criteria@[j]),
            forall|j: int| 0 <= j < i ==> criterion_sent(#[trigger] entries@[j], criteria@[j]),
        decreases criteria.len() - i,
    ))]
    while i < criteria.len() {
        let Some(entry) = criterion_entry(&criteria[i]) else {
            return Err(no_relation(criteria[i].field.as_str()));
        };
        entries.push(entry);
        i += 1;
    }
    Ok(entries)
}

/// A YARA rule's `settings`: enabled only on access, unless the status
/// disables it.
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus has no contract for `i64::from` of a `bool`"
)]
#[verus_spec(r =>
    ensures
        only(r@, set!["status"@, "severity"@, "yaraQuery"@]),
        yara_sent(r@, *yara, disabled, severity),
)]
fn yara_settings(yara: &BitdefenderYara, disabled: bool, severity: i64) -> Object {
    let BitdefenderYara {
        signature,
        on_access,
    } = yara;
    proof! {
        reveal_strlit("status");
        reveal_strlit("severity");
        reveal_strlit("yaraQuery");
    }
    let mut settings = Object::new();
    proof! { lemma_empty(settings@); }
    let status = if !disabled && *on_access { 1 } else { 0 };
    put_whole(&mut settings, "status", status);
    put_whole(&mut settings, "severity", severity);
    let query = yara_query(signature.as_str());
    put_text(&mut settings, "yaraQuery", query.as_str());
    settings
}

/// `filters`: the alert filter, sent when `alert` has text.
#[verus_spec(
    requires
        value_of(old(settings)@, "filters"@) is None,
    ensures
        filtered(final(settings)@, *alert),
        same_but(old(settings)@, final(settings)@, "filters"@),
)]
fn put_alert(settings: &mut Object, alert: &Option<String>) {
    let Some(alert) = alert else {
        return;
    };
    if alert.as_str().unicode_len() == 0 {
        return;
    }
    proof! {
        reveal_strlit("field");
        reveal_strlit("value");
        reveal_strlit("detection");
    }
    let mut filter = Object::new();
    proof! { lemma_empty(filter@); }
    put_text(&mut filter, "field", "detection");
    put_text(&mut filter, "value", alert.as_str());
    put(settings, "filters", Json::Array(vec![Json::Object(filter)]));
}

/// A Basic rule's `settings`.
#[expect(
    clippy::bool_to_int_with_if,
    reason = "Verus has no contract for `i64::from` of a `bool`"
)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(settings) => all_related(detection.criteria@) && only(
                settings@,
                set!["status"@, "severity"@, "target"@, "criteriaList"@, "filters"@],
            ) && detection_sent(settings@, *detection, disabled, severity),
            Err(_) => !all_related(detection.criteria@),
        },
)]
fn detection_settings(
    detection: &BitdefenderDetection,
    disabled: bool,
    severity: i64,
) -> Result<Object, CompileError> {
    let BitdefenderDetection {
        target,
        criteria,
        alert,
    } = detection;
    proof! {
        reveal_strlit("status");
        reveal_strlit("severity");
        reveal_strlit("target");
        reveal_strlit("criteriaList");
        reveal_strlit("filters");
    }
    let mut settings = Object::new();
    proof! { lemma_empty(settings@); }
    let status = if disabled { 0 } else { 1 };
    put_whole(&mut settings, "status", status);
    put_whole(&mut settings, "severity", severity);
    put_text(&mut settings, "target", target.as_str());
    let entries = criteria_list(criteria.as_slice())?;
    put(&mut settings, "criteriaList", Json::Array(entries));
    put_alert(&mut settings, alert);
    Ok(settings)
}

/// `settings` by kind (bitdefender-1.0, Deploy; `derive_settings`): a block
/// with `yara` is a YARA rule (its model refuses `detection` beside it).
/// `automaticActions` is sent when the tenant takes automatic actions.
#[verus_spec(r =>
    ensures
        match r {
            Ok(settings) => settings_take(block.detection, block.yara) && settings_sent(
                settings@,
                *block,
                disabled,
                severity,
                automatic,
            ),
            Err(_) => !settings_take(block.detection, block.yara),
        },
)]
fn derive_settings(
    block: &BitdefenderConfig,
    uuid: &str,
    disabled: bool,
    severity: i64,
    automatic: bool,
) -> Result<Object, CompileError> {
    let mut settings = if let Some(yara) = &block.yara {
        yara_settings(yara, disabled, severity)
    } else if let Some(detection) = &block.detection {
        detection_settings(detection, disabled, severity)?
    } else {
        return Err(neither_kind(uuid));
    };
    proof! {
        reveal_strlit("status");
        reveal_strlit("severity");
        reveal_strlit("yaraQuery");
        reveal_strlit("target");
        reveal_strlit("criteriaList");
        reveal_strlit("filters");
        reveal_strlit("automaticActions");
    }
    if automatic {
        let entries = automatic_actions(block.yara.is_some(), block.actions.as_ref());
        put(&mut settings, "automaticActions", Json::Array(entries));
    }
    Ok(settings)
}

/// Whether `targets` sets exactly one list of aliases, none blank.
// unproved(library): serde and the schema's check of the targets' shape.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == shaped(*targets))]
fn well_shaped(targets: &Json) -> bool {
    serde_json::to_value(targets).is_ok_and(|value| {
        value.as_object().is_some_and(|map| !map.is_empty()) && targets_shape_ok_json(&value)
    })
}

/// The error of targets that hold no alias list.
// unproved(no-promise): the words of a refusal.
#[verus_verify(external_body)]
fn misshapen() -> CompileError {
    target_error(
        CompileCode::BitdefenderTargetsShape,
        "targets sets exactly one of endpoint_tags and companies, a non-empty list of \
         aliases; leave targets out for the whole company",
        None,
    )
}

/// The error of aliases the tenant's table `table` does not have.
// unproved(no-promise): the words of a refusal; it lists the unknown aliases.
#[verus_verify(external_body)]
fn unknown_aliases(what: &str, table: &str, aliases: &[String], known: Option<&Json>) -> CompileError {
    let missing: Vec<&str> = aliases
        .iter()
        .map(String::as_str)
        .filter(|alias| known.and_then(|known| known.get(alias)).is_none())
        .collect();
    target_error(
        CompileCode::BitdefenderTargetUnknown,
        &format!(
            "{what} alias(es) {} are not in the tenant's {table} table",
            missing.join(", ")
        ),
        None,
    )
}

/// `error` again, naming the tenant.
// unproved(no-promise): the words of a refusal.
#[verus_verify(external_body)]
fn of_tenant(error: CompileError, tenant: &str) -> CompileError {
    target_error(error.code, &error.reason, Some(tenant))
}

/// A value that is not text, as compact JSON.
// unproved(library): serde's writer.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == compact_of(*value))]
fn compact(value: &Json) -> String {
    value.to_compact()
}

/// The value of `key` in `value`, if it is an object that has it.
#[verus_spec(r =>
    ensures
        match r {
            Some(found) => got(*value, key@) == Some(*found),
            None => got(*value, key@) is None,
        },
)]
fn member_of<'a>(value: &'a Json, key: &str) -> Option<&'a Json> {
    proof! {
        if let Json::Object(members) = value {
            lemma_index_of(members@, key@);
        }
    }
    value.get(key)
}

/// The aliases of the list `value`, each as [`Json::to_text`] writes it; none
/// when it is no list.
#[verus_spec(r => ensures tag_texts(r@) =~= listed(option_of(value)))]
fn aliases_of(value: Option<&Json>) -> Vec<String> {
    let mut aliases: Vec<String> = Vec::new();
    if let Some(Json::Array(items)) = value {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= items@.len(),
                aliases@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] aliases@[j])@ == written(items@[j]),
            decreases items.len() - i,
        ))]
        while i < items.len() {
            let alias = match &items[i] {
                Json::Str(text) => text.clone(),
                other => compact(other),
            };
            aliases.push(alias);
            i += 1;
        }
    }
    aliases
}

/// The entry of `alias` in the tenant's `table`.
#[verus_spec(r =>
    ensures
        match r {
            Some(entry) => looked_up(option_of(table), alias@) == Some(*entry),
            None => looked_up(option_of(table), alias@) is None,
        },
)]
fn lookup<'a>(table: Option<&'a Json>, alias: &str) -> Option<&'a Json> {
    match table {
        Some(table) => member_of(table, alias),
        None => None,
    }
}

/// The value of `key` in a tenant's entry, `null` when it has none.
#[verus_spec(r => ensures r == part_of(*entry, key@))]
fn part(entry: &Json, key: &str) -> Json {
    match member_of(entry, key) {
        Some(value) => value.copied(),
        None => Json::Null,
    }
}

/// `endpointTags`: `{tagId, companyId}` of each alias, in order; `None` when
/// the table lacks one.
#[expect(
    clippy::question_mark,
    reason = "the proof takes a step before the return"
)]
#[verus_spec(r =>
    ensures
        match r {
            Some(entries) => all_known(tag_texts(aliases@), option_of(table)) && tags_resolved(
                entries@,
                tag_texts(aliases@),
                option_of(table),
            ),
            None => !all_known(tag_texts(aliases@), option_of(table)),
        },
)]
fn endpoint_tag_entries(aliases: &[String], table: Option<&Json>) -> Option<Vec<Json>> {
    proof! {
        reveal_strlit("tag_id");
        reveal_strlit("company_id");
        reveal_strlit("tagId");
        reveal_strlit("companyId");
    }
    let mut entries: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= aliases@.len(),
            entries@.len() == i,
            forall|j: int|
                0 <= j < i ==> looked_up(option_of(table), (#[trigger] aliases@[j])@) is Some,
            forall|j: int|
                0 <= j < i ==> tag_resolved(
                    #[trigger] entries@[j],
                    looked_up(option_of(table), aliases@[j]@)->0,
                ),
        decreases aliases.len() - i,
    ))]
    while i < aliases.len() {
        let Some(entry) = lookup(table, aliases[i].as_str()) else {
            proof! {
                assert(tag_texts(aliases@)[i as int] == aliases@[i as int]@);
            }
            return None;
        };
        let mut tag = Object::new();
        proof! {
            lemma_empty(tag@);
            reveal_strlit("tagId");
            reveal_strlit("companyId");
        }
        put(&mut tag, "tagId", part(entry, "tag_id"));
        put(&mut tag, "companyId", part(entry, "company_id"));
        entries.push(Json::Object(tag));
        i += 1;
    }
    Some(entries)
}

/// `companiesIds`: the company of each alias, in order; `None` when the table
/// lacks one.
#[expect(
    clippy::question_mark,
    reason = "the proof takes a step before the return"
)]
#[verus_spec(r =>
    ensures
        match r {
            Some(ids) => all_known(tag_texts(aliases@), option_of(table)) && companies_resolved(
                ids@,
                tag_texts(aliases@),
                option_of(table),
            ),
            None => !all_known(tag_texts(aliases@), option_of(table)),
        },
)]
fn company_ids(aliases: &[String], table: Option<&Json>) -> Option<Vec<Json>> {
    let mut ids: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= aliases@.len(),
            ids@.len() == i,
            forall|j: int|
                0 <= j < i ==> looked_up(option_of(table), (#[trigger] aliases@[j])@) == Some(
                    ids@[j],
                ),
        decreases aliases.len() - i,
    ))]
    while i < aliases.len() {
        let Some(id) = lookup(table, aliases[i].as_str()) else {
            proof! {
                assert(tag_texts(aliases@)[i as int] == aliases@[i as int]@);
            }
            return None;
        };
        ids.push(id.copied());
        i += 1;
    }
    Some(ids)
}

/// `targets` aliases to GravityZone ids (`resolve_targets`):
/// `bitdefender_target_unknown` for an unknown one. `None` only when there
/// are no targets at all. Targets that hold no alias (`{}`, an empty or null
/// list) are refused: they must never resolve to the whole company
/// (`bitdefender_targets_shape`).
#[verus_spec(r =>
    ensures
        match r {
            Ok(out) => match targets {
                Some(targets) => shaped(*targets) && resolved(
                    out,
                    listed(got(*targets, "endpoint_tags"@)),
                    listed(got(*targets, "companies"@)),
                    option_of(endpoint_tags),
                    option_of(companies),
                ),
                None => out is None,
            },
            Err(_) => targets matches Some(targets) && !resolves(
                *targets,
                option_of(endpoint_tags),
                option_of(companies),
            ),
        },
)]
fn resolve_targets(
    targets: Option<&Json>,
    endpoint_tags: Option<&Json>,
    companies: Option<&Json>,
) -> Result<Option<Json>, CompileError> {
    let Some(targets) = targets else {
        return Ok(None);
    };
    if !well_shaped(targets) {
        return Err(misshapen());
    }
    proof! {
        reveal_strlit("endpoint_tags");
        reveal_strlit("companies");
        reveal_strlit("endpointTags");
        reveal_strlit("companiesIds");
    }
    let tags = aliases_of(member_of(targets, "endpoint_tags"));
    if !tags.is_empty() {
        let Some(entries) = endpoint_tag_entries(tags.as_slice(), endpoint_tags) else {
            return Err(unknown_aliases(
                "endpoint tag",
                "endpoint_tags",
                tags.as_slice(),
                endpoint_tags,
            ));
        };
        let mut out = Object::new();
        proof! { lemma_empty(out@); }
        put(&mut out, "endpointTags", Json::Array(entries));
        return Ok(Some(Json::Object(out)));
    }
    let names = aliases_of(member_of(targets, "companies"));
    if !names.is_empty() {
        let Some(ids) = company_ids(names.as_slice(), companies) else {
            return Err(unknown_aliases(
                "company",
                "companies",
                names.as_slice(),
                companies,
            ));
        };
        let mut out = Object::new();
        proof! { lemma_empty(out@); }
        put(&mut out, "companiesIds", Json::Array(ids));
        return Ok(Some(Json::Object(out)));
    }
    Ok(None)
}

/// The block's `targets` as authored, without its unset lists.
#[verus_spec(r =>
    ensures
        match r {
            Some(written) => targets matches Some(targets) && writes_targets(written, *targets),
            None => targets is None,
        },
)]
fn block_targets(targets: &Option<BitdefenderTargets>) -> Option<Json> {
    let Some(targets) = targets else {
        return None;
    };
    let BitdefenderTargets {
        endpoint_tags,
        companies,
    } = targets;
    proof! {
        reveal_strlit("endpoint_tags");
        reveal_strlit("companies");
    }
    let mut out = Object::new();
    proof! { lemma_empty(out@); }
    if let Some(tags) = endpoint_tags {
        put(&mut out, "endpoint_tags", string_list(tags.as_slice()));
    }
    if let Some(companies) = companies {
        put(&mut out, "companies", string_list(companies.as_slice()));
    }
    Some(Json::Object(out))
}

/// What the tenant gives a rule.
#[verus_verify]
struct TenantFacts<'a> {
    name: &'a str,
    /// Its default `targets`, for a block that sets none.
    targets: Option<&'a Json>,
    endpoint_tags: Option<&'a Json>,
    companies: Option<&'a Json>,
    tags: Vec<String>,
    company_id: Option<String>,
}

/// The block's aliases, or the tenant's default ones when the block sets no
/// list, resolved against the tenant.
#[verus_spec(r =>
    ensures
        match r {
            Ok(out) => targets_sent(out, *targets, *tenant),
            Err(_) => exists|chosen: Json|
                #[trigger] is_chosen(chosen, *targets, *tenant) && !resolves(
                    chosen,
                    option_of(tenant.endpoint_tags),
                    option_of(tenant.companies),
                ),
        },
)]
fn chosen_targets(
    targets: &Option<BitdefenderTargets>,
    tenant: &TenantFacts<'_>,
) -> Result<Option<Json>, CompileError> {
    let sets = match targets {
        Some(targets) => targets.endpoint_tags.is_some() || targets.companies.is_some(),
        None => false,
    };
    let authored = if sets { block_targets(targets) } else { None };
    let chosen = match &authored {
        Some(authored) => Some(authored),
        None => tenant.targets,
    };
    match resolve_targets(chosen, tenant.endpoint_tags, tenant.companies) {
        Ok(out) => {
            proof! {
                if authored is Some {
                    lemma_written_targets(authored->0, targets->0);
                }
            }
            Ok(out)
        }
        Err(error) => {
            proof! {
                assert(is_chosen(*chosen->0, *targets, *tenant));
            }
            Err(of_tenant(error, tenant.name))
        }
    }
}

/// What the request takes from outside the block: the rule, the run's strategy
/// and the tenant.
#[verus_verify]
struct Facts<'a> {
    uuid: &'a str,
    /// The rule's title.
    name: &'a str,
    description: &'a str,
    /// The rule's ATT&CK ids.
    techniques: Vec<String>,
    /// `response.alert_severity` as text, trimmed and lower case.
    answered: Option<String>,
    strategy: StatusStrategy,
    /// Whether the tenant takes automatic actions.
    automatic: bool,
    /// `None` for an offline preview, which sends no `targets` and no
    /// `companyId`.
    tenant: Option<TenantFacts<'a>>,
}

/// What `block` deploys: every value of it, or an error.
#[verus_spec(r =>
    ensures
        match r {
            Ok(rule) => settings_take(block.detection, block.yara) && compiles(rule, *block, *facts),
            Err(_) => !settings_take(block.detection, block.yara) || (facts.tenant matches Some(
                tenant,
            ) && exists|chosen: Json|
                #[trigger] is_chosen(chosen, block.targets, tenant) && !resolves(
                    chosen,
                    option_of(tenant.endpoint_tags),
                    option_of(tenant.companies),
                )),
        },
)]
fn gravityzone_rule(
    block: &BitdefenderConfig,
    facts: &Facts<'_>,
) -> Result<GravityZoneRule, CompileError> {
    let BitdefenderConfig {
        // Which rules a run takes, and to which tenants.
        enabled: _,
        tenants: _,
        flags: _,
        platform_schema: _,
        // GravityZone's custom rule has no parameter for them.
        contributors: _,
        // Bitdefender takes no exclusions: an entry that applies is refused
        // before the compile (`exclusion_unsupported`).
        exclusions: _,
        // In `facts`: the strategy.
        status: _,
        // Read by `derive_settings`, which takes each apart.
        actions: _,
        detection: _,
        yara: _,
        name,
        severity,
        tags,
        targets,
    } = block;
    let mut resolved_targets = None;
    let mut tenant_tags: Vec<String> = Vec::new();
    let mut company_id = None;
    if let Some(tenant) = &facts.tenant {
        resolved_targets = chosen_targets(targets, tenant)?;
        push_all(&mut tenant_tags, tenant.tags.as_slice());
        if let Some(id) = &tenant.company_id {
            company_id = Some(id.clone());
        }
    }
    let tags = derive_tags(
        tags,
        facts.techniques.as_slice(),
        facts.uuid,
        tenant_tags.as_slice(),
    );
    proof! {
        let tenant = tenant_texts(facts.tenant);
        assert(tag_texts(tenant_tags@) =~= tenant);
        lemma_same_candidates(
            written_tags(&block.tags),
            facts.techniques@,
            facts.uuid@,
            tenant_tags@,
            tenant,
        );
    }
    let answered = facts.answered.as_ref();
    let severity = derive_severity(*severity, answered);
    let disabled = matches!(facts.strategy, StatusStrategy::Disablement);
    let settings = derive_settings(block, facts.uuid, disabled, severity, facts.automatic)?;
    Ok(GravityZoneRule {
        uuid: facts.uuid.to_owned(),
        kind: if block.yara.is_some() {
            Kind::Yara
        } else {
            Kind::Detection
        },
        name: gravityzone_name(facts.name, Some(name.as_str())),
        description: derive_description(facts.description),
        tags,
        settings,
        targets: resolved_targets,
        company_id,
    })
}

/// Whether the tenant's GravityZone accepts the rules' automatic actions:
/// `automatic_actions` is `true` or unset. Any other value, text such as
/// `"true"` included, is an error that names the key, not an off switch.
pub fn automatic_actions_on(tenant: &Tenant) -> Result<bool, CompileError> {
    crate::deploy::setup_switch(tenant, "automatic_actions", true)
        .map_err(|error| CompileError::failed(DISPLAY, &error.to_string()))
}

/// What `rule` deploys under `strategy` on `tenant` (`compile_rule`). Without
/// a tenant (an offline preview) there are no tenant tags, default targets
/// or `companyId`, and `targets` is left out: its aliases resolve only
/// against a tenant ([`unresolved_targets`] names them). With one, a target
/// error names the tenant (`compile_deployment`).
// unproved(library): reads the block and gathers the facts; what the rule
// holds is [`gravityzone_rule`]'s, proved.
pub fn compile_rule(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<GravityZoneRule, CompileError> {
    let block = block_of(rule)?;
    let automatic = tenant.map_or(Ok(true), automatic_actions_on)?;
    let answered = rule
        .response()
        .and_then(|response| response.get("alert_severity"))
        .map(|written| Json::to_text(written).trim().to_lowercase());
    let tenant = tenant.map(|tenant| TenantFacts {
        name: crate::deploy::tenant_name(tenant),
        targets: setup(tenant, "targets"),
        endpoint_tags: setup(tenant, "endpoint_tags"),
        companies: setup(tenant, "companies"),
        tags: texts(setup(tenant, "tags")),
        company_id: setup(tenant, "company_id").map(Json::to_text),
    });
    let facts = Facts {
        uuid: &rule.uuid,
        name: &rule.name,
        description: rule.description(),
        techniques: crate::elastic::rule_techniques(cx, rule),
        answered,
        strategy,
        automatic,
        tenant,
    };
    gravityzone_rule(&block, &facts)
}

/// The block's `targets` aliases, which only a tenant resolves
/// (`unresolved_targets`).
pub fn unresolved_targets(rule: &Rule) -> Result<Option<Json>, CompileError> {
    Ok(block_targets(&block_of(rule)?.targets))
}

/// Whether the value holds something ([`Json::is_filled`]).
// unproved(library): `Json::is_filled` has no contract.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == filled_json(*value))]
fn is_filled(value: &Json) -> bool {
    value.is_filled()
}

/// A copy of `settings`.
// unproved(library): the derived `Clone` of `Object`, which copies every
// member in order.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == settings@)]
fn copy_object(settings: &Object) -> Object {
    settings.clone()
}

/// `createCustomRule` params, with `returnRuleId: true` (`create_params`).
#[verus_spec(r =>
    ensures
        r matches Json::Object(params) && creates(params@, *compiled),
)]
pub fn create_params(compiled: &GravityZoneRule) -> Json {
    let GravityZoneRule {
        // In the tags, as `opentide:<uuid>`.
        uuid: _,
        kind,
        name,
        description,
        tags,
        settings,
        targets,
        company_id,
    } = compiled;
    proof! {
        reveal_strlit("type");
        reveal_strlit("subtype");
        reveal_strlit("name");
        reveal_strlit("description");
        reveal_strlit("tags");
        reveal_strlit("settings");
        reveal_strlit("targets");
        reveal_strlit("companyId");
        reveal_strlit("returnRuleId");
    }
    let mut params = Object::new();
    proof! { lemma_empty(params@); }
    put_whole(&mut params, "type", RULE_TYPE);
    let subtype = match kind {
        Kind::Detection => 0,
        Kind::Yara => 1,
    };
    put_whole(&mut params, "subtype", subtype);
    put_text(&mut params, "name", name.as_str());
    put_text(&mut params, "description", description.as_str());
    put(&mut params, "tags", string_list(tags.as_slice()));
    put_members(&mut params, "settings", copy_object(settings));
    match targets {
        Some(targets) if is_filled(targets) => put(&mut params, "targets", targets.copied()),
        _ => {}
    }
    match company_id {
        Some(company) if company.as_str().unicode_len() > 0 => {
            put_text(&mut params, "companyId", company.as_str());
        }
        _ => {}
    }
    put(&mut params, "returnRuleId", Json::Bool(true));
    Json::Object(params)
}

/// `settings` with `filters: []` on a Basic rule without `alert`, where a
/// create puts `filters`: before the actions, which are last.
#[verus_spec(r => ensures updated(r@, compiled.kind, compiled.settings@))]
fn update_settings(compiled: &GravityZoneRule) -> Object {
    proof! {
        reveal_strlit("filters");
        reveal_strlit("automaticActions");
    }
    let mut settings = copy_object(&compiled.settings);
    if matches!(compiled.kind, Kind::Yara) || settings.member("filters").is_some() {
        return settings;
    }
    proof_decl! { let ghost before = settings@; }
    let actions = settings.take("automaticActions");
    proof_decl! { let ghost removed = settings@; }
    proof! {
        lemma_taken(before, "automaticActions"@);
    }
    put(&mut settings, "filters", Json::Array(Vec::new()));
    if let Some(actions) = actions {
        put(&mut settings, "automaticActions", actions);
    }
    proof! {
        assert forall|other: Seq<char>| other != "filters"@ implies #[trigger] value_of(
            settings@,
            other,
        ) == value_of(before, other) by {
            if other != "automaticActions"@ {
                assert(value_of(removed, other) == value_of(before, other));
            }
        }
    }
    settings
}

/// `updateCustomRule` params: `ruleId` and the whole payload
/// (`update_params`). Nothing is left to the stored rule.
#[verus_spec(r =>
    ensures
        r matches Json::Object(params) && updates(params@, *compiled, rule_id@),
)]
pub fn update_params(compiled: &GravityZoneRule, rule_id: &str) -> Json {
    let settings = update_settings(compiled);
    let GravityZoneRule {
        uuid: _,
        // `updateCustomRule` takes no `subtype`: a rule keeps its kind.
        kind: _,
        name,
        description,
        tags,
        settings: _,
        targets,
        // The company that owns a rule is set when it is created.
        company_id: _,
    } = compiled;
    proof! {
        reveal_strlit("ruleId");
        reveal_strlit("type");
        reveal_strlit("name");
        reveal_strlit("description");
        reveal_strlit("tags");
        reveal_strlit("settings");
        reveal_strlit("targets");
    }
    let mut params = Object::new();
    proof! { lemma_empty(params@); }
    put_text(&mut params, "ruleId", rule_id);
    put_whole(&mut params, "type", RULE_TYPE);
    put_text(&mut params, "name", name.as_str());
    put_text(&mut params, "description", description.as_str());
    put(&mut params, "tags", string_list(tags.as_slice()));
    put_members(&mut params, "settings", settings);
    let sent = match targets {
        Some(targets) if is_filled(targets) => targets.copied(),
        _ => {
            let none = Object::new();
            Json::Object(none)
        }
    };
    put(&mut params, "targets", sent);
    Json::Object(params)
}

/// `deleteCustomRule` params (`delete_params`).
#[verus_spec(r =>
    ensures
        r matches Json::Object(params) && only(params@, set!["ruleId"@, "type"@]) && text_at(
            params@,
            "ruleId"@,
        ) == Some(rule_id@) && whole_at(params@, "type"@) == Some(RULE_TYPE as int),
)]
pub fn delete_params(rule_id: &str) -> Json {
    proof! {
        reveal_strlit("ruleId");
        reveal_strlit("type");
    }
    let mut params = Object::new();
    proof! { lemma_empty(params@); }
    put_text(&mut params, "ruleId", rule_id);
    put_whole(&mut params, "type", RULE_TYPE);
    Json::Object(params)
}

/// The JSON-RPC 2.0 body without its per-request `id` (`request_body`).
#[verus_spec(r =>
    ensures
        r matches Json::Object(body) && only(body@, set!["jsonrpc"@, "method"@, "params"@])
            && text_at(body@, "jsonrpc"@) == Some("2.0"@) && text_at(body@, "method"@) == Some(
            method@,
        ) && value_of(body@, "params"@) == Some(params),
)]
pub fn request_body(method: &str, params: Json) -> Json {
    proof! {
        reveal_strlit("jsonrpc");
        reveal_strlit("method");
        reveal_strlit("params");
    }
    let mut body = Object::new();
    proof! { lemma_empty(body@); }
    put_text(&mut body, "jsonrpc", "2.0");
    put_text(&mut body, "method", method);
    put(&mut body, "params", params);
    Json::Object(body)
}

/// The request a deploy sends for `rule` on `tenant` under `action`, as a
/// body without its `id`: what a dry run shows and the connector sends.
pub fn request(
    cx: &Context<'_>,
    rule: &Rule,
    tenant: &Tenant,
    action: &Action,
) -> Result<Json, CompileError> {
    if let Action::Delete(rule_id) = action {
        return Ok(request_body(DELETE, delete_params(rule_id)));
    }
    // The dry run's and the deploy's compile (#1952).
    let compiled = <compiler::Bitdefender as Compiler>::compile(cx, rule, Some(tenant))?;
    Ok(match action {
        Action::Update(rule_id) => request_body(UPDATE, update_params(&compiled, rule_id)),
        _ => request_body(CREATE, <compiler::Bitdefender as Compiler>::body(&compiled)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Fifty YARA rules fit; the fifty-first is refused.
    #[test]
    fn the_yara_rule_limit_is_fifty() {
        assert_eq!(yara_rule_limit("lab", 0, 50), None);
        assert_eq!(yara_rule_limit("lab", 49, 1), None);
        let refused = yara_rule_limit(" lab ", 48, 3).unwrap();
        assert!(
            refused.starts_with(
                "the deploy would leave 51 YARA rules on tenant \"lab\" (48 recorded in \
                 deployment state, 3 to create)"
            ),
            "{refused}"
        );
        assert!(
            yara_rule_limit("lab", 51, 0).is_some(),
            "already past: no create fits"
        );
    }
}
