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
    ACTION_TYPES, BitdefenderActions, BitdefenderConfig, Kind, NOT_ON_YARA, ProcessAction,
    ScanType, cut, gravityzone_name, normalise,
};

use crate::Context;
use crate::compiler::{self, Compiler};
use crate::config::Tenant;
use crate::deploy::{Action, setup, texts};
use crate::json::{Json, Object};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed;
#[cfg(verus_keep_ghost)]
use opentide_schema::objects::platform::bitdefender::{
    cut_spec, normalise_spec, refused, replaced, replacement, trimmed_start,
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
pub const RULE_TYPE: i64 = 1;

/// `createCustomRule`.
pub const CREATE: &str = "createCustomRule";
/// `updateCustomRule`.
pub const UPDATE: &str = "updateCustomRule";
/// `deleteCustomRule`.
pub const DELETE: &str = "deleteCustomRule";

/// The severity of a rule whose block and response name none: Medium.
pub const DEFAULT_SEVERITY: i64 = 2;

/// `bitdefender_targets_shape`: targets that hold no alias.
pub const TARGETS_SHAPE: &str = CompileCode::BitdefenderTargetsShape.as_str();

/// `response.alert_severity` → `settings.severity` (bitdefender-1.0, Severity).
fn alert_severity(severity: &str) -> Option<i64> {
    match severity {
        "critical" | "high" => Some(3),
        "medium" => Some(2),
        "low" | "informational" => Some(1),
        _ => None,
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

/// Whitespace collapsed, normalised, cut at 1024 characters with a trailing
/// `…` (`derive_description`). The collapse is `split_whitespace`'s and
/// `join`'s; [`describe`], what follows, is proved for any collapsed text.
pub fn derive_description(description: &str) -> String {
    let collapsed: Vec<&str> = description.split_whitespace().collect();
    describe(&collapsed.join(" "))
}

/// The block's `severity`, else `response.alert_severity`'s, else Medium
/// (`derive_severity`).
pub fn derive_severity(rule: &Rule, block: &BitdefenderConfig) -> i64 {
    if let Some(severity) = block.severity {
        return severity.level();
    }
    let Some(written) = rule
        .response()
        .and_then(|response| response.get("alert_severity"))
    else {
        return DEFAULT_SEVERITY;
    };
    let text = Json::to_text(written);
    alert_severity(&text.trim().to_lowercase()).unwrap_or(DEFAULT_SEVERITY)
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

} // verus!

/// Block, ATT&CK, `opentide`, `opentide:<uuid>` and tenant tags; normalised,
/// cut at 128 characters, at least two long, unique (`derive_tags`):
/// [`identity_tags_of`] and [`tags_of`], proved, over the candidates in that
/// order.
pub fn derive_tags(
    cx: &Context<'_>,
    rule: &Rule,
    block: &BitdefenderConfig,
    tenant_tags: &[String],
) -> Vec<String> {
    let mut head: Vec<String> = block.tags.clone().unwrap_or_default();
    head.extend(crate::elastic::rule_techniques(cx, rule));
    identity_tags_of(head, &rule.uuid, tenant_tags)
}

fn scope(action: &ProcessAction) -> Json {
    let scope = action.scope();
    let mut settings = Object::new();
    settings.insert("includeParent".into(), Json::Bool(scope.include_parent));
    settings.insert("includeChildren".into(), Json::Bool(scope.include_children));
    Json::Object(settings)
}

/// Every action type the kind allows, in type order, each enabled `true` or
/// `false` (`automatic_actions`).
pub fn automatic_actions(kind: Kind, actions: Option<&BitdefenderActions>) -> Vec<Json> {
    let mut entries = Vec::new();
    for (key, code) in ACTION_TYPES {
        if kind == Kind::Yara && NOT_ON_YARA.contains(&key) {
            continue;
        }
        let settings: Option<Option<Json>> = actions.and_then(|actions| match key {
            "isolate" => actions.isolate.map(|_| None),
            "collect_investigation_package" => actions.collect_investigation_package.map(|_| None),
            "sandbox" => actions.sandbox.map(|_| None),
            "kill_process" => actions
                .kill_process
                .as_ref()
                .map(|action| Some(scope(action))),
            "antimalware_scan" => actions.antimalware_scan.map(|scan| {
                let mut settings = Object::new();
                let kind = if scan == ScanType::Quick { 1 } else { 2 };
                settings.insert("type".into(), Json::Int(kind));
                Some(Json::Object(settings))
            }),
            "quarantine" => actions
                .quarantine
                .as_ref()
                .map(|action| Some(scope(action))),
            "risk_scan" => actions.risk_scan.map(|_| None),
            _ => None,
        });
        let mut entry = Object::new();
        entry.insert("type".into(), Json::Int(code));
        entry.insert("enabled".into(), Json::Bool(settings.is_some()));
        if let Some(Some(settings)) = settings {
            entry.insert("settings".into(), settings);
        }
        entries.push(Json::Object(entry));
    }
    entries
}

/// The signature with `\n` line endings and one trailing newline
/// (`yara_query`).
pub fn yara_query(signature: &str) -> String {
    let text = opentide_core::text::universal_newlines(signature).into_owned();
    if text.ends_with('\n') {
        text
    } else {
        text + "\n"
    }
}

fn criterion_value(value: &serde_json::Value) -> Json {
    match value {
        serde_json::Value::String(text) => Json::Str(text.clone()),
        serde_json::Value::Number(number) => number.as_i64().map_or(Json::Null, Json::Int),
        serde_json::Value::Array(items) => Json::Array(items.iter().map(criterion_value).collect()),
        _ => Json::Null,
    }
}

/// `settings` by kind (bitdefender-1.0, Deploy; `derive_settings`).
pub fn derive_settings(
    rule: &Rule,
    block: &BitdefenderConfig,
    strategy: StatusStrategy,
    automatic: bool,
) -> Result<Object, CompileError> {
    let disabled = strategy == StatusStrategy::Disablement;
    let severity = derive_severity(rule, block);
    let mut settings = Object::new();
    if let Some(yara) = &block.yara {
        let status = i64::from(!disabled && yara.on_access);
        settings.insert("status".into(), Json::Int(status));
        settings.insert("severity".into(), Json::Int(severity));
        settings.insert("yaraQuery".into(), yara_query(&yara.signature).into());
    } else {
        let Some(detection) = &block.detection else {
            return Err(CompileError::failed(
                DISPLAY,
                &format!("Rule {} has neither detection nor yara", rule.uuid),
            ));
        };
        settings.insert("status".into(), Json::Int(i64::from(!disabled)));
        settings.insert("severity".into(), Json::Int(severity));
        settings.insert("target".into(), detection.target.clone().into());
        let mut criteria = Vec::with_capacity(detection.criteria.len());
        for criterion in &detection.criteria {
            let Some((relation, value)) = criterion.relation() else {
                return Err(CompileError::failed(
                    DISPLAY,
                    &format!("criterion on {} has no relation", criterion.field),
                ));
            };
            let mut entry = Object::new();
            entry.insert("field".into(), criterion.field.clone().into());
            entry.insert("relation".into(), relation.into());
            entry.insert("value".into(), criterion_value(&value));
            criteria.push(Json::Object(entry));
        }
        settings.insert("criteriaList".into(), Json::Array(criteria));
        if let Some(alert) = detection.alert.as_deref().filter(|alert| !alert.is_empty()) {
            let mut filter = Object::new();
            filter.insert("field".into(), "detection".into());
            filter.insert("value".into(), alert.into());
            settings.insert("filters".into(), Json::Array(vec![Json::Object(filter)]));
        }
    }
    if automatic {
        settings.insert(
            "automaticActions".into(),
            Json::Array(automatic_actions(block.kind(), block.actions.as_ref())),
        );
    }
    Ok(settings)
}

/// `targets` aliases to GravityZone ids (`resolve_targets`):
/// `bitdefender_target_unknown` for an unknown one. `None` only when there
/// are no targets at all. Targets that hold no alias (`{}`, an empty or null
/// list) are refused: they must never resolve to the whole company
/// (`bitdefender_targets_shape`).
pub fn resolve_targets(
    targets: Option<&Json>,
    endpoint_tags: Option<&Json>,
    companies: Option<&Json>,
) -> Result<Option<Json>, CompileError> {
    let Some(targets) = targets else {
        return Ok(None);
    };
    let shaped = serde_json::to_value(targets).is_ok_and(|value| {
        value.as_object().is_some_and(|map| !map.is_empty()) && targets_shape_ok_json(&value)
    });
    if !shaped {
        return Err(target_error(
            CompileCode::BitdefenderTargetsShape,
            "targets sets exactly one of endpoint_tags and companies, a non-empty list of \
             aliases; leave targets out for the whole company",
            None,
        ));
    }
    let tags = texts(targets.get("endpoint_tags"));
    if !tags.is_empty() {
        let known = |alias: &str| endpoint_tags.and_then(|table| table.get(alias));
        let missing: Vec<&str> = tags
            .iter()
            .map(String::as_str)
            .filter(|alias| known(alias).is_none())
            .collect();
        if !missing.is_empty() {
            return Err(target_error(
                CompileCode::BitdefenderTargetUnknown,
                &format!(
                    "endpoint tag alias(es) {} are not in the tenant's endpoint_tags table",
                    missing.join(", ")
                ),
                None,
            ));
        }
        let resolved = tags
            .iter()
            .filter_map(|alias| known(alias))
            .map(|entry| {
                let mut tag = Object::new();
                for (from, to) in [("tag_id", "tagId"), ("company_id", "companyId")] {
                    tag.insert(to.into(), entry.get(from).cloned().unwrap_or(Json::Null));
                }
                Json::Object(tag)
            })
            .collect();
        let mut out = Object::new();
        out.insert("endpointTags".into(), Json::Array(resolved));
        return Ok(Some(Json::Object(out)));
    }
    let names = texts(targets.get("companies"));
    if !names.is_empty() {
        let known = |alias: &str| companies.and_then(|table| table.get(alias));
        let missing: Vec<&str> = names
            .iter()
            .map(String::as_str)
            .filter(|alias| known(alias).is_none())
            .collect();
        if !missing.is_empty() {
            return Err(target_error(
                CompileCode::BitdefenderTargetUnknown,
                &format!(
                    "company alias(es) {} are not in the tenant's companies table",
                    missing.join(", ")
                ),
                None,
            ));
        }
        let ids = names
            .iter()
            .filter_map(|alias| known(alias))
            .cloned()
            .collect();
        let mut out = Object::new();
        out.insert("companiesIds".into(), Json::Array(ids));
        return Ok(Some(Json::Object(out)));
    }
    Ok(None)
}

/// The block's `targets` as authored, without its unset lists.
fn block_targets(block: &BitdefenderConfig) -> Option<Json> {
    let targets = block.targets.as_ref()?;
    let mut out = Object::new();
    if let Some(tags) = &targets.endpoint_tags {
        out.insert("endpoint_tags".into(), tags.clone().into());
    }
    if let Some(companies) = &targets.companies {
        out.insert("companies".into(), companies.clone().into());
    }
    Some(Json::Object(out))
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
pub fn compile_rule(
    cx: &Context<'_>,
    rule: &Rule,
    strategy: StatusStrategy,
    tenant: Option<&Tenant>,
) -> Result<GravityZoneRule, CompileError> {
    let block = block_of(rule)?;
    let automatic = tenant.map_or(Ok(true), automatic_actions_on)?;
    let mut targets = None;
    let mut tenant_tags = Vec::new();
    let mut company_id = None;
    if let Some(tenant) = tenant {
        let authored = block_targets(&block).filter(Json::is_filled);
        let chosen = authored.as_ref().or_else(|| setup(tenant, "targets"));
        targets = resolve_targets(
            chosen,
            setup(tenant, "endpoint_tags"),
            setup(tenant, "companies"),
        )
        .map_err(|error| {
            target_error(
                error.code,
                &error.reason,
                Some(crate::deploy::tenant_name(tenant)),
            )
        })?;
        tenant_tags = texts(setup(tenant, "tags"));
        company_id = setup(tenant, "company_id").map(Json::to_text);
    }
    Ok(GravityZoneRule {
        uuid: rule.uuid.clone(),
        kind: block.kind(),
        name: gravityzone_name(&rule.name, Some(&block.name)),
        description: derive_description(rule.description()),
        tags: derive_tags(cx, rule, &block, &tenant_tags),
        settings: derive_settings(rule, &block, strategy, automatic)?,
        targets,
        company_id,
    })
}

/// The block's `targets` aliases, which only a tenant resolves
/// (`unresolved_targets`).
pub fn unresolved_targets(rule: &Rule) -> Result<Option<Json>, CompileError> {
    Ok(block_targets(&block_of(rule)?))
}

/// `createCustomRule` params, with `returnRuleId: true` (`create_params`).
pub fn create_params(compiled: &GravityZoneRule) -> Json {
    let mut params = Object::new();
    params.insert("type".into(), Json::Int(RULE_TYPE));
    params.insert("subtype".into(), Json::Int(compiled.kind.subtype()));
    params.insert("name".into(), compiled.name.clone().into());
    params.insert("description".into(), compiled.description.clone().into());
    params.insert("tags".into(), compiled.tags.clone().into());
    params.insert("settings".into(), Json::Object(compiled.settings.clone()));
    if let Some(targets) = compiled
        .targets
        .as_ref()
        .filter(|targets| targets.is_filled())
    {
        params.insert("targets".into(), targets.clone());
    }
    if let Some(company) = compiled.company_id.as_deref().filter(|id| !id.is_empty()) {
        params.insert("companyId".into(), company.into());
    }
    params.insert("returnRuleId".into(), Json::Bool(true));
    Json::Object(params)
}

/// `settings` with `filters: []` on a Basic rule without `alert`, where a
/// create puts `filters`: before the actions.
fn update_settings(compiled: &GravityZoneRule) -> Object {
    if compiled.kind != Kind::Detection || compiled.settings.contains_key("filters") {
        return compiled.settings.clone();
    }
    let mut settings = Object::new();
    for (key, value) in &compiled.settings {
        if key == "automaticActions" {
            settings.insert("filters".into(), Json::Array(Vec::new()));
        }
        settings.insert(key.clone(), value.clone());
    }
    settings
        .entry("filters".to_owned())
        .or_insert_with(|| Json::Array(Vec::new()));
    settings
}

/// `updateCustomRule` params: `ruleId` and the whole payload
/// (`update_params`). Nothing is left to the stored rule.
pub fn update_params(compiled: &GravityZoneRule, rule_id: &str) -> Json {
    let mut params = Object::new();
    params.insert("ruleId".into(), rule_id.into());
    params.insert("type".into(), Json::Int(RULE_TYPE));
    params.insert("name".into(), compiled.name.clone().into());
    params.insert("description".into(), compiled.description.clone().into());
    params.insert("tags".into(), compiled.tags.clone().into());
    params.insert("settings".into(), Json::Object(update_settings(compiled)));
    params.insert(
        "targets".into(),
        compiled
            .targets
            .clone()
            .filter(Json::is_filled)
            .unwrap_or_else(|| Json::Object(Object::new())),
    );
    Json::Object(params)
}

/// `deleteCustomRule` params (`delete_params`).
pub fn delete_params(rule_id: &str) -> Json {
    let mut params = Object::new();
    params.insert("ruleId".into(), rule_id.into());
    params.insert("type".into(), Json::Int(RULE_TYPE));
    Json::Object(params)
}

/// The JSON-RPC 2.0 body without its per-request `id` (`request_body`).
pub fn request_body(method: &str, params: Json) -> Json {
    let mut body = Object::new();
    body.insert("jsonrpc".into(), "2.0".into());
    body.insert("method".into(), method.into());
    body.insert("params".into(), params);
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
