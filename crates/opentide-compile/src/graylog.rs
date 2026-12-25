//! Graylog event definitions (graylog-1.0):
//! the definition a rule's Graylog block deploys, and its requests.
//!
//! The author writes the query, the aggregation, the schedule, the event
//! fields and the notifications; the rest comes from the opentide rule: the
//! title, description, priority, tags and ATT&CK ids. Every request body is
//! built for the server version deploy read from `GET /api/`
//! (graylog-1.0, "Versions"): a body never carries a property that version
//! does not define, because Graylog 6.3 accepts an unknown property on create
//! and silently drops it.
//!
//! The condition grammar is opentide-schema's
//! ([`opentide_schema::objects::platform::graylog::condition`]), the one the
//! model checks the block with.

use std::cmp::Ordering;
use std::fmt;

use opentide_schema::objects::platform::GraylogConfig;
use opentide_schema::objects::platform::durations::duration_seconds;
use opentide_schema::objects::platform::graylog::condition::compile_condition;
use opentide_schema::objects::platform::graylog::{
    GraylogEventField, GraylogSchedule, MAX_DURATION_SECONDS, PRIORITIES, StringOrList, as_list,
    too_long_detail,
};
use opentide_schema::platforms::PlatformId;

use crate::config::Tenant;
use crate::elastic::rule_techniques;
use crate::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use crate::proofs::{decimal, is_digit};
use crate::rule::{CompileCode, CompileError, Rule};
use crate::strategy::StatusStrategy;
use crate::typed::set;
use crate::{Context, attack, typed};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::to_ascii_lowercase;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{OrdSpecImpl, PartialOrdSpecImpl};

/// The platform's identifier.
pub const PLATFORM: &str = opentide_schema::platforms::PlatformId::Graylog.as_str();

/// The platform's display name, in a failure's message.
pub const DISPLAY: &str = "Graylog";

/// `major.minor.patch` of a Graylog server.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Version(pub u64, pub u64, pub u64);

#[verus_verify]
impl PartialOrd for Version {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[verus_verify]
impl Ord for Version {
    /// The major versions, then the minor ones, then the patch levels.
    fn cmp(&self, other: &Self) -> Ordering {
        match self.0.cmp(&other.0) {
            Ordering::Equal => match self.1.cmp(&other.1) {
                Ordering::Equal => self.2.cmp(&other.2),
                order => order,
            },
            order => order,
        }
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}

/// The oldest supported version: below it a tenant fails
/// `graylog_version_unsupported`.
pub const MINIMUM_VERSION: Version = Version(6, 3, 0);
/// The version a dry run and `validate` build bodies for: no server is asked.
pub const PREVIEW_VERSION: Version = Version(7, 2, 0);
/// The advisory an affected version earns a warning for.
pub const ADVISORY: &str = "GHSA-j769-9gv9-65gr";

/// The release Informational priority (0) comes with; below it,
/// [`derive_priority`] sends Low (1).
pub const INFORMATIONAL_SINCE: Version = V7_1;

/// What `definition`, compiled for some version, carries that a server of
/// `version` does not take: each field of [`FIELDS_SINCE`] it sets (not
/// empty) below its release, and an Informational priority below
/// [`INFORMATIONAL_SINCE`]. Empty when the definition fits the version.
pub fn unsupported_fields(definition: &Object, version: Version) -> Vec<String> {
    let mut found: Vec<String> = FIELDS_SINCE
        .iter()
        .filter(|(name, _)| !takes(version, name))
        .filter(|(name, _)| definition.get(*name).is_some_and(Json::is_filled))
        .map(|(name, _)| (*name).to_owned())
        .collect();
    if version < INFORMATIONAL_SINCE && definition.get("priority") == Some(&Json::Int(0)) {
        found.push("priority 0 (Informational)".to_owned());
    }
    found
}

/// The priority of a block and a rule that name none (Medium).
pub const DEFAULT_PRIORITY: i64 = 2;
/// The interval of a block that sets none.
pub const DEFAULT_EVERY: &str = "5m";
/// The event limit of a filter that sets none.
pub const DEFAULT_EVENT_LIMIT: i64 = 100;
/// The time zone of a cron schedule that names none.
pub const DEFAULT_TIMEZONE: &str = "UTC";
/// The most ATT&CK ids a definition takes.
pub const MAX_ATTACK_IDS: usize = 64;
/// The event field that carries the ATT&CK ids before 7.2.
pub const ATTACK_FIELD: &str = "attack_techniques";

/// Event definitions.
pub const DEFINITIONS_PATH: &str = "/api/events/definitions";
/// The query check.
pub const VALIDATE_PATH: &str = "/api/search/validate";

/// The first version of each line not affected by GHSA-j769-9gv9-65gr.
#[verus_verify]
pub const FIXED_VERSIONS: [Version; 3] = [Version(6, 3, 12), Version(7, 0, 16), Version(7, 1, 12)];

#[verus_verify]
const V7_0: Version = Version(7, 0, 0);
#[verus_verify]
const V7_1: Version = Version(7, 1, 0);
#[verus_verify]
const V7_2: Version = Version(7, 2, 0);

/// The definition fields a version takes only from a release on: below it,
/// [`compile_definition`] leaves them out and Graylog would drop them.
// The releases are written out rather than `V7_1` and `V7_2`: the specs
// read this public table, and Verus refuses a private constant in it.
#[verus_verify]
pub const FIELDS_SINCE: [(&str, Version); 3] = [
    ("event_summary_template", Version(7, 1, 0)),
    ("tags", Version(7, 2, 0)),
    ("tactics_techniques", Version(7, 2, 0)),
];

/// Whether a server of `version` takes the definition field `field`
/// ([`FIELDS_SINCE`]); a field the table does not name, every version takes.
#[verus_spec(r => ensures r == takes_spec(version, field@))]
pub fn takes(version: Version, field: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 3,
            since_from(field@, 0) == since_from(field@, i as int),
        decreases 3 - i,
    ))]
    while i < 3 {
        let (name, since) = FIELDS_SINCE[i];
        if name == field {
            return version >= since;
        }
        i += 1;
    }
    true
}

/// The number the ASCII digits at `text[start..end]` write, when it fits a
/// `u64`.
#[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
#[verus_spec(r =>
    requires
        start <= end <= text@.len(),
        forall|j: int| start <= j < end ==> is_digit(#[trigger] text@[j]),
    ensures
        r == if decimal(text@.subrange(start as int, end as int)) <= u64::MAX {
            Some(decimal(text@.subrange(start as int, end as int)) as u64)
        } else {
            None
        },
)]
fn number(text: &[u8], start: usize, end: usize) -> Option<u64> {
    proof_decl! { let ghost digits = text@.subrange(start as int, end as int); }
    let mut value: u64 = 0;
    let mut k = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= k <= end <= text@.len(),
            digits == text@.subrange(start as int, end as int),
            forall|j: int| start <= j < end ==> is_digit(#[trigger] text@[j]),
            value == decimal(digits.take(k - start)),
        decreases end - k,
    ))]
    while k < end {
        let d = u64::from(text[k] - b'0');
        proof! {
            assert(digits.take(k - start + 1).drop_last() == digits.take(k - start));
            assert(digits.take(k - start + 1).last() == text@[k as int]);
        }
        let Some(next) = value.checked_mul(10) else {
            proof! {
                lemma_prefix_at_most(digits, (k - start + 1) as int);
            }
            return None;
        };
        let Some(next) = next.checked_add(d) else {
            proof! {
                lemma_prefix_at_most(digits, (k - start + 1) as int);
            }
            return None;
        };
        value = next;
        k += 1;
    }
    proof! { assert(digits.take(digits.len() as int) == digits); }
    Some(value)
}

/// The end of the run of ASCII digits that starts at `text[from]`.
#[verus_spec(end =>
    requires
        from <= text@.len(),
    ensures
        from <= end <= text@.len(),
        forall|j: int| from <= j < end ==> is_digit(#[trigger] text@[j]),
        end < text@.len() ==> !is_digit(text@[end as int]),
)]
fn run_end(text: &[u8], from: usize) -> usize {
    let mut end = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= end <= text@.len(),
            forall|j: int| from <= j < end ==> is_digit(#[trigger] text@[j]),
        decreases text.len() - end,
    ))]
    while end < text.len() && text[end] >= b'0' && text[end] <= b'9' {
        end += 1;
    }
    end
}

/// `read_version` over bytes: no `str` method, no panic, whatever the
/// server sent.
#[verus_spec(r => ensures r == read_version(text@))]
pub fn parse_version_bytes(text: &[u8]) -> Option<Version> {
    let a = run_end(text, 0);
    proof! {
        lemma_run(text@, 0, a as int);
    }
    if a == 0 || a >= text.len() || text[a] != b'.' {
        return None;
    }
    let b0 = a + 1;
    let b1 = run_end(text, b0);
    proof! {
        lemma_run(text@, b0 as int, b1 as int);
    }
    if b1 == b0 {
        return None;
    }
    let major = number(text, 0, a)?;
    let minor = number(text, b0, b1)?;
    if b1 < text.len() && text[b1] == b'.' {
        let c0 = b1 + 1;
        let c1 = run_end(text, c0);
        proof! {
            lemma_run(text@, c0 as int, c1 as int);
        }
        if c1 > c0 {
            let patch = number(text, c0, c1)?;
            return Some(Version(major, minor, patch));
        }
    }
    Some(Version(major, minor, 0))
}

/// Whether `version` is affected by the access-token revocation flaw
/// (GHSA-j769-9gv9-65gr): below the fix of its line.
#[verus_spec(r => ensures r == vulnerable(version))]
pub fn is_vulnerable(version: Version) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= 3,
            forall|j: int|
                0 <= j < i ==> !((#[trigger] FIXED_VERSIONS[j]).0 == version.0
                    && FIXED_VERSIONS[j].1 == version.1 && older(version, FIXED_VERSIONS[j])),
        decreases 3 - i,
    ))]
    while i < 3 {
        let fixed = FIXED_VERSIONS[i];
        if fixed.0 == version.0 && fixed.1 == version.1 && version < fixed {
            return true;
        }
        i += 1;
    }
    false
}

/// `(major, minor, patch)` of a `GET /api/` version (`6.3.5+eaa4b5d`):
/// leading blanks, then `major.minor[.patch]`; `None` when it is not one
/// (`parse_version`). The blanks are `str::trim_start`'s (the one step outside
/// the proof, listed in `docs/internal/proofs.md`); [`parse_version_bytes`],
/// what remains, is proved.
pub fn parse_version(text: &str) -> Option<Version> {
    parse_version_bytes(text.trim_start().as_bytes())
}
/// What a block deploys on one tenant and one server version
/// (`CompiledDefinition`).
#[derive(Debug, Clone, PartialEq)]
pub struct CompiledDefinition {
    /// The rule's UUID.
    pub uuid: String,
    /// The definition's title.
    pub title: String,
    /// The server version the body is for.
    pub version: Version,
    /// The event definition.
    pub definition: Object,
    /// `(code, message)` warnings the version or the block earns: a field the
    /// version cannot take, a priority it collapses.
    pub warnings: Vec<(&'static str, String)>,
    /// Aliases left out because no tenant resolved them (an offline preview).
    pub unresolved: Unresolved,
}

/// Aliases left out because no tenant resolved them, by the block field that
/// names them: `streams`, then `notifications`.
pub type Unresolved = Vec<(&'static str, Vec<String>)>;

impl CompiledDefinition {
    /// The definition's `config`.
    pub fn config(&self) -> Option<&Json> {
        self.definition.get("config")
    }

    /// The `opentide.<uuid>` tag, when the version sends tags (7.2+).
    pub fn uuid_tag(&self) -> Option<String> {
        let tag = format!("opentide.{}", self.uuid).to_lowercase();
        match self.definition.get("tags") {
            Some(Json::Array(tags)) if tags.iter().any(|item| item.as_str() == Some(&tag)) => {
                Some(tag)
            }
            _ => None,
        }
    }
}

/// The rule's Graylog block, read by the model `opentide validate` checks it
/// with (`GraylogConfig`, #1951; `typed::read_block`), or the error naming
/// the rule (`block_of`).
///
/// A block the model refuses (a missing `query` or `status`, an unknown key,
/// a value of the wrong type) fails with `compile_failed`, the field path the
/// rule wrote and the model's reason. A block whose only faults are values
/// the block's own check refuses (`graylog_constraints`: a duration, a cron
/// expression, an event limit outside 1-1,000) is compiled as before;
/// `validate` reports them.
pub fn block_of(rule: &Rule) -> Result<GraylogConfig, CompileError> {
    let block = rule.block(PLATFORM).ok_or_else(|| {
        CompileError::failed(
            DISPLAY,
            &format!("Rule {} ({}) has no graylog block", rule.uuid, rule.name),
        )
    })?;
    typed::read_block(block, PLATFORM, DISPLAY)
}

// --- derived fields -------------------------------------------------------------

/// The rule's Enterprise ATT&CK techniques by id, sorted, then their tactics
/// in matrix order (`attack_ids`): own techniques and those inherited through
/// `detection_model`, the set elastic-1.0 uses; at most [`MAX_ATTACK_IDS`].
pub fn attack_ids(cx: &Context<'_>, rule: &Rule) -> Vec<String> {
    let mut techniques: Vec<String> = Vec::new();
    let mut stages: Vec<&'static str> = Vec::new();
    for technique in rule_techniques(cx, rule) {
        let Some(name) = cx.attack.name(&technique) else {
            continue;
        };
        if attack::non_enterprise(name) {
            continue;
        }
        for stage in cx.attack.stages(&technique) {
            if let Some((stage, _)) = attack::tactic(&stage)
                && !stages.contains(&stage)
            {
                stages.push(stage);
            }
        }
        techniques.push(technique);
    }
    techniques.sort();
    techniques.dedup();
    techniques.extend(
        attack::TACTIC_ORDER
            .iter()
            .filter(|(stage, _)| stages.contains(stage))
            .map(|(_, tactic)| (*tactic).to_owned()),
    );
    techniques.truncate(MAX_ATTACK_IDS);
    techniques
}

/// A string-or-list field of the block as owned strings (`as_list`).
fn list(value: Option<&StringOrList>) -> Vec<String> {
    as_list(value).into_iter().map(str::to_owned).collect()
}

/// Whether a string-or-list field holds something: not absent, `""` or `[]`.
fn filled(value: Option<&StringOrList>) -> bool {
    match value {
        None => false,
        Some(StringOrList::One(one)) => !one.is_empty(),
        Some(StringOrList::Many(many)) => !many.is_empty(),
    }
}

/// A string-or-list value of the tenant's setup as a list (`as_list`).
fn setup_list(value: Option<&Json>) -> Vec<String> {
    match value {
        Some(Json::Str(one)) => vec![one.clone()],
        Some(Json::Array(items)) => items.iter().map(Json::to_text).collect(),
        _ => Vec::new(),
    }
}

/// The shared `name`, else the opentide rule `name` (`derive_title`).
pub fn derive_title(rule: &Rule, block: &GraylogConfig) -> String {
    set(Some(&block.name)).unwrap_or(&rule.name).to_owned()
}

/// The rule description, whitespace collapsed; before 7.2, an `ATT&CK:`
/// paragraph after it, and always last the marker paragraph
/// `opentide: <lowercase uuid>`: Graylog drops tags before 7.2, so the
/// description is the field a lookup by marker reads there
/// (`derive_description`, graylog-1.0 "Pull-request staging").
pub fn derive_description(rule: &Rule, ids: &[String], version: Version) -> String {
    let mut text = rule
        .description()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    if version < V7_2 && !ids.is_empty() {
        text.push_str("\n\nATT&CK: ");
        text.push_str(&ids.join(", "));
    }
    if version < V7_2 {
        text.push_str("\n\n");
        text.push_str(&crate::marker::description_line(&rule.uuid.to_lowercase()));
    }
    text
}

/// The block `priority`, else `response.alert_severity`, else none
/// (`priority_label`).
pub fn priority_label(rule: &Rule, block: &GraylogConfig) -> Option<String> {
    if let Some(priority) = set(block.priority.as_ref()) {
        return Some(priority.to_owned());
    }
    let severity = rule.response()?.get("alert_severity")?;
    match severity {
        Json::Null => None,
        Json::Str(text) => Some(text.clone()),
        other => Some(other.to_compact()),
    }
}

/// Graylog's priority for `label`; `Informational` is 1 before 7.1
/// (`derive_priority`).
pub fn derive_priority(label: Option<&str>, version: Version) -> i64 {
    let wanted = label.unwrap_or_default().trim().to_lowercase();
    let value = PRIORITIES
        .iter()
        .zip(0_i64..)
        .find(|(name, _)| name.to_lowercase() == wanted)
        .map_or(DEFAULT_PRIORITY, |(_, value)| value);
    if value == 0 && version < INFORMATIONAL_SINCE {
        1
    } else {
        value
    }
}

/// The most tags a definition takes.
#[verus_verify]
pub const MAX_TAGS: usize = 64;
/// The longest tag.
#[verus_verify]
pub const MAX_TAG_LENGTH: usize = 128;

/// The lower-case mapping of `c`, a character outside ASCII: the standard
/// library's, which yields one character or more (the trusted step of the
/// tag proofs, `docs/internal/proofs.md`).
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == lowercase_of(c), r@.len() >= 1)]
fn lowercase(c: char) -> Vec<char> {
    c.to_lowercase().collect()
}

/// `text` lower-cased, as one list of characters.
#[verus_spec(out => ensures out@ == lowered(text@), out@.len() >= text@.len())]
fn lower(text: &str) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    proof_decl! { let ghost mut read: Seq<char> = Seq::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            read == iter.history(),
            out@ == lowered(read),
            out@.len() >= read.len(),
    ))]
    for c in text.chars() {
        proof_decl! { let ghost before = read; }
        proof! {
            assert(before.push(c).drop_last() =~= before);
            assert(before.push(c).last() == c);
            read = before.push(c);
        }
        if c.is_ascii() {
            out.push(c.to_ascii_lowercase());
        } else {
            let more = lowercase(c);
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    0 <= k <= more@.len(),
                    more@ == lowercase_of(c),
                    out@ == lowered(before) + more@.take(k as int),
                decreases more.len() - k,
            ))]
            while k < more.len() {
                out.push(more[k]);
                proof! {
                    assert(more@.take(k as int + 1) =~= more@.take(k as int).push(more@[k as int]));
                    assert(lowered(before) + more@.take(k as int + 1) =~= (lowered(before)
                        + more@.take(k as int)).push(more@[k as int]));
                }
                k += 1;
            }
            proof! {
                assert(more@.take(more@.len() as int) =~= more@);
            }
        }
    }
    proof! {
        assert(read =~= text@);
    }
    out
}

/// `chars` with each character outside the tag set as `-`, the first
/// [`MAX_TAG_LENGTH`] of them.
#[verus_spec(r =>
    ensures
        r@ == capped(chars@.map_values(|c: char| tag_char(c))),
        r@.len() <= MAX_TAG_LENGTH,
        chars@.len() > 0 ==> r@.len() > 0,
        forall|i: int| 0 <= i < r@.len() ==> in_tag_set(#[trigger] r@[i]),
)]
fn tag_text(chars: &[char]) -> String {
    let mut out = String::new();
    let mut n: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= chars@.len(),
            out@ == capped(chars@.take(i as int).map_values(|c: char| tag_char(c))),
            n == out@.len(),
            i > 0 ==> n > 0,
            forall|j: int| 0 <= j < out@.len() ==> in_tag_set(#[trigger] out@[j]),
        decreases chars.len() - i,
    ))]
    while i < chars.len() {
        let c = chars[i];
        let m = if c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_' || c == '.' || c == '-'
        {
            c
        } else {
            '-'
        };
        proof! {
            let mapped = chars@.take(i as int).map_values(|c: char| tag_char(c));
            assert(chars@.take(i as int + 1).map_values(|c: char| tag_char(c)) =~= mapped.push(m));
            lemma_capped_push(mapped, m);
        }
        if n < MAX_TAG_LENGTH {
            out.push(m);
            n += 1;
        }
        i += 1;
    }
    proof! {
        assert(chars@.take(chars@.len() as int) =~= chars@);
    }
    out
}

/// Lower-cased, any character outside `[a-z0-9_.-]` as `-`, cut at 128
/// characters (`normalise_tag`): `tag_norm` of the text, so every tag holds
/// the characters of the set only, at most [`MAX_TAG_LENGTH`] of them, and
/// some when the text holds any.
#[verus_spec(r =>
    ensures
        r@ == tag_norm(tag@),
        r@.len() <= MAX_TAG_LENGTH,
        tag@.len() > 0 ==> r@.len() > 0,
        forall|i: int| 0 <= i < r@.len() ==> in_tag_set(#[trigger] r@[i]),
)]
pub fn normalise_tag(tag: &str) -> String {
    let chars = lower(tag);
    tag_text(&chars)
}

/// Whether `tags` holds `tag`.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < tags@.len() && (#[trigger] tags@[i])@ == tag@,
)]
fn holds(tags: &[String], tag: &String) -> bool {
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

/// `tag` added to `tags` when it is a tag, is not listed and there is room:
/// what a tag of the tenant, or an identity tag, gets.
#[expect(clippy::needless_else, reason = "the `else` arm carries a proof")]
#[verus_spec(
    requires
        tags_ok(old(tags)@),
        tag@.len() <= MAX_TAG_LENGTH,
        forall|i: int| 0 <= i < tag@.len() ==> in_tag_set(#[trigger] tag@[i]),
    ensures
        tags_ok(final(tags)@),
        final(tags)@.len() == old(tags)@.len() || final(tags)@.len() == old(tags)@.len() + 1,
        forall|x: Seq<char>|
            lists(final(tags)@, x) == (lists(old(tags)@, x) || (x == tag@ && tag@.len() > 0
                && old(tags)@.len() < MAX_TAGS)),
        tag@.len() > 0 && old(tags)@.len() < MAX_TAGS ==> lists(final(tags)@, tag@),
        old(tags)@.len() <= MAX_TAGS ==> final(tags)@.len() <= MAX_TAGS,
        final(tags)@.len() == old(tags)@.len() + 1 ==> !lists(old(tags)@, tag@),
        final(tags)@ == old(tags)@ || final(tags)@ == old(tags)@.push(tag),
        texts(final(tags)@) == keep(texts(old(tags)@), tag@),
)]
fn add_tag(tags: &mut Vec<String>, tag: String) {
    let room = tags.len() < MAX_TAGS;
    let nonempty = !tag.is_empty();
    let listed = holds(tags, &tag);
    proof_decl! { let ghost before = tags@; }
    proof! {
        assert(texts(before).contains(tag@) == listed) by {
            if listed {
                let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i])@ == tag@;
                assert(texts(before)[i] == tag@);
            }
        }
    }
    if room && nonempty && !listed {
        proof! {
            assert(tag_ok(tag@));
            lemma_push_ok(tags@, tag);
            assert forall|x: Seq<char>| #[trigger] lists(tags@.push(tag), x) == (lists(tags@, x) || (
            x == tag@ && tag@.len() > 0 && tags@.len() < MAX_TAGS)) by {
                lemma_lists_push(tags@, tag, x);
            }
            lemma_lists_push(tags@, tag, tag@);
        }
        tags.push(tag);
        proof! {
            assert(texts(tags@) =~= texts(before).push(tag@));
        }
    } else {
        proof! {
            assert forall|x: Seq<char>| lists(tags@, x) == (lists(tags@, x) || (x == tag@ && tag@.len()
                > 0 && tags@.len() < MAX_TAGS)) by {
                if x == tag@ && tag@.len() > 0 && tags@.len() < MAX_TAGS {
                    assert(listed);
                    assert(lists(tags@, tag@));
                }
            }
        }
    }
}

/// Each of `more` added to `tags` as it is written, in order, as [`add_tag`]
/// adds one.
#[verus_spec(
    requires
        tags_ok(old(tags)@),
        1 <= old(tags)@.len() <= MAX_TAGS,
    ensures
        tags_ok(final(tags)@),
        1 <= final(tags)@.len() <= MAX_TAGS,
        final(tags)@[0] == old(tags)@[0],
        forall|read: Seq<Seq<char>>|
            texts(old(tags)@) == #[trigger] kept(read) ==> texts(final(tags)@) == kept(
                read + normalised(more@),
            ),
)]
fn add_tags(tags: &mut Vec<String>, more: &[String]) {
    proof_decl! { let ghost before = tags@; }
    proof! {
        assert forall|read: Seq<Seq<char>>| texts(before) == #[trigger] kept(read) implies texts(tags@)
            == kept(read + normalised(more@.take(0))) by {
            assert(read + normalised(more@.take(0)) =~= read);
        }
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= more@.len(),
            tags_ok(tags@),
            1 <= tags@.len() <= MAX_TAGS,
            before.len() >= 1,
            tags@[0] == before[0],
            forall|read: Seq<Seq<char>>|
                texts(before) == #[trigger] kept(read) ==> texts(tags@) == kept(
                    read + normalised(more@.take(k as int)),
                ),
        decreases more.len() - k,
    ))]
    while k < more.len() {
        let tag = normalise_tag(&more[k]);
        proof_decl! { let ghost was = texts(tags@); }
        proof_decl! { let ghost text = tag@; }
        add_tag(tags, tag);
        proof! {
            assert forall|read: Seq<Seq<char>>| texts(before) == #[trigger] kept(read) implies texts(
                tags@,
            ) == kept(read + normalised(more@.take(k as int + 1))) by {
                let there = read + normalised(more@.take(k as int));
                assert(was == kept(there));
                lemma_kept_push(there, text);
                assert(there.push(text) =~= read + normalised(more@.take(k as int + 1)));
            }
        }
        k += 1;
    }
    proof! {
        assert(more@.take(k as int) =~= more@);
    }
}

/// `opentide.<uuid>`, block tags, `opentide`, tenant tags; normalised,
/// unique, at most 64 (`derive_tags`, graylog-1.0 "Tags"). The marker, the
/// tag the lookup by marker finds the definition by, comes first, so the cut
/// at [`MAX_TAGS`] can never drop it (#2596) and a block's own `opentide` or
/// `opentide.<other-uuid>` tag never stands where the connector reads this
/// rule's (#2655). Whatever the block and the tenant list: the list is at
/// most [`MAX_TAGS`] long, holds no tag twice, each tag is
/// `[a-z0-9_.-]{1,128}`, and it starts with `opentide.<uuid>` (as
/// `normalise_tag` writes it). The bare `opentide` follows the block's tags
/// when there is room, and is not promised: a block that lists 64 tags leaves
/// no room for it.
///
/// Nothing else is dropped and nothing else is there: the list is `kept` of
/// the marker, the block's tags, `opentide` and the tenant's (`asked`), in
/// that order; one of them that is not listed is empty, or the list is full.
#[verus_spec(tags =>
    ensures
        texts(tags@) == kept(asked(uuid@, block_tags@, tenant_tags@)),
        forall|i: int|
            0 <= i < asked(uuid@, block_tags@, tenant_tags@).len() ==> {
                let tag = #[trigger] asked(uuid@, block_tags@, tenant_tags@)[i];
                tag.len() == 0 || lists(tags@, tag) || tags@.len() == MAX_TAGS
            },
        tags@.len() <= MAX_TAGS,
        tags_ok(tags@),
        tags@.len() >= 1,
        tags@[0]@ == tag_norm("opentide."@ + uuid@),
        lists(tags@, tag_norm("opentide."@ + uuid@)),
)]
pub fn tags_kernel(uuid: &str, block_tags: &[String], tenant_tags: &[String]) -> Vec<String> {
    let mut dotted = "opentide.".to_owned();
    dotted.push_str(uuid);
    let marker = normalise_tag(&dotted);
    let bare = normalise_tag("opentide");
    proof! {
        reveal_strlit("opentide");
        reveal_strlit("opentide.");
        assert(dotted@ == "opentide."@ + uuid@);
        assert(tag_ok(marker@));
    }
    let mut tags: Vec<String> = Vec::new();
    proof_decl! { let ghost none = Seq::<Seq<char>>::empty(); }
    proof_decl! { let ghost first = none.push(marker@); }
    proof! {
        assert(texts(tags@) =~= kept(none));
        lemma_kept_push(none, marker@);
    }
    add_tag(&mut tags, marker);
    add_tags(&mut tags, block_tags);
    proof_decl! { let ghost block = first + normalised(block_tags@); }
    proof! {
        assert(texts(tags@) == kept(block));
        lemma_kept_push(block, bare@);
    }
    add_tag(&mut tags, bare);
    add_tags(&mut tags, tenant_tags);
    proof! {
        let all = asked(uuid@, block_tags@, tenant_tags@);
        assert(block.push(bare@) + normalised(tenant_tags@) =~= all);
        assert(tags@[0]@ == tag_norm("opentide."@ + uuid@));
        lemma_all_there(tags@, all);
    }
    tags
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `a` is an older release than `b`: the major versions, then the minor
/// ones, then the patch levels, each as a number.
pub open spec fn older(a: Version, b: Version) -> bool {
    a.0 < b.0 || (a.0 == b.0 && (a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)))
}

/// How `a` and `b` order: by release.
pub open spec fn order(a: Version, b: Version) -> Ordering {
    if older(a, b) {
        Ordering::Less
    } else if a == b {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

// The order's specification: erased with the ghost code from a normal build.
#[cfg(verus_keep_ghost)]
impl PartialOrdSpecImpl for Version {
    open spec fn obeys_partial_cmp_spec() -> bool {
        true
    }

    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(order(*self, *other))
    }
}

#[cfg(verus_keep_ghost)]
impl OrdSpecImpl for Version {
    open spec fn obeys_cmp_spec() -> bool {
        true
    }

    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        order(*self, *other)
    }
}

/// The release `field` comes with, looking from entry `from` of
/// [`FIELDS_SINCE`] on: the first entry that names it.
pub open spec fn since_from(field: Seq<char>, from: int) -> Option<Version>
    decreases 3 - from,
{
    if from < 0 || from >= 3 {
        None
    } else if FIELDS_SINCE[from].0@ == field {
        Some(FIELDS_SINCE[from].1)
    } else {
        since_from(field, from + 1)
    }
}

/// Whether a server of `version` takes `field`: from its release on, and
/// always for a field the table does not name.
pub open spec fn takes_spec(version: Version, field: Seq<char>) -> bool {
    match since_from(field, 0) {
        Some(since) => !older(version, since),
        None => true,
    }
}

/// A newer server takes whatever an older one does: `takes` is monotone in
/// the version, for every field.
pub proof fn lemma_takes_monotone(older_version: Version, newer: Version, field: Seq<char>)
    requires
        !older(newer, older_version),
        takes_spec(older_version, field),
    ensures
        takes_spec(newer, field),
{
}

/// Digits read as far as `k`, a prefix of all of them, are at most their
/// number.
proof fn lemma_prefix_at_most(digits: Seq<u8>, k: int)
    requires
        0 <= k <= digits.len(),
    ensures
        decimal(digits.take(k)) <= decimal(digits),
    decreases digits.len(),
{
    if k < digits.len() {
        assert(digits.drop_last().take(k) == digits.take(k));
        lemma_prefix_at_most(digits.drop_last(), k);
    } else {
        assert(digits.take(k) == digits);
    }
}

/// The version `text` starts with: `major.minor`, or `major.minor.patch`
/// when a `.` and digits follow; ASCII digits within `u64`, and anything
/// may come after (`6.3.5+eaa4b5d`). `None` for any other start.
pub open spec fn read_version(text: Seq<u8>) -> Option<Version> {
    let a = digits_at(text, 0);
    let b0 = a + 1;
    let b = digits_at(text, b0);
    let c0 = b0 + b + 1;
    let c = digits_at(text, c0);
    if a == 0 || !(a < text.len() && text[a] == 0x2E) || b == 0 {
        None
    } else {
        match (number_at(text, 0, a), number_at(text, b0, b0 + b)) {
            (Some(major), Some(minor)) => {
                if b0 + b < text.len() && text[b0 + b] == 0x2E && c > 0 {
                    match number_at(text, c0, c0 + c) {
                        Some(patch) => Some(Version(major, minor, patch)),
                        None => None,
                    }
                } else {
                    Some(Version(major, minor, 0))
                }
            },
            _ => None,
        }
    }
}

/// The number of ASCII digits in a row from `text[from]`.
pub open spec fn digits_at(text: Seq<u8>, from: int) -> int
    decreases text.len() - from,
{
    if 0 <= from < text.len() && is_digit(text[from]) {
        1 + digits_at(text, from + 1)
    } else {
        0
    }
}

/// The value of `text[start..end]` when it is within `u64`.
pub open spec fn number_at(text: Seq<u8>, start: int, end: int) -> Option<u64> {
    if decimal(text.subrange(start, end)) <= u64::MAX {
        Some(decimal(text.subrange(start, end)) as u64)
    } else {
        None
    }
}

/// A run of digits ending at `end`, from `from`, is `digits_at` long.
proof fn lemma_run(text: Seq<u8>, from: int, end: int)
    requires
        0 <= from <= end <= text.len(),
        forall|j: int| from <= j < end ==> is_digit(#[trigger] text[j]),
        end < text.len() ==> !is_digit(text[end]),
    ensures
        digits_at(text, from) == end - from,
    decreases end - from,
{
    if from < end {
        lemma_run(text, from + 1, end);
    }
}

/// Whether `version` is below the fix of its line: a fixed release exists
/// on its `major.minor` and is newer.
pub open spec fn vulnerable(version: Version) -> bool {
    exists|i: int|
        0 <= i < 3 && (#[trigger] FIXED_VERSIONS[i]).0 == version.0 && FIXED_VERSIONS[i].1
            == version.1 && older(version, FIXED_VERSIONS[i])
}

/// What `char::to_lowercase` yields for a character outside ASCII: one
/// character or more. Only the exec adapter `lowercase` says anything
/// about it.
pub uninterp spec fn lowercase_of(c: char) -> Seq<char>;

/// A character a tag holds: `[a-z0-9_.-]`.
pub open spec fn in_tag_set(c: char) -> bool {
    ('a' <= c <= 'z') || ('0' <= c <= '9') || c == '_' || c == '.' || c == '-'
}

/// What a tag holds in place of `c`: itself in the set, else `-`.
pub open spec fn tag_char(c: char) -> char {
    if in_tag_set(c) {
        c
    } else {
        '-'
    }
}

/// The lower-case mapping of `c`.
pub open spec fn lower_chars(c: char) -> Seq<char> {
    if c <= '\u{7F}' {
        seq![to_ascii_lowercase(c)]
    } else {
        lowercase_of(c)
    }
}

/// `text` lower-cased, character by character.
pub open spec fn lowered(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        lowered(text.drop_last()) + lower_chars(text.last())
    }
}

/// `text`, cut at [`MAX_TAG_LENGTH`] characters when longer.
pub open spec fn capped(text: Seq<char>) -> Seq<char> {
    if text.len() <= MAX_TAG_LENGTH {
        text
    } else {
        text.take(MAX_TAG_LENGTH as int)
    }
}

/// The tag `text` is written as: lower-cased, any character outside the set
/// as `-`, cut at [`MAX_TAG_LENGTH`] characters.
pub open spec fn tag_norm(text: Seq<char>) -> Seq<char> {
    capped(lowered(text).map_values(|c: char| tag_char(c)))
}

/// A tag a definition holds: `[a-z0-9_.-]{1,128}`.
pub open spec fn tag_ok(tag: Seq<char>) -> bool {
    &&& 1 <= tag.len() <= MAX_TAG_LENGTH
    &&& forall|i: int| 0 <= i < tag.len() ==> in_tag_set(#[trigger] tag[i])
}

/// What `capped` does to a list one item longer: the item joins while there
/// is room.
proof fn lemma_capped_push(mapped: Seq<char>, m: char)
    ensures
        capped(mapped.push(m)) == if mapped.len() < MAX_TAG_LENGTH {
            capped(mapped).push(m)
        } else {
            capped(mapped)
        },
{
    if mapped.len() < MAX_TAG_LENGTH {
        assert(capped(mapped) == mapped);
        assert(capped(mapped.push(m)) == mapped.push(m));
    } else {
        assert(capped(mapped.push(m)) =~= capped(mapped));
    }
}

/// A list of tags with none twice, each a tag a definition takes.
pub open spec fn tags_ok(tags: Seq<String>) -> bool {
    &&& forall|i: int| 0 <= i < tags.len() ==> tag_ok(#[trigger] tags[i]@)
    &&& forall|i: int, j: int|
        0 <= i < j < tags.len() ==> (#[trigger] tags[i])@ != (#[trigger] tags[j])@
}

/// The texts of `tags`, in order.
pub open spec fn texts(tags: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(tags.len(), |i: int| tags[i]@)
}

/// The tags `tags` are written as, in order.
pub open spec fn normalised(tags: Seq<String>) -> Seq<Seq<char>> {
    Seq::new(tags.len(), |i: int| tag_norm(tags[i]@))
}

/// Every tag a definition is to hold, as it is written, in order: the
/// marker, the block's, `opentide`, the tenant's.
pub open spec fn asked(uuid: Seq<char>, block: Seq<String>, tenant: Seq<String>) -> Seq<Seq<char>> {
    seq![tag_norm("opentide."@ + uuid)] + normalised(block) + seq![tag_norm("opentide"@)]
        + normalised(tenant)
}

/// `list` and `tag`, which joins it when it is not empty, not there yet, and
/// there is room.
pub open spec fn keep(list: Seq<Seq<char>>, tag: Seq<char>) -> Seq<Seq<char>> {
    if tag.len() > 0 && !list.contains(tag) && list.len() < MAX_TAGS {
        list.push(tag)
    } else {
        list
    }
}

/// The first [`MAX_TAGS`] of `tags` that are not empty, each once, in order.
pub open spec fn kept(tags: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases tags.len(),
{
    if tags.len() == 0 {
        Seq::empty()
    } else {
        keep(kept(tags.drop_last()), tags.last())
    }
}

/// One tag more is kept, or not, after those before it.
proof fn lemma_kept_push(tags: Seq<Seq<char>>, tag: Seq<char>)
    ensures
        kept(tags.push(tag)) == keep(kept(tags), tag),
{
    assert(tags.push(tag).drop_last() =~= tags);
}

/// Every tag of `read` is among `tags`, the ones kept of it, or is empty, or
/// the list is full.
proof fn lemma_all_there(tags: Seq<String>, read: Seq<Seq<char>>)
    requires
        texts(tags) == kept(read),
    ensures
        forall|j: int|
            0 <= j < read.len() ==> {
                let tag = #[trigger] read[j];
                tag.len() == 0 || lists(tags, tag) || tags.len() == MAX_TAGS
            },
{
    assert(texts(tags).len() == tags.len());
    assert forall|j: int| 0 <= j < read.len() implies {
        let tag = #[trigger] read[j];
        tag.len() == 0 || lists(tags, tag) || tags.len() == MAX_TAGS
    } by {
        lemma_kept_holds(read, j);
        if texts(tags).contains(read[j]) {
            let at = choose|at: int| 0 <= at < texts(tags).len() && texts(tags)[at] == read[j];
            assert(tags[at]@ == read[j]);
        }
    }
}

/// A tag that is not kept is empty, or the list is full.
proof fn lemma_kept_holds(tags: Seq<Seq<char>>, i: int)
    requires
        0 <= i < tags.len(),
    ensures
        kept(tags).len() <= MAX_TAGS,
        tags[i].len() == 0 || kept(tags).contains(tags[i]) || kept(tags).len() == MAX_TAGS,
    decreases tags.len(),
{
    let before = kept(tags.drop_last());
    if tags.len() == 1 {
        assert(before =~= Seq::<Seq<char>>::empty());
    } else {
        lemma_kept_holds(
            tags.drop_last(),
            if i < tags.len() - 1 {
                i
            } else {
                0
            },
        );
    }
    if kept(tags) != before {
        assert(kept(tags) == before.push(tags.last()));
        assert(kept(tags)[before.len() as int] == tags.last());
        if before.contains(tags[i]) {
            let at = choose|at: int| 0 <= at < before.len() && before[at] == tags[i];
            assert(kept(tags)[at] == tags[i]);
        }
    }
}

/// Whether `tags` holds a tag whose text is `text`.
pub open spec fn lists(tags: Seq<String>, text: Seq<char>) -> bool {
    exists|i: int| 0 <= i < tags.len() && (#[trigger] tags[i])@ == text
}

/// A valid tag no list holds, pushed, leaves a valid list.
proof fn lemma_push_ok(tags: Seq<String>, tag: String)
    requires
        tags_ok(tags),
        tag_ok(tag@),
        !lists(tags, tag@),
    ensures
        tags_ok(tags.push(tag)),
{
    let after = tags.push(tag);
    assert forall|i: int| 0 <= i < after.len() implies tag_ok(#[trigger] after[i]@) by {
        if i < tags.len() {
            assert(after[i] == tags[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies (#[trigger] after[i])@ != (
    #[trigger] after[j])@ by {
        if j < tags.len() {
            assert(after[i] == tags[i] && after[j] == tags[j]);
        } else {
            assert(after[i] == tags[i]);
            if after[i]@ == tag@ {
                assert(lists(tags, tag@));
            }
        }
    }
}

/// A tag pushed is held, and holds what was held.
proof fn lemma_lists_push(tags: Seq<String>, tag: String, x: Seq<char>)
    ensures
        lists(tags.push(tag), x) == (lists(tags, x) || x == tag@),
{
    if lists(tags, x) {
        let i = choose|i: int| 0 <= i < tags.len() && (#[trigger] tags[i])@ == x;
        assert(tags.push(tag)[i] == tags[i]);
    }
    if x == tag@ {
        assert(tags.push(tag)[tags.len() as int] == tag);
    }
    if lists(tags.push(tag), x) && !lists(tags, x) {
        let i = choose|i: int|
            0 <= i < tags.push(tag).len() && (#[trigger] tags.push(tag)[i])@ == x;
        if i < tags.len() {
            assert(tags.push(tag)[i] == tags[i]);
        }
    }
}

/// ASCII text lower-cases to as many characters.
proof fn lemma_lowered_ascii_len(text: Seq<char>)
    requires
        forall|i: int| 0 <= i < text.len() ==> text[i] <= '\u{7F}',
    ensures
        lowered(text).len() == text.len(),
    decreases text.len(),
{
    if text.len() > 0 {
        assert forall|i: int| 0 <= i < text.drop_last().len() implies text.drop_last()[i]
            <= '\u{7F}' by {
            assert(text.drop_last()[i] == text[i]);
        }
        lemma_lowered_ascii_len(text.drop_last());
    }
}

/// Lower-casing goes character by character: a text's head lower-cases to
/// the head of the result.
proof fn lemma_lowered_concat(head: Seq<char>, tail: Seq<char>)
    ensures
        lowered(head + tail) == lowered(head) + lowered(tail),
    decreases tail.len(),
{
    if tail.len() == 0 {
        assert(head + tail =~= head);
        assert(lowered(head) + lowered(tail) =~= lowered(head));
    } else {
        assert((head + tail).drop_last() =~= head + tail.drop_last());
        assert((head + tail).last() == tail.last());
        lemma_lowered_concat(head, tail.drop_last());
        assert(lowered(head) + lowered(tail.drop_last()) + lower_chars(tail.last()) =~= lowered(
            head,
        ) + (lowered(tail.drop_last()) + lower_chars(tail.last())));
    }
}

} // verus!

/// `opentide.<uuid>`, block tags, `opentide`, tenant tags; normalised,
/// unique, at most 64 (`derive_tags`): [`tags_kernel`], proved.
pub fn derive_tags(rule: &Rule, block: &GraylogConfig, tenant_tags: &[String]) -> Vec<String> {
    tags_kernel(&rule.uuid, &list(block.tags.as_ref()), tenant_tags)
}

fn template_provider(template: String) -> Json {
    let mut provider = Object::new();
    provider.insert("type".into(), "template-v1".into());
    provider.insert("template".into(), template.into());
    provider.insert("require_values".into(), false.into());
    Json::Object(provider)
}

/// An event field value's provider: a lookup, a template, or
/// a bare field name as `${source.<field>}`.
fn provider(value: &GraylogEventField) -> Json {
    match value {
        GraylogEventField::Lookup(lookup) => {
            let mut provider = Object::new();
            provider.insert("type".into(), "lookup-v1".into());
            provider.insert("table_name".into(), lookup.lookup.table.as_str().into());
            provider.insert("key_field".into(), lookup.lookup.key_field.as_str().into());
            Json::Object(provider)
        }
        GraylogEventField::Template(template) => template_provider(template.template.clone()),
        GraylogEventField::Text(field) if !field.contains("${") => {
            template_provider(format!("${{source.{field}}}"))
        }
        GraylogEventField::Text(template) => template_provider(template.clone()),
    }
}

/// `event_fields` by their value forms; before 7.2, plus
/// `attack_techniques` (`derive_field_spec`).
pub fn derive_field_spec(block: &GraylogConfig, ids: &[String], version: Version) -> Object {
    let mut spec = Object::new();
    if let Some(fields) = &block.event_fields {
        for (name, value) in fields {
            let mut field = Object::new();
            field.insert("data_type".into(), "string".into());
            field.insert("providers".into(), Json::Array(vec![provider(value)]));
            spec.insert(name.clone(), Json::Object(field));
        }
    }
    if version < V7_2 && !ids.is_empty() && !spec.contains_key(ATTACK_FIELD) {
        let mut field = Object::new();
        field.insert("data_type".into(), "string".into());
        field.insert(
            "providers".into(),
            Json::Array(vec![template_provider(ids.join(","))]),
        );
        spec.insert(ATTACK_FIELD.into(), Json::Object(field));
    }
    spec
}

/// Milliseconds in a duration (`duration_ms`), `field`'s (its path under
/// `configurations.graylog`, dotted). A duration longer than
/// [`MAX_DURATION_SECONDS`], which the model refuses too, refuses the rule
/// naming the field: its milliseconds do not fit the payload's integer
/// (#2005).
fn duration_ms(value: &str, allow_zero: bool, field: &str) -> Result<i64, CompileError> {
    let seconds = duration_seconds(value, allow_zero).map_err(|_| {
        CompileError::invalid_rule(format!(
            "Invalid duration format: {}",
            opentide_schema::configuration::repr::quote(value)
        ))
    })?;
    seconds
        .checked_mul(1000)
        .filter(|_| seconds <= MAX_DURATION_SECONDS)
        .and_then(|millis| i64::try_from(millis).ok())
        .ok_or_else(|| {
            let mut path = vec!["configurations", "graylog"];
            path.extend(field.split('.'));
            CompileError::invalid_rule(too_long_detail(
                &format!("configurations.graylog.{field}"),
                value,
            ))
            .at(&path)
        })
}

/// The time range each run searches: `window`, else `every`, else 5 minutes
/// (`window_ms`).
pub fn window_ms(block: &GraylogConfig) -> Result<i64, CompileError> {
    let window = block.schedule.as_ref().and_then(|schedule| {
        set(schedule.window.as_ref())
            .map(|value| (value, "schedule.window"))
            .or_else(|| set(schedule.every.as_ref()).map(|value| (value, "schedule.every")))
    });
    let (value, field) = window.unwrap_or((DEFAULT_EVERY, "schedule.every"));
    duration_ms(value, false, field)
}

/// The block's `streams`, else the tenant's (`stream_aliases`).
pub fn stream_aliases(block: &GraylogConfig, setup: Option<&Json>) -> Vec<String> {
    default_streams(list(block.streams.as_ref()), setup)
}

/// `own`, the aliases a block lists, or, when it lists none, the tenant's
/// `setup.streams`: the one fallback deploy ([`stream_aliases`]) and the
/// backtest's extraction share.
pub fn default_streams(own: Vec<String>, setup: Option<&Json>) -> Vec<String> {
    if !own.is_empty() {
        return own;
    }
    setup_list(setup.and_then(|setup| setup.get("streams")))
}

/// What to do about an unknown alias.
pub const ALIAS_HINT: &str = "add the alias to the tenant's stream_ids or notification_ids table, \
                              or change the block's streams or notifications";

/// Each alias's id in the tenant's `table`, or
/// `graylog_alias_unknown` naming the aliases it lacks.
fn resolve(
    aliases: &[String],
    setup: &Json,
    table: &str,
    kind: &str,
    tenant: Option<&str>,
) -> Result<Vec<String>, CompileError> {
    let known = setup.get(table).and_then(Json::as_object);
    let lookup = |alias: &str| {
        known
            .and_then(|known| known.get(alias))
            .and_then(Json::as_str)
    };
    let missing: Vec<&str> = aliases
        .iter()
        .map(String::as_str)
        .filter(|alias| lookup(alias).is_none())
        .collect();
    if !missing.is_empty() {
        let reason = format!(
            "{kind} alias(es) {} are not in the tenant's {table} table",
            missing.join(", ")
        );
        let reason = match tenant {
            Some(tenant) => format!(
                "tenant {}: {reason}",
                opentide_schema::configuration::repr::quote(tenant)
            ),
            None => reason,
        };
        return Err(CompileError::new(
            CompileCode::GraylogAliasUnknown,
            reason,
            Some(ALIAS_HINT),
        ));
    }
    Ok(aliases
        .iter()
        .filter_map(|alias| lookup(alias).map(str::to_owned))
        .collect())
}

fn strings(values: Vec<String>) -> Json {
    Json::Array(values.into_iter().map(Json::Str).collect())
}

/// The definition's `config`, and the aliases left unresolved without a
/// tenant (`derive_config`).
pub fn derive_config(
    block: &GraylogConfig,
    setup: Option<&Json>,
    tenant: Option<&str>,
) -> Result<(Object, Unresolved), CompileError> {
    let mut unresolved = Vec::new();
    let aliases = stream_aliases(block, setup);
    let streams = match setup {
        None => {
            if !aliases.is_empty() {
                unresolved.push(("streams", aliases));
            }
            Vec::new()
        }
        Some(setup) => resolve(&aliases, setup, "stream_ids", "stream", tenant)?,
    };
    let schedule: Option<&GraylogSchedule> = block.schedule.as_ref();
    let cron = schedule.and_then(|schedule| set(schedule.cron.as_ref()));
    let window = window_ms(block)?;
    let every = match cron {
        Some(_) => window,
        None => duration_ms(
            schedule
                .and_then(|schedule| set(schedule.every.as_ref()))
                .unwrap_or(DEFAULT_EVERY),
            false,
            "schedule.every",
        )?,
    };
    let mut config = Object::new();
    config.insert("type".into(), "aggregation-v1".into());
    config.insert("query".into(), block.query.as_str().into());
    config.insert("query_parameters".into(), Json::Array(Vec::new()));
    config.insert("filters".into(), Json::Array(Vec::new()));
    config.insert("streams".into(), strings(streams));
    config.insert(
        "stream_categories".into(),
        strings(list(block.stream_categories.as_ref())),
    );
    let aggregation = block.aggregation.as_ref();
    match aggregation {
        Some(aggregation) => {
            let (tree, series) = compile_condition(&aggregation.condition).map_err(|error| {
                CompileError::invalid_rule(error.message).at(&[
                    "configurations",
                    PLATFORM,
                    "aggregation",
                    "condition",
                ])
            })?;
            config.insert(
                "group_by".into(),
                strings(list(aggregation.group_by.as_ref())),
            );
            config.insert("series".into(), json(&series));
            let mut conditions = Object::new();
            conditions.insert("expression".into(), json(&tree));
            config.insert("conditions".into(), Json::Object(conditions));
        }
        None => {
            config.insert("group_by".into(), Json::Array(Vec::new()));
            config.insert("series".into(), Json::Array(Vec::new()));
            let mut conditions = Object::new();
            conditions.insert("expression".into(), Json::Null);
            config.insert("conditions".into(), Json::Object(conditions));
        }
    }
    config.insert("search_within_ms".into(), Json::Int(window));
    config.insert("execute_every_ms".into(), Json::Int(every));
    config.insert("use_cron_scheduling".into(), cron.is_some().into());
    if let (Some(cron), Some(schedule)) = (cron, schedule) {
        config.insert("cron_expression".into(), cron.into());
        config.insert(
            "cron_timezone".into(),
            set(schedule.timezone.as_ref())
                .unwrap_or(DEFAULT_TIMEZONE)
                .into(),
        );
    }
    if aggregation.is_none() {
        let limit = block.event_limit.unwrap_or(DEFAULT_EVENT_LIMIT);
        config.insert("event_limit".into(), Json::Int(limit));
    }
    Ok((config, unresolved))
}

/// A serde value as this crate's ordered JSON.
fn json<T: serde::Serialize>(value: &T) -> Json {
    Json::from_serialize(value).unwrap_or(Json::Null)
}

/// The event definition `rule` deploys on a server of `version`
/// (`compile_definition`).
///
/// `setup` is the tenant's `[tenants.setup]`; without one (an offline
/// preview), stream and notification aliases are left out and listed in
/// [`CompiledDefinition::unresolved`]. An alias the tenant does not define is
/// `graylog_alias_unknown`.
pub fn compile_definition(
    cx: &Context<'_>,
    rule: &Rule,
    version: Version,
    setup: Option<&Json>,
    tenant: Option<&str>,
) -> Result<CompiledDefinition, CompileError> {
    let block = &block_of(rule)?;
    let ids = attack_ids(cx, rule);
    let mut warnings: Vec<(&'static str, String)> = Vec::new();
    let mut definition = Object::new();
    let title = leading_fields(
        &mut definition,
        &mut warnings,
        (rule, block, &ids),
        version,
        setup,
    );
    let (mut config, mut unresolved) = derive_config(block, setup, tenant)?;
    // A rule to delete is not sent, so no entry holds it back.
    if !matches!(
        cx.statuses.strategy(&block.status),
        Ok(StatusStrategy::Deletion)
    ) {
        let query = crate::exclusions::compile_block(
            cx,
            rule,
            &block.query,
            PlatformId::Graylog,
            tenant.unwrap_or_default(),
        )
        .map_err(|findings| crate::exclusions::refused(DISPLAY, PLATFORM, &findings))?;
        config.insert("query".into(), query.into());
    }
    definition.insert("config".into(), Json::Object(config));
    definition.insert(
        "field_spec".into(),
        Json::Object(derive_field_spec(block, &ids, version)),
    );
    definition.insert("key_spec".into(), strings(list(block.event_key.as_ref())));
    let grace_period_ms = match set(block.grace_period.as_ref()) {
        Some(grace) => duration_ms(grace, true, "grace_period")?,
        None => 0,
    };
    let backlog = block.backlog.unwrap_or(0);
    let mut settings = Object::new();
    settings.insert("grace_period_ms".into(), Json::Int(grace_period_ms));
    settings.insert("backlog_size".into(), Json::Int(backlog));
    definition.insert("notification_settings".into(), Json::Object(settings));
    let notification_ids = notification_ids(block, setup, tenant, &mut unresolved)?;
    definition.insert(
        "notifications".into(),
        Json::Array(
            notification_ids
                .into_iter()
                .map(|id| {
                    let mut entry = Object::new();
                    entry.insert("notification_id".into(), id.into());
                    Json::Object(entry)
                })
                .collect(),
        ),
    );
    Ok(CompiledDefinition {
        uuid: rule.uuid.clone(),
        title,
        version,
        definition,
        warnings,
        unresolved,
    })
}

/// The definition's keys up to its `config`, in the order it is written:
/// the scope, title, description, priority, alert, remediation, summary and
/// tags. Returns the title.
fn leading_fields(
    definition: &mut Object,
    warnings: &mut Vec<(&'static str, String)>,
    (rule, block, ids): (&Rule, &GraylogConfig, &[String]),
    version: Version,
    setup: Option<&Json>,
) -> String {
    let label = priority_label(rule, block);
    let priority = derive_priority(label.as_deref(), version);
    if label
        .as_deref()
        .is_some_and(|label| label.trim().to_lowercase() == "informational")
        && priority != 0
    {
        warnings.push((
            "graylog_priority_collapsed",
            format!("Graylog {version} has no Informational priority: sent as Low (1)"),
        ));
    }
    let title = derive_title(rule, block);
    definition.insert("_scope".into(), "DEFAULT".into());
    definition.insert("title".into(), title.clone().into());
    definition.insert(
        "description".into(),
        derive_description(rule, ids, version).into(),
    );
    definition.insert("priority".into(), Json::Int(priority));
    definition.insert("alert".into(), Json::Bool(block.alert));
    if let Some(remediation) = set(block.remediation.as_ref()) {
        definition.insert("remediation_steps".into(), remediation.into());
    }
    if let Some(summary) = set(block.summary.as_ref()) {
        if takes(version, "event_summary_template") {
            definition.insert("event_summary_template".into(), summary.into());
        } else {
            warnings.push((
                "graylog_field_unsupported_version",
                format!(
                    "summary is left out: Graylog {version} has no event summary template \
                     (7.1 and later)"
                ),
            ));
        }
    }
    if takes(version, "tags") {
        let tenant_tags = setup_list(setup.and_then(|setup| setup.get("tags")));
        definition.insert(
            "tags".into(),
            strings(derive_tags(rule, block, &tenant_tags)),
        );
        definition.insert("tactics_techniques".into(), strings(ids.to_vec()));
    } else if filled(block.tags.as_ref()) {
        warnings.push((
            "graylog_field_unsupported_version",
            format!("tags are left out: Graylog {version} has no definition tags (7.2 and later)"),
        ));
    }
    title
}

/// The ids of the notifications the block names; without a `setup`, the
/// aliases are listed in `unresolved`.
fn notification_ids(
    block: &GraylogConfig,
    setup: Option<&Json>,
    tenant: Option<&str>,
    unresolved: &mut Unresolved,
) -> Result<Vec<String>, CompileError> {
    let notifications = list(block.notifications.as_ref());
    match setup {
        None => {
            if !notifications.is_empty() {
                unresolved.push(("notifications", notifications));
            }
            Ok(Vec::new())
        }
        Some(setup) => resolve(
            &notifications,
            setup,
            "notification_ids",
            "notification",
            tenant,
        ),
    }
}

// --- requests -------------------------------------------------------------------

/// 6.3: the definition with `share_request` beside it; 7.x: `{entity,
/// share_request}` (`create_body`).
pub fn create_body(compiled: &CompiledDefinition) -> Json {
    let mut body = if compiled.version < V7_0 {
        compiled.definition.clone()
    } else {
        let mut body = Object::new();
        body.insert("entity".into(), Json::Object(compiled.definition.clone()));
        body
    };
    body.insert("share_request".into(), Json::Null);
    Json::Object(body)
}

/// The bare definition with its `id`, on every version (`update_body`).
pub fn update_body(compiled: &CompiledDefinition, definition_id: &str) -> Json {
    let mut body = compiled.definition.clone();
    body.insert("id".into(), definition_id.into());
    Json::Object(body)
}

/// `POST` here creates a definition, scheduled.
pub fn create_path() -> String {
    format!("{DEFINITIONS_PATH}?schedule=true")
}

/// `PUT` here updates a definition, scheduled or not.
pub fn update_path(definition_id: &str, enabled: bool) -> String {
    format!("{DEFINITIONS_PATH}/{definition_id}?schedule={enabled}")
}

/// `DELETE` here deletes a definition.
pub fn delete_path(definition_id: &str) -> String {
    format!("{DEFINITIONS_PATH}/{definition_id}")
}

/// The `POST /api/search/validate` body for the definition's query, streams
/// and window (`validate_body`).
pub fn validate_body(compiled: &CompiledDefinition) -> Json {
    let config = compiled.config();
    let field = |key: &str| {
        config
            .and_then(|config| config.get(key))
            .cloned()
            .unwrap_or(Json::Null)
    };
    let window = match field("search_within_ms") {
        Json::Int(ms) => ms / 1000,
        _ => 0,
    };
    let mut timerange = Object::new();
    timerange.insert("type".into(), "relative".into());
    timerange.insert("range".into(), Json::Int(window));
    let mut body = Object::new();
    body.insert("query".into(), field("query"));
    body.insert("streams".into(), field("streams"));
    body.insert("stream_categories".into(), field("stream_categories"));
    body.insert("timerange".into(), Json::Object(timerange));
    Json::Object(body)
}

/// A request as the specification's goldens write it: `{method, path, body}`
/// (`api_request`).
pub fn api_request(method: &str, path: &str, body: Option<Json>) -> Json {
    let mut request = Object::new();
    request.insert("method".into(), method.into());
    request.insert("path".into(), path.into());
    request.insert("body".into(), body.unwrap_or(Json::Null));
    Json::Object(request)
}

/// The `POST` that creates the definition, scheduled (`create_request`).
pub fn create_request(compiled: &CompiledDefinition) -> Json {
    api_request("POST", &create_path(), Some(create_body(compiled)))
}

/// The update request, scheduled or not (`update_request`).
pub fn update_request(compiled: &CompiledDefinition, definition_id: &str, enabled: bool) -> Json {
    api_request(
        "PUT",
        &update_path(definition_id, enabled),
        Some(update_body(compiled, definition_id)),
    )
}

/// The setup of a tenant (`tenant.setup`), when it has one.
pub fn tenant_setup(tenant: &Tenant) -> Option<&Json> {
    Some(&tenant.setup).filter(|setup| !setup.is_null())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_fields_a_version_does_not_take() {
        let mut definition = Object::new();
        definition.insert("title".into(), "t".into());
        definition.insert("priority".into(), Json::Int(0));
        definition.insert("event_summary_template".into(), "s".into());
        definition.insert("tags".into(), Json::Array(vec!["a".into()]));
        definition.insert("tactics_techniques".into(), Json::Array(Vec::new()));
        assert_eq!(
            unsupported_fields(&definition, Version(6, 3, 12)),
            [
                "event_summary_template",
                "tags",
                "priority 0 (Informational)"
            ]
        );
        assert_eq!(unsupported_fields(&definition, Version(7, 1, 0)), ["tags"]);
        assert!(unsupported_fields(&definition, Version(7, 2, 0)).is_empty());
        assert!(takes(Version(6, 3, 0), "title"));
    }

    #[test]
    fn versions() {
        assert_eq!(parse_version("6.3.5+eaa4b5d"), Some(Version(6, 3, 5)));
        assert_eq!(parse_version(" 7.2"), Some(Version(7, 2, 0)));
        assert_eq!(parse_version("7.1.0-rc.1"), Some(Version(7, 1, 0)));
        assert_eq!(parse_version("7.2.x"), Some(Version(7, 2, 0)));
        assert_eq!(parse_version("7"), None);
        assert_eq!(parse_version("v7.2"), None);
        assert_eq!(parse_version(""), None);
        // #1946: a multi-byte character ends a part, never splits it.
        assert_eq!(parse_version("é7.2"), None);
        assert_eq!(parse_version("7.é"), None);
        assert_eq!(parse_version("7😀.2"), None);
        assert_eq!(parse_version("7.2.😀"), Some(Version(7, 2, 0)));
        assert_eq!(parse_version("7.2.3é"), Some(Version(7, 2, 3)));
        assert_eq!(Version(7, 2, 0).to_string(), "7.2.0");
    }

    #[test]
    fn vulnerable_versions() {
        assert!(is_vulnerable(Version(6, 3, 11)));
        assert!(!is_vulnerable(Version(6, 3, 12)));
        assert!(is_vulnerable(Version(7, 0, 15)));
        assert!(is_vulnerable(Version(7, 1, 0)));
        assert!(!is_vulnerable(Version(7, 1, 12)));
        assert!(!is_vulnerable(Version(7, 2, 0)));
        assert!(!is_vulnerable(Version(6, 2, 0)));
    }

    #[test]
    fn priorities() {
        assert_eq!(derive_priority(Some("High"), PREVIEW_VERSION), 3);
        assert_eq!(derive_priority(Some(" critical "), PREVIEW_VERSION), 4);
        assert_eq!(derive_priority(Some("Informational"), PREVIEW_VERSION), 0);
        assert_eq!(derive_priority(Some("Informational"), Version(7, 0, 9)), 1);
        assert_eq!(derive_priority(Some("Urgent"), PREVIEW_VERSION), 2);
        assert_eq!(derive_priority(None, PREVIEW_VERSION), 2);
    }

    #[test]
    fn tags() {
        assert_eq!(normalise_tag("Initial Access"), "initial-access");
        assert_eq!(normalise_tag("é.x_Y-1"), "-.x_y-1");
        assert_eq!(normalise_tag(&"a".repeat(200)).len(), MAX_TAG_LENGTH);
    }

    /// The formula `normalise_tag` replaced: whole-string `to_lowercase`.
    fn old_normalise_tag(tag: &str) -> String {
        tag.to_lowercase()
            .chars()
            .map(|ch| {
                if ch.is_ascii_lowercase() || ch.is_ascii_digit() || matches!(ch, '_' | '.' | '-') {
                    ch
                } else {
                    '-'
                }
            })
            .take(MAX_TAG_LENGTH)
            .collect()
    }

    #[test]
    fn a_tag_is_what_whole_string_lowercasing_gave() {
        for text in [
            "",
            "Initial Access",
            "ΑΣ",
            "ΑΣ x",
            "İstanbul",
            "\u{212A}elvin",
            "ǅ",
            "ß",
            "😀a",
        ] {
            assert_eq!(normalise_tag(text), old_normalise_tag(text), "{text:?}");
        }
        for code in 0..0x3000_u32 {
            if let Some(ch) = char::from_u32(code) {
                let text = format!("a{ch}b");
                assert_eq!(normalise_tag(&text), old_normalise_tag(&text), "{code:#x}");
            }
        }
        let long = "É".repeat(300);
        assert_eq!(normalise_tag(&long), old_normalise_tag(&long));
    }

    #[test]
    fn the_fixed_releases_are_one_per_line() {
        for (index, fixed) in FIXED_VERSIONS.iter().enumerate() {
            for other in &FIXED_VERSIONS[index + 1..] {
                assert_ne!((fixed.0, fixed.1), (other.0, other.1));
            }
        }
    }

    #[test]
    fn a_version_text_with_a_huge_number_is_none() {
        assert_eq!(parse_version("7.2.99999999999999999999"), None);
        assert_eq!(parse_version("99999999999999999999.1"), None);
        assert_eq!(
            parse_version("18446744073709551615.0.0"),
            Some(Version(u64::MAX, 0, 0))
        );
    }

    #[test]
    fn paths() {
        assert_eq!(create_path(), "/api/events/definitions?schedule=true");
        assert_eq!(
            update_path("abc", false),
            "/api/events/definitions/abc?schedule=false"
        );
        assert_eq!(delete_path("abc"), "/api/events/definitions/abc");
    }
}
