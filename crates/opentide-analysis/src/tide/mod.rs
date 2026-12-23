//! Tide YAML objects: schema/vocab diagnostics, UUID graph, query injection.
//!
//! The Rust models (`opentide-schema`) are the authority for Tide objects:
//! `opentide validate` (`opentide-workspace`) reports their findings, and the
//! LSP publishes the same `{code, field_path, severity}` with real source
//! ranges. opentide LSP owns Tide diagnostics — disable yamlls on `objects/**`.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

mod bitdefender;
mod elastic;
pub mod engines;
mod falco;
mod field_tokens;
mod flow;
mod folded;
mod google_secops;
mod harfanglab_sigma;
mod injection;
mod intel;
mod microsoft_defender;
mod microsoft_defender_nrt;
mod outline;
mod parts;
mod placeholder;
mod refs;
mod repair;
mod signals;
mod span_map;
pub mod splunk_macros;
mod sysdig;
pub mod sysdig_policies;
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "build.rs includes this file and calls `parse_vocab`; the crate itself reads the pre-parsed blob (its tests parse a file too)"
    )
)]
mod vocab_model;
mod vocabs;
mod yaml;
mod yaml_path;
mod yaml_scalar;
mod yaml_write;
mod yara;

use opentide_core::tree::{Node, NodeRef, Value};
use opentide_core::{ByteSpan, Diagnostic, LanguageId, Range, span_to_range};
use opentide_highlight::{
    HighlightSpec, HighlightToken, Profile, Setting, TideField, highlight_markdown_line,
    tide_field_at, tokens_from_spans,
};
use opentide_schema::platforms::PlatformId;
use regex::Regex;
use std::collections::BTreeMap;
use std::sync::Arc;
use yaml::YamlNode;

pub use elastic::{ElasticTenant, duration_millis, elastic_query_language, elastic_tenants};
pub use falco::{falco_context, with_falco_definitions, with_sysdig_tenants};
pub use field_tokens::{FieldSyntax, platform_field_syntax};
pub use injection::hunt_query_language;
pub use intel::{
    TideInlay, completions_tide, completions_tide_scoped, field_markdown, hover_tide,
    hover_tide_scoped, inlay_hints, resolve_completion, vocab_markdown, vocab_value,
};
pub use outline::{
    LinkTarget, OutlineKind, OutlineNode, ReferenceLens, TideLink, attack_url, document_links,
    outline, reference_lens,
};
pub use parts::InjectionPart;
pub use placeholder::is_placeholder_query;
pub use refs::{ObjectRef, ReferenceFields, is_whole_reference, object_refs};
pub use repair::repairs;
pub use signals::{
    Claim as SignalClaim, SignalDef, SignalLibrary, SignalRefKind, SignalScope, signal_markdown,
};
pub use splunk_macros::with_splunk_macros;
pub use vocabs::{Vocab, VocabKey, bundled_vocabs, vocab_for_field};
pub use yaml_path::{
    YamlCursor, document_schema_id, key_span, key_span_in, uuid_span, yaml_cursor,
};

fn rule_template() -> &'static str {
    opentide_dataset::text!("data/catalogs/tide/templates/rule.1.0.template.yaml")
}
fn objective_template() -> &'static str {
    opentide_dataset::text!("data/catalogs/tide/templates/objective.1.0.template.yaml")
}
fn threat_template() -> &'static str {
    opentide_dataset::text!("data/catalogs/tide/templates/threat.1.0.template.yaml")
}

/// Map a `configurations` field path to an injected query language.
/// CrowdStrike Next-Gen SIEM correlation rules are CQL. Elastic is not a
/// path: its language comes from the block's `type` and `language`
/// ([`elastic_query_language`]). A hunt's query
/// (`response.procedure.searches.<n>.query`) takes the language its `system`
/// names ([`hunt_query_language`]). A key that is no built-in platform (a
/// plugin's block) holds no injected query.
pub fn language_for_field_path(path: &[&str]) -> Option<LanguageId> {
    let ["configurations", platform, field @ ..] = path else {
        return None;
    };
    platform_field_language(PlatformId::parse(platform)?, field)
}

/// The language of the field at `field` (a path inside the platform's block,
/// list items by index) of a `platform` block, when the path alone says it.
/// Every built-in platform answers, so a new one cannot be left out. The
/// queries whose language depends on more than the path are not here:
/// Elastic's (`type` and `language`, [`elastic_query_language`]), Sysdig's
/// `output` and macro conditions, HarfangLab's decomposed YARA rule
/// (the `yara` module) and its Sigma block (the `harfanglab_sigma` module, assembled
/// into the document deploy sends), and a hunt's of the platforms whose block has no `query`
/// ([`hunt_query_language`]: SentinelOne's are S1QL, as its rule bodies are).
pub fn platform_field_language(platform: PlatformId, field: &[&str]) -> Option<LanguageId> {
    match platform {
        PlatformId::Sentinel | PlatformId::MicrosoftDefender => {
            matches!(field, ["query"]).then_some(LanguageId::Kql)
        }
        PlatformId::Splunk => matches!(field, ["query" | "search"]).then_some(LanguageId::Spl),
        // Lucene in each platform's dialect: the injection's platform
        // selects it (graylog-1.0, "Query dialect").
        PlatformId::CarbonBlackCloud | PlatformId::Graylog => {
            matches!(field, ["query"]).then_some(LanguageId::Lucene)
        }
        PlatformId::Sysdig => matches!(field, ["condition"]).then_some(LanguageId::Falco),
        PlatformId::Crowdstrike => matches!(field, ["query"]).then_some(LanguageId::Cql),
        // A YaraSignature (yara-1.0). HarfangLab's decomposed fragments are
        // one rule assembled from several fields ([`yara`]).
        PlatformId::Harfanglab | PlatformId::Bitdefender => {
            matches!(field, ["yara", "signature"]).then_some(LanguageId::Yara)
        }
        // A Google SecOps block's text sections: one rule, which
        // `analyze_injections` checks assembled.
        PlatformId::GoogleSecops => matches!(
            field,
            ["setup" | "events" | "outcome" | "condition" | "export"]
        )
        .then_some(LanguageId::Yaral),
        // An Exabeam correlation rule's sequence filters (exabeam-1.0).
        PlatformId::Exabeam => match field {
            ["sequences", item, "query"]
                if !item.is_empty() && item.bytes().all(|b| b.is_ascii_digit()) =>
            {
                Some(LanguageId::Exabeam)
            }
            _ => None,
        },
        // A Datadog Cloud SIEM rule's queries (RFC rfc-datadog-cloud-siem §6.8),
        // profile `rule`.
        PlatformId::Datadog => match field {
            // A third-party rule's cases take a query (datadog-1.0 §1.2).
            ["queries" | "cases", item, "query"]
                if !item.is_empty() && item.bytes().all(|b| b.is_ascii_digit()) =>
            {
                Some(LanguageId::Datadog)
            }
            _ => None,
        },
        // A SentinelOne STAR rule's bodies are S1QL 2.0 (s1ql-1.0): the
        // single-event query and each correlation sub-query. A hunt's search
        // is PowerQuery, which no field of the block holds
        // (`hunt_query_language`).
        PlatformId::SentinelOne => match field {
            ["condition", "single_event", "query"] => Some(LanguageId::S1ql),
            ["condition", "correlation", "sub_queries", item, "query"]
                if !item.is_empty() && item.bytes().all(|b| b.is_ascii_digit()) =>
            {
                Some(LanguageId::S1ql)
            }
            _ => None,
        },
        PlatformId::Elastic => None,
    }
}

/// A query block extracted from a YAML document, with indent-stripped text and
/// a mapper back onto host coordinates.
#[derive(Debug, Clone)]
pub struct InjectedQuery {
    pub language: LanguageId,
    /// The platform the query runs on, as a `configurations` key
    /// (`sentinel`, `microsoft_defender`, `elastic`): the block's key for a
    /// rule query, the entry's `system` for a hunt. It picks the query's KQL,
    /// Lucene or YARA dialect.
    pub platform: String,
    /// YAML path of the query, list items by index:
    /// `["configurations", "sentinel", "query"]`,
    /// `["response", "procedure", "searches", "0", "query"]`.
    pub field_path: Vec<String>,
    pub inner: String,
    /// Maps inner byte offset → host byte offset: where the byte starts.
    /// A decoded escape (`\u00e9`) maps the bytes of its character onto
    /// the escape's first source bytes, one each; [`Self::host_end`] says
    /// where it stops.
    pub host_map: Vec<usize>,
    /// The source text of each escape a scalar the query reads decodes
    /// (`\u00e9`, `\x41`), sorted by start: what `host_map` cannot say,
    /// since it maps the escape's decoded bytes onto its first bytes alone.
    pub escapes: Vec<ByteSpan>,
    pub host_span: ByteSpan,
    /// For text assembled from several fields (HarfangLab's decomposed YARA
    /// rule): which field each region of `inner` comes from, and which
    /// regions deploy generates. Empty for a query read from one scalar.
    pub parts: Vec<InjectionPart>,
    /// The YAML scalar style that holds the query: how a quick fix's text is
    /// written into the file ([`host_suggestion`], #3125).
    pub style: ScalarStyle,
    /// Where that scalar is, which a fix's read-back re-reads; `None` for
    /// text assembled from several scalars.
    pub place: Option<ScalarPlace>,
}

/// The YAML scalar style a query is read from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarStyle {
    /// A plain scalar (`query: a and b`).
    Plain,
    /// A single-quoted scalar, where `'` is written `''`.
    SingleQuoted,
    /// A double-quoted scalar, with YAML's backslash escapes.
    DoubleQuoted,
    /// A literal or folded block scalar (`|`, `>`).
    Block,
    /// Text assembled from several scalars (HarfangLab's decomposed YARA
    /// rule), each of its own style.
    Assembled,
}

impl ScalarStyle {
    /// The style of the scalar that starts with `first`, as `scalar_at`
    /// reads it.
    #[must_use]
    pub fn of(first: char) -> Self {
        match first {
            '"' => Self::DoubleQuoted,
            '\'' => Self::SingleQuoted,
            '|' | '>' => Self::Block,
            _ => Self::Plain,
        }
    }
}

/// A query engine's suggestion as text to write into the scalar that holds
/// the query, so that the file loads back with the suggestion in place
/// (#3125): escaped for a double-quoted scalar (`double_quoted`, the YAML
/// writer), `'` doubled for a single-quoted one, as it is in a block or plain
/// scalar. `None` when no text of that style holds it: a line break outside
/// a double-quoted scalar (a block's would need its indentation, a plain or
/// single-quoted one folds), and in a plain scalar a `: ` or ` #` (they end
/// the value), or an indicator at the scalar's start (`at_start`). Text from
/// several scalars takes only what every style holds as it is.
#[must_use]
pub fn host_suggestion(style: ScalarStyle, text: &str, at_start: bool) -> Option<String> {
    let line_break = text.contains(['\n', '\r']);
    let plain_ok = || {
        let ends_value = line_break
            || text.contains(": ")
            || text.contains(" #")
            || text.contains("\t#")
            || text.ends_with(':');
        let indicator = at_start
            && text.starts_with([
                '"', '\'', '|', '>', '!', '&', '*', '#', '%', '@', '`', '{', '[', ',', '?', '-',
            ]);
        !(ends_value || indicator)
    };
    match style {
        ScalarStyle::DoubleQuoted => {
            let quoted = opentide_schema::node::double_quoted(text);
            quoted
                .strip_prefix('"')
                .and_then(|body| body.strip_suffix('"'))
                .map(str::to_owned)
        }
        ScalarStyle::SingleQuoted => (!line_break).then(|| text.replace('\'', "''")),
        ScalarStyle::Block => (!line_break).then(|| text.to_owned()),
        ScalarStyle::Plain => plain_ok().then(|| text.to_owned()),
        ScalarStyle::Assembled => {
            // Not one scalar to read back: only text every style holds as
            // it is, with no `#` (a comment after a blank), no blank at its
            // edges, and no character YAML refuses raw.
            let raw = text
                .chars()
                .all(|c| !c.is_control() && !matches!(c, '\u{feff}' | '\u{fffe}' | '\u{ffff}'));
            (plain_ok() && !text.contains(['"', '\\', '\'', '#']) && raw && text.trim() == text)
                .then(|| text.to_owned())
        }
    }
}

/// Where a scalar is in a source: its first byte (after any tag or anchor),
/// where it ends (`Scalar::end`), and the indentation of the mapping that
/// holds it (`YamlKey::column`). What a fix's read-back re-reads.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarPlace {
    /// The scalar's first byte: its quote, its block indicator, or its text.
    pub start: usize,
    /// After its last byte.
    pub end: usize,
    /// The column of the key that holds it.
    pub indent: usize,
}

impl ScalarPlace {
    /// The place of the scalar that is the value of `key` in `source`.
    pub(crate) fn of(source: &str, key: &yaml_scalar::YamlKey) -> Option<Self> {
        let start = key.scalar?;
        let scalar = yaml_scalar::scalar_at(source, start, key.column)?;
        Some(Self {
            start,
            end: scalar.end(),
            indent: key.column,
        })
    }
}

/// How many bytes the read-backs of one scalar's fixes may re-read: `FACTOR`
/// times the scalar's length, and `SLACK` more, so that a query with many
/// fixable findings costs time linear in its length (#3125, review of
/// #3178). A fix past the budget is not offered; its finding stays.
pub(crate) struct ReadBack {
    left: usize,
}

impl ReadBack {
    /// Times the scalar's length.
    pub(crate) const FACTOR: usize = 8;
    /// Bytes on top, so that a short scalar's few fixes all fit.
    pub(crate) const SLACK: usize = 16 * 1024;

    /// The budget of the fixes of the scalar at `place`.
    pub(crate) fn of(place: ScalarPlace) -> Self {
        let length = place.end.saturating_sub(place.start);
        Self {
            left: length
                .saturating_mul(Self::FACTOR)
                .saturating_add(Self::SLACK),
        }
    }
}

#[cfg(test)]
thread_local! {
    /// The bytes every read-back of this thread has parsed: the work count
    /// `the_read_back_is_linear_in_the_query` holds to its bound.
    pub(crate) static READ_BACK_BYTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Whether writing `written` over `span` of `source` leaves the scalar at
/// `place` reading as `expected` (line breaks at either end aside, which the
/// query reader trims), as deploy's loader reads it ([`yaml::parse`]). Only
/// the edited scalar is re-read: its source, from its first byte to its
/// end, as the value of a key at its key's column, which is how its lines
/// are indented in the file. A fix that ends a plain scalar early (`#` after
/// a blank), writes a character YAML refuses raw (BEL, U+FEFF), drops a
/// blank at a scalar's edge, or breaks the scalar does not read back
/// (#3125). The bytes re-read come out of `budget`; past it, `false`.
pub(crate) fn reads_back(
    source: &str,
    (place, span): (ScalarPlace, ByteSpan),
    written: &str,
    expected: &str,
    budget: &mut ReadBack,
) -> bool {
    // A fix outside the scalar has a reversed range (`place.start..span.start` or
    // `span.end..place.end`) below, which `get` answers with `None`.
    let (Some(before), Some(after)) = (
        source.get(place.start..span.start),
        source.get(span.end..place.end),
    ) else {
        return false;
    };
    let length = before.len() + written.len() + after.len();
    let Some(left) = budget.left.checked_sub(length) else {
        return false;
    };
    budget.left = left;
    #[cfg(test)]
    READ_BACK_BYTES.with(|bytes| bytes.set(bytes.get() + length));
    let indent = " ".repeat(place.indent);
    let edited = format!("{indent}k: {before}{written}{after}\n");
    let Some(root) = yaml::parse(&edited) else {
        return false;
    };
    let breaks = ['\n', '\r'];
    root.node()
        .get("k")
        .and_then(|node| node.as_str())
        .is_some_and(|read| read.trim_matches(breaks) == expected.trim_matches(breaks))
}

/// A quick fix that writes `text` over `span` of `source`, inside the
/// scalar of style `style` at `place` whose value becomes `expected`: the
/// text to write ([`host_suggestion`]), or `None` when the edited scalar
/// does not read back as `expected` ([`reads_back`]). `at_start`: the fix
/// starts the scalar. Text assembled from several scalars (no `place`) is
/// not one value to read back: [`host_suggestion`]'s own refusals hold
/// there.
pub(crate) fn yaml_fix(
    source: &str,
    (style, place): (ScalarStyle, Option<ScalarPlace>),
    span: ByteSpan,
    (text, expected): (&str, &str),
    at_start: bool,
    budget: &mut ReadBack,
) -> Option<String> {
    let written = host_suggestion(style, text, at_start)?;
    if style == ScalarStyle::Assembled {
        return Some(written);
    }
    reads_back(source, (place?, span), &written, expected, budget).then_some(written)
}

/// What the editor's quick fix replaces of a finding at `start..end` of a
/// query's text (opentide-lsp's `suggestion_range`): for an unknown KQL
/// operator or SPL command, whose finding is the whole stage, the word the
/// stage starts with; otherwise the finding.
fn edit_span(code: &str, inner: &str, start: usize, end: usize) -> (usize, usize) {
    if code != opentide_core::codes::KQL_UNKNOWN_OPERATOR
        && code != opentide_core::codes::SPL_UNKNOWN_COMMAND
    {
        return (start, end);
    }
    let word = inner
        .get(start..)
        .unwrap_or_default()
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '-'))
        .next()
        .unwrap_or_default();
    if word.is_empty() {
        (start, end)
    } else {
        (start, (start + word.len()).min(end))
    }
}

/// The style of every scalar value of a source, by place: what a shown
/// suggestion is read back through. Read on first use and then once per file
/// (one pass over its keys), so a file's findings show their fixes in linear
/// time (#3125, review of #3178) and a file without a suggestion costs no
/// pass at all (`validate` and `lint` build one per rule file, #3489).
pub struct ShownStyles {
    source: Box<str>,
    places: std::sync::OnceLock<Vec<(ScalarPlace, ScalarStyle)>>,
}

impl ShownStyles {
    /// The scalar values of `source`, in order, read when first asked for.
    #[must_use]
    pub fn new(source: &str) -> Self {
        Self {
            source: source.into(),
            places: std::sync::OnceLock::new(),
        }
    }

    fn places(&self) -> &[(ScalarPlace, ScalarStyle)] {
        self.places.get_or_init(|| {
            let source: &str = &self.source;
            let mut places: Vec<(ScalarPlace, ScalarStyle)> = yaml_scalar::mapping_keys(source)
                .iter()
                .filter_map(|key| {
                    let place = ScalarPlace::of(source, key)?;
                    let first = source.get(place.start..)?.chars().next()?;
                    Some((place, ScalarStyle::of(first)))
                })
                .collect();
            places.sort_by_key(|(place, _)| place.start);
            places
        })
    }

    /// The text a suggestion shows (a code action's title, the CLI's
    /// `try:`): the engine's text, not the text written for its YAML
    /// scalar. `written` is a fix at `offset`; in a double-quoted scalar it
    /// is read back through YAML's escapes, in a single-quoted one `''` is
    /// `'`; elsewhere it is shown as it is.
    #[must_use]
    pub fn shown(&self, offset: usize, written: &str) -> String {
        let places = self.places();
        let at = places.partition_point(|(place, _)| place.start <= offset);
        let style = at
            .checked_sub(1)
            .and_then(|i| places.get(i))
            .filter(|(place, _)| offset <= place.end)
            .map(|(_, style)| *style);
        match style {
            Some(ScalarStyle::DoubleQuoted) => yaml::parse(&format!("\"{written}\""))
                .and_then(|root| root.node().as_str().map(str::to_owned))
                .unwrap_or_else(|| written.to_owned()),
            Some(ScalarStyle::SingleQuoted) => written.replace("''", "'"),
            _ => written.to_owned(),
        }
    }
}

/// [`ShownStyles::shown`] for one fix of `source`.
#[must_use]
pub fn shown_suggestion(source: &str, offset: usize, written: &str) -> String {
    ShownStyles::new(source).shown(offset, written)
}

impl InjectedQuery {
    /// Whether the query is a rule block's, not a hunt's search (ADR 0015 §4).
    pub(crate) fn is_rule(&self) -> bool {
        self.field_path.first().map(String::as_str) == Some("configurations")
    }

    /// The setting the query is read under: its platform names the dialect,
    /// and its place the profile, a rule's or a hunt's (ADR 0015 §4). The
    /// editor hooks read it whole; the checks add the stack.
    pub(crate) fn editor_setting(&self) -> Setting<'_> {
        Setting {
            platform: &self.platform,
            profile: if self.is_rule() {
                Profile::Rule
            } else {
                Profile::Search
            },
            stack: None,
        }
    }

    /// The host byte right after what produced inner byte `inner`: the end
    /// of the whole escape for a decoded one (`\u00e9` is six bytes, though
    /// `é` maps onto its first two), else one past [`Self::host_map`]'s byte. `None` past the text's end.
    #[must_use]
    pub fn host_end(&self, inner: usize) -> Option<usize> {
        span_map::host_end(&self.host_map, &self.escapes, inner)
    }

    /// The part holding inner byte `offset`, if the injection has parts: the
    /// first that does, else, right after the text's end, the last written
    /// part that ends there (`parts::part_at`, proved).
    #[must_use]
    pub fn part_at(&self, offset: usize) -> Option<&InjectionPart> {
        parts::part_at(&self.parts, offset).and_then(|index| self.parts.get(index))
    }

    /// Whether inner byte `offset` is text deploy generates.
    #[must_use]
    pub fn is_synthetic(&self, offset: usize) -> bool {
        self.part_at(offset).is_some_and(|p| p.synthetic)
    }

    /// The source spans the injection's own text covers: its parts that come
    /// from the document, or its whole span (`parts::host_spans`, proved
    /// never to index out of bounds).
    #[must_use]
    pub fn host_spans(&self) -> Vec<ByteSpan> {
        parts::host_spans(&self.parts, &self.host_map, &self.escapes, self.host_span)
    }
}

/// Locate the injected query (if any) covering a host byte offset.
///
/// Offsets are in the text after a leading byte-order mark
/// ([`opentide_core::strip_bom`]); `offset` may count the mark.
///
/// The inner offset is always on a character boundary of the query. A
/// decoded escape (`\u00e9` in a double-quoted scalar) is one character
/// whose bytes map onto the escape's first source bytes, one each
/// ([`InjectedQuery::host_map`]; the bytes past a short escape's end, as
/// `\L`'s, onto its last byte): a cursor on those bytes (`\` and `u` for
/// `é`) lands before the character, and one on the rest of the escape
/// (the hex digits) after it, as if the escape were typed through. Where a
/// span covers the escape, it covers all of it ([`remap_span`]). A cursor
/// right after the query's last character, or inside a last escape past
/// those bytes, is the query's end.
pub fn injection_at_offset(source: &str, offset: usize) -> Option<(InjectedQuery, usize)> {
    injection_at(source, offset, false).map(|(inj, inner, _)| (inj, inner))
}

/// [`injection_at_offset`] for completion, which also needs what is being
/// typed after a line of an assembled injection (HarfangLab's decomposed
/// YARA) but is not in its text: the blanks after the line's last
/// character, which the assembled text drops, or a new line of the field's
/// block, its indentation included. The third value is that text, empty
/// elsewhere: completion reads the injection's text with it inserted at the
/// inner offset (#1685).
pub fn injection_typed_at(source: &str, offset: usize) -> Option<(InjectedQuery, usize, String)> {
    injection_at(source, offset, true)
}

/// Whether `field` holds YARA as the author types it: the decomposed
/// HarfangLab `strings`, `condition` and `imports`. The other written parts
/// of the assembled rule are values deploy quotes into its `meta`
/// (`metadata.uuid`, `tags` items, `yara.meta.os`): the end of one is not
/// the end of a line of YARA.
fn typed_as_yara(field: &[String]) -> bool {
    matches!(
        field,
        [a, b, c, d, ..] if a == "configurations"
            && b == "harfanglab"
            && c == "yara"
            && matches!(d.as_str(), "strings" | "condition" | "imports")
    )
}

/// The end of the line of `inj`, an assembled injection, that `offset` is
/// typed after, and the text typed: blanks after the line, or with
/// `new_lines` a new line at the field's indentation or deeper. Only a
/// line of YARA ([`typed_as_yara`]) counts.
fn assembled_line_end<'s>(
    source: &'s str,
    inj: &InjectedQuery,
    offset: usize,
    new_lines: bool,
) -> Option<(usize, &'s str)> {
    // A line break (`\n`, `\r\n`, a lone `\r`) ends in one byte, and no byte of a
    // multi-byte character is one.
    let column = |at: usize| {
        at - source
            .bytes()
            .take(at)
            .rposition(|byte| byte == b'\n' || byte == b'\r')
            .map_or(0, |i| i + 1)
    };
    let written =
        |p: &&InjectionPart| !p.synthetic && p.end > p.start && typed_as_yara(&p.field_path);
    inj.parts.iter().rev().filter(written).find_map(|p| {
        // Past the last character: all of its escape, if it is one. The
        // hex digits of a last escape are past it too.
        let last = inj.host_end(p.end - 1)?;
        if *inj.host_map.get(p.end - 1)? < offset && offset < last {
            return Some((p.end, ""));
        }
        let after = (last..=source.len()).find(|&i| source.is_char_boundary(i))?;
        let gap = source.get(after..offset)?;
        if gap.chars().all(|c| c == ' ' || c == '\t') {
            return Some((p.end, gap));
        }
        if !new_lines || !gap.chars().all(|c| matches!(c, ' ' | '\t' | '\r' | '\n')) {
            return None;
        }
        // A new line still in the field's block: indented as far as its
        // lines are (a line less indented is the next key's).
        let indent = inj
            .parts
            .iter()
            .filter(written)
            .filter(|q| q.field_path == p.field_path)
            .filter_map(|q| inj.host_map.get(q.start).map(|&at| column(at)))
            .min()?;
        let typed = gap.len() - gap.rfind(['\n', '\r']).map_or(0, |i| i + 1);
        (typed >= indent).then_some((p.end, gap))
    })
}

fn injection_at(
    source: &str,
    offset: usize,
    new_lines: bool,
) -> Option<(InjectedQuery, usize, String)> {
    let (source, offset) = opentide_core::strip_bom_at(source, offset);
    for inj in extract_injections(source) {
        if let Some(inner) = inj
            .host_map
            .iter()
            .enumerate()
            .position(|(i, &h)| h == offset && !inj.is_synthetic(i))
        {
            let inner = inj.inner.floor_char_boundary(inner);
            return Some((inj, inner, String::new()));
        }
        // An assembled injection covers only its parts' text, and the end
        // of each line a field contributes: right after its last character
        // (blanks typed after it count too), where the cursor is while the
        // line is typed. The newline there is text deploy writes.
        if !inj.parts.is_empty() {
            if let Some((end, typed)) = assembled_line_end(source, &inj, offset, new_lines) {
                let typed = typed.to_owned();
                return Some((inj, end, typed));
            }
            continue;
        }
        // Right after the query's last character: where the cursor is while
        // the query is typed. It belongs to the query, at its end.
        // A plain scalar drops trailing blanks, so blanks typed after it on its
        // last line count as its end too.
        // The cursor in the hex digits of a last escape is past it as well.
        if let Some(&last) = inj.host_map.last()
            && let Some(end) = inj.host_end(inj.inner.len().saturating_sub(1))
            && last < offset
            && (offset < end
                || source
                    .get(end..offset)
                    .is_some_and(|gap| gap.chars().all(|c| c == ' ' || c == '\t')))
        {
            let end = inj.inner.len();
            return Some((inj, end, String::new()));
        }
        if offset >= inj.host_span.start && offset < inj.host_span.end {
            let inner = inj.host_map.iter().position(|&h| h >= offset).unwrap_or(
                inj.inner
                    .len()
                    .saturating_sub(1)
                    .min(inj.host_map.len().saturating_sub(1)),
            );
            let inner = inj.inner.floor_char_boundary(inner);
            return Some((inj, inner, String::new()));
        }
    }
    None
}

/// Every query a Tide object carries, read from its YAML structure, each as
/// its value (block indentation stripped, folded lines folded, quotes and
/// escapes decoded) with a map back onto the source. A key is a query only
/// at a path opentide models as one: `configurations.<platform>.query`, the
/// legacy `configurations.splunk.search`, Elastic's queries, and each hunt's
/// `response.procedure.searches.<n>.query` in the language its `system`
/// names ([`hunt_query_language`]). A drilldown search is not a query.
///
/// A leading byte-order mark is not part of the document: offsets are in the
/// text after it ([`opentide_core::strip_bom`]), so positions are the ones an
/// editor shows.
pub fn extract_injections(source: &str) -> Vec<InjectedQuery> {
    injection::extract_injections(opentide_core::strip_bom(source))
}

/// The host span of `inner`, a span of `query`'s text. An offset at or past
/// the text's end is the host offset right after its last byte, where an
/// engine's "missing `)`" points (#1431: a span starting there landed at
/// the query's start, and its frame took the whole query). A decoded escape
/// maps its character onto the escape's first bytes, so a span that starts
/// on it starts at the escape, and one that ends on it ends after the whole
/// escape ([`InjectedQuery::host_end`]), also after a query's last one.
///
/// Proved (`span_map::remap`, #2617): the span is never reversed, a span
/// starting at or past the text's end starts right after its last byte's
/// source, and on a well formed map (every scalar's, whose decoders and
/// `query_map` are proved to make one) it is inside [`InjectedQuery::host_span`].
pub fn remap_span(query: &InjectedQuery, inner: ByteSpan) -> ByteSpan {
    span_map::remap(&query.host_map, &query.escapes, query.host_span, inner)
}

/// What the engine reads of a Tide object: the fields it shows (`name`,
/// `metadata.uuid`, `metadata.schema`) and the platform blocks, from the
/// root node ([`TideObject::from_node`]).
#[derive(Debug, Clone)]
pub struct TideObject {
    pub name: Option<String>,
    pub metadata: Option<TideMetadata>,
    pub description: Option<String>,
    pub status: Option<String>,
    pub severity: Option<String>,
    pub detection_model: Option<String>,
    pub response: Option<NodeRef>,
    pub configurations: Option<NodeRef>,
    pub objective: Option<NodeRef>,
    pub threat: Option<NodeRef>,
    pub criticality: Option<String>,
    /// Every other top-level key with a string name, in document order.
    pub extra: BTreeMap<String, NodeRef>,
}

#[derive(Debug, Clone)]
pub struct TideMetadata {
    pub uuid: Option<String>,
    pub schema: Option<String>,
    pub version: Option<NodeRef>,
    pub created: Option<String>,
    pub modified: Option<String>,
    pub tlp: Option<String>,
    pub author: Option<String>,
    pub organisation: Option<NodeRef>,
}

/// A field read as text: `null` is no value, a scalar its text as written
/// ([`yaml::written_text`]), a collection a shape the object cannot have.
fn text_field(source: &str, node: Option<Node<'_>>) -> Result<Option<String>, ()> {
    match node {
        None => Ok(None),
        Some(node) if node.is_null() => Ok(None),
        Some(node) => yaml::written_text(source, node).map(Some).ok_or(()),
    }
}

/// A field of any shape; `null` is no value.
fn any_field(node: Option<Node<'_>>) -> Option<NodeRef> {
    node.filter(|node| !node.is_null()).map(Node::to_ref)
}

impl TideMetadata {
    fn from_node(source: &str, node: Node<'_>) -> Result<Self, ()> {
        if !node.is_mapping() {
            return Err(());
        }
        let text = |key: &str| text_field(source, node.get(key));
        Ok(Self {
            uuid: text("uuid")?,
            schema: text("schema")?,
            version: any_field(node.get("version")),
            created: text("created")?,
            modified: text("modified")?,
            tlp: text("tlp")?,
            author: text("author")?,
            organisation: any_field(node.get("organisation")),
        })
    }
}

/// The top-level keys [`TideObject`] reads; every other key is `extra`.
const KNOWN_KEYS: [&str; 11] = [
    "name",
    "metadata",
    "description",
    "status",
    "severity",
    "detection_model",
    "response",
    "configurations",
    "objective",
    "threat",
    "criticality",
];

impl TideObject {
    /// The object `root` holds, `source` being the text it was read from
    /// (without a byte-order mark). `None` when the root is not a mapping,
    /// or a field the engine reads as text (`name`, `metadata.uuid`, ...)
    /// is a sequence or a mapping, or `metadata` is not a mapping: then the
    /// engine reports nothing on the object, and `validate` reports its shape.
    pub fn from_node(source: &str, root: Node<'_>) -> Option<Self> {
        let Value::Map(entries) = root.value() else {
            return None;
        };
        let text = |key: &str| text_field(source, root.get(key)).ok();
        let metadata = match root.get("metadata") {
            Some(node) if !node.is_null() => Some(TideMetadata::from_node(source, node).ok()?),
            _ => None,
        };
        let extra = entries
            .iter()
            .filter_map(|entry| {
                let key = entry.key.as_str()?;
                (!KNOWN_KEYS.contains(&key)).then(|| (key.to_owned(), entry.value.to_ref()))
            })
            .collect();
        Some(Self {
            name: text("name")?,
            metadata,
            description: text("description")?,
            status: text("status")?,
            severity: text("severity")?,
            detection_model: text("detection_model")?,
            response: any_field(root.get("response")),
            configurations: any_field(root.get("configurations")),
            objective: any_field(root.get("objective")),
            threat: any_field(root.get("threat")),
            criticality: text("criticality")?,
            extra,
        })
    }

    /// [`TideObject::from_node`] of the document `source` (without a
    /// byte-order mark).
    pub fn parse(source: &str) -> Option<Self> {
        Self::from_node(source, yaml::parse(source)?.node())
    }
}

/// One object of the workspace index: what its file says, read once per
/// text. Its fields are read through [`IndexEntry`], shared: a clone is a
/// reference count, so an index rebuilt after a keystroke copies none of
/// the objects it keeps (#2002).
#[derive(Debug, Clone)]
pub struct IndexedObject(Arc<IndexEntry>);

impl IndexedObject {
    /// The entry, shared from now on.
    #[must_use]
    pub fn new(entry: IndexEntry) -> Self {
        Self(Arc::new(entry))
    }

    /// Whether `a` and `b` are one entry, not two equal ones.
    #[must_use]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        Arc::ptr_eq(&a.0, &b.0)
    }
}

impl std::ops::Deref for IndexedObject {
    type Target = IndexEntry;

    fn deref(&self) -> &IndexEntry {
        &self.0
    }
}

/// What an [`IndexedObject`] holds.
#[derive(Debug)]
pub struct IndexEntry {
    pub path: String,
    /// The schema family (`rule`, `objective`, `threat`).
    pub object_type: String,
    /// The UUID the object owns its signals under: its `metadata.uuid`, else
    /// a top-level `uuid` (what `validate` names the owner of an objective's
    /// signals by), as `validate` prints it (a number as YAML writes it).
    /// A reference finds the object by its [`identifier`](Self::identifier),
    /// which is this UUID unless the file writes both.
    pub uuid: String,
    /// The identifier `validate` indexes the object under, and a reference
    /// (a `detection_model`, an `objective.threats` entry) resolves by: a
    /// top-level `uuid` when the file writes one, else its `metadata.uuid`.
    /// `None` when that names nothing, which `validate` refuses.
    pub identifier: Option<String>,
    /// Whether the object claims [`uuid`](Self::uuid) (RFC 0011): `true` for
    /// its `metadata.uuid`, `false` for a top-level `uuid` that stands in for
    /// it, which indexes the object but claims nothing.
    pub uuid_claimed: bool,
    pub name: String,
    /// The object's root node.
    pub body: NodeRef,
    /// `metadata.schema` as written (`rule::1.1`).
    pub schema: String,
    /// The range of the `name` value (the key's when the value is not on
    /// its line), or the start of the file without one.
    pub name_range: Range,
    /// Each UUID the body's reference fields name, other than the object's
    /// own, with where ([`object_refs`], #198).
    pub refs: Vec<ObjectRef>,
}

impl IndexedObject {
    /// An index entry for an object whose text is not at hand: its
    /// references come from `body` alone, each at the start of the file.
    pub fn from_body(
        path: impl Into<String>,
        object_type: impl Into<String>,
        uuid: impl Into<String>,
        name: impl Into<String>,
        body: NodeRef,
    ) -> Self {
        let uuid = uuid.into();
        let refs = object_refs("", body.node(), &uuid);
        Self::new(IndexEntry {
            path: path.into(),
            object_type: object_type.into(),
            name: name.into(),
            schema: body
                .node()
                .get("metadata")
                .and_then(|m| m.get("schema"))
                .and_then(|s| s.as_str())
                .unwrap_or_default()
                .to_string(),
            // The UUID the host names the object by is its identifier too.
            identifier: if uuid.is_empty() {
                signals::identifier_of(body.node()).map(std::borrow::Cow::into_owned)
            } else {
                Some(uuid.clone())
            },
            uuid,
            uuid_claimed: true,
            body,
            name_range: Range::point(0, 0),
            refs,
        })
    }

    /// Whether the body names `uuid`, in any case (UUIDs compare without regard to case, RFC 0011).
    pub fn names(&self, uuid: &str) -> bool {
        self.refs
            .iter()
            .any(|r| opentide_core::ids::same_case(&r.uuid, uuid))
    }
}

pub struct AnalyzeInput<'a> {
    pub path: &'a str,
    pub source: &'a str,
    /// Tenants from `.opentide/configurations/platforms/elastic.toml`, for
    /// the stack version Elastic queries are checked against.
    pub elastic_tenants: &'a [ElasticTenant],
}

pub struct TideAnalyzeResult {
    pub diagnostics: Vec<Diagnostic>,
    pub tokens: Vec<HighlightToken>,
    pub symbols: Vec<DocumentSymbol>,
}

#[derive(Debug, Clone)]
pub struct DocumentSymbol {
    pub name: String,
    pub kind: String,
    pub range: Range,
    pub detail: Option<String>,
}

/// Spans and ranges are in the text after a leading byte-order mark
/// ([`opentide_core::strip_bom`]), converted through one line table
/// ([`opentide_core::with_line_index`]): a block's findings (a Falco
/// exception's, each at its key) are placed once each.
pub fn analyze(input: AnalyzeInput<'_>) -> TideAnalyzeResult {
    let input = AnalyzeInput {
        source: opentide_core::strip_bom(input.source),
        ..input
    };
    opentide_core::with_line_index(input.source, || {
        let root = yaml::parse(input.source);
        analyze_lines(input, root)
    })
}

/// [`analyze`]'s diagnostics on `document`, the host's parse of `source`
/// after its byte-order mark ([`opentide_core::node::load`]): the object's
/// tree is read from it, not parsed again (#1233), and the tokens and
/// symbols, which an editor shows and `lint` does not, are not made.
pub fn diagnostics_parsed(
    source: &str,
    document: &opentide_core::node::Document,
    elastic_tenants: &[ElasticTenant],
) -> Vec<Diagnostic> {
    let source = opentide_core::strip_bom(source);
    let injections = extract_injections(source);
    if injections.is_empty() {
        return Vec::new();
    }
    opentide_core::with_line_index(source, || {
        let Some(object) = TideObject::from_node(source, yaml::root_of(document).node()) else {
            return Vec::new();
        };
        let configurations = object.configurations.as_ref();
        query_analyses(source, configurations, elastic_tenants, injections)
            .into_iter()
            .flat_map(|query| query.diagnostics)
            .collect()
    })
}

#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
fn analyze_lines(input: AnalyzeInput<'_>, root: Option<NodeRef>) -> TideAnalyzeResult {
    let spec = HighlightSpec::shared().expect("spec");
    let mut diagnostics = Vec::new();
    // A file that is not YAML (`root` is `None`) is `validate`'s
    // `yaml_parse`: no finding here.
    let Some(object) = root
        .as_ref()
        .and_then(|root| TideObject::from_node(input.source, root.node()))
    else {
        return TideAnalyzeResult {
            diagnostics,
            tokens: highlight_tide(spec, input.source, &[]),
            symbols: Vec::new(),
        };
    };

    // The object's own checks (schema, vocabularies, UUIDs, references,
    // chaining, deprecated fields) and its platform blocks' are
    // `opentide-workspace`'s `validate` and `lint`: the language server
    // reports their findings and has no check of its own (UC-2.6, #821;
    // the blocks are [`block_diagnostics`], which only `lint` reads). What
    // stays here is the queries the blocks carry.
    let schema = object_schema_id(&object);
    let object_type = schema.split("::").next().unwrap_or("").to_string();

    // Injected query analysis
    let injections = extract_injections(input.source);
    let mut skip: Vec<ByteSpan> = injections
        .iter()
        .flat_map(InjectedQuery::host_spans)
        .collect();
    // The fields with a syntax of their own (a condition, a message template, #1919) are
    // coloured by their lexer, not as one string.
    let fields = field_tokens::field_spans(input.source);
    skip.extend(fields.iter().map(|field| field.host));
    let mut tokens = highlight_tide(spec, input.source, &skip);
    let field_spans: Vec<(ByteSpan, &str)> = fields
        .iter()
        .flat_map(|field| field.spans.iter().copied())
        .collect();
    tokens.extend(tokens_from_spans(spec, input.source, &field_spans).unwrap_or_default());
    for query in query_analyses(
        input.source,
        object.configurations.as_ref(),
        input.elastic_tenants,
        injections,
    ) {
        diagnostics.extend(query.diagnostics);
        tokens.extend(query.tokens);
    }

    tokens.sort_by_key(|t| (t.span.start, t.span.end));
    let symbols = document_symbols(input.source, &object, &object_type);
    TideAnalyzeResult {
        diagnostics,
        tokens,
        symbols,
    }
}

/// The queries `injections` of the object whose blocks are `configurations`,
/// each analyzed in its language, with the findings of its block it carries.
fn query_analyses(
    source: &str,
    configurations: Option<&NodeRef>,
    elastic_tenants: &[ElasticTenant],
    injections: Vec<InjectedQuery>,
) -> Vec<QueryAnalysis> {
    let configurations = configurations.map(NodeRef::node);
    let mut queries = analyze_injections(source, configurations, elastic_tenants, injections);
    attach_to_queries(source, configurations, &mut queries);
    queries
}

/// What a rule's platform blocks say that no query of theirs carries: the
/// Elastic block's advisories, the Sysdig block's tuning and list
/// advisories, the Graylog filter whose runs overlap
/// (`graylog_overlapping_window`, as the engine words it), and, when the
/// block has no query to carry them (none, or a
/// placeholder), its declared datasets, event source and exceptions.
///
/// `opentide lint` reports these (the advisory codes it owns); `validate`
/// reports the block's constraints as the object's schema check, and the
/// language server reports `validate`'s findings and the queries' analysis,
/// so [`analyze`] leaves them out: the editor walking the blocks too showed
/// one fault twice (UC-2.6, #821). Spans and ranges are in the text after a leading byte-order mark
/// ([`opentide_core::strip_bom`]).
pub fn block_diagnostics(source: &str, workspace: &[IndexedObject]) -> Vec<Diagnostic> {
    let source = opentide_core::strip_bom(source);
    match yaml::parse(source) {
        Some(root) => blocks_of(source, root.node(), workspace),
        None => Vec::new(),
    }
}

/// [`block_diagnostics`] on `document`, the host's parse of `source` after
/// its byte-order mark: the object's tree is read from it, not parsed again
/// (#1233).
pub fn block_diagnostics_parsed(
    source: &str,
    document: &opentide_core::node::Document,
    workspace: &[IndexedObject],
) -> Vec<Diagnostic> {
    let source = opentide_core::strip_bom(source);
    blocks_of(source, yaml::root_of(document).node(), workspace)
}

/// [`block_diagnostics`] on the object whose tree is `root`.
fn blocks_of(source: &str, root: Node<'_>, workspace: &[IndexedObject]) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let Some(object) = TideObject::from_node(source, root) else {
        return out;
    };
    let object_type = object_schema_id(&object);
    let object_type = object_type.split("::").next().unwrap_or("");
    let configurations = object.configurations.as_ref().map(NodeRef::node);
    if let Some(block) = configurations.and_then(|c| c.get("elastic")) {
        if !carried(source, ELASTIC_QUERY) {
            out.extend(elastic::dataset_declarations(source, block));
        }
        if object_type == "rule" {
            out.extend(elastic::block_advisories(source, root, workspace));
        }
    }
    if let Some(block) = configurations.and_then(|c| c.get("sysdig")) {
        let carried = carried(source, SYSDIG_CONDITION);
        out.extend(falco::tuning_diagnostics(source, block));
        out.extend(sysdig::list_self_references(source, block));
        if !carried {
            out.extend(falco::exception_diagnostics(source, block));
        }
    }
    if let Some(block) = configurations.and_then(|c| c.get("graylog"))
        && let Some((window, every)) =
            opentide_schema::objects::platform::graylog::overlapping_runs(block)
    {
        let path = ["configurations", "graylog", "schedule"];
        out.push(
            Diagnostic::warning(
                opentide_core::codes::GRAYLOG_OVERLAPPING_WINDOW,
                format!(
                    "this filter searches {window}s every {every}s, so runs overlap and each message alerts once per run that sees it; set `window` to `every`, or aggregate"
                ),
                elastic::path_range(source, &path),
            )
            .with_field_path(path.iter().map(ToString::to_string).collect()),
        );
    }
    out
}

/// One query injected into a Tide object, analyzed in its language. Ranges and
/// token spans are in the object file's coordinates.
#[derive(Debug, Clone)]
pub struct QueryAnalysis {
    pub query: InjectedQuery,
    pub diagnostics: Vec<Diagnostic>,
    pub tokens: Vec<HighlightToken>,
}

/// Every query injected into a Tide object, each analyzed in its language,
/// including queries with no diagnostic (so a host can count what it checked).
/// The object's other fields are not checked. A file that is not YAML has no
/// queries. Spans and ranges are in the text after a leading byte-order mark
/// ([`opentide_core::strip_bom`]). A query `opentide new` left as a
/// placeholder (`...` under `# opentide:placeholder`) has no diagnostics,
/// except a Google SecOps section whose block's `events` is written: the
/// sections are one rule, and a stand-in in it does not parse.
pub fn analyze_queries(source: &str, elastic_tenants: &[ElasticTenant]) -> Vec<QueryAnalysis> {
    let source = opentide_core::strip_bom(source);
    // The object is parsed for its queries' blocks: most objects of a
    // workspace (its threats, its objectives) carry no query.
    let injections = extract_injections(source);
    if injections.is_empty() {
        return Vec::new();
    }
    opentide_core::with_line_index(source, || {
        let configurations = TideObject::parse(source).and_then(|object| object.configurations);
        query_analyses(source, configurations.as_ref(), elastic_tenants, injections)
    })
}

/// The block findings a query carries: the datasets the Elastic block
/// reads (`index`, `threat.index`, `data_view_id`) are its query's, the
/// Sysdig block's event source and exceptions its condition's (Falco
/// appends the exceptions to the condition when it loads the rule), and the
/// Microsoft Defender block's columns, checked against what its query
/// returns, its query's ([`microsoft_defender`]). A
/// placeholder query carries none: `opentide validate` skips it, and
/// [`block_diagnostics`] reports them on the block instead.
fn attach_to_queries(source: &str, configurations: Option<Node<'_>>, out: &mut [QueryAnalysis]) {
    let carrier = |out: &mut [QueryAnalysis], path: [&str; 3]| -> Option<usize> {
        out.iter().position(|q| {
            q.query.field_path == path && !placeholder::is_placeholder_query(source, &q.query)
        })
    };
    if let Some(block) = configurations.and_then(|c| c.get("elastic"))
        && let Some(at) = carrier(out, ELASTIC_QUERY)
    {
        out[at]
            .diagnostics
            .extend(elastic::dataset_declarations(source, block));
    }
    // A continuous Defender block's NRT findings are its query's
    // ([`microsoft_defender_nrt`], #1890).
    if let Some(block) = configurations.and_then(|c| c.get("microsoft_defender"))
        && let Some(at) = carrier(out, microsoft_defender_nrt::QUERY)
    {
        let found = microsoft_defender_nrt::nrt_findings(source, block, &out[at].query);
        out[at].diagnostics.extend(found);
    }
    if let Some(block) = configurations.and_then(|c| c.get("sysdig"))
        && let Some(at) = carrier(out, SYSDIG_CONDITION)
    {
        out[at]
            .diagnostics
            .extend(exceptions_beyond_the_model(source, block));
    }
    // The Defender block's columns against what its query returns (#1885).
    if let Some(configurations) = configurations
        && let Some(at) = carrier(out, microsoft_defender::QUERY)
    {
        let found = microsoft_defender::output_findings(source, configurations, &out[at].query);
        out[at].diagnostics.extend(found);
    }
}

/// Falco's findings on the Sysdig block's exceptions, but on an exception
/// whose shape the model refuses: `validate` reports that one as the block's
/// `sysdig_exception_shape`, and Falco's own finding would show the fault
/// twice (UC-2.6, #821).
fn exceptions_beyond_the_model(source: &str, block: Node<'_>) -> Vec<Diagnostic> {
    use opentide_schema::objects::platform::sysdig::{block_codes, exception_shape_ok};
    let refused: Vec<String> = if block_codes(block).contains("sysdig_exception_shape") {
        block
            .get("exceptions")
            .and_then(|e| e.as_sequence())
            .unwrap_or_default()
            .iter()
            .enumerate()
            .filter(|(_, entry)| !exception_shape_ok(*entry))
            .map(|(index, _)| index.to_string())
            .collect()
    } else {
        Vec::new()
    };
    falco::exception_diagnostics(source, block)
        .into_iter()
        .filter(|d| {
            d.field_path
                .as_deref()
                .and_then(|path| path.get(3))
                .is_none_or(|index| !refused.contains(index))
        })
        .collect()
}

/// Whether a query of `source` (not a placeholder) is at `path`, and so
/// carries the block findings [`attach_to_queries`] gives it.
fn carried(source: &str, path: [&str; 3]) -> bool {
    extract_injections(source)
        .iter()
        .any(|q| q.field_path == path && !placeholder::is_placeholder_query(source, q))
}

const ELASTIC_QUERY: [&str; 3] = ["configurations", "elastic", "query"];
const SYSDIG_CONDITION: [&str; 3] = ["configurations", "sysdig", "condition"];

fn analyze_injections(
    source: &str,
    configurations: Option<Node<'_>>,
    elastic_tenants: &[ElasticTenant],
    injections: Vec<InjectedQuery>,
) -> Vec<QueryAnalysis> {
    let mut out = Vec::with_capacity(injections.len());
    // Every token and finding of every query is placed in the file: one
    // index of its lines, not a scan from the start for each (#817).
    let lines = opentide_core::LineIndex::new(source);
    // A Google SecOps block's sections are checked once, as the rule deploy
    // assembles; its findings on the block's YAML go with its first section.
    let secops = injections
        .iter()
        .any(is_secops_section)
        .then(|| google_secops::assembled(source, configurations))
        .flatten();
    let mut secops_block = secops.as_ref().map(|found| found.block().to_vec());
    // The rule is written once its `events` is: a section still the stand-in
    // is then part of a rule that does not parse, as 0.28.1 and deploy read
    // it, and keeps the rule's findings in it. While `events` is the
    // stand-in, the rule is the placeholder `opentide validate` skips.
    let secops_written = injections.iter().any(|inj| {
        is_secops_section(inj)
            && inj.field_path.last().map(String::as_str) == Some("events")
            && !placeholder::is_placeholder_query(source, inj)
    });
    for inj in injections {
        let mut extra = Vec::new();
        let (found, query_tokens) = engine_findings(
            source,
            configurations,
            elastic_tenants,
            secops.as_ref(),
            &mut secops_block,
            &inj,
            &mut extra,
        );
        // The stand-in `opentide new` wrote is lint's `placeholders` finding,
        // not a query to check: `opentide validate` skips it too.
        let mut diagnostics: Vec<Diagnostic> = Vec::new();
        if !placeholder::is_placeholder_query(source, &inj)
            || (secops_written && is_secops_section(&inj))
        {
            // One line table for the query: each finding's position is found in it, not by
            // scanning the query from its start (a long `in` list has a finding per element).
            let inner = opentide_core::LineIndex::new(&inj.inner);
            // The read-backs of the query's fixes share one budget (#3125).
            let mut budget = ReadBack::of(inj.place.unwrap_or(ScalarPlace {
                start: 0,
                end: 0,
                indent: 0,
            }));
            diagnostics.extend(
                found
                    .into_iter()
                    .map(|d| remap_diagnostic(source, (&lines, &inner), &inj, d, &mut budget)),
            );
            diagnostics.extend(extra);
            diagnostics.extend(folded::folded_comments(source, &inj, &query_tokens));
        }
        let tokens = query_tokens
            .iter()
            .filter_map(|t| remap_token(&lines, &inj, t))
            .collect();
        out.push(QueryAnalysis {
            query: inj,
            diagnostics,
            tokens,
        });
    }
    out
}

/// Whether the Elastic stack's version targets `inj`: ES|QL, and the Elastic block's Kibana KQL.
fn stack_targeted(inj: &InjectedQuery) -> bool {
    match inj.language {
        LanguageId::Esql => true,
        LanguageId::Kuery => inj.platform == "elastic",
        _ => false,
    }
}

/// Whether `inj` is an item of a correlation rule's `sub_queries`.
fn is_sub_query(inj: &InjectedQuery) -> bool {
    inj.field_path
        .iter()
        .any(|segment| segment == "sub_queries")
}

/// A SentinelOne correlation sub-query, which has two checks a rule body has not.
fn s1ql_sub_query(text: &str) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
    let r = opentide_s1ql::analyze_with(text, &opentide_s1ql::Context::SUB_QUERY);
    (r.diagnostics, r.tokens)
}

/// An ES|QL hunt's findings: `METADATA _id` de-duplicates a rule's alerts, and a hunt raises none.
fn esql_hunt_findings(
    mut r: opentide_highlight::AnalyzeResult,
) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
    r.diagnostics
        .retain(|d| d.code != opentide_core::codes::ESQL_METADATA_ID);
    (r.diagnostics, r.tokens)
}

/// The findings and highlight tokens of one injected query from its engine,
/// in the query's own coordinates; findings that come with its block go to
/// `extra`.
fn engine_findings(
    source: &str,
    configurations: Option<Node<'_>>,
    elastic_tenants: &[ElasticTenant],
    secops: Option<&google_secops::Assembled>,
    secops_block: &mut Option<Vec<Diagnostic>>,
    inj: &InjectedQuery,
    extra: &mut Vec<Diagnostic>,
) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
    // A block's query is a rule, a hunt's search is not (ADR 0015 §4);
    // the platform (the block's key, the hunt's `system`) names the
    // dialect.
    let rule = inj.is_rule();
    // Hunts have no tenants; only the rule block's ES|QL is targeted, and
    // the Elastic block's Kibana KQL (its embedded `not` is text from 9.6,
    // #3124; OpenSearch's dashboards run no Kibana).
    let stack = (rule && stack_targeted(inj))
        .then(|| {
            elastic::stack_target(
                configurations.and_then(|c| c.get("elastic")),
                elastic_tenants,
            )
        })
        .flatten()
        .map(|target| target.to_string());
    let setting = Setting {
        stack: stack.as_deref(),
        ..inj.editor_setting()
    };
    // `LanguageId` is non-exhaustive: Tide YAML, a configuration file and a language
    // this crate does not analyse yet have no engine, so no findings or tokens.
    let checked = || {
        engines::engine(inj.language)
            .map(|engine| engine.analyze_for(&inj.inner, &setting))
            .unwrap_or_default()
    };
    match inj.language {
        LanguageId::Eql => {
            let mut r = checked();
            // Hunts have no schedule; only the rule query is compared.
            if rule {
                *extra = elastic::maxspan_advisories(source, configurations, inj);
            }
            if let Some(indices) = elastic::ecs_indices(configurations, &inj.field_path) {
                let category_field = elastic::eql_category_field(configurations, &inj.field_path);
                let ecs = opentide_ecs::with_declared_fields(&indices, || {
                    opentide_eql::ecs_diagnostics_for(&inj.inner, category_field)
                });
                opentide_ecs::merge(&mut r.diagnostics, ecs);
            }
            (r.diagnostics, r.tokens)
        }
        LanguageId::Esql if !rule => esql_hunt_findings(checked()),
        LanguageId::Kuery => {
            let mut r = checked();
            if let Some(indices) = elastic::ecs_indices(configurations, &inj.field_path) {
                let ecs = opentide_ecs::with_declared_fields(&indices, || {
                    opentide_kuery::ecs_diagnostics(&inj.inner)
                });
                opentide_ecs::merge(&mut r.diagnostics, ecs);
            }
            (r.diagnostics, r.tokens)
        }
        LanguageId::Lucene => {
            // Carbon Black's and Graylog's dialects by their block or
            // hunt `system`; Elastic's otherwise, the one that reads ECS.
            let mut r = checked();
            let indices = (opentide_lucene::Dialect::for_platform(&inj.platform)
                == opentide_lucene::Dialect::Elastic)
                .then(|| elastic::ecs_indices(configurations, &inj.field_path))
                .flatten();
            if let Some(indices) = indices {
                let ecs = opentide_ecs::with_declared_fields(&indices, || {
                    opentide_lucene::ecs_diagnostics(&inj.inner)
                });
                opentide_ecs::merge(&mut r.diagnostics, ecs);
            }
            (r.diagnostics, r.tokens)
        }
        // The block's macros, lists and event source, and its `output`.
        LanguageId::Falco => {
            let ctx = falco::context_for(
                configurations.and_then(|c| c.get("sysdig")),
                &inj.field_path,
            );
            let r = if inj.field_path.last().map(String::as_str) == Some("output") {
                opentide_falco::analyze_output(&inj.inner, &ctx)
            } else {
                opentide_falco::analyze_with(&inj.inner, &ctx)
            };
            (r.diagnostics, r.tokens)
        }
        LanguageId::Yara => {
            let r = checked();
            let inner_lines = opentide_core::LineIndex::new(&inj.inner);
            let diagnostics = r
                .diagnostics
                .into_iter()
                .filter_map(|d| yara::on_assembled(inj, &inner_lines, d))
                .collect();
            (diagnostics, r.tokens)
        }
        LanguageId::Sigma => harfanglab_sigma::on_assembled(inj, checked()),
        LanguageId::Yaral if is_secops_section(inj) => {
            let key = inj.field_path.last().map_or("", String::as_str);
            let found = secops
                .as_ref()
                .map(|found| found.section(key))
                .unwrap_or_default();
            extra.extend(secops_block.take().unwrap_or_default());
            (found, opentide_yaral::highlight(&inj.inner))
        }
        // S1QL's two checks of a correlation sub-query (`s1ql_subquery_too_long`,
        // `s1ql_subquery_leading_not`) are Tide's: the engine's setting has no
        // flag for them (specs/languages/s1ql-1.0.md).
        LanguageId::S1ql if is_sub_query(inj) => s1ql_sub_query(&inj.inner),
        // Each engine maps the setting onto its own profile: KQL's rule
        // profile (Sentinel's limits), SPL, ES|QL, CQL (a block's query
        // is a Next-Gen SIEM correlation rule), YARA-L (a hunt with
        // `system: google_secops`, a search), Exabeam (a block's
        // sequence filter is the `rule` profile), Datadog (a block's
        // query is a detection rule's, RFC rfc-datadog-cloud-siem §6.1) and
        // S1QL (a hunt is a pipeline, profile `search`).
        _ => {
            let mut r = checked();
            block_findings(configurations, inj, rule, &mut r.diagnostics);
            (r.diagnostics, r.tokens)
        }
    }
}

/// What a query's block adds to or takes from the engine's findings: the
/// calculated fields a Datadog block defines, a Splunk rule's macro calls.
fn block_findings(
    configurations: Option<Node<'_>>,
    inj: &InjectedQuery,
    rule: bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    keep_undefined_calculated_fields(configurations, inj, diagnostics);
    add_splunk_macro_findings(configurations, inj, rule, diagnostics);
}

/// A Splunk rule's macro calls, resolved per tenant and expanded against
/// the workspace's macros in scope (splunk-macros-1.0); a hunt's search
/// and other languages get none.
fn add_splunk_macro_findings(
    configurations: Option<Node<'_>>,
    inj: &InjectedQuery,
    rule: bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    if rule && inj.language == LanguageId::Spl && inj.platform == "splunk" {
        diagnostics.extend(splunk_macros::query_diagnostics(
            &inj.inner,
            configurations.and_then(|c| c.get("splunk")),
        ));
    }
}

/// A scheduled Datadog rule's queries read the calculated fields its block
/// defines (`#name`): `datadog_calculated_field_in_rule`, which only a
/// Datadog block's query carries, stays only on the others.
fn keep_undefined_calculated_fields(
    configurations: Option<Node<'_>>,
    inj: &InjectedQuery,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let defined = datadog_calculated_fields(configurations);
    if defined.is_empty() {
        return;
    }
    let lines = opentide_core::LineIndex::new(&inj.inner);
    diagnostics.retain(|d| {
        d.code != opentide_core::codes::DATADOG_CALCULATED_FIELD_IN_RULE
            || !names_defined(&inj.inner, &lines, d, &defined)
    });
}

/// The calculated fields a scheduled Datadog block defines (`schedule` and
/// `calculated_fields[].name`); none without a schedule, where Datadog
/// refuses them.
fn datadog_calculated_fields(configurations: Option<Node<'_>>) -> Vec<String> {
    let block = configurations.and_then(|c| c.get("datadog"));
    if block.and_then(|b| b.get("schedule")).is_none() {
        return Vec::new();
    }
    block
        .and_then(|b| b.get("calculated_fields"))
        .and_then(Node::items)
        .unwrap_or_default()
        .iter()
        .filter_map(|field| field.get("name")?.as_str().map(str::to_owned))
        .collect()
}

/// Whether finding `d` is on `#name` for a `name` in `defined`.
fn names_defined(
    inner: &str,
    lines: &opentide_core::LineIndex<'_>,
    d: &Diagnostic,
    defined: &[String],
) -> bool {
    let text = inner
        .get(lines.offset(d.range.start)..lines.offset(d.range.end))
        .unwrap_or_default();
    text.strip_prefix('#')
        .is_some_and(|name| defined.iter().any(|known| known == name))
}

/// Whether `inj` is a text section of the Google SecOps block.
fn is_secops_section(inj: &InjectedQuery) -> bool {
    matches!(
        inj.field_path.iter().map(String::as_str).collect::<Vec<_>>().as_slice(),
        ["configurations", google_secops::PLATFORM, key] if google_secops::TEXT_SECTIONS.contains(key)
    )
}

fn remap_diagnostic(
    source: &str,
    (lines, inner): (&opentide_core::LineIndex<'_>, &opentide_core::LineIndex<'_>),
    inj: &InjectedQuery,
    mut d: Diagnostic,
    budget: &mut ReadBack,
) -> Diagnostic {
    let start = inner.offset(d.range.start);
    // An empty finding (an error at the end of a query) stays empty: one
    // character wide, it took the blank or comment after the query.
    let width = usize::from(d.range.end != d.range.start);
    let mut end = inner.offset(d.range.end);
    // A finding stays inside the part it starts in.
    if let Some(part) = inj.part_at(start) {
        end = end.min(part.end);
        if d.field_path.is_none() {
            d.field_path = Some(part.field_path.clone());
        }
    }
    let end = end.max(start + width);
    let span = remap_span(inj, ByteSpan::new(start, end));
    d.range = lines.range(span);
    // The engine suggests query text; the file holds it in a YAML scalar:
    // the fix is written for the scalar and kept only when the edited file
    // reads back as the engine's fixed query (#3125).
    d.suggestion = d.suggestion.and_then(|text| {
        let (from, to) = edit_span(&d.code, &inj.inner, start, end);
        let edit = remap_span(inj, ByteSpan::new(from, to));
        let expected = format!("{}{text}{}", inj.inner.get(..from)?, inj.inner.get(to..)?);
        yaml_fix(
            source,
            (inj.style, inj.place),
            edit,
            (&text, &expected),
            edit.start == inj.host_span.start,
            budget,
        )
    });
    if d.field_path.is_none() {
        d.field_path = Some(inj.field_path.clone());
    }
    d
}

fn remap_token(
    lines: &opentide_core::LineIndex<'_>,
    inj: &InjectedQuery,
    token: &HighlightToken,
) -> Option<HighlightToken> {
    if inj.is_synthetic(token.span.start) {
        return None;
    }
    let mapped = remap_span(inj, token.span);
    Some(HighlightToken {
        span: mapped,
        range: lines.range(mapped),
        capture: token.capture.clone(),
        token_type: token.token_type,
    })
}

/// `skip`, sorted, with the spans that overlap joined: what [`overlaps`]
/// reads. A span that only touches another stays apart.
fn merged(skip: &[ByteSpan]) -> Vec<ByteSpan> {
    let mut out = skip.to_vec();
    out.sort_by_key(|span| (span.start, span.end));
    let mut kept = 0;
    for read in 0..out.len() {
        let span = out[read];
        if kept > 0 && span.start < out[kept - 1].end {
            out[kept - 1].end = out[kept - 1].end.max(span.end);
        } else {
            out[kept] = span;
            kept += 1;
        }
    }
    out.truncate(kept);
    out
}

/// Whether `start..end` overlaps a span of `skip`, which is [`merged`]: the
/// spans are in order and none overlaps the next, so the first one that ends
/// after `start` is the only one that can (#3220).
fn overlaps(skip: &[ByteSpan], start: usize, end: usize) -> bool {
    let first = skip.partition_point(|span| span.end <= start);
    skip.get(first).is_some_and(|span| span.start < end)
}

/// `spans` with `start..end` as `capture`, unless it is empty or overlaps a
/// span of `skip` ([`merged`]) or one in `spans`. `spans` is kept in order
/// and without overlaps, so only the first span that ends after `start` can
/// overlap `start..end` (#3220).
fn push_span(
    spans: &mut Vec<(ByteSpan, &'static str)>,
    skip: &[ByteSpan],
    start: usize,
    end: usize,
    capture: &'static str,
) {
    if start >= end || overlaps(skip, start, end) {
        return;
    }
    let at = spans.partition_point(|(span, _)| span.end <= start);
    if spans.get(at).is_some_and(|(span, _)| span.start < end) {
        return;
    }
    spans.insert(at, (ByteSpan::new(start, end), capture));
}

fn lookup_field(schema: &str, path: &str) -> Option<&'static TideField> {
    if path.is_empty() {
        return None;
    }
    if !schema.is_empty() {
        return tide_field_at(schema, path);
    }
    let matches: Vec<_> = ["rule", "objective", "threat"]
        .into_iter()
        .filter_map(|family| tide_field_at(family, path))
        .collect();
    match matches.as_slice() {
        [field] => Some(*field),
        _ => None,
    }
}

fn block_is_query_injection(path: &str, key: &str) -> bool {
    // Platform and hunt queries are KQL/SPL. Example queries are prose.
    matches!(key, "query" | "search") && !path.contains(".examples.")
}

fn join_field_path(parent: &str, key: &str) -> String {
    if parent.is_empty() {
        key.to_string()
    } else {
        format!("{parent}.{key}")
    }
}

/// The patterns [`highlight_scalar`] tells a scalar's kind by, compiled once:
/// it runs on every scalar of every file, and compiling them each time was
/// most of `opentide lint`'s time (#806).
struct ScalarPatterns {
    schema: Regex,
    technique: Regex,
    number: Regex,
}

#[expect(
    clippy::unwrap_used,
    reason = "regex literals: an invalid pattern fails every test that reaches it"
)]
fn scalar_patterns() -> &'static ScalarPatterns {
    static PATTERNS: std::sync::OnceLock<ScalarPatterns> = std::sync::OnceLock::new();
    PATTERNS.get_or_init(|| ScalarPatterns {
        schema: Regex::new(r"^[A-Za-z][A-Za-z0-9_]*::[0-9.]+$").unwrap(),
        technique: Regex::new(r"^T[0-9]{4}(\.[0-9]{3})?$").unwrap(),
        number: Regex::new(r"^-?[0-9]+(\.[0-9]+)?$").unwrap(),
    })
}

fn highlight_scalar(
    spans: &mut Vec<(ByteSpan, &'static str)>,
    skip: &[ByteSpan],
    start: usize,
    value: &str,
    field: Option<&TideField>,
) {
    let trimmed = value.trim_end_matches(['\n', '\r', ' ', '\t']);
    let leading = value.len() - value.trim_start().len();
    let start = start + leading;
    let value = trimmed.trim_start();
    if value.is_empty()
        || value == "|"
        || value.starts_with("|-")
        || value.starts_with("|+")
        || value.starts_with('>')
    {
        return;
    }
    let end = start + value.len();
    let in_enum = field.is_some_and(|field| {
        field.enum_values.iter().any(|item| item == value)
            || field.default_value.as_deref() == Some(value)
            || field.const_value.as_deref() == Some(value)
    });
    let patterns = scalar_patterns();
    let capture = if opentide_core::ids::is_hyphenated(value) {
        "tide.uuid"
    } else if patterns.schema.is_match(value) {
        "tide.schema"
    } else if value == "true" || value == "false" {
        "boolean"
    } else if (value.starts_with('"') && value.ends_with('"'))
        || (value.starts_with('\'') && value.ends_with('\''))
    {
        "string"
    } else if in_enum || patterns.technique.is_match(value) {
        "constant"
    } else if patterns.number.is_match(value) {
        "number"
    } else {
        "string"
    };
    push_span(spans, skip, start, end, capture);
}

fn is_yaml_key_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '&' | '-')
}

fn line_key(line: &str) -> Option<(&str, usize, usize)> {
    let body = line.trim_end_matches(['\n', '\r']);
    let indent = body.bytes().take_while(|b| *b == b' ').count();
    let rest = body.get(indent..)?;
    let (key, _) = rest.split_once(':')?;
    if key.is_empty() || !key.chars().all(is_yaml_key_char) {
        return None;
    }
    Some((key, indent, indent + key.len()))
}

fn line_list_item(line: &str) -> Option<(&str, usize)> {
    let body = line.trim_end_matches(['\n', '\r']);
    let indent = body.bytes().take_while(|b| *b == b' ').count();
    let rest = body.get(indent..)?;
    let item = rest.strip_prefix("- ")?;
    Some((item, indent))
}

fn is_block_scalar(rest: &str) -> bool {
    let t = rest.trim();
    t == "|"
        || t == "|-"
        || t == "|+"
        || t == ">"
        || t == ">-"
        || t == ">+"
        || t.starts_with('|')
        || t.starts_with('>')
}

/// A block scalar being read: whether one is open, the indentation of the
/// key that opened it, and whether its body is Markdown.
#[derive(Default)]
struct BlockScalar {
    open: bool,
    indent: usize,
    markdown: bool,
}

impl BlockScalar {
    /// Opens the block scalar of `key`, at `path`, on a line indented `indent`.
    fn start(&mut self, indent: usize, field: Option<&TideField>, path: &str, key: &str) {
        self.open = true;
        self.indent = indent;
        self.markdown =
            field.is_some_and(|field| field.markdown) && !block_is_query_injection(path, key);
    }
}

/// Highlights one non-blank `line` (`body` without its line break) of a
/// block scalar starting at `byte`.
fn highlight_block_line(
    spans: &mut Vec<(ByteSpan, &'static str)>,
    skip: &[ByteSpan],
    byte: usize,
    line: &str,
    body: &str,
    markdown: bool,
) {
    if markdown {
        for (span, cap) in highlight_markdown_line(byte, body) {
            push_span(spans, skip, span.start, span.end, cap);
        }
    } else {
        let indent = line.bytes().take_while(|b| *b == b' ').count();
        let content_start = byte + indent.min(line.len());
        let content_end = byte + body.len();
        push_span(spans, skip, content_start, content_end, "string");
    }
}

/// What highlighting an entry (a key or a list item) needs from the scan of its document.
struct EntryScan<'a> {
    spans: &'a mut Vec<(ByteSpan, &'static str)>,
    skip: &'a [ByteSpan],
    schema: &'a str,
    parent_path: &'a str,
    stack: &'a mut Vec<(usize, String, bool)>,
    block: &'a mut BlockScalar,
    flow: &'a mut flow::Flow,
}

impl EntryScan<'_> {
    /// Highlights the list `item` of the line `body` (without its break)
    /// starting at `byte`, its dash at `item_indent`.
    fn highlight(&mut self, byte: usize, body: &str, item: &str, item_indent: usize) {
        let dash = byte + item_indent;
        push_span(self.spans, self.skip, dash, dash + 1, "punctuation");
        let item_at = item_indent + 2;
        let key = item
            .split_once(':')
            .map(|(key, _)| key)
            .filter(|key| !key.is_empty() && key.chars().all(is_yaml_key_char));
        let Some(key) = key else {
            let path = self.parent_path;
            self.value(byte, body, item_at, path, item_indent);
            return;
        };
        let path = join_field_path(self.parent_path, key);
        let field = lookup_field(self.schema, &path);
        let key_start = byte + item_at;
        let colon_at = key_start + key.len();
        push_span(
            self.spans,
            self.skip,
            key_start,
            colon_at,
            tide_key_capture_at_or(field),
        );
        push_span(
            self.spans,
            self.skip,
            colon_at,
            colon_at + 1,
            "punctuation.delimiter",
        );
        let value = self.value(byte, body, item_at + key.len() + 1, &path, item_at);
        if value == Opens::Block {
            self.block.start(item_indent, field, &path, key);
        }
        if value != Opens::Nothing {
            self.stack.push((item_indent, key.to_string(), true));
        }
    }

    /// Highlights the value at `from` of the line `body`, which starts at
    /// `byte`: a scalar or a flow collection of the field at `path`, whose key
    /// or dash is at column `indent`, and the comment after it.
    fn value(&mut self, byte: usize, body: &str, from: usize, path: &str, indent: usize) -> Opens {
        let mut line = flow::Line {
            spans: self.spans,
            skip: self.skip,
            schema: self.schema,
            byte,
            text: body,
        };
        if self.flow.open(&mut line, from, path, indent) {
            return Opens::Nothing;
        }
        let end = line.end_before_comment(from);
        let value = body.get(from..end).unwrap_or_default();
        if value.trim().is_empty() {
            return Opens::Entries;
        }
        if is_block_scalar(value) {
            return Opens::Block;
        }
        line.scalar(from, end, Some(path));
        Opens::Nothing
    }
}

/// What the lines under a value are.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Opens {
    /// The next entries: the value is whole.
    Nothing,
    /// The entries of the value itself: nothing is on its key's line.
    Entries,
    /// A block scalar's text.
    Block,
}

fn highlight_tide(spec: &HighlightSpec, source: &str, skip: &[ByteSpan]) -> Vec<HighlightToken> {
    let skip = &merged(skip);
    let schema = document_schema_id(source);
    let mut spans = Vec::new();
    let mut stack: Vec<(usize, String, bool)> = Vec::new();
    let mut block = BlockScalar::default();
    let mut flow = flow::Flow::default();
    let mut byte = 0usize;
    for line in yaml_path::lines_inclusive(source) {
        let indent = line.bytes().take_while(|b| *b == b' ').count();
        let trimmed = line.trim();
        let body = line.trim_end_matches(['\n', '\r']);
        let resumed = flow.resume(&mut flow::Line {
            spans: &mut spans,
            skip,
            schema: &schema,
            byte,
            text: body,
        });
        if resumed {
            byte += line.len();
            continue;
        }
        if block.open && !trimmed.is_empty() && indent <= block.indent {
            block.open = false;
            block.markdown = false;
        }

        if !block.open && trimmed.starts_with('#') {
            if let Some(hash) = line.find('#') {
                push_span(&mut spans, skip, byte + hash, byte + body.len(), "comment");
            }
            byte += line.len();
            continue;
        }

        // Block-scalar bodies are literal text, never nested YAML keys.
        if block.open {
            if !trimmed.is_empty() {
                highlight_block_line(&mut spans, skip, byte, line, body, block.markdown);
            }
            byte += line.len();
            continue;
        }

        let is_list = trimmed == "-" || trimmed.starts_with("- ");
        while stack.last().is_some_and(|(open, _, from_item)| {
            if is_list {
                *open > indent || (*open == indent && *from_item)
            } else {
                *open >= indent
            }
        }) {
            stack.pop();
        }
        let parent_path = stack
            .iter()
            .map(|(_, key, _)| key.as_str())
            .collect::<Vec<_>>()
            .join(".");

        let mut scan = EntryScan {
            spans: &mut spans,
            skip,
            schema: &schema,
            parent_path: &parent_path,
            stack: &mut stack,
            block: &mut block,
            flow: &mut flow,
        };
        if let Some((key, key_start, key_end)) = line_key(line) {
            let path = join_field_path(&parent_path, key);
            let field = lookup_field(&schema, &path);
            push_span(
                scan.spans,
                skip,
                byte + key_start,
                byte + key_end,
                tide_key_capture_at_or(field),
            );
            let colon_at = byte + key_end;
            push_span(
                scan.spans,
                skip,
                colon_at,
                colon_at + 1,
                "punctuation.delimiter",
            );
            let value = scan.value(byte, body, key_end + 1, &path, key_start);
            if value == Opens::Block {
                scan.block.start(indent, field, &path, key);
            }
            if value != Opens::Nothing {
                scan.stack.push((indent, key.to_string(), false));
            }
        } else if let Some((item, item_indent)) = line_list_item(line) {
            scan.highlight(byte, body, item, item_indent);
        }

        byte += line.len();
    }
    tokens_from_spans(spec, source, &spans).unwrap_or_default()
}

fn tide_key_capture_at_or(field: Option<&TideField>) -> &'static str {
    match field {
        Some(field) => match field.capture.as_str() {
            "tide.keyword" => "tide.keyword",
            "tide.property" => "tide.property",
            "tide.schema" => "tide.schema",
            _ => "property",
        },
        None => "property",
    }
}

fn object_schema_id(object: &TideObject) -> String {
    if let Some(schema) = object
        .metadata
        .as_ref()
        .and_then(|meta| meta.schema.clone())
    {
        return schema;
    }
    object
        .extra
        .get("meta")
        .and_then(|value| value.node().get("schema"))
        .and_then(|value| value.as_str())
        .unwrap_or("")
        .to_string()
}

/// Whether two paths name one file: separators and a drive letter's case
/// do not count, so `C:\\w\\objects/rules/x.yaml` (a path joined with `/`)
/// and the directory walk's `c:\\w\\objects\\rules\\x.yaml` are the same
/// object, not a `duplicate_id`.
pub fn same_file(a: &str, b: &str) -> bool {
    fn key(path: &str) -> String {
        let mut key = path.replace('\\', "/");
        if let Some((drive, rest)) = key.split_at_mut_checked(1)
            && rest.starts_with(':')
        {
            drive.make_ascii_lowercase();
        }
        key
    }
    a == b || key(a) == key(b)
}

fn key_range(source: &str, key: &str) -> Range {
    if let Some(idx) = source.find(&format!("{key}:")) {
        span_to_range(source, ByteSpan::new(idx, idx + key.len()))
    } else {
        Range::point(0, 0)
    }
}

fn document_symbols(source: &str, object: &TideObject, object_type: &str) -> Vec<DocumentSymbol> {
    let mut out = Vec::new();
    if let Some(name) = &object.name {
        out.push(DocumentSymbol {
            name: name.clone(),
            kind: object_type.to_string(),
            range: key_range(source, "name"),
            detail: object.metadata.as_ref().and_then(|m| m.uuid.clone()),
        });
    }
    out
}

pub fn snippet(kind: &str) -> Option<&'static str> {
    match kind {
        "rule" => Some(rule_template()),
        "objective" => Some(objective_template()),
        "threat" => Some(threat_template()),
        _ => None,
    }
}

/// Index one object file: its identity, its name's range and the UUIDs it
/// names ([`object_refs`]). Ranges are in `source` without a byte-order mark,
/// the text an editor shows.
pub fn index_object(path: &str, source: &str) -> Option<IndexedObject> {
    let source = opentide_core::strip_bom(source);
    index_value(path, source, yaml::parse(source)?)
}

/// [`index_object`] for a file a host has already parsed: `value` is what
/// `source` (without a byte-order mark) holds, and the ranges are found in
/// `source`. The language server indexes the parse `opentide-workspace`
/// made of each file this way, not a second one.
pub fn index_value(path: &str, source: &str, value: NodeRef) -> Option<IndexedObject> {
    // The name's range is placed through the file's line table, not a scan of
    // the file from its start (ADR 0014 §1, #2825).
    opentide_core::with_line_index(source, || index_value_lines(path, source, value))
}

fn index_value_lines(path: &str, source: &str, value: NodeRef) -> Option<IndexedObject> {
    let root = value.node();
    let meta = root.get("metadata")?;
    // The identifier `validate` indexes the object under, and names the owner
    // of its signals by (`signals::owner_uuid`): the `metadata.uuid`, else a
    // top-level `uuid`. A number is a name, as it is there.
    let (uuid, uuid_claimed) = signals::owner_uuid(root)?;
    let uuid = uuid.into_owned();
    let identifier = signals::identifier_of(root).map(std::borrow::Cow::into_owned);
    let schema = meta.get("schema")?.as_str().unwrap_or("").to_string();
    let object_type = schema.split("::").next()?.to_string();
    let name = root.get("name")?.as_str().unwrap_or("").to_string();
    let refs = object_refs(source, root, &uuid);
    Some(IndexedObject::new(IndexEntry {
        path: path.to_string(),
        object_type,
        name_range: name_range(source, &name),
        uuid,
        identifier,
        uuid_claimed,
        name,
        body: value,
        schema,
        refs,
    }))
}

/// The `name` value's range on the key's line, else the key's, else the
/// start of the file.
fn name_range(source: &str, name: &str) -> Range {
    let Some(key) = yaml_path::key_span(source, &["name"]) else {
        return Range::point(0, 0);
    };
    // A key's span ends where its text does.
    debug_assert!(source.is_char_boundary(key.end), "{key:?}");
    let Some(after) = source.get(key.end..) else {
        return span_to_range(source, key);
    };
    let line = after
        .find(['\n', '\r'])
        .map_or(after, |end| after.split_at(end).0);
    let span = (!name.is_empty())
        .then(|| line.find(name))
        .flatten()
        .map_or(key, |i| {
            ByteSpan::new(key.end + i, key.end + i + name.len())
        });
    span_to_range(source, span)
}

/// The object a reference to `uuid` names among `workspace`, as `validate`'s `Index::object`
/// finds it (RFC 0011): by its identifier ([`IndexEntry::identifier`]), the object that writes
/// exactly `uuid` (the later of two that do, as `validate` keeps the later file's object under
/// a key), else the first, in the order of `workspace`, that writes it in another case (ASCII
/// letters compare without regard to case). `family` limits the search to the objects of that
/// schema family.
pub(crate) fn named_object<'a>(
    workspace: &'a [IndexedObject],
    family: Option<&str>,
    uuid: &str,
) -> Option<&'a IndexedObject> {
    let mut exact = None;
    let mut first_folded = None;
    for object in workspace
        .iter()
        .filter(|o| family.is_none_or(|family| o.object_type == family))
    {
        let Some(identifier) = object.identifier.as_deref() else {
            continue;
        };
        if identifier == uuid {
            exact = Some(object);
        } else if first_folded.is_none() && opentide_core::ids::same_case(identifier, uuid) {
            first_folded = Some(object);
        }
    }
    exact.or(first_folded)
}

/// The objects of `workspace` other than `uuid`'s own whose body names it in any case, from the
/// references kept in the index.
pub fn find_refs<'a>(workspace: &'a [IndexedObject], uuid: &str) -> Vec<&'a IndexedObject> {
    workspace
        .iter()
        .filter(|o| {
            !o.identifier
                .as_deref()
                .is_some_and(|id| opentide_core::ids::same_case(id, uuid))
                && o.names(uuid)
        })
        .collect()
}

/// The object `uuid` names, as a reference finds it (`named_object`).
pub fn definition<'a>(workspace: &'a [IndexedObject], uuid: &str) -> Option<&'a IndexedObject> {
    named_object(workspace, None, uuid)
}

pub fn workspace_symbols<'a>(
    workspace: &'a [IndexedObject],
    query: &str,
) -> Vec<&'a IndexedObject> {
    let q = query.to_ascii_lowercase();
    workspace
        .iter()
        .filter(|o| {
            o.name.to_ascii_lowercase().contains(&q)
                || o.uuid.to_ascii_lowercase().contains(&q)
                || o.object_type.to_ascii_lowercase().contains(&q)
        })
        .collect()
}

#[cfg(test)]
mod same_uuid_tests;

#[cfg(test)]
mod tests;
