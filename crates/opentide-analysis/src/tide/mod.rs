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
pub(crate) mod google_secops;
mod harfanglab_sigma;
mod injection;
mod intel;
mod microsoft_defender;
mod microsoft_defender_nrt;
mod outline;
mod parts;
mod placeholder;
mod refs;
mod signals;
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
mod yaml_keys;
mod yaml_path;
mod yaml_scalar;
mod yara;

use opentide_core::node::{repair, span_map};
use opentide_core::tree::{Node, NodeRef, Value};
use opentide_core::{ByteSpan, Diagnostic, LanguageId, Range, span_to_range};
use opentide_highlight::{
    HighlightSpec, HighlightToken, Profile, Setting, TideField, TideFieldRef,
    highlight_markdown_line, tide_field_at, tokens_from_spans,
};
use opentide_schema::platforms::PlatformId;
use regex::Regex;
use std::collections::{BTreeMap, HashMap};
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
        // LEQL is not one of the analysis languages yet (#5159): the block's
        // model checks the query.
        PlatformId::Elastic | PlatformId::Rapid7 => None,
    }
}

/// A query block extracted from a YAML document, with indent-stripped text and
/// a mapper back onto host coordinates.
#[derive(Debug, Clone)]
pub struct InjectedQuery {
    pub language: LanguageId,
    /// The platform the query runs on: the block's for a rule query, the
    /// entry's `system` for a hunt. It picks the query's KQL, Lucene or YARA
    /// dialect.
    pub platform: PlatformId,
    /// YAML path of the query, list items by index:
    /// `["configurations", "sentinel", "query"]`,
    /// `["response", "procedure", "searches", "0", "query"]`.
    pub field_path: Vec<String>,
    /// The query's text. The queries that name one scalar by an alias share it and its map, so
    /// a file costs no more than it holds, however many do (#4744).
    pub inner: Arc<str>,
    /// Maps inner byte offset → host byte offset: where the byte starts.
    /// A decoded escape (`\u00e9`) maps the bytes of its character onto
    /// the escape's first source bytes, one each; [`Self::host_end`] says
    /// where it stops.
    pub host_map: Arc<[usize]>,
    /// The source text of each escape a scalar the query reads decodes
    /// (`\u00e9`, `\x41`), sorted by start: what `host_map` cannot say,
    /// since it maps the escape's decoded bytes onto its first bytes alone.
    pub escapes: Arc<[ByteSpan]>,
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
    /// Whether it may be inside a flow collection, where `,` and brackets
    /// end a plain scalar.
    pub flow: bool,
}

impl ScalarPlace {
    /// The place of the scalar that is the value of `key` in `source`;
    /// `None` when there is none, or it is not known.
    pub(crate) fn of(source: &str, key: &yaml_keys::YamlKey) -> Option<Self> {
        key.place(&key.read(source)?)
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
    let edited = if place.flow {
        format!("{{k: {before}{written}{after}\n}}")
    } else {
        let indent = " ".repeat(place.indent);
        format!("{indent}k: {before}{written}{after}\n")
    };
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
            // A scalar aliases name is read once, not once for each of them.
            let mut seen = std::collections::BTreeSet::new();
            let mut places: Vec<(ScalarPlace, ScalarStyle)> = yaml_keys::mapping_keys(source)
                .iter()
                .filter(|key| key.scalar.is_some_and(|at| seen.insert(at)))
                .filter_map(|key| Some((ScalarPlace::of(source, key)?, key.style(source)?)))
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
    /// Whether the query's map leads to where its text is written. False for a loaded query
    /// that does not read back in place (#4720): it is checked, and its findings are on its key.
    #[must_use]
    pub fn is_placed(&self) -> bool {
        self.style == ScalarStyle::Assembled || self.place.is_some()
    }

    /// Whether the query is a rule block's, not a hunt's search (ADR 0015 §4).
    pub(crate) fn is_rule(&self) -> bool {
        self.field_path.first().map(String::as_str) == Some("configurations")
    }

    /// The setting the query is read under: its platform names the dialect,
    /// and its place the profile, a rule's or a hunt's (ADR 0015 §4). The
    /// editor hooks read it whole; the checks add the stack.
    pub(crate) fn editor_setting(&self) -> Setting<'_> {
        Setting {
            platform: self.platform.as_str(),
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
        if !self.is_placed() {
            return Vec::new();
        }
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
        if !inj.is_placed() {
            continue;
        }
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
    let source = opentide_core::strip_bom(source);
    let root = yaml::parse(source);
    injection::injections_of(source, root.as_ref().map(NodeRef::node))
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
    let root = yaml::root_of(document);
    let injections = injection::injections_of(source, Some(root.node()));
    if injections.is_empty() {
        return Vec::new();
    }
    opentide_core::with_line_index(source, || {
        let Some(object) = TideObject::from_node(source, root.node()) else {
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
    let root = root.as_ref().map(NodeRef::node);
    let Some((root, object)) =
        root.and_then(|root| Some((root, TideObject::from_node(input.source, root)?)))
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
    let injections = injection::injections_of(input.source, Some(root));
    let mut skip: Vec<ByteSpan> = injections
        .iter()
        .flat_map(InjectedQuery::host_spans)
        .collect();
    // The fields with a syntax of their own (a condition, a message template, #1919) are
    // coloured by their lexer, not as one string.
    let fields = field_tokens::field_spans(input.source, root);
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
        if !carried(source, root, ELASTIC_QUERY) {
            out.extend(elastic::dataset_declarations(source, block));
        }
        if object_type == "rule" {
            out.extend(elastic::block_advisories(source, root, workspace));
        }
    }
    if let Some(block) = configurations.and_then(|c| c.get("sysdig")) {
        let carried = carried(source, root, SYSDIG_CONDITION);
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
    let root = yaml::parse(source);
    queries_of(source, root.as_ref().map(NodeRef::node), elastic_tenants)
}

/// [`analyze_queries`] of the text `document` was read from, on its tree: the
/// text is not parsed again (#4806).
pub fn analyze_queries_parsed(
    document: &opentide_core::node::Document,
    elastic_tenants: &[ElasticTenant],
) -> Vec<QueryAnalysis> {
    let root = yaml::root_of(document);
    queries_of(document.source(), Some(root.node()), elastic_tenants)
}

/// [`analyze_queries`] on the object whose tree is `root`: `None` for a text
/// the loader refuses.
fn queries_of(
    source: &str,
    root: Option<Node<'_>>,
    elastic_tenants: &[ElasticTenant],
) -> Vec<QueryAnalysis> {
    // The object is read for its queries' blocks: most objects of a
    // workspace (its threats, its objectives) carry no query.
    let injections = injection::injections_of(source, root);
    if injections.is_empty() {
        return Vec::new();
    }
    opentide_core::with_line_index(source, || {
        let configurations = root
            .and_then(|root| TideObject::from_node(source, root))
            .and_then(|object| object.configurations);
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

/// Whether a query of `source`, which loads as `root`, (not a placeholder) is at `path`, and so
/// carries the block findings [`attach_to_queries`] gives it.
fn carried(source: &str, root: Node<'_>, path: [&str; 3]) -> bool {
    injection::injections_of(source, Some(root))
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
    let mut coloured = std::collections::BTreeSet::new();
    let mut engines = SharedResults::of(&injections);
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
            (secops.as_ref(), &mut secops_block),
            &mut engines,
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
                flow: false,
            }));
            diagnostics.extend(
                found
                    .into_iter()
                    .map(|d| remap_diagnostic(source, (&lines, &inner), &inj, d, &mut budget)),
            );
            diagnostics.extend(extra);
            diagnostics.extend(folded::folded_comments(source, &inj, &query_tokens));
        }
        // Text that is read more than once, by an alias, is coloured once: a query another one
        // reads too, or a value two parts of an assembled one share.
        let first = inj.place.is_none_or(|place| coloured.insert(place.start));
        let assembled = inj.place.is_none();
        let mut parts = std::collections::BTreeSet::new();
        let tokens = query_tokens
            .iter()
            .filter(|_| first)
            .filter_map(|t| remap_token(&lines, &inj, t))
            .filter(|t| !assembled || parts.insert((t.span.start, t.span.end)))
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
        LanguageId::Kuery => inj.platform == PlatformId::Elastic,
        _ => false,
    }
}

/// The Elastic stack `inj` is checked for. Hunts have no tenants; only the rule block's ES|QL is
/// targeted, and the Elastic block's Kibana KQL (its embedded `not` is text from 9.6, #3124;
/// OpenSearch's dashboards run no Kibana).
fn stack_of(
    configurations: Option<Node<'_>>,
    elastic_tenants: &[ElasticTenant],
    inj: &InjectedQuery,
) -> Option<String> {
    (inj.is_rule() && stack_targeted(inj))
        .then(|| {
            elastic::stack_target(
                configurations.and_then(|c| c.get("elastic")),
                elastic_tenants,
            )
        })
        .flatten()
        .map(|target| target.to_string())
}

/// Whether `inj` is an item of a correlation rule's `sub_queries`.
fn is_sub_query(inj: &InjectedQuery) -> bool {
    inj.field_path
        .iter()
        .any(|segment| segment == "sub_queries")
}

/// A SentinelOne correlation sub-query, which has two checks a rule body has not.
fn s1ql_sub_query(text: &str) -> opentide_highlight::AnalyzeResult {
    opentide_s1ql::analyze_with(text, &opentide_s1ql::Context::SUB_QUERY)
}

/// The engines' results on the scalars more than one query of a file reads, by an alias: each
/// is analysed once for a language and a setting, not once for each query that names it (#4744).
struct SharedResults {
    /// Where the scalars start that more than one query reads.
    shared: std::collections::BTreeSet<usize>,
    results: HashMap<SharedSetting, opentide_highlight::AnalyzeResult>,
}

/// All that an engine's result on a scalar depends on.
#[derive(PartialEq, Eq, Hash)]
struct SharedSetting {
    scalar: usize,
    language: LanguageId,
    platform: PlatformId,
    rule: bool,
    sub_query: bool,
    stack: Option<String>,
}

impl SharedResults {
    fn of(injections: &[InjectedQuery]) -> Self {
        let mut seen = std::collections::BTreeSet::new();
        Self {
            shared: injections
                .iter()
                .filter_map(|inj| inj.place)
                .map(|place| place.start)
                .filter(|start| !seen.insert(*start))
                .collect(),
            results: HashMap::new(),
        }
    }

    /// The result on `inj` under the Elastic `stack`: `analyze`'s, or the one it gave another
    /// query of the same scalar and setting.
    fn of_query(
        &mut self,
        inj: &InjectedQuery,
        stack: Option<&str>,
        analyze: impl FnOnce() -> opentide_highlight::AnalyzeResult,
    ) -> opentide_highlight::AnalyzeResult {
        let analyze = || {
            #[cfg(test)]
            ANALYZED_BYTES.with(|bytes| bytes.set(bytes.get() + inj.inner.len()));
            analyze()
        };
        let Some(place) = inj.place.filter(|place| self.shared.contains(&place.start)) else {
            return analyze();
        };
        let setting = SharedSetting {
            scalar: place.start,
            language: inj.language,
            platform: inj.platform,
            rule: inj.is_rule(),
            sub_query: is_sub_query(inj),
            stack: stack.map(str::to_owned),
        };
        self.results.entry(setting).or_insert_with(analyze).clone()
    }
}

#[cfg(test)]
thread_local! {
    /// The bytes this thread gave the engines for the queries of Tide objects: the work count
    /// `a_query_many_entries_name_is_analysed_once` holds to its bound.
    pub(crate) static ANALYZED_BYTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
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
    (secops, secops_block): (
        Option<&google_secops::Assembled>,
        &mut Option<Vec<Diagnostic>>,
    ),
    engines: &mut SharedResults,
    inj: &InjectedQuery,
    extra: &mut Vec<Diagnostic>,
) -> (Vec<Diagnostic>, Vec<HighlightToken>) {
    // A block's query is a rule, a hunt's search is not (ADR 0015 §4);
    // the platform (the block's key, the hunt's `system`) names the
    // dialect.
    let rule = inj.is_rule();
    let stack = stack_of(configurations, elastic_tenants, inj);
    let setting = Setting {
        stack: stack.as_deref(),
        ..inj.editor_setting()
    };
    // `LanguageId` is non-exhaustive: Tide YAML, a configuration file and a language
    // this crate does not analyse yet have no engine, so no findings or tokens.
    let mut checked = || {
        engines.of_query(inj, stack.as_deref(), || {
            engines::engine(inj.language)
                .map(|engine| engine.analyze_for(&inj.inner, &setting))
                .unwrap_or_default()
        })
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
            let indices = (opentide_lucene::Dialect::for_platform(inj.platform.as_str())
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
                .filter_map(|d| yara::on_assembled(inj, &inner_lines, configurations, d))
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
        LanguageId::S1ql if is_sub_query(inj) => {
            let r = engines.of_query(inj, None, || s1ql_sub_query(&inj.inner));
            (r.diagnostics, r.tokens)
        }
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
    if rule && inj.language == LanguageId::Spl && inj.platform == PlatformId::Splunk {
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

/// Whether `edit` of `source` holds the very text of `from..to` of an assembled query, and is so
/// where a fix for it goes. The pieces of such a query have no place of their own to read an
/// edited one back from, and one that does not read in place has every byte on its key (#4720):
/// a fix there would replace the key.
fn written_as_read(
    source: &str,
    inj: &InjectedQuery,
    (from, to): (usize, usize),
    edit: ByteSpan,
) -> bool {
    // An insertion replaces nothing: the character it goes before, or after, tells the place.
    let same = |inner: std::ops::Range<usize>, host: std::ops::Range<usize>| {
        !inner.is_empty()
            && inj
                .inner
                .get(inner)
                .is_some_and(|text| source.get(host) == Some(text))
    };
    if from < to {
        return same(from..to, edit.start..edit.end);
    }
    let after = inj
        .inner
        .get(from..)
        .and_then(|text| text.chars().next())
        .map_or(0, char::len_utf8);
    let before = inj
        .inner
        .get(..from)
        .and_then(|text| text.chars().next_back())
        .map_or(0, char::len_utf8);
    same(from..from + after, edit.start..edit.start + after)
        || same(
            from - before..from,
            edit.start.saturating_sub(before)..edit.start,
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
    let span = if inj.is_placed() {
        remap_span(inj, ByteSpan::new(start, end))
    } else {
        inj.host_span
    };
    d.range = lines.range(span);
    // The engine suggests query text; the file holds it in a YAML scalar:
    // the fix is written for the scalar and kept only when the edited file
    // reads back as the engine's fixed query (#3125).
    d.suggestion = d.suggestion.and_then(|text| {
        let (from, to) = edit_span(&d.code, &inj.inner, start, end);
        let edit = remap_span(inj, ByteSpan::new(from, to));
        let expected = format!("{}{text}{}", inj.inner.get(..from)?, inj.inner.get(to..)?);
        if inj.style == ScalarStyle::Assembled && !written_as_read(source, inj, (from, to), edit) {
            return None;
        }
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
    if !inj.is_placed() || inj.is_synthetic(token.span.start) {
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

fn lookup_field(schema: &str, path: &str) -> Option<TideFieldRef> {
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
        [field] => Some(field.clone()),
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
            tide_key_capture_at_or(field.as_deref()),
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
            self.block.start(item_indent, field.as_deref(), &path, key);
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
                tide_key_capture_at_or(field.as_deref()),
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
                scan.block.start(indent, field.as_deref(), &path, key);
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
mod same_uuid_tests {
    use super::{definition, find_refs, index_object};
    use opentide_core::ids::same_case as same_uuid;

    const A: &str = "0000abcd-0000-4000-8001-00000000000a";

    /// An objective that lists the threat `threats` names and a rule that names `model`, each
    /// reference as written, and the threat itself.
    fn workspace(threats: &str, model: &str) -> Vec<super::IndexedObject> {
        [
            (
                "/w/t.yaml",
                format!("name: T\nmetadata:\n  uuid: {A}\n  schema: threat::1.0\n"),
            ),
            (
                "/w/o.yaml",
                format!(
                    "name: O\nmetadata:\n  uuid: 0000abcd-0000-4000-8002-00000000000b\n  schema: objective::1.0\nobjective:\n  threats: [{threats}]\n"
                ),
            ),
            (
                "/w/r.yaml",
                format!(
                    "name: R\nmetadata:\n  uuid: 0000abcd-0000-4000-8003-00000000000c\n  schema: rule::1.0\ndetection_model: {model}\n"
                ),
            ),
        ]
        .iter()
        .map(|(path, text)| index_object(path, text).unwrap())
        .collect()
    }

    /// RFC 0011: every UUID comparison ignores case, so the editor's definition, references and
    /// the object that names it agree with `validate` (#4071).
    #[test]
    fn a_reference_in_another_case_is_found_by_definition_and_references() {
        assert!(same_uuid(A, &A.to_uppercase()));
        assert!(!same_uuid(A, "0000abce-0000-4000-8001-00000000000a"));
        let workspace = workspace(&A.to_uppercase(), "0000ABCD-0000-4000-8002-00000000000B");
        // The upper-case reference finds its object, and the threat is named by the objective.
        assert_eq!(
            definition(&workspace, &A.to_uppercase()).unwrap().path,
            "/w/t.yaml"
        );
        let named: Vec<&str> = find_refs(&workspace, A)
            .iter()
            .map(|o| o.path.as_str())
            .collect();
        assert_eq!(named, ["/w/o.yaml"]);
        // And a lower-case lookup of the objective finds the rule that names it in capitals.
        let named: Vec<&str> = find_refs(&workspace, "0000abcd-0000-4000-8002-00000000000b")
            .iter()
            .map(|o| o.path.as_str())
            .collect();
        assert_eq!(named, ["/w/r.yaml"]);
    }

    /// RFC 0011: a reference is never trimmed, so a quoted value with blanks around a UUID names
    /// nothing: not for the definition, not for the references of the object, not for the hover.
    #[test]
    fn a_padded_reference_names_nothing() {
        let padded = format!("' {A} '");
        let workspace = workspace(&padded, "' 0000abcd-0000-4000-8002-00000000000b '");
        assert!(definition(&workspace, &format!(" {A} ")).is_none());
        assert!(definition(&workspace, &format!("{A}\t")).is_none());
        assert!(definition(&workspace, A).is_some());
        // The objective that lists ` A ` does not name the threat `A`, and the rule does not name
        // its objective.
        assert!(find_refs(&workspace, A).is_empty());
        assert!(find_refs(&workspace, "0000abcd-0000-4000-8002-00000000000b").is_empty());
        // The hover on the UUID inside the padded value shows no object, and the same value
        // without its blanks does.
        let hover = |model: &str| {
            let source = format!("name: R\ndetection_model: {model}\n");
            let at = source
                .to_ascii_lowercase()
                .find("0000abcd-0000-4000-8002")
                .unwrap()
                + 4;
            crate::tide::hover_tide(&source, at, &workspace).unwrap_or_default()
        };
        assert!(hover("0000abcd-0000-4000-8002-00000000000b").starts_with("**O**"));
        assert!(hover("0000ABCD-0000-4000-8002-00000000000B").starts_with("**O**"));
        let md = hover("' 0000abcd-0000-4000-8002-00000000000b '");
        assert!(md.starts_with("**Detection Model**"), "{md}");
        assert!(
            hover("\"0000abcd-0000-4000-8002-00000000000b \"").starts_with("**Detection Model**")
        );
        // A double-quoted value spells its blanks with escapes: the source holds no blank, the
        // value parsed does, and the hover goes by the value.
        for model in [
            "\"\\t0000abcd-0000-4000-8002-00000000000b\"",
            "\"0000abcd-0000-4000-8002-00000000000b\\n\"",
            "\"\\x200000abcd-0000-4000-8002-00000000000b\"",
            "\"0000abcd-0000-4000-8002-00000000000b\\u0020\"",
        ] {
            let md = hover(model);
            assert!(md.starts_with("**Detection Model**"), "{model}: {md}");
        }
        // An escape that spells a letter of the UUID leaves it whole.
        let md = hover("\"\\x30000abcd-0000-4000-8002-00000000000b\"");
        assert!(md.starts_with("**O**"), "{md}");
    }

    /// A UUID inside a reference is whole or not by what the reference parses to: an escaped
    /// blank is a blank, another spelling of the same text in the file is not the reference,
    /// and a byte-order mark or a wide character before the value moves no offset.
    #[test]
    fn an_escaped_or_repeated_reference_is_judged_by_its_own_value() {
        let uuid = "0000abcd-0000-4000-8002-00000000000b";
        let at_last = |source: &str| source.rfind(uuid).unwrap() + 4;
        for model in [
            format!("\"\\t{uuid}\""),
            format!("\"{uuid}\\n\""),
            format!("\"\\x20{uuid}\""),
            format!("\"{uuid}\\u0020\""),
            format!("'\u{a0}{uuid}'"),
            format!("\" {uuid}\""),
        ] {
            for head in ["", "\u{feff}", "\u{feff}# \u{1f600} \u{e9}\n"] {
                let source = format!("{head}name: R\ndetection_model: {model}\n");
                let whole = crate::tide::is_whole_reference(&source, at_last(&source), uuid);
                // A no-break space is no blank to the loader: the value is a name of its own.
                assert!(!whole, "{head:?} {model}");
            }
        }
        // The value is the UUID though the text spells it with an escape.
        let spelled = format!(
            "name: R\ndetection_model: \"{}\"\n",
            uuid.replacen('0', "\\x30", 1)
        );
        let at = spelled.find("000abcd").unwrap() + 3;
        assert!(crate::tide::is_whole_reference(&spelled, at, uuid));
        // The same text in a description is not the reference's: the description's UUID is
        // nobody's, and the reference's own is padded.
        let source =
            format!("name: R\ndescription: |\n  \t{uuid}\ndetection_model: \"\\t{uuid}\"\n");
        let described = source.find(uuid).unwrap() + 4;
        assert!(crate::tide::is_whole_reference(&source, described, uuid));
        assert!(!crate::tide::is_whole_reference(
            &source,
            at_last(&source),
            uuid
        ));
        // Whole ones stay whole behind the same prefixes.
        for model in [uuid.to_owned(), format!("\"{uuid}\""), format!("'{uuid}'")] {
            for head in ["", "\u{feff}", "\u{feff}# \u{1f600} \u{e9}\n"] {
                let source = format!("{head}name: R\ndetection_model: {model}\n");
                assert!(
                    crate::tide::is_whole_reference(&source, at_last(&source), uuid),
                    "{head:?} {model}"
                );
            }
        }
    }

    /// Document links and inlay hints follow the same rule: a UUID inside a reference that is
    /// more than the UUID links to nothing and shows no hint, however the blanks are written;
    /// the same UUID in a description does, and so does the reference without its blanks.
    #[test]
    fn links_and_hints_skip_a_padded_reference() {
        let uuid = "0000abcd-0000-4000-8002-00000000000b";
        let workspace = workspace(A, uuid);
        let rule = |model: &str| {
            format!(
                "name: R\nmetadata:\n  uuid: 0000abcd-0000-4000-8003-00000000000c\n  schema: rule::1.0\ndescription: see {uuid}\ndetection_model: {model}\n"
            )
        };
        let held = |model: &str| {
            let source = rule(model);
            let named = |at: usize| (at, at + uuid.len());
            let links = super::document_links(&source, &workspace);
            let hints = super::inlay_hints(&source, &workspace);
            let described = source.find(uuid).unwrap();
            // The description's UUID names the objective in both, whatever the field holds.
            assert!(
                links
                    .iter()
                    .any(|l| (l.span.start, l.span.end) == named(described))
            );
            assert!(hints.iter().any(|h| h.path == "/w/o.yaml"));
            let field = source.rfind(uuid).unwrap();
            let linked = links
                .iter()
                .any(|l| (l.span.start, l.span.end) == named(field));
            let end = opentide_core::offset_to_position(&source, field + uuid.len());
            let hinted = hints.iter().any(|h| h.position == end);
            assert_eq!(linked, hinted, "{model}");
            linked
        };
        assert!(held(uuid));
        assert!(held(&uuid.to_uppercase()));
        assert!(held(&format!("'{uuid}'")));
        for model in [
            format!("' {uuid}'"),
            format!("\"{uuid} \""),
            format!("\"\\t{uuid}\""),
            format!("\"{uuid}\\n\""),
            format!("\"\\x20{uuid}\""),
        ] {
            assert!(!held(&model), "{model}");
        }
    }

    #[test]
    fn a_uuid_is_a_whole_reference_or_no_reference_at_all() {
        let uuid = "0000abcd-0000-4000-8002-00000000000b";
        let whole = |model: &str| {
            let source = format!("name: R\ndetection_model: {model}\n");
            let at = source.to_ascii_lowercase().find(uuid).unwrap() + 4;
            crate::tide::is_whole_reference(&source, at, uuid)
        };
        assert!(whole(uuid));
        assert!(whole(&uuid.to_uppercase()));
        assert!(whole(&format!("'{uuid}'")));
        assert!(!whole(&format!("' {uuid} '")));
        assert!(!whole(&format!("\"{uuid} \"")));
        // A UUID in a field that is no reference is nobody's: it is not refused.
        let source = format!("name: R\ndescription: see {uuid}\n");
        assert!(crate::tide::is_whole_reference(
            &source,
            source.find(uuid).unwrap() + 4,
            uuid
        ));
        // Nor is one in a buffer that does not parse.
        let broken = format!("name: [\ndetection_model: ' {uuid} '\n");
        assert!(crate::tide::is_whole_reference(
            &broken,
            broken.find(uuid).unwrap() + 4,
            uuid
        ));
    }

    /// One ASCII fold, with `validate`: `x-\u{c9}` and `x-\u{e9}` are two UUIDs, and a capital
    /// ASCII letter is the small one.
    #[test]
    fn only_ascii_letters_compare_without_regard_to_case() {
        assert!(same_uuid("ABC", "abc"));
        assert!(same_uuid("x-\u{c9}", "X-\u{c9}"));
        assert!(!same_uuid("x-\u{c9}", "x-\u{e9}"));
        let one = index_object(
            "/w/a.yaml",
            "name: A\nmetadata:\n  uuid: x-\u{c9}\n  schema: threat::1.0\n",
        )
        .unwrap();
        let workspace = [one];
        assert!(definition(&workspace, "X-\u{c9}").is_some());
        assert!(definition(&workspace, "x-\u{e9}").is_none());
        assert!(crate::tide::uuid_span("uuid: x-\u{c9}", "X-\u{c9}").is_some());
        assert!(crate::tide::uuid_span("uuid: x-\u{c9}", "x-\u{e9}").is_none());
    }

    /// A file that writes a top-level `uuid` and a `metadata.uuid` is the object of the top-level
    /// one to a reference (`validate` indexes it under that): the editor's definition, links and
    /// inlay hints agree, and `metadata.uuid` names no object.
    #[test]
    fn a_reference_finds_the_identifier_not_the_metadata_uuid() {
        const TOP: &str = "0000abcd-0000-4000-8001-0000000000a1";
        let both = index_object(
            "/w/t.yaml",
            &format!("name: T\nuuid: {TOP}\nmetadata:\n  uuid: {A}\n  schema: threat::1.0\n"),
        )
        .unwrap();
        let rule = |model: &str| {
            format!(
                "name: R\nmetadata:\n  uuid: 0000abcd-0000-4000-8003-00000000000c\n  schema: rule::1.0\ndetection_model: {model}\n"
            )
        };
        let workspace = [both];
        assert_eq!(workspace[0].uuid, A);
        assert_eq!(workspace[0].identifier.as_deref(), Some(TOP));
        assert_eq!(
            definition(&workspace, &TOP.to_uppercase()).unwrap().path,
            "/w/t.yaml"
        );
        assert!(definition(&workspace, A).is_none());
        let links = |model: &str| super::document_links(&rule(model), &workspace);
        assert_eq!(links(&TOP.to_uppercase()).len(), 1);
        assert!(links(A).is_empty());
        let hints = |model: &str| super::inlay_hints(&rule(model), &workspace);
        assert_eq!(hints(TOP)[0].uuid, TOP);
        assert!(hints(A).is_empty());
        // Whoever names the identifier uses the object; the claimed UUID is named by none.
        assert!(find_refs(&workspace, TOP).is_empty());
    }
}

#[cfg(test)]
mod tests {
    use super::PlatformId;
    use super::{
        ByteSpan, InjectedQuery, LanguageId, ScalarStyle, ShownStyles, add_splunk_macro_findings,
        merged, overlaps, push_span, stack_targeted, with_splunk_macros,
    };
    use opentide_core::Diagnostic;
    use opentide_core::splunk_macros::{Macro, MacroWorkspace, Origin, Sharing, Tenant};
    use std::sync::Arc;

    fn injected(language: LanguageId, platform: &str, search: &str) -> InjectedQuery {
        InjectedQuery {
            language,
            platform: PlatformId::parse(platform).unwrap(),
            field_path: ["configurations", platform, "query"]
                .map(str::to_owned)
                .to_vec(),
            inner: search.into(),
            host_map: (0..search.len()).collect(),
            escapes: Vec::new().into(),
            host_span: ByteSpan::new(0, search.len()),
            parts: Vec::new(),
            style: ScalarStyle::Plain,
            place: None,
        }
    }

    /// The Elastic stack's version is for ES|QL and the Elastic block's Kibana KQL alone.
    #[test]
    fn the_stack_version_targets_esql_and_the_elastic_blocks_kuery() {
        let targeted =
            |language, platform| stack_targeted(&injected(language, platform, "process.name : x"));
        assert!(targeted(LanguageId::Esql, "elastic"));
        assert!(targeted(LanguageId::Kuery, "elastic"));
        assert!(!targeted(LanguageId::Kuery, "splunk"));
        assert!(!targeted(LanguageId::Eql, "elastic"));
        assert!(!targeted(LanguageId::Lucene, "elastic"));
        assert!(!targeted(LanguageId::Kql, "sentinel"));
    }

    /// A workspace of one tenant with one macro, `known`.
    fn macros() -> Arc<MacroWorkspace> {
        Arc::new(MacroWorkspace {
            macros: vec![Macro {
                name: "known".into(),
                args: Vec::new(),
                definition: "index=main".into(),
                iseval: false,
                validation: String::new(),
                description: String::new(),
                app: None,
                sharing: Sharing::App,
                tenants: vec!["prod".into()],
                origin: Origin::File(0),
            }]
            .into(),
            tenants: vec![Tenant {
                name: "prod".into(),
                app: "search".into(),
            }],
            snapshots: std::collections::BTreeMap::new(),
            path: "splunk.toml".into(),
        })
    }

    fn macro_findings(language: LanguageId, platform: &str, rule: bool) -> Vec<Diagnostic> {
        let inj = injected(language, platform, "`missing` | stats count");
        let mut found = Vec::new();
        with_splunk_macros(Some(macros()), || {
            add_splunk_macro_findings(None, &inj, rule, &mut found);
        });
        found
    }

    /// A Splunk rule's search, and only that, has its macro calls resolved:
    /// not a hunt's search, not another language's query, not another
    /// platform's block, each of which has a backtick call all the same.
    #[test]
    fn only_a_splunk_rules_spl_search_has_its_macro_calls_resolved() {
        let found = macro_findings(LanguageId::Spl, "splunk", true);
        let codes: Vec<&str> = found.iter().map(|d| d.code.as_str()).collect();
        assert_eq!(codes, ["splunk_macro_unknown"]);
        assert_eq!(found[0].range.start.character, 0);
        // A hunt's search.
        assert!(macro_findings(LanguageId::Spl, "splunk", false).is_empty());
        // Another language on the Splunk platform.
        assert!(macro_findings(LanguageId::Kql, "splunk", true).is_empty());
        // The same language of another platform's block.
        assert!(macro_findings(LanguageId::Spl, "sentinel", true).is_empty());
        // Neither: another platform's language, a rule or not.
        assert!(macro_findings(LanguageId::Kql, "sentinel", true).is_empty());
        assert!(macro_findings(LanguageId::Kql, "sentinel", false).is_empty());
    }

    /// #3489: the styles of a file's scalars are read when a suggestion is
    /// shown, not when the file's findings are placed: `validate` and `lint`
    /// build them for every rule file, most of which have no suggestion.
    #[test]
    fn shown_styles_read_the_source_only_when_a_suggestion_is_shown() {
        let source = "query: \"a\\tb\"\n";
        let styles = ShownStyles::new(source);
        assert!(styles.places.get().is_none());
        assert_eq!(styles.shown(10, "x\\ty"), "x\ty");
        assert!(styles.places.get().is_some());
    }

    /// #3220: `push_span` reads the neighbours of a span, not all of them;
    /// it keeps what the scan of every span kept, whatever the order the
    /// spans come in and whatever `skip` holds (empty, nested, touching).
    #[test]
    fn push_span_keeps_what_the_scan_of_every_span_kept() {
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = |below: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            usize::try_from(seed % below as u64).unwrap_or(0)
        };
        for _ in 0..2_000 {
            let skip: Vec<ByteSpan> = (0..next(6))
                .map(|_| {
                    let start = next(40);
                    ByteSpan::new(start, start + next(8))
                })
                .collect();
            let joined = merged(&skip);
            let mut fast: Vec<(ByteSpan, &'static str)> = Vec::new();
            let mut slow: Vec<(ByteSpan, &'static str)> = Vec::new();
            for _ in 0..next(30) {
                let start = next(48);
                let end = start + next(6);
                push_span(&mut fast, &joined, start, end, "string");
                let blocked = skip.iter().any(|s| start < s.end && end > s.start)
                    || slow.iter().any(|(s, _)| start < s.end && end > s.start);
                if start < end && !blocked {
                    slow.push((ByteSpan::new(start, end), "string"));
                }
            }
            slow.sort_by_key(|(span, _)| span.start);
            assert_eq!(fast, slow, "skip {skip:?}");
            for start in 0..50 {
                for end in start..start + 4 {
                    assert_eq!(
                        overlaps(&joined, start, end),
                        skip.iter().any(|s| start < s.end && end > s.start),
                        "{start}..{end} in {skip:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn push_span_takes_a_span_that_touches_its_neighbours() {
        let mut spans = vec![(ByteSpan::new(0, 2), "a"), (ByteSpan::new(8, 10), "c")];
        push_span(&mut spans, &[], 2, 8, "b");
        assert_eq!(
            spans,
            [
                (ByteSpan::new(0, 2), "a"),
                (ByteSpan::new(2, 8), "b"),
                (ByteSpan::new(8, 10), "c")
            ]
        );
        push_span(&mut spans, &[], 1, 3, "x");
        push_span(&mut spans, &[], 7, 9, "x");
        push_span(&mut spans, &[], 2, 8, "x");
        push_span(&mut spans, &[], 3, 3, "x");
        assert_eq!(spans.len(), 3);
    }

    #[test]
    fn same_file_ignores_separators_and_drive_case() {
        assert!(super::same_file(
            "C:\\w\\objects/rules/x.yaml",
            "c:\\w\\objects\\rules\\x.yaml"
        ));
        assert!(super::same_file("/w/objects/x.yaml", "/w/objects/x.yaml"));
        assert!(!super::same_file("/w/objects/x.yaml", "/w/objects/y.yaml"));
    }

    #[test]
    fn vocabularies_suggest_by_the_shared_rule() {
        let tlp = vocab_for_field("tlp").expect("the tlp vocabulary");
        assert_eq!(tlp.suggest("ambr").as_deref(), Some("amber"));
        assert_eq!(tlp.suggest("AMBER").as_deref(), Some("amber"));
        assert_eq!(tlp.suggest("whitish"), None);
    }
    use super::*;
    use opentide_core::codes;

    /// #2002: an index rebuilt from the entries it kept copies none of them;
    /// each clone is the same entry, with the same fields.
    #[test]
    fn a_cloned_index_entry_is_the_same_entry() {
        let source = "name: Règle 😀\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.1\ndetection_model: 00000000-0000-4000-8002-000000000001\n";
        let entry = index_object("objects/rules/r.yaml", source).unwrap();
        let index: Arc<[IndexedObject]> = vec![entry.clone(), entry.clone()].into();
        assert!(index.iter().all(|kept| IndexedObject::ptr_eq(kept, &entry)));
        assert_eq!(index[0].name, "Règle 😀");
        assert!(index[1].names("00000000-0000-4000-8002-000000000001"));
        let twin = index_object("objects/rules/r.yaml", source).unwrap();
        assert!(!IndexedObject::ptr_eq(&twin, &entry));
    }

    /// The object checks are `opentide-workspace`'s `validate` (UC-2.6,
    /// #821): an object with a broken UUID, an unknown TLP, a dangling
    /// reference, a file name that is not its slug, no author, a duplicate
    /// UUID and a deprecated key gets none of those findings here.
    #[test]
    fn the_object_checks_are_left_to_validate() {
        let broken = r#"
name: Some Rule
metadata:
  uuid: not-a-uuid
  schema: rule::1.0
  tlp: clearr
detection_model: 00000000-0000-4000-8002-00000000ffff
meta:
  tlp: clear
"#;
        assert!(index_object("objects/rules/twin.yaml", broken).is_some());
        let diagnostics = analyze(AnalyzeInput {
            path: "objects/rules/not-the-slug.yaml",
            source: broken,
            elastic_tenants: &[],
        })
        .diagnostics;
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        // A file that is not YAML is validate's `yaml_parse`, not a finding here.
        let unparsed = analyze(AnalyzeInput {
            path: "objects/rules/x.yaml",
            source: "name: [",
            elastic_tenants: &[],
        });
        assert!(unparsed.diagnostics.is_empty());
        assert!(!codes::ALL.contains(&"filename_slug"));
    }

    const RULE: &str = r#"
name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
description: |
  test
status: STAGING
severity: High
detection_model: 00000000-0000-4000-8002-000000000001
response:
  alert_severity: High
configurations:
  sentinel:
    query: |
      SecurityEvent
      | where EventID == 4688
      | take 1
"#;

    fn shape_findings(source: &str) -> Vec<(String, String, Range)> {
        analyze(AnalyzeInput {
            path: "objects/rules/rule.yaml",
            source,
            elastic_tenants: &[],
        })
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::SCHEMA_VALIDATION)
        .map(|d| {
            (
                d.field_path.unwrap_or_default().join("."),
                d.message,
                d.range,
            )
        })
        .collect()
    }

    const VALID_RULE: &str = r#"name: Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000002
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Someone
  #reviewed: YYYY-MM-DD
description: |
  test
detection_model: 00000000-0000-4000-8002-000000000001
response:
  alert_severity: High
configurations:
  splunk:
    status: DESIGN
    query: index=main
"#;

    #[test]
    fn a_valid_object_has_no_shape_finding() {
        assert_eq!(shape_findings(VALID_RULE), vec![]);
        let older = VALID_RULE.replace("rule::1.1", "rule::1.0");
        assert_eq!(shape_findings(&older), vec![]);
    }

    #[test]
    fn a_merge_key_fills_the_fields_it_merges() {
        // YAML 1.2 leaves `<<` an ordinary key (crates/opentide-schema/YAML.md);
        // the object's shape is `validate`'s, so the engine reports none.
        let source = VALID_RULE.replace(
            "    status: DESIGN\n",
            "    <<: &base\n      status: DESIGN\n",
        );
        assert_eq!(shape_findings(&source), vec![]);
    }

    #[test]
    fn a_quoted_query_key_is_still_the_query() {
        let source = VALID_RULE.replace("rule::1.1", "rule::1.0").replace(
            "    query: index=main\n",
            "    \"query\": |\n      index=main | statz\n",
        );
        let queries = extract_injections(&source);
        assert_eq!(queries.len(), 1, "{queries:?}");
        assert_eq!(&*queries[0].inner, "index=main | statz");
    }

    #[test]
    fn an_indentation_indicator_with_a_shallower_line_does_not_panic() {
        // `|2`: the first line is indented further than a later one holding
        // a multi-byte character. Cutting that line at the first line's
        // indentation split the character.
        let source = "name: Rule\nmetadata:\n  schema: rule::1.1\nconfigurations:\n  sentinel:\n    query: |2\n        SecurityEvent\n      xé\n";
        let queries = extract_injections(source);
        assert_eq!(queries.len(), 1);
        assert!(queries[0].inner.ends_with("xé"), "{:?}", queries[0].inner);
    }

    #[test]
    fn a_revision_the_catalog_does_not_know_reports_no_unknown_key() {
        let source = VALID_RULE.replace("rule::1.1", "rule::7.0").replace(
            "  author: Someone\n",
            "  author: Someone\n  future_field: 1\n",
        );
        assert!(
            shape_findings(&source)
                .iter()
                .all(|(path, _, _)| path != "metadata.future_field")
        );
    }

    #[test]
    fn non_ascii_text_keeps_later_query_positions_exact() {
        // `🔥` is four bytes and two UTF-16 units; `é` is two bytes and one unit.
        for prefix in ["\"ab\"", "\"é\"", "\"🔥🔥\""] {
            let src = format!(
                "name: Rule\nmetadata:\n  schema: rule::1.0\nconfigurations:\n  sentinel:\n    query: |\n      SecurityEvent\n      | where Account == {prefix} | wher EventID == 1\n"
            );
            let (query,) = match extract_injections(&src).as_slice() {
                [query] => (query.clone(),),
                other => panic!("{other:?}"),
            };
            assert_eq!(query.host_map.len(), query.inner.len());
            assert_eq!(
                src.get(query.host_span.start..query.host_span.start + 13)
                    .unwrap(),
                "SecurityEvent"
            );
            let r = analyze(AnalyzeInput {
                path: "objects/rules/rule.yaml",
                source: &src,
                elastic_tenants: &[],
            });
            let d = r
                .diagnostics
                .iter()
                .find(|d| d.code == codes::KQL_UNKNOWN_OPERATOR)
                .expect("wher");
            let line = src.lines().nth(d.range.start.line as usize).unwrap();
            let units: Vec<u16> = line.encode_utf16().collect();
            let at = String::from_utf16(&units[d.range.start.character as usize..]).unwrap();
            assert!(at.starts_with("wher"), "{prefix}: {at:?}");
            assert_eq!(d.range.start.line, d.range.end.line, "{prefix}");
        }
    }

    fn threat_src(threat_body: &str) -> String {
        format!(
            r#"
name: Simulated Actor
criticality: High
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
  schema: threat::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
threat:
{threat_body}"#
        )
    }

    fn analyze_threat(threat_body: &str) -> TideAnalyzeResult {
        let src = threat_src(threat_body);
        analyze(AnalyzeInput {
            path: "objects/threats/t.yaml",
            source: &src,
            elastic_tenants: &[],
        })
    }

    #[test]
    fn valid_threat_lists_are_not_schema_errors() {
        let r = analyze_threat(
            "  severity: Substantial incident\n  impact:\n    - Data Breach\n  leverage:\n    - Information Gathering\n  viability: Likely\n",
        );
        let bad = ["impact", "leverage", "severity", "viability"];
        assert!(
            !r.diagnostics.iter().any(|d| {
                matches!(
                    d.code.as_str(),
                    codes::SCHEMA_VALIDATION | codes::VOCAB_UNKNOWN
                ) && d.field_path.as_ref().is_some_and(|path| {
                    path.len() == 2 && path[0] == "threat" && bad.contains(&path[1].as_str())
                })
            }),
            "{:?}",
            r.diagnostics
        );
    }

    #[test]
    fn language_for_field_path_table() {
        assert_eq!(
            language_for_field_path(&["configurations", "sentinel", "query"]),
            Some(LanguageId::Kql)
        );
        assert_eq!(
            language_for_field_path(&["configurations", "splunk", "search"]),
            Some(LanguageId::Spl)
        );
        assert_eq!(
            language_for_field_path(&["configurations", "crowdstrike", "query"]),
            Some(LanguageId::Cql)
        );
        assert_eq!(
            language_for_field_path(&["configurations", "crowdstrike", "details"]),
            None
        );
        assert_eq!(
            language_for_field_path(&["configurations", "carbon_black_cloud", "query"]),
            Some(LanguageId::Lucene)
        );
        assert_eq!(
            language_for_field_path(&["configurations", "sysdig", "condition"]),
            Some(LanguageId::Falco)
        );
    }

    /// Every field of every built-in platform's block that holds a query,
    /// and fields next to them that do not.
    #[test]
    fn every_platform_names_the_fields_that_hold_its_queries() {
        use opentide_schema::platforms::PlatformId;
        let accepted: &[(PlatformId, &[&str], LanguageId)] = &[
            (PlatformId::Sentinel, &["query"], LanguageId::Kql),
            (PlatformId::MicrosoftDefender, &["query"], LanguageId::Kql),
            (PlatformId::Splunk, &["query"], LanguageId::Spl),
            (PlatformId::Splunk, &["search"], LanguageId::Spl),
            (PlatformId::CarbonBlackCloud, &["query"], LanguageId::Lucene),
            (PlatformId::Graylog, &["query"], LanguageId::Lucene),
            (PlatformId::Sysdig, &["condition"], LanguageId::Falco),
            (PlatformId::Crowdstrike, &["query"], LanguageId::Cql),
            (
                PlatformId::Harfanglab,
                &["yara", "signature"],
                LanguageId::Yara,
            ),
            (
                PlatformId::Bitdefender,
                &["yara", "signature"],
                LanguageId::Yara,
            ),
            (PlatformId::GoogleSecops, &["setup"], LanguageId::Yaral),
            (PlatformId::GoogleSecops, &["events"], LanguageId::Yaral),
            (PlatformId::GoogleSecops, &["outcome"], LanguageId::Yaral),
            (PlatformId::GoogleSecops, &["condition"], LanguageId::Yaral),
            (PlatformId::GoogleSecops, &["export"], LanguageId::Yaral),
            (
                PlatformId::Exabeam,
                &["sequences", "0", "query"],
                LanguageId::Exabeam,
            ),
            (
                PlatformId::Exabeam,
                &["sequences", "12", "query"],
                LanguageId::Exabeam,
            ),
            (
                PlatformId::SentinelOne,
                &["condition", "single_event", "query"],
                LanguageId::S1ql,
            ),
            (
                PlatformId::SentinelOne,
                &["condition", "correlation", "sub_queries", "1", "query"],
                LanguageId::S1ql,
            ),
        ];
        for (platform, field, language) in accepted {
            assert_eq!(
                platform_field_language(*platform, field),
                Some(*language),
                "{platform:?} {field:?}"
            );
        }
        let refused: &[(PlatformId, &[&str])] = &[
            (PlatformId::Sentinel, &["search"]),
            (PlatformId::Sentinel, &["query", "x"]),
            (PlatformId::Sysdig, &["query"]),
            (PlatformId::Harfanglab, &["yara", "strings"]),
            (PlatformId::Bitdefender, &["yara"]),
            (PlatformId::GoogleSecops, &["query"]),
            (PlatformId::Exabeam, &["sequences", "", "query"]),
            (PlatformId::Exabeam, &["sequences", "x", "query"]),
            (PlatformId::Exabeam, &["query"]),
            (PlatformId::Elastic, &["query"]),
            (PlatformId::SentinelOne, &["query"]),
            (PlatformId::SentinelOne, &["condition", "query"]),
            (
                PlatformId::SentinelOne,
                &["condition", "single_event", "query", "x"],
            ),
            (
                PlatformId::SentinelOne,
                &["condition", "correlation", "sub_queries", "x", "query"],
            ),
            (
                PlatformId::SentinelOne,
                &["condition", "correlation", "sub_queries", "", "query"],
            ),
        ];
        for (platform, field) in refused {
            assert_eq!(
                platform_field_language(*platform, field),
                None,
                "{platform:?} {field:?}"
            );
        }
    }

    #[test]
    fn a_google_secops_export_section_is_extracted() {
        let source = "configurations:\n  google_secops:\n    events: |\n      \
                      $e.metadata.event_type = \"PROCESS_LAUNCH\"\n    export: |\n      \
                      $ip = $e.principal.ip\n";
        let injected = extract_injections(source);
        let export = injected
            .iter()
            .find(|query| query.field_path == ["configurations", "google_secops", "export"])
            .unwrap_or_else(|| panic!("no export in {injected:?}"));
        assert_eq!(export.language, LanguageId::Yaral);
        assert_eq!(export.platform, PlatformId::GoogleSecops);
    }

    /// Every built-in platform's hunt language, and a key that is no
    /// platform (a plugin's block, a typo) holding no query.
    #[test]
    fn every_platform_says_which_language_its_hunts_are() {
        use opentide_schema::platforms::PlatformId;
        let expected = |platform: PlatformId| match platform {
            PlatformId::Sentinel | PlatformId::MicrosoftDefender => Some(LanguageId::Kql),
            PlatformId::Splunk => Some(LanguageId::Spl),
            PlatformId::CarbonBlackCloud | PlatformId::Graylog => Some(LanguageId::Lucene),
            PlatformId::Crowdstrike => Some(LanguageId::Cql),
            PlatformId::GoogleSecops => Some(LanguageId::Yaral),
            PlatformId::Exabeam => Some(LanguageId::Exabeam),
            PlatformId::Datadog => Some(LanguageId::Datadog),
            PlatformId::Elastic => Some(LanguageId::Esql),
            // PowerQuery, the search profile of S1QL.
            PlatformId::SentinelOne => Some(LanguageId::S1ql),
            // Sysdig's query is a block's `condition`, never a hunt's.
            PlatformId::Sysdig
            | PlatformId::Harfanglab
            | PlatformId::Bitdefender
            | PlatformId::Rapid7 => None,
        };
        for platform in PlatformId::ALL {
            assert_eq!(
                hunt_query_language(platform.as_str(), Some("esql")),
                expected(platform),
                "{platform:?}"
            );
        }
        assert_eq!(hunt_query_language("acme", None), None);
        assert_eq!(
            language_for_field_path(&["configurations", "acme", "query"]),
            None
        );
        assert_eq!(
            language_for_field_path(&["configurations", "sentinel", "query", "x"]),
            None
        );
        assert_eq!(
            language_for_field_path(&["configurations", "exabeam", "sequences", "3", "query"]),
            Some(LanguageId::Exabeam)
        );
        assert_eq!(
            language_for_field_path(&["configurations", "exabeam", "sequences", "x", "query"]),
            None
        );
    }

    #[test]
    fn extracts_block_scalar_kql() {
        let inj = extract_injections(RULE);
        assert_eq!(inj.len(), 1);
        assert_eq!(inj[0].language, LanguageId::Kql);
        assert!(inj[0].inner.contains("SecurityEvent"));
        assert!(
            !inj[0].inner.contains("      SecurityEvent"),
            "indent should be stripped: {:?}",
            inj[0].inner
        );
    }

    #[test]
    fn extracts_splunk_flow_search() {
        let src = "configurations:\n  splunk:\n    search: index=main | head 1\n";
        let inj = extract_injections(src);
        assert_eq!(inj.len(), 1);
        assert_eq!(inj[0].language, LanguageId::Spl);
        assert_eq!(&*inj[0].inner, "index=main | head 1");
    }

    #[test]
    fn detection_model_absence_is_not_a_schema_error() {
        let src = RULE.replace(
            "detection_model: 00000000-0000-4000-8002-000000000001\n",
            "",
        );
        let r = analyze(AnalyzeInput {
            path: "objects/rules/sentinel-kql-rule.yaml",
            source: &src,
            elastic_tenants: &[],
        });
        assert!(
            !r.diagnostics.iter().any(|d| {
                d.message.contains("detection_model") && d.code == codes::SCHEMA_VALIDATION
            }),
            "{:?}",
            r.diagnostics
        );
    }

    /// The rule fixture with its `detection_model` naming `target`.
    fn rule_naming(target: &str) -> String {
        RULE.replace("00000000-0000-4000-8002-000000000001", target)
    }

    fn invalid_refs(source: &str) -> Vec<Diagnostic> {
        analyze(AnalyzeInput {
            path: "objects/rules/sentinel-kql-rule.yaml",
            source,
            elastic_tenants: &[],
        })
        .diagnostics
        .into_iter()
        .filter(|d| d.code == codes::INVALID_REF)
        .collect()
    }

    #[test]
    fn detection_model_naming_an_objective_is_valid() {
        let found = invalid_refs(&rule_naming("00000000-0000-4000-8002-000000000001"));
        assert!(found.is_empty(), "{found:?}");
    }

    #[test]
    fn detection_model_naming_a_signal_is_valid() {
        // #213: a signal lives inside its objective; opentide accepts its UUID.
        for signal in [
            "00000000-0000-4000-8099-000000000001",
            "00000000-0000-4000-8099-000000000002",
        ] {
            let found = invalid_refs(&rule_naming(signal));
            assert!(found.is_empty(), "{signal}: {found:?}");
        }
    }

    #[test]
    fn injected_kql_tokens_land_on_yaml() {
        let r = analyze(AnalyzeInput {
            path: "objects/rules/sentinel-kql-rule.yaml",
            source: RULE,
            elastic_tenants: &[],
        });
        assert!(
            r.tokens.iter().any(|t| t.capture == "tide.property"),
            "{:?}",
            r.tokens
                .iter()
                .map(|t| t.capture.as_str())
                .collect::<Vec<_>>()
        );
        assert!(
            r.tokens
                .iter()
                .any(|t| t.capture == "keyword" || t.capture == "function" || t.capture == "type"),
            "expected inner KQL tokens, got {:?}",
            r.tokens.iter().map(|t| &t.capture).collect::<Vec<_>>()
        );
    }

    fn token_text<'a>(
        source: &'a str,
        tokens: &'a [HighlightToken],
        capture: &str,
    ) -> Vec<&'a str> {
        tokens
            .iter()
            .filter(|t| t.capture == capture)
            .map(|t| source.get(t.span.start..t.span.end).unwrap())
            .collect()
    }

    #[test]
    fn tide_values_use_legend_captures() {
        let r = analyze(AnalyzeInput {
            path: "objects/rules/sentinel-kql-rule.yaml",
            source: RULE,
            elastic_tenants: &[],
        });
        let uuid_vals = token_text(RULE, &r.tokens, "tide.uuid");
        assert!(
            uuid_vals.contains(&"00000000-0000-4000-8003-000000000001"),
            "{uuid_vals:?}"
        );
        let schema_vals = token_text(RULE, &r.tokens, "tide.schema");
        assert!(schema_vals.contains(&"rule::1.0"), "{schema_vals:?}");
        // A rule-level status has no enum and no default since opentide#745.
        assert!(!token_text(RULE, &r.tokens, "constant").contains(&"STAGING"));
        assert!(token_text(RULE, &r.tokens, "constant").contains(&"clear"));
        assert!(token_text(RULE, &r.tokens, "constant").contains(&"High"));
        let uuid_keys = token_text(RULE, &r.tokens, "tide.property");
        assert!(uuid_keys.contains(&"uuid"), "{uuid_keys:?}");
        let starts: Vec<usize> = r.tokens.iter().map(|t| t.span.start).collect();
        let mut sorted = starts.clone();
        sorted.sort_unstable();
        assert_eq!(starts, sorted, "semantic tokens must be in document order");
    }

    #[test]
    fn carbon_black_query_is_lucene_in_its_dialect() {
        let src = r#"name: Carbon Black rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000019
  schema: rule::1.0
configurations:
  carbon_black_cloud:
    enabled: true
    schema: platform::carbon_black_cloud::1.0
    query: |
      process_name:cmd.exe AND _exists_:parent_name
      AND netconn_count:[1 TO
      5]
"#;
        let r = analyze(AnalyzeInput {
            path: "objects/rules/carbon-black-rule.yaml",
            source: src,
            elastic_tenants: &[],
        });
        let lucene: Vec<_> = r
            .diagnostics
            .iter()
            .filter(|d| d.code.starts_with("lucene_"))
            .collect();
        // `_exists_` is Elasticsearch-only; the newline inside the range is
        // fine because deploy joins lines with spaces.
        assert!(
            lucene
                .iter()
                .any(|d| d.code == codes::LUCENE_ELASTICSEARCH_ONLY
                    && d.field_path.as_deref()
                        == Some(
                            &[
                                "configurations".to_string(),
                                "carbon_black_cloud".into(),
                                "query".into()
                            ][..]
                        )),
            "{lucene:?}"
        );
        assert!(
            lucene
                .iter()
                .all(|d| d.severity != opentide_core::Severity::Error),
            "{lucene:?}"
        );
    }

    #[test]
    fn hunts_query_injects_from_system_field() {
        // Real objects put `system:` and `query:` as same-indent mapping siblings
        // under `- purpose:`, not as a nested child of `- system:`.
        let src = r#"
name: Hunt
metadata:
  uuid: 00000000-0000-4000-8003-000000000099
  schema: rule::1.0
response:
  procedure:
    searches:
    - purpose: Check for Shai-Hulud network IOC egress from the device
      system: microsoft_defender
      query: |-
        DeviceNetworkEvents
        | take 1
configurations:
  crowdstrike:
    query: index=main
"#;
        let r = analyze(AnalyzeInput {
            path: "objects/rules/hunt.yaml",
            source: src,
            elastic_tenants: &[],
        });
        assert!(
            r.tokens.iter().any(|t| t.capture == "type"
                && src.get(t.span.start..t.span.end).unwrap() == "DeviceNetworkEvents"),
            "{:?}",
            r.tokens
                .iter()
                .map(|t| (
                    t.capture.as_str(),
                    src.get(t.span.start..t.span.end).unwrap()
                ))
                .collect::<Vec<_>>()
        );
        let purpose_keys = token_text(src, &r.tokens, "tide.property");
        assert!(purpose_keys.contains(&"purpose"), "{purpose_keys:?}");
        // The CrowdStrike block's query is CQL: `index` is a field.
        assert!(
            r.tokens.iter().any(|t| t.capture == "property"
                && src.get(t.span.start..t.span.end).unwrap() == "index"),
            "{:?}",
            r.tokens
        );
    }

    #[test]
    fn snippet_matches_generate_templates() {
        // `tests/snippets.rs` compares each with opentide-schema's generator.
        assert!(snippet("rule").unwrap().contains("schema: rule::1.0"));
    }

    #[test]
    fn crowdstrike_query_is_cql() {
        let rule = |query: &str| {
            format!(
                "name: X\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000099\n  schema: rule::1.0\nconfigurations:\n  crowdstrike:\n    query: |\n      {query}\n"
            )
        };
        let found = |src: &str| {
            analyze(AnalyzeInput {
                path: "objects/rules/x.yaml",
                source: src,
                elastic_tenants: &[],
            })
            .diagnostics
            .into_iter()
            .filter(|d| d.code.starts_with("cql_"))
            .collect::<Vec<_>>()
        };
        assert_eq!(
            found(&rule("#event_simpleName=ProcessRollup2 | groupBy(aid)")),
            vec![]
        );
        let src = rule("#event_simpleName=ProcessRollup2 | groupBi(aid)");
        let d = found(&src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::CQL_UNKNOWN_FUNCTION);
        assert_eq!(
            d[0].field_path.as_deref(),
            Some(
                &[
                    "configurations".to_string(),
                    "crowdstrike".into(),
                    "query".into()
                ][..]
            )
        );
        // Placed on the YAML, where `groupBi` is written.
        let start = opentide_core::position_to_offset(&src, d[0].range.start);
        assert!(
            src.get(start..).unwrap().starts_with("groupBi"),
            "{:?}",
            src.get(start..)
        );
        // The rule block is a correlation rule: correlate() takes no other aggregate.
        let d = found(&rule(
            "correlate(A: { a=1 }, B: { b=1 | aid <=> A.aid }, within=5m) | count()",
        ));
        assert!(
            d.iter().any(|d| d.code == codes::CQL_CORRELATE_AGGREGATE),
            "{d:#?}"
        );
    }

    #[test]
    fn markdown_description_uses_markdown_captures() {
        let src = r#"
name: Markdown Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000099
  schema: rule::1.0
description: |-
  #### MDR Technical Details
  Aggregates `DeviceFileEvents` to flag hosts.
  - Threshold: `PathThreshold = 15`
  1. Review the sample paths
response:
  alert_severity: High
  procedure:
    analysis: |-
      1. Review the sample paths
configurations:
  microsoft_defender:
    enabled: true
    alert:
      title: Hello
      recommendation: |-
        Isolate the `host`
    schedule:
      frequency: 1H
"#;
        let r = analyze(AnalyzeInput {
            path: "objects/rules/markdown-rule.yaml",
            source: src,
            elastic_tenants: &[],
        });
        let pairs: Vec<(&str, &str)> = r
            .tokens
            .iter()
            .map(|t| {
                (
                    t.capture.as_str(),
                    src.get(t.span.start..t.span.end).unwrap(),
                )
            })
            .collect();
        assert!(
            pairs
                .iter()
                .any(|(c, t)| *c == "markdown.heading" && t.contains("####")),
            "{pairs:?}"
        );
        assert!(
            pairs
                .iter()
                .any(|(c, t)| *c == "markdown.code" && t.contains("DeviceFileEvents")),
            "{pairs:?}"
        );
        assert!(
            pairs.iter().any(|(c, _)| *c == "markdown.list"),
            "{pairs:?}"
        );
        assert!(
            pairs
                .iter()
                .any(|(c, t)| *c == "tide.property" && *t == "alert"),
            "alert should be a Tide property, got {pairs:?}"
        );
        assert!(
            pairs
                .iter()
                .any(|(c, t)| *c == "tide.property" && *t == "microsoft_defender"),
            "{pairs:?}"
        );
        assert!(
            pairs
                .iter()
                .any(|(c, t)| *c == "tide.property" && *t == "schedule"),
            "{pairs:?}"
        );
        assert!(
            pairs
                .iter()
                .any(|(c, t)| *c == "tide.property" && *t == "recommendation"),
            "{pairs:?}"
        );
        assert!(
            !pairs.iter().any(|(c, t)| *c == "property" && *t == "alert"),
            "alert must not fall through to generic property: {pairs:?}"
        );
    }

    #[test]
    fn go_to_definition_and_refs() {
        let obj = index_object("objects/objectives/o.yaml", "name: Obj\nmetadata:\n  uuid: 00000000-0000-4000-8002-000000000001\n  schema: objective::1.0\n").unwrap();
        let ws = [obj];
        assert!(definition(&ws, "00000000-0000-4000-8002-000000000001").is_some());
        let rule = index_object("objects/rules/sentinel-kql-rule.yaml", RULE).unwrap();
        let ws = [ws[0].clone(), rule];
        assert!(!find_refs(&ws, "00000000-0000-4000-8002-000000000001").is_empty());
    }

    /// #850: the engine reads Tide YAML with the loader `validate` uses.
    fn analyzed(source: &str) -> TideAnalyzeResult {
        analyze(AnalyzeInput {
            path: "objects/rules/r.yaml",
            source,
            elastic_tenants: &[],
        })
    }

    const WHER: &str = "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8003-000000000001\n  schema: rule::1.0\nconfigurations:\n  sentinel:\n    query: |\n      SecurityEvent\n      | wher EventID == 1\n";

    #[test]
    fn a_field_read_as_text_keeps_a_scalar_as_written() {
        let source = WHER.replace("name: R", "name: 0x1F");
        let symbols = analyzed(&source).symbols;
        assert_eq!(symbols[0].name, "0x1F");
        let source = WHER.replace("schema: rule::1.0", "schema: 1.10");
        assert_eq!(analyzed(&source).symbols[0].kind, "1.10");
        let object = TideObject::parse(&WHER.replace("name: R", "name: &n !!int 12")).unwrap();
        assert_eq!(object.name.as_deref(), Some("12"));
        assert_eq!(
            TideObject::parse(&WHER.replace("name: R", "name: ~"))
                .unwrap()
                .name,
            None
        );
    }

    #[test]
    fn an_object_of_another_shape_has_no_findings() {
        for shape in ["name: [R]", "name: {a: b}", "metadata: x\nname: R"] {
            let source = WHER.replacen("name: R", shape, 1);
            let result = analyzed(&source);
            assert!(
                result.diagnostics.is_empty(),
                "{shape}: {:?}",
                result.diagnostics
            );
            assert!(result.symbols.is_empty(), "{shape}");
        }
        assert!(TideObject::parse("- a\n").is_none());
        assert!(TideObject::parse("").is_none());
    }

    #[test]
    fn a_text_the_loader_refuses_has_no_findings_and_a_deep_one_has_them() {
        let codes = |source: &str| -> Vec<String> {
            analyzed(source)
                .diagnostics
                .into_iter()
                .map(|d| d.code)
                .collect()
        };
        assert_eq!(codes(WHER), [codes::KQL_UNKNOWN_OPERATOR]);
        // `validate` reports these as `yaml_parse`: a tag outside the core
        // schema, a key written twice, an integer past 64 bits.
        for refused in [
            "extra: !Ref x\n",
            "name: S\n",
            "big: 18446744073709551615\n",
        ] {
            let source = format!("{WHER}{refused}");
            assert!(codes(&source).is_empty(), "{refused}");
            assert!(index_object("r.yaml", &source).is_none(), "{refused}");
        }
        // Nesting past serde_yaml's 128 levels loads, as `validate` loads it.
        let deep = format!("{WHER}deep: {}{}\n", "[".repeat(200), "]".repeat(200));
        assert_eq!(codes(&deep), [codes::KQL_UNKNOWN_OPERATOR]);
        assert!(index_object("r.yaml", &deep).is_some());
    }

    #[test]
    fn a_cursor_inside_an_escape_lands_on_its_character_boundary() {
        // The escape decodes to `é`, two bytes that map onto its backslash
        // and its `u`: a cursor on the `u` once landed on the second byte.
        // Its hex digits map onto nothing and land on a boundary as well.
        let source =
            "name: R\nconfigurations:\n  sentinel:\n    query: \"T | where A == \\u00e9\"\n";
        let escape = source.find("\\u00e9").unwrap();
        for offset in escape..escape + "\\u00e9".len() {
            let (inj, inner) = injection_at_offset(source, offset).unwrap();
            assert!(inj.inner.is_char_boundary(inner), "{offset} -> {inner}");
        }
        for offset in [escape, escape + 1] {
            let (inj, inner) = injection_at_offset(source, offset).unwrap();
            assert_eq!(inj.inner.get(inner..).unwrap(), "\u{e9}", "{offset}");
        }
    }

    /// The end of a HarfangLab `yara.condition` line, where the cursor is
    /// while it is typed, is in the assembled rule (#1685): no injection
    /// covered it, so completion there offered nothing.
    #[test]
    fn a_cursor_at_the_end_of_a_decomposed_yara_line_is_in_the_rule() {
        let source = "name: R\nconfigurations:\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n        $cmd and #cmd > 1\n";
        let end = source.find("> 1").unwrap() + "> 1".len();
        let (inj, inner) = injection_at_offset(source, end).unwrap();
        assert!(
            inj.inner
                .get(..inner)
                .unwrap()
                .ends_with("$cmd and #cmd > 1"),
            "{inner}"
        );
        assert!(!inj.is_synthetic(inner.saturating_sub(1)));
        // The end of the strings line, too; not a byte past the newline.
        let strings_end = source.find("ascii").unwrap() + "ascii".len();
        let (inj, inner) = injection_at_offset(source, strings_end).unwrap();
        assert!(
            inj.inner
                .get(..inner)
                .unwrap()
                .ends_with("\"cmd.exe\" ascii"),
            "{inner}"
        );
        assert!(injection_at_offset(source, end + 1).is_none());
    }

    /// What is typed after a decomposed line and not in the assembled text
    /// (#1685 review): the blanks the block drops, and a new line of the
    /// block at its indentation; not a line less indented, which is the
    /// next key's. The end of the first of two lines, and of a line ending
    /// in a character of several bytes, map too.
    #[test]
    fn completion_sees_what_is_typed_after_a_decomposed_line() {
        let head = "name: R\nconfigurations:\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii // café\n      condition: |\n";
        // Blanks after `$cmd`: the block keeps them, the assembled text not.
        let source = format!("{head}        $cmd \n");
        let at = source.rfind("$cmd ").unwrap() + "$cmd ".len();
        let (inj, inner, typed) = injection_typed_at(&source, at).unwrap();
        assert!(inj.inner.get(..inner).unwrap().ends_with("$cmd"), "{inner}");
        assert_eq!(typed, " ");
        // A new line in the block, indented as its lines are.
        let source = format!("{head}        $cmd and\n        ");
        let (inj, inner, typed) = injection_typed_at(&source, source.len()).unwrap();
        assert!(
            inj.inner.get(..inner).unwrap().ends_with("$cmd and"),
            "{inner}"
        );
        assert_eq!(typed, "\n        ");
        // Hover and definition do not take it: nothing is written there.
        assert!(injection_at_offset(&source, source.len()).is_none());
        // Less indented than the block: the next key's line, not the rule.
        let source = format!("{head}        $cmd and\n      ");
        assert!(injection_typed_at(&source, source.len()).is_none());
        // The end of the first of two lines.
        let source = format!("{head}        $cmd and\n        #cmd > 1\n");
        let at = source.find("$cmd and").unwrap() + "$cmd and".len();
        let (inj, inner, typed) = injection_typed_at(&source, at).unwrap();
        assert!(
            inj.inner.get(..inner).unwrap().ends_with("$cmd and"),
            "{inner}"
        );
        assert_eq!(typed, "");
        assert!(inj.inner.get(inner..).unwrap().starts_with('\n'));
        // A line ending in `é`, two bytes.
        let at = source.find("café").unwrap() + "café".len();
        let (inj, inner, typed) = injection_typed_at(&source, at).unwrap();
        assert!(
            inj.inner.get(..inner).unwrap().ends_with("// café"),
            "{inner}"
        );
        assert_eq!(typed, "");
    }

    #[test]
    fn a_cursor_after_a_short_escape_of_a_long_character_lands_after_it() {
        // `\L` is two source bytes for U+2028's three: its last byte once
        // mapped onto `f` as well, and a cursor before `f` landed before
        // U+2028.
        let source = "name: R\nconfigurations:\n  sentinel:\n    query: \"T\\Lfoo\"\n";
        let f = source.find("foo").unwrap();
        let (inj, inner) = injection_at_offset(source, f).unwrap();
        assert_eq!(inj.inner.get(inner..).unwrap(), "foo");
        for offset in [f - 2, f - 1] {
            let (inj, inner) = injection_at_offset(source, offset).unwrap();
            assert_eq!(inj.inner.get(inner..).unwrap(), "\u{2028}foo", "{offset}");
        }
    }

    /// #1946: keys, drive letters and names among multi-byte text.
    #[test]
    fn keys_paths_and_names_with_multi_byte_text() {
        assert_eq!(super::line_key("  key: é😀\n"), Some(("key", 2, 5)));
        assert_eq!(super::line_key("  clé: 1"), None);
        assert!(super::same_file("C:\\w\\é😀.yaml", "c:/w/é😀.yaml"));
        assert!(!super::same_file("É:/w", "é:/w"));
        assert!(!super::same_file("😀:/w", "😀:/x"));
        let source = "# é😀\nname: \"Règle 😀\"\n";
        let range = super::name_range(source, "Règle 😀");
        assert_eq!((range.start.line, range.start.character), (1, 7));
        assert_eq!(range.end.character, 7 + 8);
    }

    /// #3359: what is typed after a decomposed line is read on lines ended by
    /// a lone `\r`: the column of the block's lines and of the new line. The
    /// injections come from the `\r` text itself (#3378).
    #[test]
    fn completion_sees_what_is_typed_on_lines_ending_in_cr() {
        let head = "name: R\nconfigurations:\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n";
        let typed_at = |tail: &str| {
            let lf = format!("{head}{tail}");
            let cr = lf.replace('\n', "\r");
            let inj = extract_injections(&cr).into_iter().next().unwrap();
            assembled_line_end(&cr, &inj, cr.len(), true).map(|(_, typed)| typed.to_owned())
        };
        assert_eq!(
            typed_at("        $cmd and\n        ").as_deref(),
            Some("\r        ")
        );
        // Less indented than the block (by one column, and by two): the next
        // key's line, not the rule.
        assert_eq!(typed_at("        $cmd and\n       "), None);
        assert_eq!(typed_at("        $cmd and\n      "), None);
    }

    /// #3359: highlighting numbers the lines of a document as LSP 3.17 does:
    /// the tokens are the same where the lines end in `\n`, `\r\n` or a
    /// lone `\r` (a comment's end, a key's value, a block's lines).
    #[test]
    fn highlight_reads_lines_ending_in_cr() {
        let spec = HighlightSpec::shared().expect("spec");
        let lf = "# c\nname: R\nmetadata:\n  tlp: clear\n  uuid: 00000000-0000-4000-8003-000000000001\nconfigurations:\n  sentinel:\n    query: |\n      T\n";
        let want = highlight_tide(spec, lf, &[]);
        assert!(want.len() > 4, "{want:?}");
        for break_ in ["\r", "\r\n"] {
            let text = lf.replace('\n', break_);
            let got = highlight_tide(spec, &text, &[]);
            assert_eq!(got.len(), want.len(), "{break_:?}: {got:?}");
            let extra = break_.len() - 1;
            for (g, w) in got.iter().zip(&want) {
                let shift =
                    |at: usize| at + lf.bytes().take(at).filter(|b| *b == b'\n').count() * extra;
                assert_eq!(
                    g.span,
                    ByteSpan::new(shift(w.span.start), shift(w.span.end))
                );
                assert_eq!(g.capture, w.capture, "{break_:?}");
                assert_eq!(g.range.start.line, w.range.start.line, "{break_:?}");
            }
        }
    }

    /// An indented comment is coloured from its `#`, not from its line's start.
    #[test]
    fn an_indented_comment_is_highlighted_from_its_hash() {
        let spec = HighlightSpec::shared().expect("spec");
        let source = "metadata:\n  # why\n  tlp: clear\n";
        let comments: Vec<ByteSpan> = highlight_tide(spec, source, &[])
            .into_iter()
            .filter(|token| token.capture == "comment")
            .map(|token| token.span)
            .collect();
        assert_eq!(comments, [ByteSpan::new(12, 17)]);
    }

    /// #3359: the `name` value is looked for on the key's own line, which a
    /// lone `\r` ends.
    #[test]
    fn the_name_is_looked_for_on_the_keys_line_ending_in_cr() {
        let source = "name:\rdescription: Rule\r";
        let range = super::name_range(source, "Rule");
        assert_eq!(range, span_to_range(source, ByteSpan::new(0, 4)));
    }

    /// #3378: the same queries, at the same LSP positions, whether the lines
    /// end in `\n`, `\r\n` or a lone `\r`: a literal, a folded, a plain, a
    /// double-quoted and a single-quoted scalar, with empty lines, and a
    /// HarfangLab rule assembled from several fields.
    #[test]
    fn injections_are_the_same_whatever_ends_the_lines() {
        let lf = "name: R\nconfigurations:\n  sentinel:\n    query: |\n      T\n\n      | where a == 1\n  splunk:\n    query: >-\n      index=a\n\n      | head 1\n  elastic:\n    type: query\n    language: kuery\n    query: \"message: a\n      b\n\n      c\"\n  crowdstrike:\n    query: 'x\n\n      y'\n  graylog:\n    query: a\n      b\n  harfanglab:\n    yara:\n      strings: |\n        $cmd = \"cmd.exe\" ascii\n      condition: |\n        $cmd\n";
        let want = extract_injections(lf);
        assert!(want.len() >= 5, "{want:?}");
        for break_ in ["\r\n", "\r"] {
            let text = lf.replace('\n', break_);
            let got = extract_injections(&text);
            assert_eq!(got.len(), want.len(), "{break_:?}");
            for (g, w) in got.iter().zip(&want) {
                assert_eq!(g.field_path, w.field_path, "{break_:?}");
                assert_eq!(g.inner, w.inner, "{break_:?}");
                assert_eq!(g.language, w.language, "{break_:?}");
                // Where each query is, as an editor counts it: the lines
                // and columns of its extent and of every byte it maps.
                let at = |text: &str, span: ByteSpan| span_to_range(text, span);
                assert_eq!(at(&text, g.host_span), at(lf, w.host_span), "{break_:?}");
                assert_eq!(g.host_map.len(), w.host_map.len(), "{break_:?}");
                for (gm, wm) in g.host_map.iter().zip(w.host_map.iter()) {
                    let (gr, wr) = (
                        at(&text, ByteSpan::new(*gm, *gm)),
                        at(lf, ByteSpan::new(*wm, *wm)),
                    );
                    // A folded line's break maps to a position on the line
                    // it ends: the same line and column in every copy.
                    assert_eq!(gr, wr, "{break_:?} {} {gm} {wm}", g.inner);
                }
            }
        }
    }

    /// A query many hunts name by an alias is read and analysed once, and each hunt has the
    /// findings it would have with the text written out (#4744).
    #[test]
    fn a_query_many_entries_name_is_analysed_once() {
        let text = format!("SecurityEvent | tak 5 // {}", "z".repeat(5000));
        let file = |first: &str, other: &str, entries: usize| {
            let hunts =
                format!("      - system: sentinel\n        query: {other}\n").repeat(entries);
            format!(
                "name: Objective\nmetadata:\n  schema: objective::1.0\nresponse:\n  procedure:\n    searches:\n      - system: sentinel\n        query: {first}\n{hunts}      - system: microsoft_defender\n        query: {other}\n"
            )
        };
        let codes = |source: &str| -> Vec<(String, Vec<String>)> {
            analyze_queries(source, &[])
                .into_iter()
                .map(|found| {
                    let codes = found.diagnostics.into_iter().map(|d| {
                        assert_eq!(d.field_path.as_ref(), Some(&found.query.field_path));
                        d.code
                    });
                    (found.query.field_path.join("."), codes.collect())
                })
                .collect()
        };
        let source = file(&format!("&q '{text}'"), "*q", 200);
        let queries = extract_injections(&source);
        assert_eq!(queries.len(), 202);
        for query in &queries {
            assert!(Arc::ptr_eq(&query.inner, &queries[0].inner));
            assert!(Arc::ptr_eq(&query.host_map, &queries[0].host_map));
        }
        let before = ANALYZED_BYTES.with(std::cell::Cell::get);
        let found = codes(&source);
        let analysed = ANALYZED_BYTES.with(std::cell::Cell::get) - before;
        assert_eq!(analysed, 2 * text.len(), "once for each platform");
        assert!(
            found.iter().all(|(_, codes)| !codes.is_empty()),
            "{found:?}"
        );
        let quoted = format!("'{text}'");
        let written = file(&quoted, &quoted, 2);
        assert_eq!(
            codes(&file(&format!("&q {quoted}"), "*q", 2)),
            codes(&written)
        );
    }
}
